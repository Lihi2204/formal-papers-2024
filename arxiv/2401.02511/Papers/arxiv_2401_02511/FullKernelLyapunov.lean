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
public import Papers.arxiv_2401_02511.PerturbedTargetPDE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Estimate and Constants for the Full-Kernel DeepONet Gain Scheduler

Formalizes the stability constants and `H¹` Lyapunov decay estimate (`\ref{lemma:V_bound}`)
for the full-kernel perturbed target system of `arXiv:2401.02511v1`: thresholds
(`fullKernelR0`, `fullKernelEpsStar`, `fullKernelPsi0`, `fullKernelDelta`, `fullKernelRho`,
`fullKernelF`, `fullKernelM`, `fullKernelOmega0`) and `lemma_V_bound`.

## Main declarations

- `Papers.arxiv_2401_02511.fullKernelR0`, `Papers.arxiv_2401_02511.fullKernelEpsStar`,
  `Papers.arxiv_2401_02511.fullKernelPsi0`, `Papers.arxiv_2401_02511.fullKernelDelta`,
  `Papers.arxiv_2401_02511.fullKernelRho`, `Papers.arxiv_2401_02511.fullKernelF`,
  `Papers.arxiv_2401_02511.fullKernelM`, `Papers.arxiv_2401_02511.fullKernelOmega0`
- `Papers.arxiv_2401_02511.lemma_V_bound`

## Source correspondence & errata

- `\label{lemma:V_bound}`: `fullKernelR0`, `fullKernelEpsStar`, `lemma_V_bound`.
- Thresholds for `\label{lemma:local_stability_target}`,
  and `\label{theorem:loc_stability_base}`: `fullKernelPsi0`, `fullKernelDelta`,
  `fullKernelRho`, `fullKernelF`, `fullKernelM`, `fullKernelOmega0`.
- Errata: `\eqref{eq:wx_1_bound}` (`main.tex:718`) omits a factor of 2 (`(a + b)^2 ≤ 2a^2 + 2b^2`)
  giving `4 Ω̄^2 V w_x^2(0, t) + 2 ε^2 (1 + B_β + Ω̄)^2 w^2(0, t)`; `\eqref{eq:wt_def}`
  (`main.tex:536`) and `w_{xt}` (`main.tex:699`) misplace a parenthesis; `\eqref{eq:I_13}`
  (`main.tex:670`) writes `\delta(x, t)` for `\delta(x, w(0, t))`; `\eqref{eq:I_23}`–`24`
  (`main.tex:707-708`) write `w_x(w, t)` for `w_x(x, t)`; `main.tex:909-910` writes `e^{-c^* t}`
  for `e^{-c t / 2}`; `\ref{lemma:V_bound}` (`main.tex:619, 786`) is slacked to
  `fullKernelR0 := (1 / 2) * min R_3 (B_ν^2 / 2)` so `u(0, t) ∈ (-B_ν, B_ν)` stays open.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter Metric Set Topology intervalIntegral
open MeasureTheory (volume)

/-! ### 1. Explicit Full-Kernel Stability Thresholds and Asymptotics -/

section StabilityConstants

private noncomputable def fkA (Bβ Bβν Bβx Bβxν : ℝ) : ℝ := max (max Bβ Bβν) (max Bβx Bβxν)
private noncomputable def fkKNu (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  let α := fkA Bβ Bβν Bβx Bβxν; α * Real.exp α * (1 + α)
private noncomputable def fkKXNu (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  let α := fkA Bβ Bβν Bβx Bβxν; α * Real.exp α * (1 + 2 * α) + α ^ 2 * Real.exp α * (α + 1)
private noncomputable def fkL1 (Bβ : ℝ) : ℝ := (Bβ + (1 + Bβ)) * Real.exp (1 + Bβ)
private noncomputable def fkOm1 (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  (fkKNu Bβ Bβν Bβx Bβxν + 1) * (fkL1 Bβ + 1)
private noncomputable def fkOmX1 (Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  fkL1 Bβ * (fkKNu Bβ Bβν Bβx Bβxν + 1) + (1 + fkL1 Bβ) * (fkKXNu Bβ Bβν Bβx Bβxν + 1)
private noncomputable def fkOmX2 (Bβ Bβν Bβx Bβxν : ℝ) : ℝ := fkKNu Bβ Bβν Bβx Bβxν + 1
private noncomputable def fkR1 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  Real.exp (-c) / (16 * fkOm1 Bβ Bβν Bβx Bβxν ^ 2)
private noncomputable def fkR2 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (fkR1 c Bβ Bβν Bβx Bβxν) (c * Real.exp (-c) / (32 * fkOm1 Bβ Bβν Bβx Bβxν ^ 2))
private noncomputable def fkR3 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (fkR2 c Bβ Bβν Bβx Bβxν) (c * Real.exp (-c) /
    (64 * (fkOmX1 Bβ Bβν Bβx Bβxν ^ 2 + fkOmX2 Bβ Bβν Bβx Bβxν ^ 2)))
private noncomputable def fkE1 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min 1 (1 / Real.sqrt (2 + 8 * Real.exp c * (1 + Bβ + fkOm1 Bβ Bβν Bβx Bβxν) ^ 2))
private noncomputable def fkE2 (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (fkE1 c Bβ Bβν Bβx Bβxν)
    (Real.sqrt ((c / 4) / (c / 4 + 4 * (1 + Bβ) ^ 2 * ((Real.exp c - 1) / c))))
private noncomputable def fkKH (Bβ : ℝ) : ℝ := 1 + Bβ * Real.exp Bβ
private noncomputable def fkKHX (Bβ Bβx : ℝ) : ℝ :=
  1 + (Bβx + Bβ ^ 2 * Real.exp Bβ + Bβx * Bβ * Real.exp Bβ)
private noncomputable def fkLHX (Bβ Bβx : ℝ) : ℝ :=
  fkKHX Bβ Bβx + fkKH Bβ * fkL1 Bβ + fkKHX Bβ Bβx * fkL1 Bβ

/-- Explicit Lyapunov initial radius `R_0` from `\ref{lemma:V_bound}` (`M' / 2`). -/
noncomputable def fullKernelR0 (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (fkR3 c Bβ Bβν Bβx Bβxν) (Bν ^ 2 / 2)
lemma fullKernelR0_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    fullKernelR0 Bν c Bβ Bβν Bβx Bβxν =
      let α := max (max Bβ Bβν) (max Bβx Bβxν); let kBarν := α * Real.exp α * (1 + α)
      let kBarXν := α * Real.exp α * (1 + 2 * α) + α ^ 2 * Real.exp α * (α + 1)
      let lBar1 := (Bβ + (1 + Bβ)) * Real.exp (1 + Bβ); let ΩBar1 := (kBarν + 1) * (lBar1 + 1)
      let ΩBarX1 := lBar1 * (kBarν + 1) + (1 + lBar1) * (kBarXν + 1); let ΩBarX2 := kBarν + 1
      let R1 := Real.exp (-c) / (16 * ΩBar1 ^ 2)
      let R2 := min R1 (c * Real.exp (-c) / (32 * ΩBar1 ^ 2))
      let R3 := min R2 (c * Real.exp (-c) / (64 * (ΩBarX1 ^ 2 + ΩBarX2 ^ 2)))
      (1 / 2 : ℝ) * min R3 (Bν ^ 2 / 2) := by
  rw [fullKernelR0.eq_1, fkR3.eq_1, fkR2.eq_1, fkR1.eq_1, fkOmX2.eq_1, fkOmX1.eq_1,
    fkOm1.eq_1, fkL1.eq_1, fkKXNu.eq_1, fkKNu.eq_1, fkA.eq_1]

/-- Explicit DeepONet approximation accuracy threshold `\epsilon^*` from `\ref{lemma:V_bound}`. -/
noncomputable def fullKernelEpsStar (c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (fkE2 c Bβ Bβν Bβx Bβxν)
    (Real.sqrt ((c / 4) / (4 * (1 + Bβ + Bβx) ^ 2 * ((Real.exp c - 1) / c))))
lemma fullKernelEpsStar_def (c Bβ Bβν Bβx Bβxν : ℝ) :
    fullKernelEpsStar c Bβ Bβν Bβx Bβxν =
      let α := max (max Bβ Bβν) (max Bβx Bβxν); let kBarν := α * Real.exp α * (1 + α)
      let lBar1 := (Bβ + (1 + Bβ)) * Real.exp (1 + Bβ); let ΩBar1 := (kBarν + 1) * (lBar1 + 1)
      let ε1 := min 1 (1 / Real.sqrt (2 + 8 * Real.exp c * (1 + Bβ + ΩBar1) ^ 2))
      let ε2 := min ε1
        (Real.sqrt ((c / 4) / (c / 4 + 4 * (1 + Bβ) ^ 2 * ((Real.exp c - 1) / c))))
      min ε2 (Real.sqrt ((c / 4) / (4 * (1 + Bβ + Bβx) ^ 2 * ((Real.exp c - 1) / c)))) := by
  rw [fullKernelEpsStar.eq_1, fkE2.eq_1, fkE1.eq_1, fkOm1.eq_1, fkL1.eq_1, fkKNu.eq_1, fkA.eq_1]

/-- Target-system $H^1$ stability threshold `\Psi_0 = 2 e^{-c} R_0`
(`\ref{lemma:local_stability_target}`). -/
noncomputable def fullKernelPsi0 (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  2 * Real.exp (-c) * fullKernelR0 Bν c Bβ Bβν Bβx Bβxν
lemma fullKernelPsi0_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν =
      2 * Real.exp (-c) * fullKernelR0 Bν c Bβ Bβν Bβx Bβxν := fullKernelPsi0.eq_1 ..

/-- Target-to-plant norm upper bound `\delta` (`\ref{lemma:equiv_norm_target_base}`, `ε = 1`). -/
noncomputable def fullKernelDelta (Bβ Bβx : ℝ) : ℝ :=
  6 + 4 * fkKH Bβ ^ 2 + 4 * fkKHX Bβ Bβx ^ 2
lemma fullKernelDelta_def (Bβ Bβx : ℝ) :
    fullKernelDelta Bβ Bβx =
      let kHatBar := 1 + Bβ * Real.exp Bβ
      let kHatXBar := 1 + (Bβx + Bβ ^ 2 * Real.exp Bβ + Bβx * Bβ * Real.exp Bβ)
      6 + 4 * kHatBar ^ 2 + 4 * kHatXBar ^ 2 := by
  rw [fullKernelDelta.eq_1, fkKH.eq_1, fkKHX.eq_1]

/-- Plant-to-target norm upper bound `\rho` (`\ref{lemma:equiv_norm_target_base}`, `ε = 1`). -/
noncomputable def fullKernelRho (Bβ Bβx : ℝ) : ℝ :=
  7 + 4 * fkL1 Bβ ^ 2 + 4 * fkLHX Bβ Bβx ^ 2
lemma fullKernelRho_def (Bβ Bβx : ℝ) :
    fullKernelRho Bβ Bβx =
      let kHatBar := 1 + Bβ * Real.exp Bβ
      let kHatXBar := 1 + (Bβx + Bβ ^ 2 * Real.exp Bβ + Bβx * Bβ * Real.exp Bβ)
      let lHatBar := (Bβ + (1 + Bβ)) * Real.exp (1 + Bβ)
      let lHatXBar := kHatXBar + kHatBar * lHatBar + kHatXBar * lHatBar
      7 + 4 * lHatBar ^ 2 + 4 * lHatXBar ^ 2 := by
  rw [fullKernelRho.eq_1, fkLHX.eq_1, fkL1.eq_1, fkKHX.eq_1, fkKH.eq_1]

/-- Combined norm-equivalence constant `f(\breve{B}) = \rho \delta`
(`\ref{theorem:loc_stability_base}`). -/
noncomputable def fullKernelF (Bβ Bβx : ℝ) : ℝ := fullKernelRho Bβ Bβx * fullKernelDelta Bβ Bβx
lemma fullKernelF_def (Bβ Bβx : ℝ) :
    fullKernelF Bβ Bβx = fullKernelRho Bβ Bβx * fullKernelDelta Bβ Bβx := fullKernelF.eq_1 ..

/-- Exponential overshoot constant `M(c, \breve{B}) = f e^c`
(`\ref{theorem:loc_stability_base}`). -/
noncomputable def fullKernelM (c Bβ Bβx : ℝ) : ℝ := fullKernelF Bβ Bβx * Real.exp c
lemma fullKernelM_def (c Bβ Bβx : ℝ) :
    fullKernelM c Bβ Bβx = fullKernelF Bβ Bβx * Real.exp c := fullKernelM.eq_1 ..

/-- Plant $H^1$ region of attraction `\Omega_0 = \min(\Psi_0 / \delta, B_\nu^2)`
(`\ref{theorem:loc_stability_base}`). -/
noncomputable def fullKernelOmega0 (Bν c Bβ Bβν Bβx Bβxν : ℝ) : ℝ :=
  min (fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν / fullKernelDelta Bβ Bβx) (Bν ^ 2)
lemma fullKernelOmega0_def (Bν c Bβ Bβν Bβx Bβxν : ℝ) :
    fullKernelOmega0 Bν c Bβ Bβν Bβx Bβxν =
      min (fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν / fullKernelDelta Bβ Bβx) (Bν ^ 2) :=
  fullKernelOmega0.eq_1 ..

private lemma fkA_nn {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) : 0 ≤ fkA Bβ Bβν Bβx Bβxν :=
  h0.trans ((le_max_left _ _).trans (le_max_left _ _))
private lemma fk_nn {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) :
    0 ≤ fkKNu Bβ Bβν Bβx Bβxν ∧ 0 ≤ fkKXNu Bβ Bβν Bβx Bβxν ∧ 0 ≤ fkL1 Bβ ∧
    1 ≤ fkOm1 Bβ Bβν Bβx Bβxν ∧ 1 ≤ fkOmX1 Bβ Bβν Bβx Bβxν ∧ 1 ≤ fkOmX2 Bβ Bβν Bβx Bβxν := by
  have hα := fkA_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hk : 0 ≤ fkKNu Bβ Bβν Bβx Bβxν := by dsimp [fkKNu]; positivity
  have hkx : 0 ≤ fkKXNu Bβ Bβν Bβx Bβxν := by dsimp [fkKXNu]; positivity
  have hl : 0 ≤ fkL1 Bβ := by dsimp [fkL1]; positivity
  refine ⟨hk, hkx, hl, ?_, ?_, ?_⟩ <;> [dsimp [fkOm1]; dsimp [fkOmX1]; dsimp [fkOmX2]] <;>
    nlinarith
private lemma fk_mono {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ} (h0 : 0 ≤ Bβ)
    (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    fkKNu Bβ Bβν Bβx Bβxν ≤ fkKNu Bβ' Bβν' Bβx' Bβxν' ∧
    fkKXNu Bβ Bβν Bβx Bβxν ≤ fkKXNu Bβ' Bβν' Bβx' Bβxν' ∧ fkL1 Bβ ≤ fkL1 Bβ' ∧
    fkOm1 Bβ Bβν Bβx Bβxν ≤ fkOm1 Bβ' Bβν' Bβx' Bβxν' ∧
    fkOmX1 Bβ Bβν Bβx Bβxν ≤ fkOmX1 Bβ' Bβν' Bβx' Bβxν' ∧
    fkOmX2 Bβ Bβν Bβx Bβxν ≤ fkOmX2 Bβ' Bβν' Bβx' Bβxν' := by
  have hα0 := fkA_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hα := max_le_max (max_le_max h1 h1ν) (max_le_max h1x h1xν); have hα' := hα0.trans hα
  have h0' := h0.trans h1
  have hk : fkKNu Bβ Bβν Bβx Bβxν ≤ fkKNu Bβ' Bβν' Bβx' Bβxν' := by dsimp [fkKNu, fkA] at *; gcongr
  have hkx : fkKXNu Bβ Bβν Bβx Bβxν ≤ fkKXNu Bβ' Bβν' Bβx' Bβxν' := by
    dsimp [fkKXNu, fkA] at *; gcongr
  have hl : fkL1 Bβ ≤ fkL1 Bβ' := by dsimp [fkL1]; gcongr
  obtain ⟨hk0, _, hl0, _⟩ := fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hk' := hk0.trans hk; have hl' := hl0.trans hl
  refine ⟨hk, hkx, hl, ?_, ?_, ?_⟩ <;> [dsimp [fkOm1]; dsimp [fkOmX1]; dsimp [fkOmX2]] <;> gcongr
private lemma fkR3_pos {c Bβ Bβν Bβx Bβxν : ℝ} (hc : 0 < c) (h0 : 0 ≤ Bβ) :
    0 < fkR3 c Bβ Bβν Bβx Bβxν := by
  obtain ⟨_, _, _, h1, h2, h3⟩ := fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  exact lt_min (lt_min (by dsimp [fkR1]; positivity) (by positivity)) (by positivity)
private lemma fkR3_anti {c Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ} (hc : 0 < c)
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    fkR3 c Bβ' Bβν' Bβx' Bβxν' ≤ fkR3 c Bβ Bβν Bβx Bβxν := by
  obtain ⟨_, _, _, hm1, hmx1, hmx2⟩ := fk_mono h0 h1 h1ν h1x h1xν
  obtain ⟨_, _, _, h1o, hx1, hx2⟩ := fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  exact min_le_min (min_le_min (by dsimp [fkR1]; gcongr) (by gcongr)) (by gcongr)
/-- Positivity of `fullKernelR0` when `Bν > 0`, `c > 0`, and `Bβ ≥ 0`. -/
lemma fullKernelR0_pos {Bν c Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (hc : 0 < c) (h0 : 0 ≤ Bβ) :
    0 < fullKernelR0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_pos (by norm_num) (lt_min (fkR3_pos hc h0) (by positivity))
/-- `fullKernelR0` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma fullKernelR0_antitoneOn {Bν c : ℝ} (hc : 0 < c) {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ}
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    fullKernelR0 Bν c Bβ' Bβν' Bβx' Bβxν' ≤ fullKernelR0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_le_mul_of_nonneg_left (min_le_min (fkR3_anti hc h0 h1 h1ν h1x h1xν) le_rfl) (by norm_num)
/-- Decay rate `fullKernelR0 = O(c * exp(-c))` as `c → ∞`. -/
lemma fullKernelR0_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (h0 : 0 ≤ Bβ) :
    (fun c ↦ fullKernelR0 Bν c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ c * Real.exp (-c) := by
  have hΩ := (fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0).2.2.2.1
  refine Asymptotics.isBigO_iff.mpr ⟨1 / (64 * fkOm1 Bβ Bβν Bβx Bβxν ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  rw [Real.norm_of_nonneg (fullKernelR0_pos hBν hc h0).le,
    Real.norm_of_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _))) (by norm_num)).trans_eq (by ring)
private lemma exp_sub_one_div_pos {c : ℝ} (hc : 0 < c) : 0 < (Real.exp c - 1) / c :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)) hc
/-- Positivity of `fullKernelEpsStar` when `c > 0`, `Bβ ≥ 0`, `Bβx ≥ 0`. -/
lemma fullKernelEpsStar_pos {c Bβ Bβν Bβx Bβxν : ℝ} (hc : 0 < c) (h0 : 0 ≤ Bβ) (h0x : 0 ≤ Bβx) :
    0 < fullKernelEpsStar c Bβ Bβν Bβx Bβxν := by
  have hΩ := (fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0).2.2.2.1
  have hE := exp_sub_one_div_pos hc; have hB : 0 < 1 + Bβ + Bβx := by linarith
  exact lt_min (lt_min (lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
    (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))))
    (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))
/-- Upper bound `fullKernelEpsStar ≤ 1`. -/
lemma fullKernelEpsStar_le_one (c Bβ Bβν Bβx Bβxν : ℝ) :
    fullKernelEpsStar c Bβ Bβν Bβx Bβxν ≤ 1 :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
/-- `fullKernelEpsStar` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma fullKernelEpsStar_antitoneOn {c : ℝ} (hc : 0 < c) {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ}
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h0x : 0 ≤ Bβx) (h1x : Bβx ≤ Bβx')
    (h1xν : Bβxν ≤ Bβxν') :
    fullKernelEpsStar c Bβ' Bβν' Bβx' Bβxν' ≤ fullKernelEpsStar c Bβ Bβν Bβx Bβxν := by
  have hΩ := (fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0).2.2.2.1
  have hmΩ := (fk_mono h0 h1 h1ν h1x h1xν).2.2.2.1
  have hE := exp_sub_one_div_pos hc; have hB : 0 < 1 + Bβ + Bβx := by linarith
  exact min_le_min (min_le_min (min_le_min le_rfl (one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))))
    (Real.sqrt_le_sqrt (by gcongr))) (Real.sqrt_le_sqrt (by gcongr))
/-- Decay rate `fullKernelEpsStar = O(exp(-c / 2))` as `c → ∞`. -/
lemma fullKernelEpsStar_isBigO {Bβ Bβν Bβx Bβxν : ℝ} (h0 : 0 ≤ Bβ) (h0x : 0 ≤ Bβx) :
    (fun c ↦ fullKernelEpsStar c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ Real.exp (-c / 2) := by
  have hΩ := (fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0).2.2.2.1
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  have hrad : 4 * Real.exp c ≤ 2 + 8 * Real.exp c * (1 + Bβ + fkOm1 Bβ Bβν Bβx Bβxν) ^ 2 := by
    have : 4 ≤ (1 + Bβ + fkOm1 Bβ Bβν Bβx Bβxν) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos c]
  have hsqrt : Real.sqrt (4 * Real.exp c) = 2 * Real.exp (c / 2) := by
    rw [show 4 * Real.exp c = (2 * Real.exp (c / 2)) ^ 2 by
      rw [mul_pow, sq (Real.exp (c / 2)), ← Real.exp_add, add_halves]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [Real.norm_of_nonneg (fullKernelEpsStar_pos hc h0 h0x).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt hrad)).trans_eq ?_)))
  rw [hsqrt, show -c / 2 = -(c / 2) by ring, Real.exp_neg]; field_simp
/-- Positivity of `fullKernelPsi0`. -/
lemma fullKernelPsi0_pos {Bν c Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (hc : 0 < c) (h0 : 0 ≤ Bβ) :
    0 < fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_pos (mul_pos zero_lt_two (Real.exp_pos _)) (fullKernelR0_pos hBν hc h0)
/-- `fullKernelPsi0` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma fullKernelPsi0_antitoneOn {Bν c : ℝ} (hc : 0 < c) {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ}
    (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν') (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    fullKernelPsi0 Bν c Bβ' Bβν' Bβx' Bβxν' ≤ fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν :=
  mul_le_mul_of_nonneg_left (fullKernelR0_antitoneOn hc h0 h1 h1ν h1x h1xν) (by positivity)
/-- Decay rate `fullKernelPsi0 = O(c * exp(-2 * c))` as `c → ∞`. -/
lemma fullKernelPsi0_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (h0 : 0 ≤ Bβ) :
    (fun c ↦ fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ c * Real.exp (-2 * c) := by
  have hmul := (Asymptotics.isBigO_refl (fun c : ℝ ↦ 2 * Real.exp (-c)) atTop).mul
    (fullKernelR0_isBigO Bν (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν h0)
  have h2 : (fun c : ℝ ↦ 2 * Real.exp (-c) * (c * Real.exp (-c))) =O[atTop]
      fun c ↦ c * Real.exp (-2 * c) :=
    (Asymptotics.isBigO_const_mul_self 2 (fun c ↦ c * Real.exp (-2 * c)) atTop).congr'
      (Eventually.of_forall fun c ↦ by
        dsimp only; rw [show -2 * c = -c + -c by ring, Real.exp_add]; ring) EventuallyEq.rfl
  exact (hmul.trans h2).congr' (Eventually.of_forall fun _ ↦ (fullKernelPsi0_def ..).symm)
    EventuallyEq.rfl
/-- Lower bound `6 ≤ fullKernelDelta Bβ Bβx` (strictly positive everywhere). -/
lemma six_le_fullKernelDelta (Bβ Bβx : ℝ) : 6 ≤ fullKernelDelta Bβ Bβx := by
  dsimp [fullKernelDelta]; nlinarith [sq_nonneg (fkKH Bβ), sq_nonneg (fkKHX Bβ Bβx)]
/-- Positivity of `fullKernelDelta`. -/
lemma fullKernelDelta_pos (Bβ Bβx : ℝ) : 0 < fullKernelDelta Bβ Bβx :=
  lt_of_lt_of_le (by norm_num) (six_le_fullKernelDelta Bβ Bβx)
private lemma fullKernelDelta_mono {Bβ Bβ' Bβx Bβx' : ℝ} (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ')
    (h0x : 0 ≤ Bβx) (h1x : Bβx ≤ Bβx') : fullKernelDelta Bβ Bβx ≤ fullKernelDelta Bβ' Bβx' := by
  have hk0 : 0 ≤ fkKH Bβ := by dsimp [fkKH]; positivity
  have hkx0 : 0 ≤ fkKHX Bβ Bβx := by dsimp [fkKHX]; positivity
  have h0' := h0.trans h1; have h0x' := h0x.trans h1x
  have hk : fkKH Bβ ≤ fkKH Bβ' := by dsimp [fkKH]; gcongr
  have hkx : fkKHX Bβ Bβx ≤ fkKHX Bβ' Bβx' := by dsimp [fkKHX]; gcongr
  dsimp [fullKernelDelta]; gcongr
/-- Lower bound `7 ≤ fullKernelRho Bβ Bβx` (strictly positive everywhere). -/
lemma seven_le_fullKernelRho (Bβ Bβx : ℝ) : 7 ≤ fullKernelRho Bβ Bβx := by
  dsimp [fullKernelRho]; nlinarith [sq_nonneg (fkL1 Bβ), sq_nonneg (fkLHX Bβ Bβx)]
/-- Positivity of `fullKernelRho`. -/
lemma fullKernelRho_pos (Bβ Bβx : ℝ) : 0 < fullKernelRho Bβ Bβx :=
  lt_of_lt_of_le (by norm_num) (seven_le_fullKernelRho Bβ Bβx)
/-- Positivity of `fullKernelF`. -/
lemma fullKernelF_pos (Bβ Bβx : ℝ) : 0 < fullKernelF Bβ Bβx :=
  mul_pos (fullKernelRho_pos Bβ Bβx) (fullKernelDelta_pos Bβ Bβx)
/-- Positivity of `fullKernelM`. -/
lemma fullKernelM_pos (c Bβ Bβx : ℝ) : 0 < fullKernelM c Bβ Bβx :=
  mul_pos (fullKernelF_pos Bβ Bβx) (Real.exp_pos c)
/-- Positivity of `fullKernelOmega0`. -/
lemma fullKernelOmega0_pos {Bν c Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (hc : 0 < c) (h0 : 0 ≤ Bβ) :
    0 < fullKernelOmega0 Bν c Bβ Bβν Bβx Bβxν :=
  lt_min (div_pos (fullKernelPsi0_pos hBν hc h0) (fullKernelDelta_pos Bβ Bβx)) (by positivity)
/-- `fullKernelOmega0` is antitone in `(Bβ, Bβν, Bβx, Bβxν)` on `[0, ∞)^4`. -/
lemma fullKernelOmega0_antitoneOn {Bν c : ℝ} (hBν : 0 < Bν) (hc : 0 < c)
    {Bβ Bβ' Bβν Bβν' Bβx Bβx' Bβxν Bβxν' : ℝ} (h0 : 0 ≤ Bβ) (h1 : Bβ ≤ Bβ') (h1ν : Bβν ≤ Bβν')
    (h0x : 0 ≤ Bβx) (h1x : Bβx ≤ Bβx') (h1xν : Bβxν ≤ Bβxν') :
    fullKernelOmega0 Bν c Bβ' Bβν' Bβx' Bβxν' ≤ fullKernelOmega0 Bν c Bβ Bβν Bβx Bβxν :=
  min_le_min (div_le_div₀ (fullKernelPsi0_pos hBν hc h0).le
    (fullKernelPsi0_antitoneOn hc h0 h1 h1ν h1x h1xν) (fullKernelDelta_pos Bβ Bβx)
    (fullKernelDelta_mono h0 h1 h0x h1x)) le_rfl
/-- Decay rate `fullKernelOmega0 = O(c * exp(-2 * c))` as `c → ∞`. -/
lemma fullKernelOmega0_isBigO (Bν : ℝ) {Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) (h0 : 0 ≤ Bβ) :
    (fun c ↦ fullKernelOmega0 Bν c Bβ Bβν Bβx Bβxν) =O[atTop] fun c ↦ c * Real.exp (-2 * c) := by
  refine (Asymptotics.IsBigO.of_bound (1 / 6) ?_).trans
    (fullKernelPsi0_isBigO Bν (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν h0)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  have hp := fullKernelPsi0_pos (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν hc h0
  rw [Real.norm_of_nonneg (fullKernelOmega0_pos hBν hc h0).le, Real.norm_of_nonneg hp.le]
  exact ((min_le_left _ _).trans (div_le_div_of_nonneg_left hp.le (by norm_num)
    (six_le_fullKernelDelta Bβ Bβx))).trans_eq (by ring)

end StabilityConstants

/-! ### 2. Lyapunov Estimate for the Perturbed Target System (`lemma:V_bound`) -/

section TargetLyapunov

private lemma two_mul_sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]
private lemma cont_exp_Icc (c : ℝ) : ContinuousOn (fun x ↦ Real.exp (c * x)) (Icc 0 1) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma cmul {X : Type*} [TopologicalSpace X] (a : ℝ) {f : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ a * f x) s := continuousOn_const.fun_mul hf
private lemma ii_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable g volume 0 1 :=
  (hg.mono (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable
private lemma slice_x_Icc {g : ℝ → ℝ → ℝ} {t₁ t₂ t : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) (ht : t ∈ Icc t₁ t₂) :
    ContinuousOn (fun x ↦ g x t) (Icc 0 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩
private lemma slice_u_Ici {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun x ↦ g x t) (Icc 0 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma cont_int_param {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) :
    ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..1, g x τ) (Icc t₁ t₂) := by
  let px := Set.projIcc (0 : ℝ) 1 zero_le_one; let pt := Set.projIcc t₁ t₂ ht
  have hpx : Continuous (fun x : ℝ ↦ (px x : ℝ)) := continuous_subtype_val.comp continuous_projIcc
  have hpt : Continuous (fun τ : ℝ ↦ (pt τ : ℝ)) := continuous_subtype_val.comp continuous_projIcc
  have hG : Continuous (Function.uncurry fun τ x ↦ g (px x) (pt τ)) :=
    hg.comp_continuous ((hpx.comp continuous_snd).prodMk (hpt.comp continuous_fst))
      fun q ↦ ⟨(px q.2).2, (pt q.1).2⟩
  refine (continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := (0 : ℝ))
    hG continuous_const).continuousOn.congr fun τ hτ ↦ integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  simp [px, pt, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem ht hτ]

private lemma cs_exp_prod_Icc (c : ℝ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) : (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x| * |g x|) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) *
        (∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2) := by
  have he := cont_exp_Icc c; have hf2 := ii_Icc (he.fun_mul (hf.fun_pow 2))
  have hg2 := ii_Icc (he.fun_mul (hg.fun_pow 2))
  have hfg := ii_Icc ((he.fun_mul hf.abs).fun_mul hg.abs)
  set A := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2
  set B := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x| * |g x|
  set C := ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2
  have hA0 : 0 ≤ A := integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hB0 : 0 ≤ B := integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hC0 : 0 ≤ C := integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hq (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (|f x| - t * |g x|) ^ 2 :=
      integral_nonneg zero_le_one fun _ _ ↦ by positivity
    rwa [integral_congr (g := fun x ↦ Real.exp (c * x) * f x ^ 2 -
        2 * t * (Real.exp (c * x) * |f x| * |g x|) + t ^ 2 * (Real.exp (c * x) * g x ^ 2))
        (fun _ _ ↦ by rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring),
      integral_add (hf2.sub (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2)),
      integral_sub hf2 (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
  rcases eq_or_lt_of_le hB0 with hBz | hBp
  · rw [← hBz]; nlinarith only [hA0, hC0]
  · rcases eq_or_lt_of_le hC0 with hCz | hCp
    · have ht := hq ((A + 1) / (2 * B)); rw [← hCz, mul_zero, add_zero] at ht
      have heq : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith only [ht, heq]
    · have hid : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
        field_simp; ring
      linarith only [mul_nonneg hC0 (hq (B / C)), hid]

private lemma cs_exp_Icc (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) := by
  simpa using cs_exp_prod_Icc c hf (continuousOn_const (c := (1 : ℝ)))

private lemma integral_exp_mul_eq {c : ℝ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x)) = (Real.exp c - 1) / c := by
  simpa [mul_zero, mul_one, Real.exp_zero, sub_div] using integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ Real.exp (c * x) / c) (f' := fun x ↦ Real.exp (c * x)) (a := 0) (b := 1)
    (fun x _ ↦ ((((hasDerivAt_id' x).const_mul c).exp).div_const c).congr_deriv (by field_simp))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)

private lemma integral_exp_mul_le {c : ℝ} (hc : 0 < c) : (Real.exp c - 1) / c ≤ Real.exp c := by
  rw [div_le_iff₀ hc]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-c)) (Real.exp_pos c).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma ibp_exp_sq (c : ℝ) {g gx : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hgx : ContinuousOn gx (Icc 0 1))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (gx x) (Icc 0 1) x) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x * gx x) =
      (Real.exp c / 2) * g 1 ^ 2 - g 0 ^ 2 / 2 -
        c * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2) := by
  have he := cont_exp_Icc c; have hi1 := ii_Icc ((cmul c he).fun_mul (hg.fun_pow 2))
  have hi2 := ii_Icc (he.fun_mul ((cmul 2 hg).fun_mul hgx))
  have hftc := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun x ↦ Real.exp (c * x) * g x ^ 2)
    (f' := fun x ↦ c * Real.exp (c * x) * g x ^ 2 + Real.exp (c * x) * (2 * g x * gx x))
    (he.fun_mul (hg.fun_pow 2)) (fun x hx ↦ ((((by simpa [mul_comm] using
      ((hasDerivAt_id' x).const_mul c).exp) : HasDerivAt (fun r ↦ Real.exp (c * r))
      (c * Real.exp (c * x)) x).mul (((hd x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).pow 2)).congr_deriv (by dsimp; ring))) (hi1.add hi2)
  rw [integral_add hi1 hi2] at hftc
  have hcon : (∫ x in (0 : ℝ)..1, c * Real.exp (c * x) * g x ^ 2) =
      c * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr fun _ _ ↦ by ring
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul] at hftc; rw [hcon] at hftc; linarith

/-- Spatial derivative `HasDerivWithinAt` of the full-kernel backstepping transform. -/
lemma w_hasDeriv_dx {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : 0 ≤ t)
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun ξ ↦ backsteppingTransform kHat u ξ t)
      (dx (backsteppingTransform kHat u) x t) (Icc 0 1) x :=
  have hu := slice_u_Ici (isClosedLoopPlantSolution_continuousOn hsol) ht
  have hux := slice_u_Ici (isClosedLoopPlantSolution_dx_continuousOn hsol) ht
  have hdx := fun _ hξ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ ht
  (backsteppingTransform_hasDerivWithinAt_dx hkHat hu hux hdx hu0 hx).congr_deriv
    (dx_backsteppingTransform_ibp hkHat hu hux hdx hu0 hx).symm

private lemma wx_hasDeriv_dx {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hkHat : HasRectC11Regularity Bν kHat) (hsol : IsClosedLoopPlantSolution β kHat u)
    {t : ℝ} (ht : 0 ≤ t) (hu0 : u 0 t ∈ Icc (-Bν) Bν) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun ξ ↦ dx (backsteppingTransform kHat u) ξ t)
      (dx (dx (backsteppingTransform kHat u)) x t) (Icc 0 1) x :=
  have hu := slice_u_Ici (isClosedLoopPlantSolution_continuousOn hsol) ht
  have hux := slice_u_Ici (isClosedLoopPlantSolution_dx_continuousOn hsol) ht
  have hdx := fun _ hξ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ ht
  have hdxx := fun _ hξ ↦ isClosedLoopPlantSolution_dx_hasDerivWithinAt_dx hsol hξ ht
  (dx_backsteppingTransform_hasDerivWithinAt_dx hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1
    hu hux hdx hdxx hu0 hx).congr_deriv
    (dx_dx_backsteppingTransform_formula hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1
      hu hux hdx hdxx hu0 hx).symm

private lemma lyapV_continuousOn_box {Bν : ℝ} (c : ℝ) {t₁ t₂ : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hkHat : HasRectC11Regularity Bν kHat) (hsol : IsClosedLoopPlantSolution β kHat u)
    (ht : t₁ ≤ t₂) (hsub : Icc t₁ t₂ ⊆ Ici (0 : ℝ))
    (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (lyapV c (backsteppingTransform kHat u)) (Icc t₁ t₂) := by
  let w := backsteppingTransform kHat u
  have hS := Set.prod_mono (Subset.rfl : Icc (0 : ℝ) 1 ⊆ _) hsub
  have hu := (isClosedLoopPlantSolution_continuousOn hsol).mono hS
  have he : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (c * p.1)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
  have hw := backsteppingTransform_continuousOn_box hkHat.1 hu hu0
  have hwx := dx_backsteppingTransform_continuousOn_box hkHat.1 hu
    ((isClosedLoopPlantSolution_dx_continuousOn hsol).mono hS)
    (fun ξ hξ _ hτ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ (hsub hτ)) hu0
  refine ((cmul (1 / 2) (cont_int_param ht (g := fun x τ ↦ Real.exp (c * x) * w x τ ^ 2)
    (he.fun_mul (hw.fun_pow 2)))).congr (g := lyapV1 c w) fun _ _ ↦ by rw [lyapV1_apply]
    ).fun_add ((cmul (1 / 2) (cont_int_param ht (g := fun x τ ↦ Real.exp (c * x) * dx w x τ ^ 2)
      (he.fun_mul (hwx.fun_pow 2)))).congr (g := lyapV2 c w) fun _ _ ↦ by rw [lyapV2_apply]
    ) |>.congr fun _ _ ↦ by rw [lyapV_apply]

private lemma u0_open_nhds {Bν : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    ∃ δ > 0, ∀ τ ∈ Ici (0 : ℝ), |τ - t| < δ → u 0 τ ∈ Ioo (-Bν) Bν := by
  have h0c : ContinuousOn (fun τ ↦ u 0 τ) (Ici 0) := hu.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩
  obtain ⟨δ, hδp, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((h0c t ht) (isOpen_Ioo.mem_nhds hu0))
  exact ⟨δ, hδp, fun τ hτ hlt ↦ hδ ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hlt), hτ⟩⟩

private lemma exists_pos_time_box {Bν : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 < t) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t ∈ Ioo t₁ t₂ ∧ Icc t₁ t₂ ⊆ Ici (0 : ℝ) ∧
      ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Ioo (-Bν) Bν := by
  obtain ⟨δ, hδp, hδ⟩ := u0_open_nhds hu ht.le hu0
  let η := min (t / 2) (δ / 2); have hη : 0 < η := lt_min (half_pos ht) (half_pos hδp)
  have ht1 : 0 < t - η := by linarith [min_le_left (t / 2) (δ / 2)]
  have hsub : Icc (t - η) (t + η) ⊆ Ici (0 : ℝ) := fun _ hτ ↦ (ht1.trans_le hτ.1).le
  refine ⟨t - η, t + η, ht1, ⟨by linarith, by linarith⟩, hsub, fun τ hτ ↦ hδ τ (hsub hτ) ?_⟩
  rw [abs_lt]; constructor <;> linarith [min_le_right (t / 2) (δ / 2), hτ.1, hτ.2]

private lemma half_integral_exp_sq_hasDerivAt {c t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    {g gt : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hgt : ContinuousOn (Function.uncurry gt) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun r ↦ g x r) (gt x τ) (Icc t₁ t₂) τ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x τ ^ 2)
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x t * gt x t)) t := by
  have he : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (c * p.1)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
  exact ((hasDerivWithinAt_integral_right_param_Icc (a := 0) (b := 1) zero_le_one
    (f := fun x τ ↦ Real.exp (c * x) * g x τ ^ 2)
    (fnu := fun x τ ↦ Real.exp (c * x) * (2 * g x τ * gt x τ))
    (he.fun_mul (hg.fun_pow 2)) (he.fun_mul ((cmul 2 hg).fun_mul hgt))
    (fun x hx τ hτ ↦ (((hd x hx τ hτ).pow 2).const_mul
      (Real.exp (c * x))).congr_deriv
      (by ring)) (Ioo_subset_Icc_self ht)).const_mul (1 / 2 : ℝ)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma integral_exp_two_prod_decomp (c A₁ A₂ A₃ : ℝ) {f g g0 g1 g2 g3 : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hg0 : ContinuousOn g0 (Icc 0 1))
    (hg1 : ContinuousOn g1 (Icc 0 1)) (hg2 : ContinuousOn g2 (Icc 0 1))
    (hg3 : ContinuousOn g3 (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = g0 x + A₁ * g1 x + (g2 x + A₃ * g3 x) * A₂) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x * f x) =
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * g x * g0 x)) +
      (A₁ * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x * g1 x) +
      (A₂ * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x * g2 x) +
      (A₂ * A₃ * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x * g3 x) := by
  have he := cont_exp_Icc c; have i0 := ii_Icc (he.fun_mul ((cmul 2 hg).fun_mul hg0))
  have i1 := ii_Icc ((he.fun_mul hg).fun_mul hg1); have i2 := ii_Icc ((he.fun_mul hg).fun_mul hg2)
  have i3 := ii_Icc ((he.fun_mul hg).fun_mul hg3)
  rw [integral_congr (g := fun x ↦ Real.exp (c * x) * (2 * g x * g0 x) +
        (2 * A₁) * (Real.exp (c * x) * g x * g1 x) + ((2 * A₂) * (Real.exp (c * x) * g x * g2 x) +
          (2 * (A₂ * A₃)) * (Real.exp (c * x) * g x * g3 x)))
      (fun x hx ↦ by rw [hf x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]; ring),
    integral_add (i0.add (i1.const_mul _)) ((i2.const_mul _).add (i3.const_mul _)),
    integral_add i0 (i1.const_mul _), integral_add (i2.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]; ring

private lemma lyapV_hasDerivAt {Bν c : ℝ} (hBν : 0 < Bν) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasRectC11Regularity Bν β) (hkHat : HasRectC11Regularity Bν kHat)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : 0 < t)
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    let k := backsteppingKernel β; let w := backsteppingTransform kHat u
    let om := omegaTarget Bν k kHat (inverseKernel kHat) w
    let I1 := -(w 0 t ^ 2 / 2) - c * lyapV1 c w t +
      (-dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t) +
      (w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * deltaErr β k kHat x (w 0 t)) +
      w 0 t * kernelErr k kHat 0 (w 0 t) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t
    let I2 := (Real.exp c / 2) * dx w 1 t ^ 2 - dx w 0 t ^ 2 / 2 - c * lyapV2 c w t +
      (-dx w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t * dx om x t) +
      (w 0 t * ∫ x in (0 : ℝ)..1,
        Real.exp (c * x) * dx w x t * dx (deltaErr β k kHat) x (w 0 t)) +
      w 0 t * kernelErr k kHat 0 (w 0 t) *
        ∫ x in (0 : ℝ)..1, Real.exp (c * x) * dx w x t * dx om x t
    HasDerivAt (lyapV c w) (I1 + I2) t := by
  intro k w om I1 I2
  obtain ⟨t₁, t₂, ht₁, ht_oo, hsub, hu0_oo⟩ :=
    exists_pos_time_box (isClosedLoopPlantSolution_continuousOn hsol) ht hu0
  have ht_mem := Ioo_subset_Icc_self ht_oo
  have hu0_icc (τ) (hτ : τ ∈ Icc t₁ t₂) := Ioo_subset_Icc_self (hu0_oo τ hτ)
  have hw0_icc (τ) (hτ : τ ∈ Icc t₁ t₂) : w 0 τ ∈ Icc (-Bν) Bν := by
    simpa [w, backsteppingTransform_zero] using hu0_icc τ hτ
  have hS := Set.prod_mono (Subset.rfl : Icc (0 : ℝ) 1 ⊆ _) hsub
  have hu_box := (isClosedLoopPlantSolution_continuousOn hsol).mono hS
  have hux_box := (isClosedLoopPlantSolution_dx_continuousOn hsol).mono hS
  have hw_box := backsteppingTransform_continuousOn_box hkHat.1 hu_box hu0_icc
  have hwx_box := dx_backsteppingTransform_continuousOn_box hkHat.1 hu_box hux_box
    (fun ξ hξ _ hτ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ (hsub hτ)) hu0_icc
  have hwxx_box := backsteppingTransform_dxx_continuousOn hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1
    hu_box hux_box ((isClosedLoopPlantSolution_dxx_continuousOn hsol).mono hS)
    (fun ξ hξ _ hτ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ (hsub hτ))
    (fun ξ hξ _ hτ ↦ isClosedLoopPlantSolution_dx_hasDerivWithinAt_dx hsol hξ (hsub hτ)) hu0_icc
  have hk_reg := backsteppingKernel_hasRectC11Regularity hBν hβ
  have hkerr_reg := kernelErr_hasRectC11Regularity hk_reg hkHat
  have hlHat_cont := inverseKernel_continuousOn hkHat.1
  have hOm_box := omegaTarget_continuousOn_box hk_reg.2.2.1
    (hkerr_reg.2.2.1.neg.congr fun _ _ ↦ rfl) hlHat_cont hw_box hw0_icc
  have hOmx_box := dx_omegaTarget_continuousOn_box hBν hk_reg hkHat hlHat_cont hw_box hw0_icc
  have hw0_c : ContinuousOn (fun p : ℝ × ℝ ↦ w 0 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    hw_box.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have hwx0_c : ContinuousOn (fun p : ℝ × ℝ ↦ dx w 0 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    hwx_box.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have herr0_c : ContinuousOn (fun p : ℝ × ℝ ↦ kernelErr k kHat 0 (w 0 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := hkerr_reg.1.comp (continuousOn_const.prodMk hw0_c)
    fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hw0_icc _ hp.2⟩
  have hdelta_box := ((hkerr_reg.1.neg.add (continuousOn_conv_param_rect hβ.1 hkerr_reg.1)).comp
    (continuousOn_fst.prodMk hw0_c) fun _ hp ↦ ⟨hp.1, hw0_icc _ hp.2⟩).congr
    (g := Function.uncurry fun x τ ↦ deltaErr β k kHat x (w 0 τ)) fun _ _ ↦ rfl
  have hdeltax_box := ((dx_deltaErr_continuousOn hβ.1 hβ.2.1 hβ.2.2.2.2.1 hk_reg.1 hk_reg.2.1
    hk_reg.2.2.2.2.1 hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1).comp (continuousOn_fst.prodMk hw0_c)
    fun _ hp ↦ ⟨hp.1, hw0_icc _ hp.2⟩).congr
    (g := Function.uncurry fun x τ ↦ dx (deltaErr β k kHat) x (w 0 τ)) fun _ _ ↦ rfl
  let wt : ℝ → ℝ → ℝ := fun x τ ↦ dx w x τ - dx w 0 τ * om x τ +
    (deltaErr β k kHat x (w 0 τ) + kernelErr k kHat 0 (w 0 τ) * om x τ) * w 0 τ
  let wxt : ℝ → ℝ → ℝ := fun x τ ↦ dx (dx w) x τ - dx w 0 τ * dx om x τ +
    (dx (deltaErr β k kHat) x (w 0 τ) + kernelErr k kHat 0 (w 0 τ) * dx om x τ) * w 0 τ
  have hd1 := half_integral_exp_sq_hasDerivAt (c := c) ht_oo (g := w) (gt := wt) hw_box
    ((hwx_box.fun_sub (hwx0_c.fun_mul hOm_box)).fun_add
      ((hdelta_box.fun_add (herr0_c.fun_mul hOm_box)).fun_mul hw0_c))
    fun _ hx _ hτ ↦ (backsteppingTransform_hasDerivWithinAt_dt hBν hβ hkHat hsol hx
      (hsub hτ) (hu0_oo _ hτ)).mono hsub
  have hd2 := half_integral_exp_sq_hasDerivAt (c := c) ht_oo (g := fun x τ ↦ dx w x τ) (gt := wxt)
    hwx_box ((hwxx_box.fun_sub (hwx0_c.fun_mul hOmx_box)).fun_add
      ((hdeltax_box.fun_add (herr0_c.fun_mul hOmx_box)).fun_mul hw0_c))
    fun _ hx _ hτ ↦ (dx_backsteppingTransform_hasDerivWithinAt_dt hBν hβ hkHat hsol hx
      (ht₁.trans_le hτ.1) (hu0_oo _ hτ)).mono hsub
  have hw_x := slice_x_Icc hw_box ht_mem; have hwx_x := slice_x_Icc hwx_box ht_mem
  have hwxx_x := slice_x_Icc hwxx_box ht_mem
  have hom_x := slice_x_Icc hOm_box ht_mem; have homx_x := slice_x_Icc hOmx_box ht_mem
  have hV1_eq : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * w x t * wt x t) =
      I1 := by
    have hibp := ibp_exp_sq c hw_x hwx_x fun _ hx ↦
      w_hasDeriv_dx hkHat.1 hsol ht.le (hu0_icc t ht_mem) hx
    rw [backsteppingTransform_one hsol ht.le, zero_pow two_ne_zero, mul_zero, zero_sub,
      ← lyapV1_apply] at hibp
    rw [integral_exp_two_prod_decomp c (-dx w 0 t) (w 0 t) (kernelErr k kHat 0 (w 0 t))
      hw_x hwx_x hom_x (slice_x_Icc hdelta_box ht_mem) hom_x fun x _ ↦ by dsimp [wt]; ring, hibp]
  have hV2_eq :
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (2 * dx w x t * wxt x t) = I2 := by
    have hibp := ibp_exp_sq c hwx_x hwxx_x fun _ hx ↦
      wx_hasDeriv_dx hkHat hsol ht.le (hu0_icc t ht_mem) hx
    rw [← lyapV2_apply] at hibp
    rw [integral_exp_two_prod_decomp c (-dx w 0 t) (w 0 t) (kernelErr k kHat 0 (w 0 t))
      hwx_x hwxx_x homx_x (slice_x_Icc hdeltax_box ht_mem) homx_x fun x _ ↦ by dsimp [wxt]; ring,
      hibp]
  exact ((hd1.congr_deriv hV1_eq).add (hd2.congr_deriv hV2_eq)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by rw [Pi.add_apply, lyapV_apply, lyapV1_apply, lyapV2_apply])

/-- Lower bound `‖w(·, t)‖_{L²}² ≤ 2 V₁(t)` for `c ≥ 0`. -/
lemma l2Sq_le_two_lyapV1 {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hw : ContinuousOn (fun x ↦ w x t) (Icc 0 1)) : l2Sq (fun x ↦ w x t) ≤ 2 * lyapV1 c w t := by
  rw [l2Sq_apply, lyapV1_apply]
  linarith [integral_mono_on (μ := volume) zero_le_one (ii_Icc (hw.fun_pow 2))
    (ii_Icc ((cont_exp_Icc c).fun_mul (hw.fun_pow 2))) fun x hx ↦
      le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (mul_nonneg hc hx.1))]
/-- Lower bound `‖∂_x w(·, t)‖_{L²}² ≤ 2 V₂(t)` for `c ≥ 0`. -/
lemma l2Sq_dx_le_two_lyapV2 {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hwx : ContinuousOn (fun x ↦ dx w x t) (Icc 0 1)) :
    l2Sq (fun x ↦ dx w x t) ≤ 2 * lyapV2 c w t := by
  simpa [lyapV2_apply, lyapV1_apply] using l2Sq_le_two_lyapV1 hc (dx w) t hwx

/-- Upper bound `∫₀¹ e^{cx} f(x)² dx ≤ e^c ‖f‖_{L²}²` for `c ≥ 0`. -/
lemma integral_exp_sq_le_exp_l2Sq {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) ≤ Real.exp c * l2Sq f := by
  rw [l2Sq_apply, ← integral_const_mul]
  exact integral_mono_on (μ := volume) zero_le_one
    (ii_Icc ((cont_exp_Icc c).fun_mul (hf.fun_pow 2)))
    (ii_Icc (cmul (Real.exp c) (hf.fun_pow 2))) fun x hx ↦
      (mul_le_mul_of_nonneg_right (exp_mul_le_exp hc hx) (sq_nonneg _)).trans_eq (by ring)

private lemma cs_exp_abs_sq {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |g x|) ^ 2 ≤
      Real.exp c * (∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2) :=
  (integral_exp_mul_eq hc.ne' ▸ cs_exp_Icc c hg).trans
    ((mul_le_mul_of_nonneg_left (integral_exp_mul_le hc)
      (integral_nonneg (f := fun x ↦ Real.exp (c * x) * g x ^ 2) zero_le_one
        fun _ _ ↦ by positivity)).trans_eq (mul_comm _ _))

private lemma cs_exp_prod_abs_sq {c : ℝ} (hc : 0 ≤ c) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |g x| * |f x|) ^ 2 ≤
      Real.exp c * l2Sq f * (∫ x in (0 : ℝ)..1, Real.exp (c * x) * g x ^ 2) :=
  ((cs_exp_prod_Icc c hg hf).trans (mul_le_mul_of_nonneg_left
    (integral_exp_sq_le_exp_l2Sq hc hf)
    (integral_nonneg zero_le_one fun _ _ ↦ by positivity))).trans_eq (by ring)

private lemma abs_integral_exp_mul_le (c C : ℝ) {f h : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hh : ContinuousOn h (Icc 0 1)) (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ C) :
    |∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x * h x| ≤
      C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x| := by
  have he := cont_exp_Icc c; rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm zero_le_one).trans (integral_mono_on (μ := volume)
    zero_le_one (ii_Icc ((he.fun_mul hf).fun_mul hh)).norm
    (ii_Icc (cmul C (he.fun_mul hf.abs))) fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hbd x hx)
    (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq (by ring)

private lemma abs_mul_integral_exp_bound {c C : ℝ} (hc : 0 < c) (a : ℝ) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ C) :
    a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x * h x ≤
      a ^ 2 / 8 + 4 * C ^ 2 * ((Real.exp c - 1) / c) *
        ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) := by
  have hcs := cs_exp_Icc c hf; rw [integral_exp_mul_eq hc.ne'] at hcs
  have hS2 : 2 * (C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|) ^ 2 ≤
      4 * C ^ 2 * ((Real.exp c - 1) / c) *
        ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) := by
    rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg C)]
  have hq : |a| * (C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|) ≤
      a ^ 2 / 8 + 2 * (C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|) ^ 2 := by
    rw [← sq_abs a]
    nlinarith only [sq_nonneg (|a| / 2 - 2 * (C * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |f x|))]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
    (abs_integral_exp_mul_le c C hf hh hbd) (abs_nonneg _)).trans (hq.trans (add_le_add le_rfl
    hS2))))

private lemma abs_mul_integral_exp_l2Sq_bound {c C : ℝ} (hc : 0 < c) (a : ℝ) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ C * ∫ y in (0 : ℝ)..1, |f y|) :
    a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x * h x ≤
      a ^ 2 / 8 + 4 * C ^ 2 * Real.exp c * l2Sq f *
        ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2) := by
  set W₁ := ∫ y in (0 : ℝ)..1, |f y|
  have hW_l2 : W₁ ^ 2 ≤ l2Sq f := by simpa [W₁, l2Sq_apply] using cs_exp_Icc 0 hf
  have hv : 0 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * f x ^ 2 :=
    mul_nonneg (by norm_num) (integral_nonneg zero_le_one fun _ _ ↦ by positivity)
  have h1 : (C * W₁) ^ 2 * ((Real.exp c - 1) / c) ≤ Real.exp c * (C ^ 2 * l2Sq f) :=
    (mul_pow C W₁ 2 ▸ mul_le_mul (mul_le_mul_of_nonneg_left hW_l2 (sq_nonneg C))
      (integral_exp_mul_le hc) (exp_sub_one_div_pos hc).le
      (mul_nonneg (sq_nonneg C) (l2Sq_nonneg _))).trans_eq (by ring)
  linarith only [abs_mul_integral_exp_bound hc a hf hh hbd,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) hv]

private lemma lyapV1_nonneg (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ lyapV1 c w t := by
  rw [lyapV1_apply]
  exact mul_nonneg (by norm_num) (integral_nonneg zero_le_one fun _ _ ↦ by positivity)
private lemma lyapV2_nonneg (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ lyapV2 c w t := by
  rw [lyapV2_apply]
  exact mul_nonneg (by norm_num) (integral_nonneg zero_le_one fun _ _ ↦ by positivity)
private lemma lyapV_nonneg (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ lyapV c w t := by
  rw [lyapV_apply]; exact add_nonneg (lyapV1_nonneg c w t) (lyapV2_nonneg c w t)

/-- Continuity on `[0, 1]` of `w(·, t)` and `∂_x w(·, t)` for a closed-loop solution. -/
lemma backsteppingTransform_continuousOn_x {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : 0 ≤ t)
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    ContinuousOn (fun x ↦ backsteppingTransform kHat u x t) (Icc 0 1) ∧
      ContinuousOn (fun x ↦ dx (backsteppingTransform kHat u) x t) (Icc 0 1) := by
  have hu_t := slice_u_Ici (isClosedLoopPlantSolution_continuousOn hsol) ht
  have hux_t := slice_u_Ici (isClosedLoopPlantSolution_dx_continuousOn hsol) ht
  have hk_sl := slice_left_continuousOn hkHat hu0
  exact ⟨(hu_t.sub (continuousOn_conv_Icc hk_sl hu_t)).congr fun _ _ ↦ rfl,
    ((hux_t.sub (hk_sl.mul continuousOn_const)).sub (continuousOn_conv_Icc hk_sl hux_t)).congr
      fun x hx ↦ dx_backsteppingTransform_ibp hkHat hu_t hux_t
        (fun _ hξ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ ht) hu0 hx⟩

private lemma inverseKernel_abs_le_fkL1 {Bν Bβ ε : ℝ} {β kHat : ℝ → ℝ → ℝ}
    (hβc : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hβb : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (herr0 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |backsteppingKernel β x ν - kHat x ν| ≤ ε)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |inverseKernel kHat x ν| ≤ fkL1 Bβ := by
  have hBβ : 0 ≤ Bβ := (abs_nonneg _).trans (hβb 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have h1 : (1 + Bβ) * ε * x ≤ 1 + Bβ := (mul_le_of_le_one_right (mul_nonneg (by linarith) hε0)
    hx.2).trans (mul_le_of_le_one_right (by linarith) hε1)
  have h2 : (1 + Bβ) * ε ≤ 1 + Bβ := mul_le_of_le_one_right (by linarith) hε1
  refine (inverseKernel_abs_le hβc hkHat hβb herr0 hx hν).trans ?_; dsimp [fkL1]; gcongr

private lemma kernelErr_abs_bounds {Bν ε : ℝ} {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat)
    (herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
        |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| ≤ ε) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |kernelErr k kHat x ν| ≤ ε) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dx (kernelErr k kHat) x ν| ≤ ε) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dnu Bν (kernelErr k kHat) x ν| ≤ ε) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dxnu Bν (kernelErr k kHat) x ν| ≤ ε) := by
  refine ⟨fun x hx ν hν ↦ ?_, fun x hx ν hν ↦ ?_, fun x hx ν hν ↦ ?_, fun x hx ν hν ↦ ?_⟩ <;>
    (have h := herr x hx ν hν; have := abs_nonneg (k x ν - kHat x ν)
     have := abs_nonneg (dnu Bν k x ν - dnu Bν kHat x ν)
     have := abs_nonneg (dxnu Bν k x ν - dxnu Bν kHat x ν)
     have := abs_nonneg (dx k x ν - dx kHat x ν))
  · rw [kernelErr_apply]; linarith
  · rw [dx_kernelErr_eq (hk.2.2.2.2.1 x hx ν hν).differentiableWithinAt
      (hkHat.2.2.2.2.1 x hx ν hν).differentiableWithinAt]; linarith
  · rw [dnu_kernelErr_eq (hk.2.2.2.2.2.1 x hx ν hν).differentiableWithinAt
      (hkHat.2.2.2.2.2.1 x hx ν hν).differentiableWithinAt]; linarith
  · rw [dxnu_kernelErr_eq hν (fun η hη ↦ (hk.2.2.2.2.1 x hx η hη).differentiableWithinAt)
      (fun η hη ↦ (hkHat.2.2.2.2.1 x hx η hη).differentiableWithinAt)
      (hk.2.2.2.2.2.2 x hx ν hν).differentiableWithinAt
      (hkHat.2.2.2.2.2.2 x hx ν hν).differentiableWithinAt]; linarith

private lemma omx_integral_prod_bound {c Ωx1 Ωx2 : ℝ} (hc : 0 < c) {w_x w_f omx : ℝ → ℝ}
    (hw : ContinuousOn w_f (Icc 0 1)) (hwx : ContinuousOn w_x (Icc 0 1))
    (homx : ContinuousOn omx (Icc 0 1))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |omx x| ≤ Ωx1 * (∫ y in (0 : ℝ)..1, |w_f y|) + Ωx2 * |w_f x|)
    {a b : ℝ} (hb : 0 ≤ b) (hab : |a| ≤ b) :
    a * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x * omx x ≤
      b ^ 2 / 4 + 4 * Real.exp c * (Ωx1 ^ 2 + Ωx2 ^ 2) * l2Sq w_f *
        ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x ^ 2) := by
  set W₁ := ∫ y in (0 : ℝ)..1, |w_f y|; set he := cont_exp_Icc c
  set V2 := (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x ^ 2
  have i1 := ii_Icc (cmul (Ωx1 * W₁) (he.fun_mul hwx.abs))
  have i2 := ii_Icc (cmul Ωx2 ((he.fun_mul hwx.abs).fun_mul hw.abs))
  have hOmx_int : |∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x * omx x| ≤
      Ωx1 * W₁ * (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x|) +
        Ωx2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x| * |w_f x| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul (r := Ωx1 * W₁),
      ← integral_const_mul (r := Ωx2), ← integral_add i1 i2]
    refine (norm_integral_le_integral_norm zero_le_one).trans (integral_mono_on zero_le_one
      (ii_Icc ((he.fun_mul hwx).fun_mul homx)).norm (i1.add i2) fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hbd x hx)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq (by ring)
  set P1 := Ωx1 * W₁ * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x|
  set P2 := Ωx2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w_x x| * |w_f x|
  have hW_l2 : W₁ ^ 2 ≤ l2Sq w_f := by simpa [W₁, l2Sq_apply] using cs_exp_Icc 0 hw
  have hv2_eq : (∫ x in (0 : ℝ)..1, Real.exp (c * x) * w_x x ^ 2) = 2 * V2 := by dsimp [V2]; ring
  have hP1 : P1 ^ 2 ≤ 2 * Real.exp c * Ωx1 ^ 2 * l2Sq w_f * V2 :=
    ((mul_le_mul (mul_le_mul_of_nonneg_left hW_l2 (sq_nonneg Ωx1))
      (hv2_eq ▸ cs_exp_abs_sq hc hwx) (sq_nonneg _)
      (mul_nonneg (sq_nonneg Ωx1) (l2Sq_nonneg _))).trans_eq' (by dsimp [P1]; ring)).trans_eq
      (by ring)
  have hP2 : P2 ^ 2 ≤ 2 * Real.exp c * Ωx2 ^ 2 * l2Sq w_f * V2 :=
    ((mul_le_mul_of_nonneg_left (hv2_eq ▸ cs_exp_prod_abs_sq hc.le hw hwx)
      (sq_nonneg Ωx2)).trans_eq' (by dsimp [P2]; ring)).trans_eq (by ring)
  have hq : b * (P1 + P2) ≤ b ^ 2 / 4 + (P1 + P2) ^ 2 := by
    nlinarith only [sq_nonneg (b / 2 - (P1 + P2))]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul hab hOmx_int (abs_nonneg _)
    hb).trans (by linarith only [hq, sq_nonneg (P1 - P2), hP1, hP2])))

private lemma lyapV_deriv_le {Bν c Bβ Bβν Bβx Bβxν ε : ℝ} (hBν : 0 < Bν) (hc : 0 < c)
    (h0 : 0 ≤ Bβ) (h0x : 0 ≤ Bβx) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β) (hkHat : HasRectC11Regularity Bν kHat)
    (hε_pos : 0 < ε) (hε_le : ε ≤ fullKernelEpsStar c Bβ Bβν Bβx Bβxν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
        |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : 0 < t)
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν)
    (hV : lyapV c (backsteppingTransform kHat u) t ≤ fkR3 c Bβ Bβν Bβx Bβxν) :
    ∃ V' : ℝ, HasDerivAt (lyapV c (backsteppingTransform kHat u)) V' t ∧
      V' ≤ -(c / 2) * lyapV c (backsteppingTransform kHat u) t := by
  set k := backsteppingKernel β; set lHat := inverseKernel kHat
  set w := backsteppingTransform kHat u; set om := omegaTarget Bν k kHat lHat w
  have hk_reg := backsteppingKernel_hasRectC11Regularity hBν hβ.1
  have hkerr_reg := kernelErr_hasRectC11Regularity hk_reg hkHat
  have hu0_icc : u 0 t ∈ Icc (-Bν) Bν := Ioo_subset_Icc_self hu0
  have hw0_icc : w 0 t ∈ Icc (-Bν) Bν := by simpa [w, backsteppingTransform_zero] using hu0_icc
  obtain ⟨hw_t, hwx_t⟩ := backsteppingTransform_continuousOn_x hkHat.1 hsol ht.le hu0_icc
  change ContinuousOn (fun x ↦ w x t) (Icc 0 1) at hw_t
  change ContinuousOn (fun x ↦ dx w x t) (Icc 0 1) at hwx_t
  obtain ⟨herr0, herrX, herrNu, herrXNu⟩ := kernelErr_abs_bounds hk_reg hkHat herr
  have hε_le1 := hε_le.trans (fullKernelEpsStar_le_one c Bβ Bβν Bβx Bβxν)
  have hα := fkA_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have ⟨_, _, hL1_nn, hΩ1_ge, _, _⟩ := fk_nn (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) h0
  have hk_nu_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) : |dnu Bν k ξ (w 0 t)| ≤ fkKNu Bβ Bβν Bβx Bβxν := by
    have hm0 : 0 ≤ max Bβ Bβν := h0.trans (le_max_left _ _)
    have h1 : max Bβ Bβν * ξ ≤ fkA Bβ Bβν Bβx Bβxν :=
      (mul_le_of_le_one_right hm0 hξ.2).trans (le_max_left _ _)
    have h2 : max Bβ Bβν ≤ fkA Bβ Bβν Bβx Bβxν := le_max_left _ _
    have h3 : 0 ≤ 1 + max Bβ Bβν * ξ := add_nonneg zero_le_one (mul_nonneg hm0 hξ.1)
    refine (backsteppingKernel_dnu_abs_le hBν hβ.1.1 hβ.1.2.2.1 hβ.1.2.2.2.2.2.1
      (fun r hr η hη ↦ (hβ.2 r hr η hη).1) (fun r hr η hη ↦ (hβ.2 r hr η hη).2.1)
      hξ hw0_icc).trans ?_; dsimp [fkKNu]; gcongr
  have hk_xnu_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) :
      |dxnu Bν k ξ (w 0 t)| ≤ fkKXNu Bβ Bβν Bβx Bβxν := by
    have he := exp_mul_le_exp hα hξ
    have hsq : fkA Bβ Bβν Bβx Bβxν ^ 2 * ξ ≤ fkA Bβ Bβν Bβx Bβxν ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hξ.2
    refine (backsteppingKernel_dxnu_abs_le hBν hβ hξ hw0_icc).trans ?_
    dsimp [fkKXNu, fkA] at *; gcongr
  have hl_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) : |lHat ξ (w 0 t)| ≤ fkL1 Bβ :=
    inverseKernel_abs_le_fkL1 hβ.1.1 hkHat.1 (fun r hr η hη ↦ (hβ.2 r hr η hη).1)
      hε_pos.le hε_le1 herr0 hξ hw0_icc
  have hd_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) : |deltaErr β k kHat ξ (w 0 t)| ≤ ε * (1 + Bβ) :=
    deltaErr_abs_le (fun r hr ↦ (hβ.2 r hr (w 0 t) hw0_icc).1)
      (fun r hr ↦ herr0 r hr (w 0 t) hw0_icc) hξ
  have hdx_bd ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) :
      |dx (deltaErr β k kHat) ξ (w 0 t)| ≤ ε * (1 + Bβ + Bβx) :=
    dx_deltaErr_abs_le hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1 hk_reg.1 hk_reg.2.2.2.2.1 hkHat.1
      hkHat.2.2.2.2.1 (fun r hr η hη ↦ (hβ.2 r hr η hη).1)
      (fun r hr η hη ↦ (hβ.2 r hr η hη).2.2.1) herr0 herrX hξ hw0_icc
  have hk_nu_sl := slice_left_continuousOn hk_reg.2.2.1 hw0_icc
  have hd2_sl : ContinuousOn (fun ξ ↦ delta2Err Bν k kHat ξ (w 0 t)) (Icc 0 1) :=
    (slice_left_continuousOn hkerr_reg.2.2.1 hw0_icc).neg.congr fun _ _ ↦ rfl
  have hl_sl := slice_left_continuousOn (inverseKernel_continuousOn hkHat.1) hw0_icc
  have hom_t := omegaTarget_continuousOn_x hk_nu_sl hd2_sl hl_sl hw_t
  have homx_t : ContinuousOn (fun x ↦ dx om x t) (Icc 0 1) := (dx_omegaTarget_continuousOn_box
    (w := fun x _ ↦ w x t) (t₁ := t) (t₂ := t) hBν hk_reg hkHat
    (inverseKernel_continuousOn hkHat.1) (hw_t.comp continuousOn_fst fun _ hp ↦ hp.1)
    (fun _ _ ↦ hw0_icc)).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩
  have hd_sl : ContinuousOn (fun x ↦ deltaErr β k kHat x (w 0 t)) (Icc 0 1) :=
    ((slice_left_continuousOn hkerr_reg.1 hw0_icc).neg.add (continuousOn_conv_Icc
      (slice_left_continuousOn hβ.1.1 hw0_icc)
      (slice_left_continuousOn hkerr_reg.1 hw0_icc))).congr fun _ _ ↦ rfl
  have hdx_sl := slice_left_continuousOn (dx_deltaErr_continuousOn hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1
    hk_reg.1 hk_reg.2.1 hk_reg.2.2.2.2.1 hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1) hw0_icc
  set W₁ := ∫ y in (0 : ℝ)..1, |w y t|; set Ω1 := fkOm1 Bβ Bβν Bβx Bβxν
  set Ωx1 := fkOmX1 Bβ Bβν Bβx Bβxν; set Ωx2 := fkOmX2 Bβ Bβν Bβx Bβxν
  have hW_nn : 0 ≤ W₁ := integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hom_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |om x t| ≤ Ω1 * W₁ :=
    (omegaTarget_abs_le hk_nu_sl hd2_sl hl_sl hw_t hk_nu_bd
      (fun ξ hξ ↦ delta2Err_abs_le (herrNu ξ hξ (w 0 t) hw0_icc)) hl_bd hx).trans
      (by dsimp [Ω1, fkOm1]; gcongr)
  have homx_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |dx om x t| ≤ Ωx1 * W₁ + Ωx2 * |w x t| :=
    (dx_omegaTarget_abs_le hBν hk_reg hkHat hw0_icc hl_sl hw_t hk_nu_bd hk_xnu_bd
      (fun ξ hξ ↦ delta2Err_abs_le (herrNu ξ hξ (w 0 t) hw0_icc))
      (fun ξ hξ ↦ dx_delta2Err_abs_le hBν hk_reg hkHat hξ hw0_icc (herrXNu ξ hξ (w 0 t) hw0_icc))
      hl_bd hx).trans (by dsimp [Ωx1, Ωx2, fkOmX1, fkOmX2]; gcongr)
  have hW_l2 : W₁ ^ 2 ≤ l2Sq (fun y ↦ w y t) := by simpa [W₁, l2Sq_apply] using cs_exp_Icc 0 hw_t
  have hv1_nn := lyapV1_nonneg c w t; have hv2_nn := lyapV2_nonneg c w t
  have hI12 := abs_mul_integral_exp_l2Sq_bound (C := Ω1) hc (-dx w 0 t) hw_t hom_t hom_bd
  rw [← lyapV1_apply, neg_sq] at hI12
  have hI13 := abs_mul_integral_exp_bound hc (w 0 t) hw_t hd_sl hd_bd
  rw [← lyapV1_apply] at hI13
  have hI14 := abs_mul_integral_exp_l2Sq_bound (C := ε * Ω1) hc (w 0 t) hw_t (cmul _ hom_t)
    fun x hx ↦ ((abs_mul _ _).trans_le (mul_le_mul (herr0 0 ⟨le_rfl, zero_le_one⟩ (w 0 t)
      hw0_icc) (hom_bd x hx) (abs_nonneg _) hε_pos.le)).trans_eq (by ring)
  have hcon : w 0 t * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t *
      (kernelErr k kHat 0 (w 0 t) * om x t) = w 0 t * kernelErr k kHat 0 (w 0 t) *
      ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * om x t := by
    rw [← integral_const_mul, ← integral_const_mul]; exact integral_congr fun _ _ ↦ by ring
  rw [hcon, ← lyapV1_apply] at hI14
  have hI22 := omx_integral_prod_bound hc hw_t hwx_t homx_t homx_bd (a := -dx w 0 t)
    (b := |dx w 0 t|) (abs_nonneg _) (abs_neg _).le
  rw [sq_abs, ← lyapV2_apply] at hI22
  have hI23 := abs_mul_integral_exp_bound hc (w 0 t) hwx_t hdx_sl hdx_bd
  rw [← lyapV2_apply] at hI23
  have hI24 := omx_integral_prod_bound hc hw_t hwx_t homx_t homx_bd
    (a := w 0 t * kernelErr k kHat 0 (w 0 t)) (b := ε * |w 0 t|)
    (mul_nonneg hε_pos.le (abs_nonneg _)) ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
      (herr0 0 ⟨le_rfl, zero_le_one⟩ (w 0 t) hw0_icc) (abs_nonneg _)).trans_eq (by ring)))
  rw [mul_pow, sq_abs, ← lyapV2_apply] at hI24
  have hV_le_R2 := hV.trans (min_le_left _ _); have hV_le_R1 := hV_le_R2.trans (min_le_left _ _)
  have h2V_le_1 : 2 * lyapV c w t ≤ 1 := by
    have hR1 : fkR1 c Bβ Bβν Bβx Bβxν ≤ 1 / 16 := by
      dsimp [fkR1]; have hexp := Real.exp_le_one_iff.mpr (by linarith only [hc] : -c ≤ 0)
      have hden : 16 ≤ 16 * Ω1 ^ 2 := by linarith only [one_le_pow₀ (n := 2) hΩ1_ge]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hexp, hden]
    linarith only [hV_le_R1, hR1]
  have hl2_le_2V : l2Sq (fun y ↦ w y t) ≤ 2 * lyapV c w t := by
    rw [lyapV_apply]; linarith only [l2Sq_le_two_lyapV1 hc.le w t hw_t, hv2_nn]
  have hwx1_bd : dx w 1 t ^ 2 ≤
      4 * Ω1 ^ 2 * lyapV c w t * dx w 0 t ^ 2 + 2 * ε ^ 2 * (1 + Bβ + Ω1) ^ 2 * w 0 t ^ 2 := by
    have hom1 := (hom_bd 1 ⟨zero_le_one, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hW_l2.trans hl2_le_2V)) (by linarith))
    have hk_om : |kernelErr k kHat 0 (w 0 t) * om 1 t| ≤ ε * Ω1 := (abs_mul _ _).trans_le
      (mul_le_mul (herr0 0 ⟨le_rfl, zero_le_one⟩ (w 0 t) hw0_icc) (hom1.trans
        (mul_le_of_le_one_right (by linarith) (Real.sqrt_le_one.mpr h2V_le_1)))
        (abs_nonneg _) hε_pos.le)
    have hlin : |dx w 1 t| ≤
        Ω1 * Real.sqrt (2 * lyapV c w t) * |dx w 0 t| + ε * (1 + Bβ + Ω1) * |w 0 t| := by
      rw [dx_backsteppingTransform_one hBν hβ.1 hkHat hsol ht.le hu0, show om 1 t * dx w 0 t -
          w 0 t * (deltaErr β k kHat 1 (w 0 t) + kernelErr k kHat 0 (w 0 t) * om 1 t) =
          om 1 t * dx w 0 t + (-w 0 t) * (deltaErr β k kHat 1 (w 0 t) +
            kernelErr k kHat 0 (w 0 t) * om 1 t) by ring]
      refine (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right hom1 (abs_nonneg _))) ?_)
      rw [abs_mul, abs_neg]
      have hbr := ((abs_add_le _ _).trans (add_le_add (hd_bd 1 ⟨zero_le_one, le_rfl⟩)
        hk_om)).trans_eq (by ring : ε * (1 + Bβ) + ε * Ω1 = ε * (1 + Bβ + Ω1))
      exact (mul_le_mul_of_nonneg_left hbr (abs_nonneg _)).trans_eq (by ring)
    refine (((sq_abs (dx w 1 t)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hlin 2).trans
      (two_mul_sq_add_le _ _)).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg zero_le_two (lyapV_nonneg c w t)), sq_abs, sq_abs]; ring
  have hce := (Real.exp_pos c).ne'; have hΩne : fkOm1 Bβ Bβν Bβx Bβxν ≠ 0 := by linarith
  have h_wx0 : 2 * Real.exp c * Ω1 ^ 2 * lyapV c w t * dx w 0 t ^ 2 ≤ dx w 0 t ^ 2 / 8 := by
    have hR1 : 2 * Real.exp c * Ω1 ^ 2 * fkR1 c Bβ Bβν Bβx Bβxν = 1 / 8 := by
      dsimp only [fkR1, Ω1]; rw [Real.exp_neg]; field_simp; ring
    have hV1 : 2 * Real.exp c * Ω1 ^ 2 * lyapV c w t ≤
        2 * Real.exp c * Ω1 ^ 2 * fkR1 c Bβ Bβν Bβx Bβxν := by gcongr
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hV1, hR1] : -1 / 8 + 2 * Real.exp c * Ω1 ^ 2 * lyapV c w t ≤ 0)
      (sq_nonneg (dx w 0 t))]
  have h_w0 : ε ^ 2 * w 0 t ^ 2 / 4 +
      Real.exp c * ε ^ 2 * (1 + Bβ + Ω1) ^ 2 * w 0 t ^ 2 ≤ w 0 t ^ 2 / 8 := by
    have hsq := pow_le_pow_left₀ hε_pos.le
      (hε_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity),
      le_div_iff₀ (by positivity : 0 < 2 + 8 * Real.exp c * (1 + Bβ + Ω1) ^ 2)] at hsq
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hsq] : -1 / 8 + ε ^ 2 * (1 / 4 + Real.exp c * (1 + Bβ + Ω1) ^ 2) ≤ 0)
      (sq_nonneg (w 0 t))]
  have h_v1 : (4 * Ω1 ^ 2 * Real.exp c * l2Sq (fun y ↦ w y t) +
      4 * (ε * (1 + Bβ)) ^ 2 * ((Real.exp c - 1) / c) +
      4 * (ε * Ω1) ^ 2 * Real.exp c * l2Sq (fun y ↦ w y t)) * lyapV1 c w t - c * lyapV1 c w t ≤
      -(c / 2) * lyapV1 c w t := by
    have hE_pos := exp_sub_one_div_pos hc
    have hR2 := hl2_le_2V.trans (mul_le_mul_of_nonneg_left (hV_le_R2.trans (min_le_right _ _))
      zero_le_two)
    have hT1 : 4 * Ω1 ^ 2 * Real.exp c * l2Sq (fun y ↦ w y t) ≤ c / 4 :=
      (mul_le_mul_of_nonneg_left hR2 (by positivity)).trans_eq
        (by dsimp only [Ω1]; rw [Real.exp_neg]; field_simp; ring)
    have hT3 : 4 * (ε * Ω1) ^ 2 * Real.exp c * l2Sq (fun y ↦ w y t) ≤ ε ^ 2 * (c / 4) :=
      (mul_le_mul_of_nonneg_left hT1 (sq_nonneg ε)).trans_eq' (by ring)
    have hden : 0 < c / 4 + 4 * (1 + Bβ) ^ 2 * ((Real.exp c - 1) / c) := by positivity
    have hsq := pow_le_pow_left₀ hε_pos.le
      (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))) 2
    rw [Real.sq_sqrt (div_nonneg (by positivity) hden.le), le_div_iff₀ hden] at hsq
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hT1, hT3, hsq]) hv1_nn
  have h_v2 : (8 * Real.exp c * (Ωx1 ^ 2 + Ωx2 ^ 2) * l2Sq (fun y ↦ w y t) +
      4 * (ε * (1 + Bβ + Bβx)) ^ 2 * ((Real.exp c - 1) / c)) * lyapV2 c w t - c * lyapV2 c w t ≤
      -(c / 2) * lyapV2 c w t := by
    have hE_pos := exp_sub_one_div_pos hc
    have hR3 := hl2_le_2V.trans (mul_le_mul_of_nonneg_left (hV.trans (min_le_right _ _))
      zero_le_two)
    have hne : fkOmX1 Bβ Bβν Bβx Bβxν ^ 2 + fkOmX2 Bβ Bβν Bβx Bβxν ^ 2 ≠ 0 := by positivity
    have hT1 : 8 * Real.exp c * (Ωx1 ^ 2 + Ωx2 ^ 2) * l2Sq (fun y ↦ w y t) ≤ c / 4 :=
      (mul_le_mul_of_nonneg_left hR3 (by positivity)).trans_eq
        (by dsimp only [Ωx1, Ωx2]; rw [Real.exp_neg]; field_simp; ring)
    have hB : 0 < 1 + Bβ + Bβx := by linarith only [h0, h0x]
    have hden : 0 < 4 * (1 + Bβ + Bβx) ^ 2 * ((Real.exp c - 1) / c) := by positivity
    have hsq := pow_le_pow_left₀ hε_pos.le (hε_le.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (div_nonneg (by positivity) hden.le), le_div_iff₀ hden] at hsq
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hT1, hsq]) hv2_nn
  refine ⟨_, lyapV_hasDerivAt hBν hβ.1 hkHat hsol ht hu0, ?_⟩
  have hI21_bd : (Real.exp c / 2) * dx w 1 t ^ 2 - dx w 0 t ^ 2 / 2 - c * lyapV2 c w t ≤
      2 * Real.exp c * Ω1 ^ 2 * lyapV c w t * dx w 0 t ^ 2 - dx w 0 t ^ 2 / 2 +
        Real.exp c * ε ^ 2 * (1 + Bβ + Ω1) ^ 2 * w 0 t ^ 2 - c * lyapV2 c w t := by
    linarith only [mul_le_mul_of_nonneg_left hwx1_bd (by positivity : 0 ≤ Real.exp c / 2)]
  rw [lyapV_apply]
  linarith only [hI12, hI13, hI14, hI21_bd, hI22, hI23, hI24, h_w0, h_wx0, h_v1, h_v2]

private lemma agmon_u0_lt_of_V_lt {Bν c : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hkHat : HasRectC11Regularity Bν kHat) (hsol : IsClosedLoopPlantSolution β kHat u)
    {t : ℝ} (ht : 0 ≤ t) (hu0 : u 0 t ∈ Icc (-Bν) Bν)
    (hV_lt : lyapV c (backsteppingTransform kHat u) t < Bν ^ 2 / 2) (hc : 0 ≤ c) :
    u 0 t ∈ Ioo (-Bν) Bν := by
  set w := backsteppingTransform kHat u
  obtain ⟨hw_t, hwx_t⟩ := backsteppingTransform_continuousOn_x hkHat.1 hsol ht hu0
  have hag := (agmon_ineq_zero_of_one hw_t hwx_t (fun x hx ↦
    w_hasDeriv_dx hkHat.1 hsol ht hu0 hx) (backsteppingTransform_one hsol ht)).2
  rw [backsteppingTransform_zero] at hag
  have hle : l2Sq (fun x ↦ w x t) + l2Sq (fun x ↦ dx w x t) ≤ 2 * lyapV c w t := by
    rw [lyapV_apply]
    linarith [l2Sq_le_two_lyapV1 hc w t hw_t, l2Sq_dx_le_two_lyapV2 hc w t hwx_t]
  have hsq : |u 0 t| ^ 2 < Bν ^ 2 := by rw [sq_abs]; linarith
  exact abs_lt.mp (by nlinarith [abs_nonneg (u 0 t), hu0.1, hu0.2])

private lemma exists_right_extend_open {Bν c M' : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hkHat : HasRectC11Regularity Bν kHat) (hsol : IsClosedLoopPlantSolution β kHat u)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu0 : u 0 t₀ ∈ Ioo (-Bν) Bν)
    (hV0 : lyapV c (backsteppingTransform kHat u) t₀ < M') :
    ∃ η > 0, ∀ τ ∈ Icc t₀ (t₀ + η),
      u 0 τ ∈ Ioo (-Bν) Bν ∧ lyapV c (backsteppingTransform kHat u) τ < M' := by
  obtain ⟨δ₁, hδ₁p, hδ₁⟩ := u0_open_nhds (isClosedLoopPlantSolution_continuousOn hsol) ht₀ hu0
  have hu0_box : ∀ τ ∈ Icc t₀ (t₀ + δ₁ / 2), u 0 τ ∈ Ioo (-Bν) Bν := fun τ hτ ↦
    hδ₁ τ (ht₀.trans hτ.1) (by rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]; linarith [hτ.2])
  have hVc := lyapV_continuousOn_box c hkHat hsol (t₁ := t₀) (t₂ := t₀ + δ₁ / 2) (by linarith)
    (fun _ hτ ↦ ht₀.trans hτ.1) (fun τ hτ ↦ Ioo_subset_Icc_self (hu0_box τ hτ))
  obtain ⟨δ₂, hδ₂p, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hVc t₀ ⟨le_rfl, by linarith⟩) (isOpen_Iio.mem_nhds hV0))
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁p) (half_pos hδ₂p), fun τ hτ ↦ ?_⟩
  have hτ1 : τ ∈ Icc t₀ (t₀ + δ₁ / 2) :=
    ⟨hτ.1, hτ.2.trans (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2)])⟩
  refine ⟨hu0_box τ hτ1, hδ₂ ⟨Metric.mem_ball.mpr ?_, hτ1⟩⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
  linarith [hτ.2, min_le_right (δ₁ / 2) (δ₂ / 2)]

/-- Lemma `\ref{lemma:V_bound}`: local $H^1$ Lyapunov exponential stability of the perturbed
target system using `fullKernelR0 = (1/2) * min R3 (Bν^2 / 2)` so `|u(0, t)| < Bν` strictly
for all `t ≥ 0`. -/
theorem lemma_V_bound {Bν c Bβ Bβν Bβx Bβxν ε : ℝ} (hBν : 0 < Bν) (hc : 0 < c)
    (h0 : 0 ≤ Bβ) (_h0ν : 0 ≤ Bβν) (h0x : 0 ≤ Bβx) (_h0xν : 0 ≤ Bβxν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hkHat : HasRectC11Regularity Bν kHat) (hε_pos : 0 < ε)
    (hε_le : ε ≤ fullKernelEpsStar c Bβ Bβν Bβx Bβxν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
        |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0_init : u 0 0 ∈ Icc (-Bν) Bν)
    (hV0 : lyapV c (backsteppingTransform kHat u) 0 ≤ fullKernelR0 Bν c Bβ Bβν Bβx Bβxν) :
    (∀ t ∈ Ici (0 : ℝ), lyapV c (backsteppingTransform kHat u) t ≤
      lyapV c (backsteppingTransform kHat u) 0 * Real.exp (-(c / 2) * t)) ∧
    (∀ t ∈ Ici (0 : ℝ), |u 0 t| < Bν) := by
  set w := backsteppingTransform kHat u; set M' := min (fkR3 c Bβ Bβν Bβx Bβxν) (Bν ^ 2 / 2)
  have hM'_pos : 0 < M' := lt_min (fkR3_pos hc h0) (by positivity)
  have hR0_eq : fullKernelR0 Bν c Bβ Bβν Bβx Bβxν = (1 / 2 : ℝ) * M' := fullKernelR0.eq_1 ..
  have hV0_lt_M' : lyapV c w 0 < M' := by linarith
  have hu0_oo := agmon_u0_lt_of_V_lt hkHat hsol le_rfl hu0_init
    (hV0_lt_M'.trans_le (min_le_right _ _)) hc.le
  have hdecay_on : ∀ T : ℝ, 0 ≤ T → (∀ τ ∈ Icc (0 : ℝ) T, u 0 τ ∈ Icc (-Bν) Bν) →
      (∀ s ∈ Ioo (0 : ℝ) T, u 0 s ∈ Ioo (-Bν) Bν ∧ lyapV c w s ≤ fkR3 c Bβ Bβν Bβx Bβxν) →
      lyapV c w T ≤ lyapV c w 0 * Real.exp (-(c / 2) * T) := fun T hT hbox hgood ↦ by
    let φ : ℝ → ℝ := fun τ ↦ Real.exp ((c / 2) * τ) * lyapV c w τ
    have hφ_cont : ContinuousOn φ (Icc 0 T) := (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul
      (lyapV_continuousOn_box c hkHat hsol hT (fun _ hτ ↦ hτ.1) hbox)
    have hφ_pt : ∀ s ∈ interior (Icc 0 T),
        HasDerivAt φ (deriv φ s) s ∧ deriv φ s ≤ 0 := fun s hs ↦ by
      rw [interior_Icc] at hs
      obtain ⟨V', hd, hbd⟩ := lyapV_deriv_le hBν hc h0 h0x hβ hkHat hε_pos hε_le
        herr hsol hs.1 (hgood s hs).1 (hgood s hs).2
      have hde : HasDerivAt (fun τ ↦ Real.exp ((c / 2) * τ))
          ((c / 2) * Real.exp ((c / 2) * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (c / 2)).exp
      have hdφ := (hde.mul hd).congr_deriv (by ring :
        (c / 2 * Real.exp (c / 2 * s)) * lyapV c w s + Real.exp (c / 2 * s) * V' =
          (c / 2 * lyapV c w s + V') * Real.exp ((c / 2) * s))
      exact ⟨hdφ.deriv ▸ hdφ,
        hdφ.deriv.symm ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le⟩
    have hle := (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
      (fun s hs ↦ (hφ_pt s hs).1.differentiableAt.differentiableWithinAt)
      fun s hs ↦ (hφ_pt s hs).2) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    dsimp [φ] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle
    have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(c / 2) * T)).le
    rwa [mul_assoc, mul_comm (lyapV c w T), ← mul_assoc, ← Real.exp_add,
      show (c / 2) * T + -(c / 2) * T = 0 by ring, Real.exp_zero, one_mul] at hm
  let S : Set ℝ := {s ∈ Ici (0 : ℝ) | u 0 s ∉ Ioo (-Bν) Bν ∨ M' ≤ lyapV c w s}
  have hnot_empty : ¬ S.Nonempty := fun hS_ne ↦ by
    have hBdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩; set tStar := sInf S
    obtain ⟨η, hηp, hη⟩ := exists_right_extend_open hkHat hsol le_rfl hu0_oo hV0_lt_M'
    have htStar_pos : 0 < tStar := hηp.trans_le (le_csInf hS_ne fun s hs ↦ by
      by_contra! hslt; have p := hη s ⟨hs.1, by linarith⟩
      rcases hs.2 with h1 | h2 <;> [exact h1 p.1; exact not_lt_of_ge h2 p.2])
    have hico : ∀ τ ∈ Ico (0 : ℝ) tStar, u 0 τ ∈ Ioo (-Bν) Bν ∧ lyapV c w τ < M' := fun τ hτ ↦ by
      by_contra! hbad; by_cases h1 : u 0 τ ∈ Ioo (-Bν) Bν
      · exact absurd (csInf_le hBdd ⟨hτ.1, Or.inr (hbad h1)⟩) hτ.2.not_ge
      · exact absurd (csInf_le hBdd ⟨hτ.1, Or.inl h1⟩) hτ.2.not_ge
    have hu0_tStar : u 0 tStar ∈ Icc (-Bν) Bν := by
      have h0c : ContinuousOn (fun τ ↦ u 0 τ) (Ici 0) :=
        (isClosedLoopPlantSolution_continuousOn hsol).comp
          (continuous_const.prodMk continuous_id).continuousOn
            fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩
      have hcl : closure (Ico (0 : ℝ) tStar) = Icc 0 tStar := closure_Ico htStar_pos.ne
      have hsub : (fun τ ↦ u 0 τ) '' Ico (0 : ℝ) tStar ⊆ Icc (-Bν) Bν := by
        rintro _ ⟨τ, hτ, rfl⟩; exact Ioo_subset_Icc_self (hico τ hτ).1
      exact (isClosed_Icc.closure_subset_iff.mpr hsub)
        ((h0c.mono (by rw [hcl]; exact fun _ h ↦ h.1 :
          closure (Ico (0 : ℝ) tStar) ⊆ Ici 0)).image_closure
        ⟨tStar, hcl ▸ ⟨htStar_pos.le, le_rfl⟩, rfl⟩)
    have hV_tStar : lyapV c w tStar ≤ lyapV c w 0 * Real.exp (-(c / 2) * tStar) := hdecay_on tStar
      htStar_pos.le (fun τ hτ ↦ (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ hu0_tStar) fun hlt ↦
        Ioo_subset_Icc_self (hico τ ⟨hτ.1, hlt⟩).1) fun s hs ↦
      ⟨(hico s ⟨hs.1.le, hs.2⟩).1, (hico s ⟨hs.1.le, hs.2⟩).2.le.trans (min_le_left _ _)⟩
    have hV_tStar_lt : lyapV c w tStar < M' := by
      have hexp := Real.exp_le_one_iff.mpr (by nlinarith [htStar_pos, hc] : -(c / 2) * tStar ≤ 0)
      linarith [mul_le_of_le_one_right (lyapV_nonneg c w 0) hexp]
    obtain ⟨η', hη'p, hη'⟩ := exists_right_extend_open hkHat hsol htStar_pos.le
      (agmon_u0_lt_of_V_lt hkHat hsol htStar_pos.le hu0_tStar
        (hV_tStar_lt.trans_le (min_le_right _ _)) hc.le) hV_tStar_lt
    linarith [hη'p, le_csInf hS_ne fun s hs ↦ by
      by_contra! hlt; rcases lt_or_ge s tStar with hslt | hsge
      · rcases hs.2 with h1 | h2 <;> [exact h1 (hico s ⟨hs.1, hslt⟩).1;
          exact not_lt_of_ge h2 (hico s ⟨hs.1, hslt⟩).2]
      · rcases hs.2 with h1 | h2 <;> [exact h1 (hη' s ⟨hsge, hlt.le⟩).1;
          exact not_lt_of_ge h2 (hη' s ⟨hsge, hlt.le⟩).2]]
  have hall_good : ∀ t ∈ Ici (0 : ℝ), u 0 t ∈ Ioo (-Bν) Bν ∧ lyapV c w t < M' := fun t ht ↦ by
    by_contra! hbad; by_cases h1 : u 0 t ∈ Ioo (-Bν) Bν
    · exact hnot_empty ⟨t, ht, Or.inr (hbad h1)⟩
    · exact hnot_empty ⟨t, ht, Or.inl h1⟩
  refine ⟨fun t ht ↦ hdecay_on t ht (fun τ hτ ↦ Ioo_subset_Icc_self (hall_good τ hτ.1).1)
    fun s hs ↦ ⟨(hall_good s hs.1.le).1, (hall_good s hs.1.le).2.le.trans (min_le_left _ _)⟩,
    fun t ht ↦ abs_lt.mpr (hall_good t ht).1⟩

end TargetLyapunov

end Papers.arxiv_2401_02511
