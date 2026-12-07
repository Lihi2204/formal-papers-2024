module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v4), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2410_14292.EulerModel
public import Papers.arxiv_2410_14292.LocalExtrema

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Compressible Euler Blended PAMPA Scheme and Positivity Preservation

Formalization of the positivity-preserving blended PAMPA scheme for 1D ideal-gas compressible
Euler, optimal GQL internal-energy blending via Appendix A whitened spectral radius, safety-scaled
boundary-CFL extensions, smooth-extrema-relaxed local density maximum principle, and concrete
three-stage Shu–Osher SSP-RK3 invariant-domain preservation and periodic conservation from
`arXiv:2410.14292v4` under standard Lean axioms:

1. **Blended 1D Euler PAMPA scheme (`Section 3.4`)**: `eulerBlendedAvgStep`, `eulerBlendedPtStep`,
   discrete telescoping conservation (`sum_Icc_eulerBlendedAvgStep`), and convex-combination
   decompositions via perturbed Riemann intermediate states.
2. **Optimal GQL positivity-preserving blending (`Section 3.4`)**: `eulerDensityBlend`,
   `eulerEnergyBlend` (`eulerEnergyBlend_eq_min_sInf_gqlRatio`), `eulerPosBlend`, strict-CFL
   positivity (`eulerBlendedAvgStep_mem_eulerInvariantDomain`,
   `eulerBlendedPtStep_mem_eulerInvariantDomain`), safety-factor boundary-CFL extensions, and
   sharpness counterexample `eulerBoundaryCfl_reaches_zero_energy`.
3. **Local density maximum principle & smooth-extrema relaxation (`Sections 3.3 & 3.4`)**:
   local density clamping (`eulerLocalDensityAvgBlend`) and parabolic smooth-extrema relaxation
   (`IsSmoothDensityProfile`, `isSmoothDensityProfile_of_quadratic`, `eulerRelaxedDensityAvgBlend`,
   `eulerRelaxedDensityLmpBlendSeq`, `eulerInterfaceRelaxedDensityLmpBlendSeq`,
   `eulerRelaxedDensityLmpBlendSeq_chain`, `eulerRelaxedDensityLmpBlendSeq_of_smooth`,
   `eulerBlendedAvgStep_withRelaxedDensityLmp_guarantees`).
4. **Coupled semi-discrete Euler BP-PAMPA & SSP-RK3 (`Sections 2, 3.4 & 4`)**: stagewise wave
   speeds, coupled operator `eulerPampaRhs` (`forwardEulerStep_eulerPampaRhs_eq`), and three-stage
   SSP-RK3 positivity and periodic conservation (`shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`,
   `shuOsherRK3_eulerPampa_conserved`).

## Main declarations

- Scheme & conservation: `eulerFluxDiff`, `eulerBlendedFlux`, `eulerBlendedAvgStep`,
  `eulerResDiffRight`, `eulerResDiffLeft`, `eulerBlendedResRight`, `eulerBlendedResLeft`,
  `eulerBlendedPtStep`, `sum_Icc_eulerBlendedAvgStep`, `eulerBlendedAvgStep_eq_convex_comb`,
  `eulerBlendedPtStep_eq_convex_comb`.
- Blending & positivity: `eulerDensityBlend`, `eulerEnergyBlend`, `eulerPosBlend`,
  `eulerEnergyBlend_eq_min_sInf_gqlRatio`, `eulerAvgBlendSeq`, `eulerPtBlendLeftSeq`,
  `eulerPtBlendRightSeq`, `eulerBlendedAvgStep_mem_eulerInvariantDomain`,
  `eulerBlendedPtStep_mem_eulerInvariantDomain`,
  `eulerBlendedAvgStep_scaled_mem_eulerInvariantDomain`,
  `eulerBlendedPtStep_scaled_mem_eulerInvariantDomain`, `eulerBoundaryCfl_reaches_zero_energy`.
- Density LMP & smooth relaxation: `eulerLocalDensityMin`, `eulerLocalDensityMax`,
  `eulerLocalDensityAvgBlend`, `eulerAvgBlendWithDensityLmp`, `IsSmoothDensityProfile`,
  `eulerBlendedAvgStep_withDensityLmp_mem_eulerInvariantDomain_and_density_Icc`,
  `isSmoothDensityProfile_of_quadratic`, `eulerRelaxedDensityAvgBlend`,
  `eulerRelaxedDensityLmpBlendSeq`, `eulerInterfaceRelaxedDensityLmpBlendSeq`,
  `eulerRelaxedDensityLmpBlendSeq_chain`, `eulerRelaxedDensityLmpBlendSeq_of_smooth`,
  `eulerBlendedAvgStep_withRelaxedDensityLmp_guarantees`.
- Coupled SSP-RK3: `eulerStateAvgWaveSpeed`, `eulerStatePtWaveSpeedLeft`,
  `eulerStatePtWaveSpeedRight`, `eulerPampaRhs`, `forwardEulerStep_eulerPampaRhs_eq`,
  `shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`, `shuOsherRK3_eulerPampa_conserved`.

## Source correspondence

- Subsection 3.4 (`\label{EulerGQL}`, Eq. `(3.19)` `\label{GQL_D}`, lines 532–596 of
  `PAMPA_blending.tex`, `arXiv:2410.14292v4`): `eulerDensityBlend`, `eulerEnergyBlend`,
  `eulerPosBlend`, `eulerAvgBlendSeq`, `eulerPtBlendLeftSeq`, `eulerPtBlendRightSeq`,
  `eulerBlendedAvgStep_mem_eulerInvariantDomain`, `eulerBlendedPtStep_mem_eulerInvariantDomain`,
  `eulerLocalDensityAvgBlend`, `IsSmoothDensityProfile`, `eulerRelaxedDensityAvgBlend`,
  `eulerRelaxedDensityLmpBlendSeq`, `eulerBlendedAvgStep_withRelaxedDensityLmp_guarantees`.
- Sections 2 & 4 (`\label{sec2}`, lines 145, 599, 725 of `PAMPA_blending.tex`,
  `arXiv:2410.14292v4`): `eulerPampaRhs`, `forwardEulerStep_eulerPampaRhs_eq`,
  `shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`, `shuOsherRK3_eulerPampa_conserved`.

## Formalization Notes

- **Right-arrow typo in `EulerGQL` (line 550 of `PAMPA_blending.tex`, `arXiv:2410.14292v4`)**:
  Line 550 writes `\Delta \overrightarrow{\Phi}_{j+1/2} \cdot \bm{\nu}` for the rightward-cell
  point constraint at node $x_j$, whereas lines 547, 565, 571, and Eqs. `(3.7)` and `(3.11)` show
  the residual on cell $I_{j+1/2}$ is the leftward residual `\Delta \overleftarrow{\Phi}_{j+1/2}`.
  Here `eulerResDiffLeft` and `eulerPtBlendRightSeq` use the consistent leftward residual.
- **Strict vs. non-strict positivity at extremal blending and boundary CFL (lines 545–550,
  555–571, 591 of `PAMPA_blending.tex`, `arXiv:2410.14292v4`)**:
  When an unclamped ratio in lines 555–571 is less than $1$, the perturbed intermediate states
  $\widetilde{\mathbf{u}}$ only satisfy $\rho \ge 0$ and $\mathbf{u} \cdot \bm{\nu} \ge 0$
  (touching $0$ at the extremal value), rather than strict $> 0$ as written in lines 545–550; at
  the equality CFL boundary $\lambda(\alpha_j + \alpha_{j+1}) = 1$, the unscaled formulas can reach
  $\partial\mathcal{D}$. Strict positivity holds unconditionally under strict CFL `< 1`, and up to
  boundary CFL `≤ 1` whenever a safety factor `σ ∈ [0, 1)` scales the blending upper bounds.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

open Matrix
open scoped MatrixOrder

/-! ### 1. Blended Euler PAMPA Scheme and Positivity Preservation -/

/-- Interface flux difference $\Delta\mathcal{F}_j = \mathbf{f}(\mathbf{u}_j) -
\mathcal{F}_j^{\mathrm{LO}}$. -/
noncomputable def eulerFluxDiff (γ : ℝ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  eulerFlux γ (uPt j) - eulerLlfFlux γ (α j) (uAvg (j - 1)) (uAvg j)
/-- Blended interface numerical flux $\mathcal{F}_j = \mathcal{F}_j^{\mathrm{LO}} +
\eta_j \Delta\mathcal{F}_j$. -/
noncomputable def eulerBlendedFlux (γ : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  eulerLlfFlux γ (α j) (uAvg (j - 1)) (uAvg j) + η j • eulerFluxDiff γ α uAvg uPt j
/-- Forward Euler cell-average update on cell $I_{j+1/2}$ driven by `eulerBlendedFlux`. -/
noncomputable def eulerBlendedAvgStep (γ lam : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  uAvg j - lam • (eulerBlendedFlux γ α η uAvg uPt (j + 1) - eulerBlendedFlux γ α η uAvg uPt j)
/-- Rightward residual difference $\Delta\overrightarrow{\Phi}_{j-1/2}$. -/
noncomputable def eulerResDiffRight (γ : ℝ) (βL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  eulerHoResRight γ uAvg uPt j - eulerLoResRight γ (βL j) (uAvg (j - 1)) (uPt j)
/-- Leftward residual difference $\Delta\overleftarrow{\Phi}_{j+1/2}$. -/
noncomputable def eulerResDiffLeft (γ : ℝ) (βR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  eulerHoResLeft γ uAvg uPt j - eulerLoResLeft γ (βR j) (uPt j) (uAvg j)
/-- Blended rightward residual $\overrightarrow{\Phi}_{j-1/2}$. -/
noncomputable def eulerBlendedResRight (γ : ℝ) (βL θL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  eulerLoResRight γ (βL j) (uAvg (j - 1)) (uPt j) + θL j • eulerResDiffRight γ βL uAvg uPt j
/-- Blended leftward residual $\overleftarrow{\Phi}_{j+1/2}$. -/
noncomputable def eulerBlendedResLeft (γ : ℝ) (βR θR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  eulerLoResLeft γ (βR j) (uPt j) (uAvg j) + θR j • eulerResDiffLeft γ βR uAvg uPt j
/-- Forward Euler interface point-value update at node $x_j$ driven by blended Euler residuals. -/
noncomputable def eulerBlendedPtStep (γ lam : ℝ) (βL βR θL θR : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  uPt j - (2 * lam) •
    (eulerBlendedResRight γ βL θL uAvg uPt j + eulerBlendedResLeft γ βR θR uAvg uPt j)
theorem eulerFluxDiff_def (γ : ℝ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerFluxDiff γ α uAvg uPt j =
      eulerFlux γ (uPt j) - eulerLlfFlux γ (α j) (uAvg (j - 1)) (uAvg j) := rfl
theorem eulerBlendedFlux_def (γ : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerBlendedFlux γ α η uAvg uPt j =
      eulerLlfFlux γ (α j) (uAvg (j - 1)) (uAvg j) + η j • eulerFluxDiff γ α uAvg uPt j := rfl
theorem eulerBlendedAvgStep_def (γ lam : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerBlendedAvgStep γ lam α η uAvg uPt j = uAvg j -
      lam • (eulerBlendedFlux γ α η uAvg uPt (j + 1) - eulerBlendedFlux γ α η uAvg uPt j) := rfl
theorem eulerResDiffRight_def (γ : ℝ) (βL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerResDiffRight γ βL uAvg uPt j =
      eulerHoResRight γ uAvg uPt j - eulerLoResRight γ (βL j) (uAvg (j - 1)) (uPt j) := rfl
theorem eulerResDiffLeft_def (γ : ℝ) (βR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerResDiffLeft γ βR uAvg uPt j =
      eulerHoResLeft γ uAvg uPt j - eulerLoResLeft γ (βR j) (uPt j) (uAvg j) := rfl
theorem eulerBlendedResRight_def (γ : ℝ) (βL θL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerBlendedResRight γ βL θL uAvg uPt j = eulerLoResRight γ (βL j) (uAvg (j - 1)) (uPt j) +
      θL j • eulerResDiffRight γ βL uAvg uPt j := rfl
theorem eulerBlendedResLeft_def (γ : ℝ) (βR θR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerBlendedResLeft γ βR θR uAvg uPt j = eulerLoResLeft γ (βR j) (uPt j) (uAvg j) +
      θR j • eulerResDiffLeft γ βR uAvg uPt j := rfl
theorem eulerBlendedPtStep_def (γ lam : ℝ) (βL βR θL θR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (j : ℤ) : eulerBlendedPtStep γ lam βL βR θL θR uAvg uPt j = uPt j - (2 * lam) •
      (eulerBlendedResRight γ βL θL uAvg uPt j + eulerBlendedResLeft γ βR θR uAvg uPt j) := rfl
/-- Exact discrete telescoping conservation of mass, momentum, and total energy for
`eulerBlendedAvgStep` over `Finset.Icc a b` for $a \le b$. -/
theorem sum_Icc_eulerBlendedAvgStep (γ lam : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, eulerBlendedAvgStep γ lam α η uAvg uPt j =
      (∑ j ∈ Finset.Icc a b, uAvg j) - lam • (eulerBlendedFlux γ α η uAvg uPt (b + 1) -
        eulerBlendedFlux γ α η uAvg uPt a) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab; induction n with
  | zero => simp [eulerBlendedAvgStep_def]
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1 : ℕ)) =
        insert (a + (n + 1 : ℕ)) (Finset.Icc a (a + n)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : a + (n + 1 : ℕ) ∉ Finset.Icc a (a + n) := by
      simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    ext c; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerBlendedAvgStep_def]
    rw [show a + ↑(n + 1) = a + ↑n + 1 by push_cast; ring]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Left perturbed intermediate state $\widetilde{\mathbf{u}}_{j+1/2}^L$ for the Euler
cell-average update. -/
noncomputable def eulerAvgIntermLeft (γ : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) + (η j / α j) • eulerFluxDiff γ α uAvg uPt j
/-- Right perturbed intermediate state $\widetilde{\mathbf{u}}_{j+1/2}^R$ for the Euler
cell-average update. -/
noncomputable def eulerAvgIntermRight (γ : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ := eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) -
  (η (j + 1) / α (j + 1)) • eulerFluxDiff γ α uAvg uPt (j + 1)
/-- Left perturbed intermediate state $\widetilde{\mathbf{u}}_j^L$ for the Euler interface
point-value update. -/
noncomputable def eulerPtIntermLeft (γ : ℝ) (βL θL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ := eulerRiemannInterm γ (βL j) (uAvg (j - 1)) (uPt j) -
  (θL j / βL j) • eulerResDiffRight γ βL uAvg uPt j
/-- Right perturbed intermediate state $\widetilde{\mathbf{u}}_j^R$ for the Euler interface
point-value update. -/
noncomputable def eulerPtIntermRight (γ : ℝ) (βR θR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    Fin 3 → ℝ := eulerRiemannInterm γ (βR j) (uPt j) (uAvg j) -
  (θR j / βR j) • eulerResDiffLeft γ βR uAvg uPt j
theorem eulerAvgIntermLeft_def (γ : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerAvgIntermLeft γ α η uAvg uPt j = eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) +
      (η j / α j) • eulerFluxDiff γ α uAvg uPt j := rfl
theorem eulerAvgIntermRight_def (γ : ℝ) (α η : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerAvgIntermRight γ α η uAvg uPt j =
      eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) -
        (η (j + 1) / α (j + 1)) • eulerFluxDiff γ α uAvg uPt (j + 1) := rfl
theorem eulerPtIntermLeft_def (γ : ℝ) (βL θL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerPtIntermLeft γ βL θL uAvg uPt j = eulerRiemannInterm γ (βL j) (uAvg (j - 1)) (uPt j) -
      (θL j / βL j) • eulerResDiffRight γ βL uAvg uPt j := rfl
theorem eulerPtIntermRight_def (γ : ℝ) (βR θR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerPtIntermRight γ βR θR uAvg uPt j = eulerRiemannInterm γ (βR j) (uPt j) (uAvg j) -
      (θR j / βR j) • eulerResDiffLeft γ βR uAvg uPt j := rfl
/-- Convex-combination decomposition of `eulerBlendedAvgStep` when
$\alpha_j, \alpha_{j+1} \neq 0$. -/
theorem eulerBlendedAvgStep_eq_convex_comb (γ lam : ℝ) {α η : ℤ → ℝ}
    (uAvg uPt : ℤ → Fin 3 → ℝ) {j : ℤ} (hαL : α j ≠ 0) (hαR : α (j + 1) ≠ 0) :
    eulerBlendedAvgStep γ lam α η uAvg uPt j =
      (1 - lam * α j - lam * α (j + 1)) • uAvg j +
        (lam * α j) • eulerAvgIntermLeft γ α η uAvg uPt j +
        (lam * α (j + 1)) • eulerAvgIntermRight γ α η uAvg uPt j := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerBlendedAvgStep_def,
    eulerBlendedFlux_def, eulerFluxDiff_def, eulerLlfFlux_def, eulerAvgIntermLeft_def,
    eulerAvgIntermRight_def, eulerRiemannInterm_def, add_sub_cancel_right]
  field_simp; ring
/-- Convex-combination decomposition of `eulerBlendedPtStep` when
$\beta_{L,j}, \beta_{R,j} \neq 0$. -/
theorem eulerBlendedPtStep_eq_convex_comb (γ lam : ℝ) {βL βR θL θR : ℤ → ℝ}
    (uAvg uPt : ℤ → Fin 3 → ℝ) {j : ℤ} (hβL : βL j ≠ 0) (hβR : βR j ≠ 0) :
    eulerBlendedPtStep γ lam βL βR θL θR uAvg uPt j =
      (1 - 2 * lam * βL j - 2 * lam * βR j) • uPt j +
        (2 * lam * βL j) • eulerPtIntermLeft γ βL θL uAvg uPt j +
        (2 * lam * βR j) • eulerPtIntermRight γ βR θR uAvg uPt j := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerBlendedPtStep_def,
    eulerBlendedResRight_def, eulerBlendedResLeft_def, eulerResDiffRight_def, eulerResDiffLeft_def,
    eulerLoResRight_def, eulerLoResLeft_def, eulerPtIntermLeft_def, eulerPtIntermRight_def,
    eulerRiemannInterm_def]
  field_simp; ring
/-- Optimal scalar blending parameter $\min(1, \frac{\alpha}{|\delta_0|} u^*_0)$ for preserving
nonnegative density. -/
noncomputable def eulerDensityBlend (α : ℝ) (uStar δ : Fin 3 → ℝ) : ℝ :=
  if δ 0 = 0 then 1 else min 1 ((α / |δ 0|) * uStar 0)
/-- Optimal GQL internal-energy blending parameter via `optimalGqlBlend`. -/
noncomputable def eulerEnergyBlend (α : ℝ) (uStar δ : Fin 3 → ℝ)
    (hu : uStar ∈ eulerInvariantDomain) : ℝ :=
  optimalGqlBlend (uStar 0) (uStar 1) (uStar 2) (δ 0) (δ 1) (δ 2)
    (posDef_quadMatrix_of_mem_eulerInvariantDomain hu) α
/-- Combined positivity-preserving blending coefficient $\min(\eta^\rho, \eta^e)$. -/
noncomputable def eulerPosBlend (α : ℝ) (uStar δ : Fin 3 → ℝ)
    (hu : uStar ∈ eulerInvariantDomain) : ℝ :=
  min (eulerDensityBlend α uStar δ) (eulerEnergyBlend α uStar δ hu)
theorem eulerDensityBlend_def (α : ℝ) (uStar δ : Fin 3 → ℝ) :
    eulerDensityBlend α uStar δ =
      if δ 0 = 0 then 1 else min 1 ((α / |δ 0|) * uStar 0) := rfl
theorem eulerEnergyBlend_def (α : ℝ) (uStar δ : Fin 3 → ℝ)
    (hu : uStar ∈ eulerInvariantDomain) :
    eulerEnergyBlend α uStar δ hu =
      optimalGqlBlend (uStar 0) (uStar 1) (uStar 2) (δ 0) (δ 1) (δ 2)
        (posDef_quadMatrix_of_mem_eulerInvariantDomain hu) α := rfl
theorem eulerPosBlend_def (α : ℝ) (uStar δ : Fin 3 → ℝ)
    (hu : uStar ∈ eulerInvariantDomain) :
    eulerPosBlend α uStar δ hu =
      min (eulerDensityBlend α uStar δ) (eulerEnergyBlend α uStar δ hu) := rfl
/-- Exact variational equivalence of `eulerEnergyBlend` with
$\min\big(1,\; \alpha \inf_{\delta \cdot \bm{\nu} \neq 0}
\frac{\mathbf{u}^* \cdot \bm{\nu}}{|\delta \cdot \bm{\nu}|}\big)$. -/
theorem eulerEnergyBlend_eq_min_sInf_gqlRatio {α : ℝ} {uStar δ : Fin 3 → ℝ}
    (hu : uStar ∈ eulerInvariantDomain) (hδ : δ ≠ 0) :
    eulerEnergyBlend α uStar δ hu =
      min 1 (α * sInf {r : ℝ | ∃ ν : ℝ, δ ⬝ᵥ gqlNormal ν ≠ 0 ∧
        r = (uStar ⬝ᵥ gqlNormal ν) / |δ ⬝ᵥ gqlNormal ν|}) := by
  have hnot0 : (δ 0, δ 1, δ 2) ≠ (0, 0, 0) := fun heq ↦ hδ (by
    ext i; fin_cases i
    · exact congr_arg Prod.fst heq
    · exact congr_arg (fun p ↦ p.2.1) heq
    · exact congr_arg (fun p ↦ p.2.2) heq)
  have hquad0 : quadMatrix (δ 0) (δ 1) (δ 2) ≠ 0 := by
    rw [ne_eq, quadMatrix_eq_zero_iff]; intro ⟨h0, h1, h2⟩; apply hδ
    ext i; fin_cases i <;> assumption
  have hset : {r : ℝ | ∃ ν : ℝ, δ ⬝ᵥ gqlNormal ν ≠ 0 ∧
      r = (uStar ⬝ᵥ gqlNormal ν) / |δ ⬝ᵥ gqlNormal ν|} =
      {r : ℝ | ∃ ν : ℝ, quadPoly (δ 0) (δ 1) (δ 2) ν ≠ 0 ∧
        r = quadPoly (uStar 0) (uStar 1) (uStar 2) ν / |quadPoly (δ 0) (δ 1) (δ 2) ν|} := by
    ext r; refine exists_congr fun ν ↦ ?_
    have hq1 : δ ⬝ᵥ gqlNormal ν = quadPoly (δ 0) (δ 1) (δ 2) ν / 2 := by
      linarith [two_mul_dotProduct_gqlNormal δ ν]
    have hq2 : uStar ⬝ᵥ gqlNormal ν = quadPoly (uStar 0) (uStar 1) (uStar 2) ν / 2 := by
      linarith [two_mul_dotProduct_gqlNormal uStar ν]
    rw [hq1, hq2, abs_div, abs_of_pos (zero_lt_two' ℝ),
      div_div_div_cancel_right₀ (two_ne_zero' ℝ)]
    exact and_congr_left fun _ ↦ by constructor <;> intro h <;> simp_all [div_eq_zero_iff]
  rw [eulerEnergyBlend_def, optimalGqlBlend_def, optimalGqlRatio_def, ite_eq_right_iff.mpr
    (fun h ↦ False.elim (hquad0 h)), hset,
    sInf_quadRatio_eq_inv_spectralRadius (posDef_quadMatrix_of_mem_eulerInvariantDomain hu) hnot0]
theorem eulerDensityBlend_mem_Icc {α : ℝ} (hα : 0 ≤ α) {uStar : Fin 3 → ℝ}
    (hu : 0 ≤ uStar 0) (δ : Fin 3 → ℝ) :
    eulerDensityBlend α uStar δ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eulerDensityBlend_def]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg hα (abs_nonneg _)) hu), min_le_left _ _⟩
theorem eulerEnergyBlend_mem_Icc {α : ℝ} (hα : 0 ≤ α) {uStar : Fin 3 → ℝ}
    (hu : uStar ∈ eulerInvariantDomain) (δ : Fin 3 → ℝ) :
    eulerEnergyBlend α uStar δ hu ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eulerEnergyBlend_def]
  exact optimalGqlBlend_mem_Icc _ _ _ _ _ _ (posDef_quadMatrix_of_mem_eulerInvariantDomain hu) hα
theorem eulerPosBlend_mem_Icc {α : ℝ} (hα : 0 ≤ α) {uStar : Fin 3 → ℝ}
    (hu : uStar ∈ eulerInvariantDomain) (δ : Fin 3 → ℝ) :
    eulerPosBlend α uStar δ hu ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := eulerDensityBlend_mem_Icc hα hu.1.le δ
  have he := eulerEnergyBlend_mem_Icc hα hu δ
  exact ⟨le_min hd.1 he.1, le_trans (min_le_left _ _) hd.2⟩
/-- Nonnegative density bound $u^*_0 \pm \eta (\delta_0 / \alpha) \ge 0$ whenever
$0 \le \eta \le \mathrm{eulerDensityBlend}(\alpha, \mathbf{u}^*, \bm{\delta})$. -/
theorem perturbed_density_nonneg_of_le {α η : ℝ} (hα : 0 < α) {uStar δ : Fin 3 → ℝ}
    (hu0 : 0 ≤ uStar 0) (hη0 : 0 ≤ η) (hη : η ≤ eulerDensityBlend α uStar δ) :
    0 ≤ uStar 0 + (η / α) * δ 0 ∧ 0 ≤ uStar 0 - (η / α) * δ 0 := by
  rw [eulerDensityBlend_def] at hη; split_ifs at hη with hδ0
  · simp [hδ0, hu0]
  · have habs : 0 < |δ 0| := abs_pos.mpr hδ0
    have hm := mul_le_mul_of_nonneg_right (le_trans hη (min_le_right _ _)) habs.le
    have hid : (α / |δ 0|) * uStar 0 * |δ 0| = α * uStar 0 := by field_simp
    have hbound : |(η / α) * δ 0| ≤ uStar 0 := by
      rw [abs_mul, abs_div, abs_of_nonneg hη0, abs_of_pos hα, div_mul_eq_mul_div, div_le_iff₀ hα]
      linarith [mul_comm (uStar 0) α]
    obtain ⟨h1, h2⟩ := abs_le.mp hbound; exact ⟨by linarith, by linarith⟩
/-- Strict density positivity $u^*_0 \pm \eta (\delta_0 / \alpha) > 0$ when strictly below the
density upper bound. -/
theorem perturbed_density_pos_of_lt {α η : ℝ} (hα : 0 < α) {uStar δ : Fin 3 → ℝ}
    (hu0 : 0 < uStar 0) (hη0 : 0 ≤ η)
    (hη_lt : δ 0 = 0 ∨ η < (α / |δ 0|) * uStar 0) :
    0 < uStar 0 + (η / α) * δ 0 ∧ 0 < uStar 0 - (η / α) * δ 0 := by
  rcases hη_lt with hδ0 | hη_lt
  · simp [hδ0, hu0]
  · by_cases hδ0 : δ 0 = 0
    · simp [hδ0, hu0]
    · have habs : 0 < |δ 0| := abs_pos.mpr hδ0
      have hm := mul_lt_mul_of_pos_right hη_lt habs
      have hid : (α / |δ 0|) * uStar 0 * |δ 0| = α * uStar 0 := by field_simp
      have hbound : |(η / α) * δ 0| < uStar 0 := by
        rw [abs_mul, abs_div, abs_of_nonneg hη0, abs_of_pos hα, div_mul_eq_mul_div, div_lt_iff₀ hα]
        linarith [mul_comm (uStar 0) α]
      obtain ⟨h1, h2⟩ := abs_lt.mp hbound; exact ⟨by linarith, by linarith⟩
/-- Any $0 \le \eta \le \mathrm{eulerPosBlend}(\alpha, \mathbf{u}^*, \delta)$ keeps both perturbed
states in `eulerClosedGqlCone`. -/
theorem perturbed_mem_eulerClosedGqlCone_of_le {α η : ℝ} (hα : 0 < α) {uStar δ : Fin 3 → ℝ}
    (hu : uStar ∈ eulerInvariantDomain) (hη0 : 0 ≤ η)
    (hη : η ≤ eulerPosBlend α uStar δ hu) :
    uStar + (η / α) • δ ∈ eulerClosedGqlCone ∧ uStar - (η / α) • δ ∈ eulerClosedGqlCone := by
  have hd_le : η ≤ eulerDensityBlend α uStar δ := le_trans hη (min_le_left _ _)
  have he_le : η ≤ eulerEnergyBlend α uStar δ hu := le_trans hη (min_le_right _ _)
  have h1 : η ≤ 1 := le_trans he_le (eulerEnergyBlend_mem_Icc hα.le hu δ).2
  have hd := perturbed_density_nonneg_of_le hα hu.1.le hη0 hd_le
  have hB := posDef_quadMatrix_of_mem_eulerInvariantDomain hu
  have hpoly : ∀ ν : ℝ, η * |quadPoly (δ 0) (δ 1) (δ 2) ν| ≤
      α * quadPoly (uStar 0) (uStar 1) (uStar 2) ν :=
    (le_optimalGqlBlend_iff (uStar 0) (uStar 1) (uStar 2) (δ 0) (δ 1) (δ 2) hB hα.le
      ⟨hη0, h1⟩).mp (by simpa [eulerEnergyBlend_def] using he_le)
  have hdot : ∀ ν : ℝ, 0 ≤ (uStar + (η / α) • δ) ⬝ᵥ gqlNormal ν ∧
      0 ≤ (uStar - (η / α) • δ) ⬝ᵥ gqlNormal ν := fun ν ↦ by
    have hp := hpoly ν
    rw [← two_mul_dotProduct_gqlNormal δ ν, ← two_mul_dotProduct_gqlNormal uStar ν, abs_mul,
      abs_of_pos (zero_lt_two' ℝ)] at hp
    have hdiv_abs : |(η / α) * (δ ⬝ᵥ gqlNormal ν)| ≤ uStar ⬝ᵥ gqlNormal ν := by
      rw [abs_mul, abs_div, abs_of_nonneg hη0, abs_of_pos hα, div_mul_eq_mul_div, div_le_iff₀ hα]
      linarith [mul_comm (uStar ⬝ᵥ gqlNormal ν) α]
    obtain ⟨hla, hha⟩ := abs_le.mp hdiv_abs
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨by simpa using hd.1, fun ν ↦ (hdot ν).1⟩, ⟨by simpa using hd.2, fun ν ↦ (hdot ν).2⟩⟩
/-- Scaled strict positivity under safety factor $\sigma \in [0, 1)$. -/
theorem perturbed_mem_eulerInvariantDomain_of_lt_safety {α η σ : ℝ} (hα : 0 < α)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {uStar δ : Fin 3 → ℝ} (hu : uStar ∈ eulerInvariantDomain)
    (hη0 : 0 ≤ η) (hη : η ≤ σ * eulerPosBlend α uStar δ hu) :
    uStar + (η / α) • δ ∈ eulerInvariantDomain ∧
      uStar - (η / α) • δ ∈ eulerInvariantDomain := by
  have hd_le : η ≤ σ * eulerDensityBlend α uStar δ :=
    le_trans hη (mul_le_mul_of_nonneg_left (min_le_left _ _) hσ0)
  have he_le : η ≤ σ * eulerEnergyBlend α uStar δ hu :=
    le_trans hη (mul_le_mul_of_nonneg_left (min_le_right _ _) hσ0)
  have hd_strict : δ 0 = 0 ∨ η < (α / |δ 0|) * uStar 0 := by
    by_cases hδ0 : δ 0 = 0
    · exact Or.inl hδ0
    · right
      have hpos : 0 < (α / |δ 0|) * uStar 0 := mul_pos (div_pos hα (abs_pos.mpr hδ0)) hu.1
      have hm : eulerDensityBlend α uStar δ ≤ (α / |δ 0|) * uStar 0 := by
        rw [eulerDensityBlend_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hδ0 h))]
        exact min_le_right _ _
      calc η ≤ σ * ((α / |δ 0|) * uStar 0) := le_trans hd_le (mul_le_mul_of_nonneg_left hm hσ0)
        _ < 1 * ((α / |δ 0|) * uStar 0) := mul_lt_mul_of_pos_right hσ1 hpos
        _ = (α / |δ 0|) * uStar 0 := one_mul _
  have hd := perturbed_density_pos_of_lt hα hu.1 hη0 hd_strict
  have hB := posDef_quadMatrix_of_mem_eulerInvariantDomain hu
  let hC := isHermitian_whitenedMatrix (isHermitian_quadMatrix (δ 0) (δ 1) (δ 2)) hB
  have hρ_strict : η * hermitianSpectralRadius hC < α := by
    by_cases hρ0 : hermitianSpectralRadius hC = 0
    · simpa [hρ0] using hα
    · have hρ_pos : 0 < hermitianSpectralRadius hC :=
        lt_of_le_of_ne (hermitianSpectralRadius_nonneg hC) (Ne.symm hρ0)
      have hA_ne : quadMatrix (δ 0) (δ 1) (δ 2) ≠ 0 := fun hA0 ↦ hρ0
        ((hermitianSpectralRadius_eq_zero_iff hC).mpr ((whitenedMatrix_eq_zero_iff hB).mpr hA0))
      have he_eq : eulerEnergyBlend α uStar δ hu ≤ α / hermitianSpectralRadius hC := by
        rw [eulerEnergyBlend_def, optimalGqlBlend_def, optimalGqlRatio_def,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hA_ne h)), div_eq_mul_inv]
        exact min_le_right 1 (α * (hermitianSpectralRadius hC)⁻¹)
      have hη_lt : η < α / hermitianSpectralRadius hC := calc
        η ≤ σ * (α / hermitianSpectralRadius hC) :=
          le_trans he_le (mul_le_mul_of_nonneg_left he_eq hσ0)
        _ < 1 * (α / hermitianSpectralRadius hC) :=
          mul_lt_mul_of_pos_right hσ1 (div_pos hα hρ_pos)
        _ = α / hermitianSpectralRadius hC := one_mul _
      exact (lt_div_iff₀ hρ_pos).mp hη_lt
  have hdot : ∀ ν : ℝ, 0 < (uStar + (η / α) • δ) ⬝ᵥ gqlNormal ν ∧
      0 < (uStar - (η / α) • δ) ⬝ᵥ gqlNormal ν := fun ν ↦ by
    have hp := gql_blend_strict_bound_of_lt (δ 0) (δ 1) (δ 2) hB hη0 hρ_strict ν
    rw [← two_mul_dotProduct_gqlNormal δ ν, ← two_mul_dotProduct_gqlNormal uStar ν, abs_mul,
      abs_of_pos (zero_lt_two' ℝ)] at hp
    have hdiv_abs : |(η / α) * (δ ⬝ᵥ gqlNormal ν)| < uStar ⬝ᵥ gqlNormal ν := by
      rw [abs_mul, abs_div, abs_of_nonneg hη0, abs_of_pos hα, div_mul_eq_mul_div, div_lt_iff₀ hα]
      linarith [mul_comm (uStar ⬝ᵥ gqlNormal ν) α]
    obtain ⟨hla, hha⟩ := abs_lt.mp hdiv_abs
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    exact ⟨by linarith, by linarith⟩
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam]
  exact ⟨⟨by simpa using hd.1, fun ν ↦ (hdot ν).1⟩, ⟨by simpa using hd.2, fun ν ↦ (hdot ν).2⟩⟩
/-- Canonical cell-average blending sequence $\eta_j$ for 1D Euler. -/
noncomputable def eulerAvgBlendSeq {γ : ℝ} (hγ : 1 < γ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) : ℝ :=
  eulerPosBlend (α j) (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j))
    (eulerFluxDiff γ α uAvg uPt j)
    (eulerRiemannInterm_mem_eulerInvariantDomain hγ (hAvg (j - 1)) (hAvg j) (hα j))
/-- Canonical leftward point-residual blending sequence $\theta_{j-1/2}$ at $x_j$. -/
noncomputable def eulerPtBlendLeftSeq {γ : ℝ} (hγ : 1 < γ) (βL : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβL : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uPt k) ≤ βL k) (j : ℤ) : ℝ :=
  eulerPosBlend (βL j) (eulerRiemannInterm γ (βL j) (uAvg (j - 1)) (uPt j))
    (eulerResDiffRight γ βL uAvg uPt j)
    (eulerRiemannInterm_mem_eulerInvariantDomain hγ (hAvg (j - 1)) (hPt j) (hβL j))
/-- Canonical rightward point-residual blending sequence $\theta_{j+1/2}$ at $x_j$. -/
noncomputable def eulerPtBlendRightSeq {γ : ℝ} (hγ : 1 < γ) (βR : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβR : ∀ k : ℤ, eulerWaveSpeed γ (uPt k) (uAvg k) ≤ βR k) (j : ℤ) : ℝ :=
  eulerPosBlend (βR j) (eulerRiemannInterm γ (βR j) (uPt j) (uAvg j))
    (eulerResDiffLeft γ βR uAvg uPt j)
    (eulerRiemannInterm_mem_eulerInvariantDomain hγ (hPt j) (hAvg j) (hβR j))
theorem eulerAvgBlendSeq_def {γ : ℝ} (hγ : 1 < γ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) :
    eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j =
      eulerPosBlend (α j) (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j))
        (eulerFluxDiff γ α uAvg uPt j)
        (eulerRiemannInterm_mem_eulerInvariantDomain hγ (hAvg (j - 1)) (hAvg j) (hα j)) := rfl
theorem eulerPtBlendLeftSeq_def {γ : ℝ} (hγ : 1 < γ) (βL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain) (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβL : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uPt k) ≤ βL k) (j : ℤ) :
    eulerPtBlendLeftSeq hγ βL uAvg uPt hAvg hPt hβL j =
      eulerPosBlend (βL j) (eulerRiemannInterm γ (βL j) (uAvg (j - 1)) (uPt j))
        (eulerResDiffRight γ βL uAvg uPt j)
        (eulerRiemannInterm_mem_eulerInvariantDomain hγ (hAvg (j - 1)) (hPt j) (hβL j)) := rfl
theorem eulerPtBlendRightSeq_def {γ : ℝ} (hγ : 1 < γ) (βR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain) (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβR : ∀ k : ℤ, eulerWaveSpeed γ (uPt k) (uAvg k) ≤ βR k) (j : ℤ) :
    eulerPtBlendRightSeq hγ βR uAvg uPt hAvg hPt hβR j =
      eulerPosBlend (βR j) (eulerRiemannInterm γ (βR j) (uPt j) (uAvg j))
        (eulerResDiffLeft γ βR uAvg uPt j)
        (eulerRiemannInterm_mem_eulerInvariantDomain hγ (hPt j) (hAvg j) (hβR j)) := rfl
theorem eulerAvgBlendSeq_mem_Icc {γ : ℝ} (hγ : 1 < γ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) :
    eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j ∈ Set.Icc (0 : ℝ) 1 :=
  eulerPosBlend_mem_Icc ((eulerWaveSpeed_pos hγ (hAvg (j - 1))).le.trans (hα j)) _ _
theorem eulerPtBlendLeftSeq_mem_Icc {γ : ℝ} (hγ : 1 < γ) (βL : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain) (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβL : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uPt k) ≤ βL k) (j : ℤ) :
    eulerPtBlendLeftSeq hγ βL uAvg uPt hAvg hPt hβL j ∈ Set.Icc (0 : ℝ) 1 :=
  eulerPosBlend_mem_Icc ((eulerWaveSpeed_pos hγ (hAvg (j - 1))).le.trans (hβL j)) _ _
theorem eulerPtBlendRightSeq_mem_Icc {γ : ℝ} (hγ : 1 < γ) (βR : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain) (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβR : ∀ k : ℤ, eulerWaveSpeed γ (uPt k) (uAvg k) ≤ βR k) (j : ℤ) :
    eulerPtBlendRightSeq hγ βR uAvg uPt hAvg hPt hβR j ∈ Set.Icc (0 : ℝ) 1 :=
  eulerPosBlend_mem_Icc ((eulerWaveSpeed_pos hγ (hPt j)).le.trans (hβR j)) _ _
/-- **Main Euler Cell-Average Positivity Theorem (Strict CFL, Bounded Limiter)**:
under $\gamma > 1$, $\bar{\mathbf{u}} \in \mathcal{D}$, acoustic wave speeds, strict CFL
$\lambda(\alpha_j + \alpha_{j+1}) < 1$, and $0 \le \eta \le \eta^{\mathrm{BP}}$,
`eulerBlendedAvgStep` remains strictly inside `eulerInvariantDomain`. -/
theorem eulerBlendedAvgStep_mem_eulerInvariantDomain_of_le {γ lam : ℝ} (hγ : 1 < γ)
    {α η : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : lam * (α j + α (j + 1)) < 1)
    (hηL0 : 0 ≤ η j) (hηL : η j ≤ eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j)
    (hηR0 : 0 ≤ η (j + 1)) (hηR : η (j + 1) ≤ eulerAvgBlendSeq hγ α uAvg uPt hAvg hα (j + 1)) :
    eulerBlendedAvgStep γ lam α η uAvg uPt j ∈ eulerInvariantDomain := by
  have hαL : 0 < α j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg (j - 1))) (hα j)
  have hαR : 0 < α (j + 1) := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg j)) (by
    simpa [add_sub_cancel_right] using hα (j + 1))
  have hL := (perturbed_mem_eulerClosedGqlCone_of_le hαL _ hηL0 hηL).1
  have hR' : eulerAvgIntermRight γ α η uAvg uPt j ∈ eulerClosedGqlCone := by
    simpa [eulerAvgIntermRight_def, add_sub_cancel_right] using
      (perturbed_mem_eulerClosedGqlCone_of_le hαR _ hηR0 hηR).2
  rw [eulerBlendedAvgStep_eq_convex_comb γ lam uAvg uPt hαL.ne' hαR.ne']
  exact convex3_mem_eulerInvariantDomain_of_closed (by linarith) (mul_nonneg hlam hαL.le)
    (mul_nonneg hlam hαR.le) (hAvg j) hL hR'
/-- **Main Euler Cell-Average Positivity Theorem (Exact Unscaled Formula)**. -/
theorem eulerBlendedAvgStep_mem_eulerInvariantDomain {γ lam : ℝ} (hγ : 1 < γ)
    {α : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : lam * (α j + α (j + 1)) < 1) :
    eulerBlendedAvgStep γ lam α (eulerAvgBlendSeq hγ α uAvg uPt hAvg hα) uAvg uPt j ∈
      eulerInvariantDomain :=
  eulerBlendedAvgStep_mem_eulerInvariantDomain_of_le hγ hAvg hα hlam hcfl
    (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα j).1 le_rfl
    (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα (j + 1)).1 le_rfl
/-- **Main Euler Point-Value Positivity Theorem (Strict CFL, Bounded Limiter)**:
under $\gamma > 1$, $\bar{\mathbf{u}}, \mathbf{u} \in \mathcal{D}$, acoustic wave speeds,
strict CFL $2\lambda(\beta_{L,j} + \beta_{R,j}) < 1$, and $0 \le \theta \le \theta^{\mathrm{BP}}$,
`eulerBlendedPtStep` stays in `eulerInvariantDomain`. -/
theorem eulerBlendedPtStep_mem_eulerInvariantDomain_of_le {γ lam : ℝ} (hγ : 1 < γ)
    {βL βR θL θR : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβL : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uPt k) ≤ βL k)
    (hβR : ∀ k : ℤ, eulerWaveSpeed γ (uPt k) (uAvg k) ≤ βR k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : 2 * lam * (βL j + βR j) < 1)
    (hθL0 : 0 ≤ θL j) (hθL : θL j ≤ eulerPtBlendLeftSeq hγ βL uAvg uPt hAvg hPt hβL j)
    (hθR0 : 0 ≤ θR j) (hθR : θR j ≤ eulerPtBlendRightSeq hγ βR uAvg uPt hAvg hPt hβR j) :
    eulerBlendedPtStep γ lam βL βR θL θR uAvg uPt j ∈ eulerInvariantDomain := by
  have hβL_pos : 0 < βL j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg (j - 1))) (hβL j)
  have hβR_pos : 0 < βR j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hPt j)) (hβR j)
  rw [eulerBlendedPtStep_eq_convex_comb γ lam uAvg uPt hβL_pos.ne' hβR_pos.ne']
  exact convex3_mem_eulerInvariantDomain_of_closed (by linarith) (by positivity) (by positivity)
    (hPt j) (perturbed_mem_eulerClosedGqlCone_of_le hβL_pos _ hθL0 hθL).2
    (perturbed_mem_eulerClosedGqlCone_of_le hβR_pos _ hθR0 hθR).2
/-- **Main Euler Point-Value Positivity Theorem (Exact Unscaled Formula)**. -/
theorem eulerBlendedPtStep_mem_eulerInvariantDomain {γ lam : ℝ} (hγ : 1 < γ)
    {βL βR : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβL : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uPt k) ≤ βL k)
    (hβR : ∀ k : ℤ, eulerWaveSpeed γ (uPt k) (uAvg k) ≤ βR k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : 2 * lam * (βL j + βR j) < 1) :
    eulerBlendedPtStep γ lam βL βR
        (eulerPtBlendLeftSeq hγ βL uAvg uPt hAvg hPt hβL)
        (eulerPtBlendRightSeq hγ βR uAvg uPt hAvg hPt hβR) uAvg uPt j ∈
      eulerInvariantDomain :=
  eulerBlendedPtStep_mem_eulerInvariantDomain_of_le hγ hAvg hPt hβL hβR hlam hcfl
    (eulerPtBlendLeftSeq_mem_Icc hγ βL uAvg uPt hAvg hPt hβL j).1 le_rfl
    (eulerPtBlendRightSeq_mem_Icc hγ βR uAvg uPt hAvg hPt hβR j).1 le_rfl
/-- **Boundary-CFL Euler Cell-Average Theorem (Safety Factor $\sigma \in [0, 1)$)**. -/
theorem eulerBlendedAvgStep_scaled_mem_eulerInvariantDomain {γ lam σ : ℝ} (hγ : 1 < γ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {α η : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : lam * (α j + α (j + 1)) ≤ 1)
    (hηL0 : 0 ≤ η j) (hηL : η j ≤ σ * eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j)
    (hηR0 : 0 ≤ η (j + 1))
    (hηR : η (j + 1) ≤ σ * eulerAvgBlendSeq hγ α uAvg uPt hAvg hα (j + 1)) :
    eulerBlendedAvgStep γ lam α η uAvg uPt j ∈ eulerInvariantDomain := by
  have hαL : 0 < α j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg (j - 1))) (hα j)
  have hαR : 0 < α (j + 1) := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg j)) (by
    simpa [add_sub_cancel_right] using hα (j + 1))
  have hL := (perturbed_mem_eulerInvariantDomain_of_lt_safety hαL hσ0 hσ1 _ hηL0 hηL).1
  have hR' : eulerAvgIntermRight γ α η uAvg uPt j ∈ eulerInvariantDomain := by
    simpa [eulerAvgIntermRight_def, add_sub_cancel_right] using
      (perturbed_mem_eulerInvariantDomain_of_lt_safety hαR hσ0 hσ1 _ hηR0 hηR).2
  rw [eulerBlendedAvgStep_eq_convex_comb γ lam uAvg uPt hαL.ne' hαR.ne']
  exact linear_comb3_mem_eulerInvariantDomain (by linarith) (mul_nonneg hlam hαL.le)
    (mul_nonneg hlam hαR.le) (by ring) (hAvg j) hL hR'
/-- **Boundary-CFL Euler Point-Value Theorem (Safety Factor $\sigma \in [0, 1)$)**. -/
theorem eulerBlendedPtStep_scaled_mem_eulerInvariantDomain {γ lam σ : ℝ} (hγ : 1 < γ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {βL βR θL θR : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain)
    (hβL : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uPt k) ≤ βL k)
    (hβR : ∀ k : ℤ, eulerWaveSpeed γ (uPt k) (uAvg k) ≤ βR k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : 2 * lam * (βL j + βR j) ≤ 1)
    (hθL0 : 0 ≤ θL j) (hθL : θL j ≤ σ * eulerPtBlendLeftSeq hγ βL uAvg uPt hAvg hPt hβL j)
    (hθR0 : 0 ≤ θR j) (hθR : θR j ≤ σ * eulerPtBlendRightSeq hγ βR uAvg uPt hAvg hPt hβR j) :
    eulerBlendedPtStep γ lam βL βR θL θR uAvg uPt j ∈ eulerInvariantDomain := by
  have hβL_pos : 0 < βL j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg (j - 1))) (hβL j)
  have hβR_pos : 0 < βR j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hPt j)) (hβR j)
  rw [eulerBlendedPtStep_eq_convex_comb γ lam uAvg uPt hβL_pos.ne' hβR_pos.ne']
  exact linear_comb3_mem_eulerInvariantDomain (by linarith) (by positivity) (by positivity)
    (by ring) (hPt j) (perturbed_mem_eulerInvariantDomain_of_lt_safety hβL_pos hσ0 hσ1 _ hθL0 hθL).2
    (perturbed_mem_eulerInvariantDomain_of_lt_safety hβR_pos hσ0 hσ1 _ hθR0 hθR).2

/-! ### 2. Local Density Maximum Principle and Smooth-Extrema Relaxation -/

/-- Local density lower bound $\rho_{j+1/2}^{\min} = \min(\bar{\rho}_{j+1/2}, \rho_j^*,
\rho_{j+1}^*)$ on cell $I_{j+1/2}$. -/
noncomputable def eulerLocalDensityMin (γ : ℝ) (α : ℤ → ℝ) (uAvg : ℤ → Fin 3 → ℝ) (j : ℤ) : ℝ :=
  min (uAvg j 0) (min (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0)
    (eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0))
/-- Local density upper bound $\rho_{j+1/2}^{\max} = \max(\bar{\rho}_{j+1/2}, \rho_j^*,
\rho_{j+1}^*)$ on cell $I_{j+1/2}$. -/
noncomputable def eulerLocalDensityMax (γ : ℝ) (α : ℤ → ℝ) (uAvg : ℤ → Fin 3 → ℝ) (j : ℤ) : ℝ :=
  max (uAvg j 0) (max (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0)
    (eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0))
/-- Local maximum-principle flux blending coefficient on conserved density. -/
noncomputable def eulerLocalDensityAvgBlend (γ : ℝ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (j : ℤ) : ℝ :=
  let dF := eulerFluxDiff γ α uAvg uPt j 0
  let rhoStar := eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0
  if dF = 0 then 1
  else if 0 < dF then min 1 ((α j / |dF|) * min (eulerLocalDensityMax γ α uAvg j - rhoStar)
      (rhoStar - eulerLocalDensityMin γ α uAvg (j - 1)))
  else min 1 ((α j / |dF|) * min (rhoStar - eulerLocalDensityMin γ α uAvg j)
      (eulerLocalDensityMax γ α uAvg (j - 1) - rhoStar))
/-- Combined density-LMP + GQL positivity-preserving blending coefficient. -/
noncomputable def eulerAvgBlendWithDensityLmp {γ : ℝ} (hγ : 1 < γ) (α : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) : ℝ :=
  min (eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j) (eulerLocalDensityAvgBlend γ α uAvg uPt j)
theorem eulerLocalDensityMin_def (γ : ℝ) (α : ℤ → ℝ) (uAvg : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerLocalDensityMin γ α uAvg j = min (uAvg j 0)
      (min (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0)
        (eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0)) := rfl
theorem eulerLocalDensityMax_def (γ : ℝ) (α : ℤ → ℝ) (uAvg : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerLocalDensityMax γ α uAvg j = max (uAvg j 0)
      (max (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0)
        (eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0)) := rfl
theorem eulerLocalDensityAvgBlend_def (γ : ℝ) (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerLocalDensityAvgBlend γ α uAvg uPt j =
      let dF := eulerFluxDiff γ α uAvg uPt j 0
      let rhoStar := eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0
      if dF = 0 then 1
      else if 0 < dF then min 1 ((α j / |dF|) * min (eulerLocalDensityMax γ α uAvg j - rhoStar)
          (rhoStar - eulerLocalDensityMin γ α uAvg (j - 1)))
      else min 1 ((α j / |dF|) * min (rhoStar - eulerLocalDensityMin γ α uAvg j)
          (eulerLocalDensityMax γ α uAvg (j - 1) - rhoStar)) := rfl
theorem eulerAvgBlendWithDensityLmp_def {γ : ℝ} (hγ : 1 < γ) (α : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) :
    eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j =
      min (eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j) (eulerLocalDensityAvgBlend γ α uAvg uPt j) :=
  rfl
theorem eulerLocalDensityAvgBlend_mem_Icc {γ : ℝ} (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hα : ∀ k : ℤ, 0 ≤ α k) (j : ℤ) :
    eulerLocalDensityAvgBlend γ α uAvg uPt j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eulerLocalDensityAvgBlend_def]; dsimp only
  set rhoStar := eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0
  have h1 : rhoStar ≤ eulerLocalDensityMax γ α uAvg j := by
    rw [eulerLocalDensityMax_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : eulerLocalDensityMin γ α uAvg (j - 1) ≤ rhoStar := by
    rw [eulerLocalDensityMin_def, sub_add_cancel]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have h3 : eulerLocalDensityMin γ α uAvg j ≤ rhoStar := by
    rw [eulerLocalDensityMin_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h4 : rhoStar ≤ eulerLocalDensityMax γ α uAvg (j - 1) := by
    rw [eulerLocalDensityMax_def, sub_add_cancel]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg (hα j) (abs_nonneg _))
      (le_min (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))), min_le_left _ _⟩
  · exact ⟨le_min zero_le_one (mul_nonneg (div_nonneg (hα j) (abs_nonneg _))
      (le_min (sub_nonneg.mpr h3) (sub_nonneg.mpr h4))), min_le_left _ _⟩
private theorem scalar_perturbed_mem_Icc {m M s α η d : ℝ}
    (hs : s ∈ Set.Icc m M) (hα : 0 < α) (hη0 : 0 ≤ η)
    (hpos : 0 < d → η ≤ (α / |d|) * (M - s)) (hneg : d < 0 → η ≤ (α / |d|) * (s - m)) :
    s + (η / α) * d ∈ Set.Icc m M := by
  rcases lt_trichotomy 0 d with hd | rfl | hd
  · have hm := hpos hd; rw [abs_of_pos hd] at hm
    have hmul : (η / α) * d ≤ M - s := by
      have h1 := mul_le_mul_of_nonneg_right hm hd.le
      have hid : (α / d) * (M - s) * d = α * (M - s) := by field_simp [hd.ne']
      rw [hid] at h1; rw [div_mul_eq_mul_div, div_le_iff₀ hα]; linarith [mul_comm (M - s) α]
    exact ⟨by linarith [hs.1, mul_nonneg (div_nonneg hη0 hα.le) hd.le], by linarith⟩
  · simpa using hs
  · have hm := hneg hd; rw [abs_of_neg hd] at hm
    have hmul : -((η / α) * d) ≤ s - m := by
      have h1 := mul_le_mul_of_nonneg_right hm (neg_pos.mpr hd).le
      have hid : (α / (-d)) * (s - m) * (-d) = α * (s - m) := by field_simp [hd.ne]
      rw [hid] at h1; rw [show -(η / α * d) = (η * (-d)) / α by ring, div_le_iff₀ hα]
      linarith [mul_comm (s - m) α]
    have hnp : (η / α) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hη0 hα.le) hd.le
    exact ⟨by linarith, by linarith [hs.2]⟩
private theorem eulerBlendedAvgStep_density_mem_Icc_of_le {γ lam : ℝ} {α η : ℤ → ℝ}
    {uAvg uPt : ℤ → Fin 3 → ℝ} {j : ℤ} (hαL : 0 < α j) (hαR : 0 < α (j + 1))
    (hlam : 0 ≤ lam) (hcfl : lam * (α j + α (j + 1)) ≤ 1)
    (hηL0 : 0 ≤ η j) (hηR0 : 0 ≤ η (j + 1))
    (hL_pos : 0 < eulerFluxDiff γ α uAvg uPt j 0 →
      η j ≤ (α j / |eulerFluxDiff γ α uAvg uPt j 0|) *
        (eulerLocalDensityMax γ α uAvg j -
          eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0))
    (hL_neg : eulerFluxDiff γ α uAvg uPt j 0 < 0 →
      η j ≤ (α j / |eulerFluxDiff γ α uAvg uPt j 0|) *
        (eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0 -
          eulerLocalDensityMin γ α uAvg j))
    (hR_pos : 0 < eulerFluxDiff γ α uAvg uPt (j + 1) 0 →
      η (j + 1) ≤ (α (j + 1) / |eulerFluxDiff γ α uAvg uPt (j + 1) 0|) *
        (eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0 -
          eulerLocalDensityMin γ α uAvg j))
    (hR_neg : eulerFluxDiff γ α uAvg uPt (j + 1) 0 < 0 →
      η (j + 1) ≤ (α (j + 1) / |eulerFluxDiff γ α uAvg uPt (j + 1) 0|) *
        (eulerLocalDensityMax γ α uAvg j -
          eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0)) :
    eulerBlendedAvgStep γ lam α η uAvg uPt j 0 ∈
      Set.Icc (eulerLocalDensityMin γ α uAvg j) (eulerLocalDensityMax γ α uAvg j) := by
  set m := eulerLocalDensityMin γ α uAvg j; set M := eulerLocalDensityMax γ α uAvg j
  have hM_rho : uAvg j 0 ∈ Set.Icc m M := by
    simp only [m, M, eulerLocalDensityMin_def, eulerLocalDensityMax_def]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hL_rho : eulerAvgIntermLeft γ α η uAvg uPt j 0 ∈ Set.Icc m M := by
    rw [eulerAvgIntermLeft_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine scalar_perturbed_mem_Icc ⟨?_, ?_⟩ hαL hηL0 hL_pos hL_neg
    · simp only [m, eulerLocalDensityMin_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    · simp only [M, eulerLocalDensityMax_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_rho : eulerAvgIntermRight γ α η uAvg uPt j 0 ∈ Set.Icc m M := by
    rw [eulerAvgIntermRight_def]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0 -
        (η (j + 1) / α (j + 1)) * eulerFluxDiff γ α uAvg uPt (j + 1) 0 =
      eulerRiemannInterm γ (α (j + 1)) (uAvg j) (uAvg (j + 1)) 0 +
        (η (j + 1) / α (j + 1)) * (-eulerFluxDiff γ α uAvg uPt (j + 1) 0) by ring]
    refine scalar_perturbed_mem_Icc ⟨?_, ?_⟩ hαR hηR0
      (fun hp ↦ by rw [abs_neg]; exact hR_neg (neg_pos.mp hp))
      (fun hn ↦ by rw [abs_neg]; exact hR_pos (neg_neg_iff_pos.mp hn))
    · simp only [m, eulerLocalDensityMin_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    · simp only [M, eulerLocalDensityMax_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  rw [eulerBlendedAvgStep_eq_convex_comb γ lam uAvg uPt hαL.ne' hαR.ne']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc0 : 0 ≤ 1 - lam * α j - lam * α (j + 1) := by linarith
  have hc1 : 0 ≤ lam * α j := mul_nonneg hlam hαL.le
  have hc2 : 0 ≤ lam * α (j + 1) := mul_nonneg hlam hαR.le
  exact ⟨by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hM_rho.1),
      mul_nonneg hc1 (sub_nonneg.mpr hL_rho.1), mul_nonneg hc2 (sub_nonneg.mpr hR_rho.1)],
    by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hM_rho.2),
      mul_nonneg hc1 (sub_nonneg.mpr hL_rho.2), mul_nonneg hc2 (sub_nonneg.mpr hR_rho.2)]⟩
/-- Combining `eulerAvgBlendSeq` with the local density maximum-principle limiter preserves both
`eulerInvariantDomain` and the local density maximum principle `[rhoMin, rhoMax]`. -/
theorem eulerBlendedAvgStep_withDensityLmp_mem_eulerInvariantDomain_and_density_Icc {γ lam : ℝ}
    (hγ : 1 < γ) {α : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : lam * (α j + α (j + 1)) < 1) :
    let η := eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα
    eulerBlendedAvgStep γ lam α η uAvg uPt j ∈ eulerInvariantDomain ∧
      eulerBlendedAvgStep γ lam α η uAvg uPt j 0 ∈
        Set.Icc (eulerLocalDensityMin γ α uAvg j) (eulerLocalDensityMax γ α uAvg j) := by
  intro η
  have hαL : 0 < α j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg (j - 1))) (hα j)
  have hαR : 0 < α (j + 1) := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg j)) (by
    simpa [add_sub_cancel_right] using hα (j + 1))
  have hα_nn : ∀ k : ℤ, 0 ≤ α k := fun k ↦ (eulerWaveSpeed_pos hγ (hAvg (k - 1))).le.trans (hα k)
  have hηL0 : 0 ≤ η j := le_min (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα j).1
    (eulerLocalDensityAvgBlend_mem_Icc α uAvg uPt hα_nn j).1
  have hηR0 : 0 ≤ η (j + 1) := le_min (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα (j + 1)).1
    (eulerLocalDensityAvgBlend_mem_Icc α uAvg uPt hα_nn (j + 1)).1
  refine ⟨eulerBlendedAvgStep_mem_eulerInvariantDomain_of_le hγ hAvg hα hlam hcfl
    hηL0 (min_le_left _ _) hηR0 (min_le_left _ _),
    eulerBlendedAvgStep_density_mem_Icc_of_le hαL hαR hlam hcfl.le hηL0 hηR0 ?_ ?_ ?_ ?_⟩
  · intro hdpos
    have hle : η j ≤ eulerLocalDensityAvgBlend γ α uAvg uPt j := min_le_right _ _
    rw [eulerLocalDensityAvgBlend_def] at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdpos.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hdpos h] at hle
    exact le_trans (le_trans hle (min_le_right _ _))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hαL.le (abs_nonneg _)))
  · intro hdneg
    have hle : η j ≤ eulerLocalDensityAvgBlend γ α uAvg uPt j := min_le_right _ _
    rw [eulerLocalDensityAvgBlend_def] at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdneg.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hdneg)] at hle
    exact le_trans (le_trans hle (min_le_right _ _))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hαL.le (abs_nonneg _)))
  · intro hdpos
    have hle : η (j + 1) ≤ eulerLocalDensityAvgBlend γ α uAvg uPt (j + 1) := min_le_right _ _
    rw [eulerLocalDensityAvgBlend_def] at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdpos.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hdpos h] at hle
    simpa [add_sub_cancel_right] using le_trans (le_trans hle (min_le_right _ _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hαR.le (abs_nonneg _)))
  · intro hdneg
    have hle : η (j + 1) ≤ eulerLocalDensityAvgBlend γ α uAvg uPt (j + 1) := min_le_right _ _
    rw [eulerLocalDensityAvgBlend_def] at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdneg.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hdneg)] at hle
    simpa [add_sub_cancel_right] using le_trans (le_trans hle (min_le_right _ _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hαR.le (abs_nonneg _)))
/-- Smooth-profile predicate relaxing the local density maximum principle on cell $I_{j+1/2}$ by
applying `IsSmoothCellProfile` to the conserved density component $\rho = u_0$. -/
def IsSmoothDensityProfile (dx : ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) : Prop :=
  IsSmoothCellProfile dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j
theorem isSmoothDensityProfile_def (dx : ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    IsSmoothDensityProfile dx uAvg uPt j =
      IsSmoothCellProfile dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := rfl
@[simp, grind =] theorem isSmoothDensityProfile_iff {dx : ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ} {j : ℤ} :
    IsSmoothDensityProfile dx uAvg uPt j ↔
      IsSmoothCellProfile dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := Iff.rfl
/-- **Exact Quadratic Smooth-Extremum Preservation for Conserved Density**: for $\Delta x \neq 0$
and any quadratic polynomial $p(x) = c_2 x^2 + c_1 x + c_0$, if interface point densities and
cell-average densities are sampled from $p$, then `IsSmoothDensityProfile dx uAvg uPt j` holds on
every cell $j \in \mathbb{Z}$. -/
theorem isSmoothDensityProfile_of_quadratic {dx : ℝ} (hdx : dx ≠ 0) (c₂ c₁ c₀ : ℝ)
    {p : ℝ → ℝ} (hp : ∀ x, p x = c₂ * x ^ 2 + c₁ * x + c₀)
    {uAvg uPt : ℤ → Fin 3 → ℝ} (huPt : ∀ k : ℤ, uPt k 0 = p (k * dx))
    (huAvg : ∀ k : ℤ, uAvg k 0 = (∫ x in (k * dx)..((k + 1) * dx), p x) / dx) :
    ∀ j : ℤ, IsSmoothDensityProfile dx uAvg uPt j := fun j ↦ by
  rw [isSmoothDensityProfile_iff]
  refine isSmoothCellProfile_of_quadratic hdx c₂ c₁ c₀ hp huPt (fun k ↦ ?_) j
  simpa [Int.cast_add, Int.cast_one] using huAvg k
/-- Per-cell smooth-extrema-relaxed density LMP flux blending factor at interface $x_j$, relaxing
the local density constraint on cell $I_{j+1/2}$ or $I_{j-1/2}$ whenever `IsSmoothDensityProfile`
holds on that cell. -/
noncomputable def eulerRelaxedDensityAvgBlend (γ dx : ℝ) (α : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) : ℝ := by
  classical
  let dF := eulerFluxDiff γ α uAvg uPt j 0
  let rhoStar := eulerRiemannInterm γ (α j) (uAvg (j - 1)) (uAvg j) 0
  exact if dF = 0 then 1
    else if 0 < dF then
      min (if IsSmoothDensityProfile dx uAvg uPt j then 1
          else (α j / |dF|) * (eulerLocalDensityMax γ α uAvg j - rhoStar))
        (if IsSmoothDensityProfile dx uAvg uPt (j - 1) then 1
          else (α j / |dF|) * (rhoStar - eulerLocalDensityMin γ α uAvg (j - 1)))
    else
      min (if IsSmoothDensityProfile dx uAvg uPt j then 1
          else (α j / |dF|) * (rhoStar - eulerLocalDensityMin γ α uAvg j))
        (if IsSmoothDensityProfile dx uAvg uPt (j - 1) then 1
          else (α j / |dF|) * (eulerLocalDensityMax γ α uAvg (j - 1) - rhoStar))
/-- Combined GQL positivity + per-cell smooth-extrema-relaxed density LMP blending sequence
$\eta_j$ for 1D Euler cell averages. -/
noncomputable def eulerRelaxedDensityLmpBlendSeq {γ : ℝ} (hγ : 1 < γ) (dx : ℝ) (α : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) : ℝ :=
  min (eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j)
    (eulerRelaxedDensityAvgBlend γ dx α uAvg uPt j)
theorem eulerRelaxedDensityLmpBlendSeq_def {γ : ℝ} (hγ : 1 < γ) (dx : ℝ) (α : ℤ → ℝ)
    (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) :
    eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j =
      min (eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j)
        (eulerRelaxedDensityAvgBlend γ dx α uAvg uPt j) := rfl
/-- Interface-switching smooth-extrema-relaxed density LMP blending sequence using
`eulerAvgBlendSeq` when both adjacent cells satisfy `IsSmoothDensityProfile` and
`eulerAvgBlendWithDensityLmp` otherwise. -/
noncomputable def eulerInterfaceRelaxedDensityLmpBlendSeq {γ : ℝ} (hγ : 1 < γ) (dx : ℝ)
    (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) : ℝ := by
  classical
  exact if IsSmoothDensityProfile dx uAvg uPt (j - 1) ∧ IsSmoothDensityProfile dx uAvg uPt j then
    eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j
  else
    eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j
private theorem eulerLocalDensityAvgBlend_le_relaxed {γ dx : ℝ} {α : ℤ → ℝ}
    (uAvg uPt : ℤ → Fin 3 → ℝ) {j : ℤ} (hα : 0 ≤ α j) :
    eulerLocalDensityAvgBlend γ α uAvg uPt j ≤
      eulerRelaxedDensityAvgBlend γ dx α uAvg uPt j := by
  classical
  rw [eulerLocalDensityAvgBlend_def]; unfold eulerRelaxedDensityAvgBlend; dsimp only
  have hc : 0 ≤ α j / |eulerFluxDiff γ α uAvg uPt j 0| := div_nonneg hα (abs_nonneg _)
  have hL : ∀ a b : ℝ, min 1 (α j / |eulerFluxDiff γ α uAvg uPt j 0| * min a b) ≤
      α j / |eulerFluxDiff γ α uAvg uPt j 0| * a := fun a b ↦
    le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left (min_le_left a b) hc)
  have hR : ∀ a b : ℝ, min 1 (α j / |eulerFluxDiff γ α uAvg uPt j 0| * min a b) ≤
      α j / |eulerFluxDiff γ α uAvg uPt j 0| * b := fun a b ↦
    le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left (min_le_right a b) hc)
  split_ifs
  · exact le_rfl
  · exact le_min (min_le_left _ _) (min_le_left _ _)
  · exact le_min (min_le_left _ _) (hR _ _)
  · exact le_min (hL _ _) (min_le_left _ _)
  · exact le_min (hL _ _) (hR _ _)
  · exact le_min (min_le_left _ _) (min_le_left _ _)
  · exact le_min (min_le_left _ _) (hR _ _)
  · exact le_min (hL _ _) (min_le_left _ _)
  · exact le_min (hL _ _) (hR _ _)
private theorem eulerRelaxedDensityAvgBlend_of_smooth (γ : ℝ) {dx : ℝ} (α : ℤ → ℝ)
    {uAvg uPt : ℤ → Fin 3 → ℝ} {j : ℤ}
    (hsL : IsSmoothDensityProfile dx uAvg uPt (j - 1))
    (hsR : IsSmoothDensityProfile dx uAvg uPt j) :
    eulerRelaxedDensityAvgBlend γ dx α uAvg uPt j = 1 := by
  classical
  unfold eulerRelaxedDensityAvgBlend; dsimp only; split_ifs <;> simp_all
/-- Smooth-cell relaxation identity: whenever both cells $I_{j-1/2}$ and $I_{j+1/2}$ satisfy
`IsSmoothDensityProfile`, both `eulerRelaxedDensityLmpBlendSeq` and
`eulerInterfaceRelaxedDensityLmpBlendSeq` reduce to `eulerAvgBlendSeq`. -/
theorem eulerRelaxedDensityLmpBlendSeq_of_smooth {γ : ℝ} (hγ : 1 < γ) (dx : ℝ)
    (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) {j : ℤ}
    (hsL : IsSmoothDensityProfile dx uAvg uPt (j - 1))
    (hsR : IsSmoothDensityProfile dx uAvg uPt j) :
    eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j =
        eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j ∧
      eulerInterfaceRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j =
        eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j := by
  refine ⟨?_, ?_⟩
  · rw [eulerRelaxedDensityLmpBlendSeq_def, eulerRelaxedDensityAvgBlend_of_smooth γ α hsL hsR]
    exact min_eq_left (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα j).2
  · classical
    unfold eulerInterfaceRelaxedDensityLmpBlendSeq
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsL, hsR⟩ h
/-- Ordering chain `0 ≤ eulerAvgBlendWithDensityLmp ≤ eulerInterfaceRelaxedDensityLmpBlendSeq ≤
eulerRelaxedDensityLmpBlendSeq ≤ eulerAvgBlendSeq`. -/
theorem eulerRelaxedDensityLmpBlendSeq_chain {γ : ℝ} (hγ : 1 < γ) (dx : ℝ)
    (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) :
    0 ≤ eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j ∧
      eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j ≤
        eulerInterfaceRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j ∧
      eulerInterfaceRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j ≤
        eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j ∧
      eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j ≤
        eulerAvgBlendSeq hγ α uAvg uPt hAvg hα j := by
  have hα_nn : ∀ k : ℤ, 0 ≤ α k := fun k ↦ (eulerWaveSpeed_pos hγ (hAvg (k - 1))).le.trans (hα k)
  have h0 : 0 ≤ eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j :=
    le_min (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα j).1
      (eulerLocalDensityAvgBlend_mem_Icc α uAvg uPt hα_nn j).1
  have hrel : eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j ≤
      eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j :=
    min_le_min_left _ (eulerLocalDensityAvgBlend_le_relaxed uAvg uPt (hα_nn j))
  refine ⟨h0, ?_, ?_, min_le_left _ _⟩
  · classical
    unfold eulerInterfaceRelaxedDensityLmpBlendSeq
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  · by_cases hs : IsSmoothDensityProfile dx uAvg uPt (j - 1) ∧ IsSmoothDensityProfile dx uAvg uPt j
    · obtain ⟨h1, h2⟩ := eulerRelaxedDensityLmpBlendSeq_of_smooth hγ dx α uAvg uPt hAvg hα hs.1 hs.2
      rw [h1, h2]
    · classical
      have hns : eulerInterfaceRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j =
          eulerAvgBlendWithDensityLmp hγ α uAvg uPt hAvg hα j := by
        unfold eulerInterfaceRelaxedDensityLmpBlendSeq
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
      rw [hns]; exact hrel
theorem eulerRelaxedDensityLmpBlendSeq_mem_Icc {γ : ℝ} (hγ : 1 < γ) (dx : ℝ)
    (α : ℤ → ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ)
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k) (j : ℤ) :
    eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := eulerRelaxedDensityLmpBlendSeq_chain hγ dx α uAvg uPt hAvg hα j
  exact ⟨le_trans h0 (le_trans h1 h2),
    le_trans h3 (eulerAvgBlendSeq_mem_Icc hγ α uAvg uPt hAvg hα j).2⟩
/-- **Joint Positivity and Smooth-Extrema-Relaxed Density LMP Theorem**: under $\gamma > 1$,
$\bar{\mathbf{u}} \in \mathcal{D}$, acoustic wave speeds, and strict CFL
$\lambda(\alpha_j + \alpha_{j+1}) < 1$, `eulerRelaxedDensityLmpBlendSeq` simultaneously guarantees
`eulerBlendedAvgStep ∈ eulerInvariantDomain` on every cell and local density bounds
`[eulerLocalDensityMin, eulerLocalDensityMax]` on every cell failing `IsSmoothDensityProfile`. -/
theorem eulerBlendedAvgStep_withRelaxedDensityLmp_guarantees {γ dx lam : ℝ}
    (hγ : 1 < γ) {α : ℤ → ℝ} {uAvg uPt : ℤ → Fin 3 → ℝ}
    (hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain)
    (hα : ∀ k : ℤ, eulerWaveSpeed γ (uAvg (k - 1)) (uAvg k) ≤ α k)
    (hlam : 0 ≤ lam) {j : ℤ} (hcfl : lam * (α j + α (j + 1)) < 1) :
    let η := eulerRelaxedDensityLmpBlendSeq hγ dx α uAvg uPt hAvg hα
    eulerBlendedAvgStep γ lam α η uAvg uPt j ∈ eulerInvariantDomain ∧
      (¬IsSmoothDensityProfile dx uAvg uPt j →
        eulerBlendedAvgStep γ lam α η uAvg uPt j 0 ∈
          Set.Icc (eulerLocalDensityMin γ α uAvg j) (eulerLocalDensityMax γ α uAvg j)) := by
  intro η
  have hαL : 0 < α j := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg (j - 1))) (hα j)
  have hαR : 0 < α (j + 1) := lt_of_lt_of_le (eulerWaveSpeed_pos hγ (hAvg j)) (by
    simpa [add_sub_cancel_right] using hα (j + 1))
  have hηL0 : 0 ≤ η j := (eulerRelaxedDensityLmpBlendSeq_mem_Icc hγ dx α uAvg uPt hAvg hα j).1
  have hηR0 : 0 ≤ η (j + 1) :=
    (eulerRelaxedDensityLmpBlendSeq_mem_Icc hγ dx α uAvg uPt hAvg hα (j + 1)).1
  refine ⟨eulerBlendedAvgStep_mem_eulerInvariantDomain_of_le hγ hAvg hα hlam hcfl
    hηL0 (min_le_left _ _) hηR0 (min_le_left _ _), fun hns ↦
    eulerBlendedAvgStep_density_mem_Icc_of_le hαL hαR hlam hcfl.le hηL0 hηR0 ?_ ?_ ?_ ?_⟩
  · intro hdpos; classical
    have hle : η j ≤ eulerRelaxedDensityAvgBlend γ dx α uAvg uPt j := min_le_right _ _
    unfold eulerRelaxedDensityAvgBlend at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdpos.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hdpos h] at hle
    have hb := le_trans hle (min_le_left _ _); rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hns] at hb
  · intro hdneg; classical
    have hle : η j ≤ eulerRelaxedDensityAvgBlend γ dx α uAvg uPt j := min_le_right _ _
    unfold eulerRelaxedDensityAvgBlend at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdneg.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hdneg)] at hle
    have hb := le_trans hle (min_le_left _ _); rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hns] at hb
  · intro hdpos; classical
    have hle : η (j + 1) ≤ eulerRelaxedDensityAvgBlend γ dx α uAvg uPt (j + 1) := min_le_right _ _
    unfold eulerRelaxedDensityAvgBlend at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdpos.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hdpos h] at hle
    have hb := le_trans hle (min_le_right _ _); rw [add_sub_cancel_right] at hb
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hns] at hb
  · intro hdneg; classical
    have hle : η (j + 1) ≤ eulerRelaxedDensityAvgBlend γ dx α uAvg uPt (j + 1) := min_le_right _ _
    unfold eulerRelaxedDensityAvgBlend at hle; dsimp only at hle
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdneg.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hdneg)] at hle
    have hb := le_trans hle (min_le_right _ _); rw [add_sub_cancel_right] at hb
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hns] at hb

/-! ### 3. Coupled Semi-Discrete Euler BP-PAMPA Operator and 3-Stage SSP-RK3 -/

/-- Interface acoustic wave speed $\alpha_k = \alpha(\bar{\mathbf{u}}_{k-1/2},
\bar{\mathbf{u}}_{k+1/2})$ evaluated on a coupled state `u = (uAvg, uPt)`. -/
noncomputable def eulerStateAvgWaveSpeed (γ : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ))
    (k : ℤ) : ℝ := eulerWaveSpeed γ (u.1 (k - 1)) (u.1 k)
/-- Leftward point-residual acoustic wave speed $\beta_{k-1/2} =
\alpha(\bar{\mathbf{u}}_{k-1/2}, \mathbf{u}_k)$ evaluated on a coupled state `u = (uAvg, uPt)`. -/
noncomputable def eulerStatePtWaveSpeedLeft (γ : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ))
    (k : ℤ) : ℝ := eulerWaveSpeed γ (u.1 (k - 1)) (u.2 k)
/-- Rightward point-residual acoustic wave speed $\beta_{k+1/2} =
\alpha(\mathbf{u}_k, \bar{\mathbf{u}}_{k+1/2})$ evaluated on a coupled state `u = (uAvg, uPt)`. -/
noncomputable def eulerStatePtWaveSpeedRight (γ : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ))
    (k : ℤ) : ℝ := eulerWaveSpeed γ (u.2 k) (u.1 k)
theorem eulerStateAvgWaveSpeed_def (γ : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) (k : ℤ) :
    eulerStateAvgWaveSpeed γ u k = eulerWaveSpeed γ (u.1 (k - 1)) (u.1 k) := rfl
theorem eulerStatePtWaveSpeedLeft_def (γ : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) (k : ℤ) :
    eulerStatePtWaveSpeedLeft γ u k = eulerWaveSpeed γ (u.1 (k - 1)) (u.2 k) := rfl
theorem eulerStatePtWaveSpeedRight_def (γ : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) (k : ℤ) :
    eulerStatePtWaveSpeedRight γ u k = eulerWaveSpeed γ (u.2 k) (u.1 k) := rfl
/-- Concrete coupled semi-discrete 1D Euler BP-PAMPA spatial operator on
`(ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)`, recomputing stagewise acoustic wave speeds,
smooth-extrema-relaxed density-LMP + GQL flux blending, and GQL point-residual blending when
`1 < γ` and `(u.1, u.2)` lie in `eulerInvariantDomain` (and returning `0` off-domain). -/
noncomputable def eulerPampaRhs (γ dx : ℝ)
    (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) :
    (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ) := by
  classical
  exact if h : 1 < γ ∧ (∀ k : ℤ, u.1 k ∈ eulerInvariantDomain) ∧
      (∀ k : ℤ, u.2 k ∈ eulerInvariantDomain) then
    let α := eulerStateAvgWaveSpeed γ u
    let βL := eulerStatePtWaveSpeedLeft γ u
    let βR := eulerStatePtWaveSpeedRight γ u
    let η := eulerRelaxedDensityLmpBlendSeq h.1 dx α u.1 u.2 h.2.1 (fun _ ↦ le_rfl)
    let θL := eulerPtBlendLeftSeq h.1 βL u.1 u.2 h.2.1 h.2.2 (fun _ ↦ le_rfl)
    let θR := eulerPtBlendRightSeq h.1 βR u.1 u.2 h.2.1 h.2.2 (fun _ ↦ le_rfl)
    (fun j ↦ -(1 / dx) • (eulerBlendedFlux γ α η u.1 u.2 (j + 1) -
        eulerBlendedFlux γ α η u.1 u.2 j),
      fun j ↦ -(2 / dx) • (eulerBlendedResRight γ βL θL u.1 u.2 j +
        eulerBlendedResLeft γ βR θR u.1 u.2 j))
  else 0
/-- On-domain evaluation of `eulerPampaRhs` whenever `1 < γ` and all cell averages and interface
point values lie in `eulerInvariantDomain`. -/
theorem eulerPampaRhs_of_mem {γ : ℝ} (hγ : 1 < γ) (dx : ℝ)
    {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hAvg : ∀ k : ℤ, u.1 k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, u.2 k ∈ eulerInvariantDomain) :
    eulerPampaRhs γ dx u =
      let α := eulerStateAvgWaveSpeed γ u
      let βL := eulerStatePtWaveSpeedLeft γ u
      let βR := eulerStatePtWaveSpeedRight γ u
      let η := eulerRelaxedDensityLmpBlendSeq hγ dx α u.1 u.2 hAvg (fun _ ↦ le_rfl)
      let θL := eulerPtBlendLeftSeq hγ βL u.1 u.2 hAvg hPt (fun _ ↦ le_rfl)
      let θR := eulerPtBlendRightSeq hγ βR u.1 u.2 hAvg hPt (fun _ ↦ le_rfl)
      (fun j ↦ -(1 / dx) • (eulerBlendedFlux γ α η u.1 u.2 (j + 1) -
          eulerBlendedFlux γ α η u.1 u.2 j),
        fun j ↦ -(2 / dx) • (eulerBlendedResRight γ βL θL u.1 u.2 j +
          eulerBlendedResLeft γ βR θR u.1 u.2 j)) := by
  classical
  unfold eulerPampaRhs; split_ifs with h <;> [rfl; exact False.elim (h ⟨hγ, hAvg, hPt⟩)]
/-- One `forwardEulerStep` of `eulerPampaRhs γ dx` with time step `dt` and mesh spacing `dx ≠ 0`
coincides with `(eulerBlendedAvgStep, eulerBlendedPtStep)` at mesh ratio `dt / dx`. -/
theorem forwardEulerStep_eulerPampaRhs_eq {γ dx : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (dt : ℝ)
    {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hAvg : ∀ k : ℤ, u.1 k ∈ eulerInvariantDomain)
    (hPt : ∀ k : ℤ, u.2 k ∈ eulerInvariantDomain) :
    forwardEulerStep (eulerPampaRhs γ dx) dt u =
      let α := eulerStateAvgWaveSpeed γ u
      let βL := eulerStatePtWaveSpeedLeft γ u
      let βR := eulerStatePtWaveSpeedRight γ u
      let η := eulerRelaxedDensityLmpBlendSeq hγ dx α u.1 u.2 hAvg (fun _ ↦ le_rfl)
      let θL := eulerPtBlendLeftSeq hγ βL u.1 u.2 hAvg hPt (fun _ ↦ le_rfl)
      let θR := eulerPtBlendRightSeq hγ βR u.1 u.2 hAvg hPt (fun _ ↦ le_rfl)
      (eulerBlendedAvgStep γ (dt / dx) α η u.1 u.2,
        eulerBlendedPtStep γ (dt / dx) βL βR θL θR u.1 u.2) := by
  rw [forwardEulerStep_apply, eulerPampaRhs_of_mem hγ dx hAvg hPt]; ext j i
  · change u.1 j i + dt * (-(1 / dx) * (eulerBlendedFlux γ _ _ u.1 u.2 (j + 1) i -
        eulerBlendedFlux γ _ _ u.1 u.2 j i)) = eulerBlendedAvgStep γ (dt / dx) _ _ u.1 u.2 j i
    rw [eulerBlendedAvgStep_def]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  · change u.2 j i + dt * (-(2 / dx) * (eulerBlendedResRight γ _ _ u.1 u.2 j i +
        eulerBlendedResLeft γ _ _ u.1 u.2 j i)) =
        eulerBlendedPtStep γ (dt / dx) _ _ _ _ u.1 u.2 j i
    rw [eulerBlendedPtStep_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
private theorem eulerShuOsherRK3_stage_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 =
      forwardEulerStep L dt (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 0) := by
  rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one, Fin.val_zero]
  change (1 : ℝ) • _ + (dt * 1) • _ = _; rw [one_smul, mul_one, forwardEulerStep_apply]
private theorem eulerShuOsherRK3_stage_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) •
        forwardEulerStep L dt (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1) := by
  rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    shuOsherStages_zero, forwardEulerStep_apply]
  change ((3 / 4 : ℝ) • u₀ + (dt * 0) • L u₀) +
      ((1 / 4 : ℝ) • _ + (dt * (1 / 4 : ℝ)) • _) = _; module
private theorem eulerShuOsherRK3_stage_three {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 3 =
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) •
        forwardEulerStep L dt (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2) := by
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero, forwardEulerStep_apply]
  change ((1 / 3 : ℝ) • u₀ + (dt * 0) • L u₀) + ((0 : ℝ) • _ + (dt * 0) • _) +
      ((2 / 3 : ℝ) • _ + (dt * (2 / 3 : ℝ)) • _) = _; module
private theorem forwardEulerStep_eulerPampaRhs_mem {γ dx dt : ℝ}
    (hγ : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt) {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hu : ∀ k : ℤ, u.1 k ∈ eulerInvariantDomain ∧ u.2 k ∈ eulerInvariantDomain)
    (hcfl : ∀ j : ℤ,
      (dt / dx) * (eulerStateAvgWaveSpeed γ u j + eulerStateAvgWaveSpeed γ u (j + 1)) < 1 ∧
      2 * (dt / dx) * (eulerStatePtWaveSpeedLeft γ u j + eulerStatePtWaveSpeedRight γ u j) < 1) :
    ∀ j : ℤ, (forwardEulerStep (eulerPampaRhs γ dx) dt u).1 j ∈ eulerInvariantDomain ∧
      (forwardEulerStep (eulerPampaRhs γ dx) dt u).2 j ∈ eulerInvariantDomain := fun j ↦ by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  rw [forwardEulerStep_eulerPampaRhs_eq hγ hdx.ne' dt (fun k ↦ (hu k).1) (fun k ↦ (hu k).2)]
  exact ⟨(eulerBlendedAvgStep_withRelaxedDensityLmp_guarantees (dx := dx) hγ
      (fun k ↦ (hu k).1) (fun _ ↦ le_rfl) hlam (hcfl j).1).1,
    eulerBlendedPtStep_mem_eulerInvariantDomain hγ (fun k ↦ (hu k).1) (fun k ↦ (hu k).2)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hlam (hcfl j).2⟩
/-- **3-Stage SSP-RK3 Euler Invariant-Domain Preservation**: for $\gamma > 1$, $\Delta x > 0$,
$\Delta t \ge 0$, initial data `u₀` in `eulerInvariantDomain`, and stagewise CFL bounds across
stages $s < 3$, all stages $0 \le i \le 3$ of `shuOsherStages` with `eulerPampaRhs γ dx` keep
all cell averages and interface point values strictly inside `eulerInvariantDomain`. -/
theorem shuOsherRK3_eulerPampa_mem_eulerInvariantDomain {γ dx dt : ℝ}
    (hγ : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {u₀ : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hu₀ : ∀ k : ℤ, u₀.1 k ∈ eulerInvariantDomain ∧ u₀.2 k ∈ eulerInvariantDomain)
    (hcfl : ∀ s < 3,
      let us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ s
      ∀ j : ℤ,
        (dt / dx) * (eulerStateAvgWaveSpeed γ us j + eulerStateAvgWaveSpeed γ us (j + 1)) < 1 ∧
        2 * (dt / dx) *
          (eulerStatePtWaveSpeedLeft γ us j + eulerStatePtWaveSpeedRight γ us j) < 1) :
    ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).1 j ∈
        eulerInvariantDomain ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).2 j ∈
        eulerInvariantDomain := by
  let M (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) : Prop :=
    ∀ j : ℤ, u.1 j ∈ eulerInvariantDomain ∧ u.2 j ∈ eulerInvariantDomain
  have hconv : ∀ {u v} {c₀ c₁ : ℝ}, 0 ≤ c₀ → 0 ≤ c₁ → c₀ + c₁ = 1 → M u → M v →
      M (c₀ • u + c₁ • v) := fun hc₀ hc₁ hsum hu hv j ↦
    ⟨convex_eulerInvariantDomain (hu j).1 (hv j).1 hc₀ hc₁ hsum,
      convex_eulerInvariantDomain (hu j).2 (hv j).2 hc₀ hc₁ hsum⟩
  let us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀
  have h0 : M (us 0) := by dsimp only [us]; rw [shuOsherStages_zero]; exact hu₀
  have h1 : M (us 1) := by
    dsimp only [us]; rw [eulerShuOsherRK3_stage_one]
    exact forwardEulerStep_eulerPampaRhs_mem hγ hdx hdt h0 (hcfl 0 (by omega))
  have h2 : M (us 2) := by
    dsimp only [us]; rw [eulerShuOsherRK3_stage_two]
    exact hconv (by norm_num) (by norm_num) (by norm_num) hu₀
      (forwardEulerStep_eulerPampaRhs_mem hγ hdx hdt h1 (hcfl 1 (by omega)))
  have h3 : M (us 3) := by
    dsimp only [us]; rw [eulerShuOsherRK3_stage_three]
    exact hconv (by norm_num) (by norm_num) (by norm_num) hu₀
      (forwardEulerStep_eulerPampaRhs_mem hγ hdx hdt h2 (hcfl 2 (by omega)))
  intro i hi; interval_cases i <;> [exact h0; exact h1; exact h2; exact h3]
private theorem eulerPosBlend_congr {α₁ α₂ : ℝ} {u₁ u₂ δ₁ δ₂ : Fin 3 → ℝ}
    {hu₁ : u₁ ∈ eulerInvariantDomain} {hu₂ : u₂ ∈ eulerInvariantDomain}
    (hα : α₁ = α₂) (hu : u₁ = u₂) (hδ : δ₁ = δ₂) :
    eulerPosBlend α₁ u₁ δ₁ hu₁ = eulerPosBlend α₂ u₂ δ₂ hu₂ := by
  subst hα; subst hu; subst hδ; rfl
private theorem isSmoothDensityProfile_periodic {dx : ℝ} (hdx : dx ≠ 0)
    {uAvg uPt : ℤ → Fin 3 → ℝ} {N : ℤ}
    (hAvg : ∀ k : ℤ, uAvg (k + N) = uAvg k) (hPt : ∀ k : ℤ, uPt (k + N) = uPt k) (j : ℤ) :
    IsSmoothDensityProfile dx uAvg uPt (j + N) ↔ IsSmoothDensityProfile dx uAvg uPt j := by
  have hAvg0 : ∀ k : ℤ, uAvg (k + N) 0 = uAvg k 0 := fun k ↦ congr_fun (hAvg k) 0
  have hPt0 : ∀ k : ℤ, uPt (k + N) 0 = uPt k 0 := fun k ↦ congr_fun (hPt k) 0
  have hpm1 : j + N - 1 = j - 1 + N := by omega
  have hpp1 : j + N + 1 = j + 1 + N := by omega
  have hpp2 : j + N + 2 = j + 2 + N := by omega
  have hdMid : pampaDerivMid dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) (j + N) =
      pampaDerivMid dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := by
    rw [pampaDerivMid_eq hdx, pampaDerivMid_eq hdx, hpp1, hPt0 (j + 1), hPt0 j]
  have hdL : pampaDerivLeft dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) (j + N) =
      pampaDerivLeft dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := by
    rw [pampaDerivLeft_eq hdx, pampaDerivLeft_eq hdx, hpp1, hPt0 j, hAvg0 j, hPt0 (j + 1)]
  have hdR : pampaDerivRight dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) (j + N) =
      pampaDerivRight dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := by
    rw [pampaDerivRight_eq hdx, pampaDerivRight_eq hdx, hpp1, hPt0 j, hAvg0 j, hPt0 (j + 1)]
  have hnMin : neighborDerivMin dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) (j + N) =
      neighborDerivMin dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := by
    rw [neighborDerivMin_eq hdx, neighborDerivMin_eq hdx, hpm1, hpp1, hpp2, hPt0 (j - 1),
      hAvg0 (j - 1), hPt0 j, hPt0 (j + 1), hAvg0 (j + 1), hPt0 (j + 2)]
  have hnMax : neighborDerivMax dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) (j + N) =
      neighborDerivMax dx (fun k ↦ uAvg k 0) (fun k ↦ uPt k 0) j := by
    rw [neighborDerivMax_eq hdx, neighborDerivMax_eq hdx, hpm1, hpp1, hpp2, hPt0 (j - 1),
      hAvg0 (j - 1), hPt0 j, hPt0 (j + 1), hAvg0 (j + 1), hPt0 (j + 2)]
  rw [isSmoothDensityProfile_iff, isSmoothDensityProfile_iff, isSmoothCellProfile_iff,
    isSmoothCellProfile_iff, smoothDetectLeft_def, smoothDetectRight_def, hdMid, hdL, hdR,
    hnMin, hnMax, ← smoothDetectLeft_def, ← smoothDetectRight_def]
private theorem forwardEulerStep_eulerPampaRhs_periodic_and_conserved {γ dx dt : ℝ} {N : ℤ}
    (a : ℤ) (hN : 1 ≤ N) (hγ : 1 < γ) (hdx : dx ≠ 0) {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hu : ∀ k : ℤ, u.1 k ∈ eulerInvariantDomain ∧ u.2 k ∈ eulerInvariantDomain)
    (hper : ∀ k : ℤ, u.1 (k + N) = u.1 k ∧ u.2 (k + N) = u.2 k) :
    (∀ j : ℤ, (forwardEulerStep (eulerPampaRhs γ dx) dt u).1 (j + N) =
        (forwardEulerStep (eulerPampaRhs γ dx) dt u).1 j ∧
      (forwardEulerStep (eulerPampaRhs γ dx) dt u).2 (j + N) =
        (forwardEulerStep (eulerPampaRhs γ dx) dt u).2 j) ∧
    ∑ j ∈ Finset.Icc a (a + N - 1), (forwardEulerStep (eulerPampaRhs γ dx) dt u).1 j =
      ∑ j ∈ Finset.Icc a (a + N - 1), u.1 j := by
  have hAvg_mem : ∀ k : ℤ, u.1 k ∈ eulerInvariantDomain := fun k ↦ (hu k).1
  have hPt_mem : ∀ k : ℤ, u.2 k ∈ eulerInvariantDomain := fun k ↦ (hu k).2
  have hAvg : ∀ k : ℤ, u.1 (k + N) = u.1 k := fun k ↦ (hper k).1
  have hPt : ∀ k : ℤ, u.2 (k + N) = u.2 k := fun k ↦ (hper k).2
  have hα_le : ∀ k : ℤ, eulerWaveSpeed γ (u.1 (k - 1)) (u.1 k) ≤ eulerStateAvgWaveSpeed γ u k :=
    fun _ ↦ le_rfl
  have hβL_le : ∀ k : ℤ, eulerWaveSpeed γ (u.1 (k - 1)) (u.2 k) ≤
      eulerStatePtWaveSpeedLeft γ u k := fun _ ↦ le_rfl
  have hβR_le : ∀ k : ℤ, eulerWaveSpeed γ (u.2 k) (u.1 k) ≤ eulerStatePtWaveSpeedRight γ u k :=
    fun _ ↦ le_rfl
  set α := eulerStateAvgWaveSpeed γ u; set βL := eulerStatePtWaveSpeedLeft γ u
  set βR := eulerStatePtWaveSpeedRight γ u
  let η := eulerRelaxedDensityLmpBlendSeq hγ dx α u.1 u.2 hAvg_mem hα_le
  let θL := eulerPtBlendLeftSeq hγ βL u.1 u.2 hAvg_mem hPt_mem hβL_le
  let θR := eulerPtBlendRightSeq hγ βR u.1 u.2 hAvg_mem hPt_mem hβR_le
  have hα : ∀ k : ℤ, α (k + N) = α k := fun k ↦ by
    simp only [α, eulerStateAvgWaveSpeed_def, show k + N - 1 = k - 1 + N by omega, hAvg]
  have hβL : ∀ k : ℤ, βL (k + N) = βL k := fun k ↦ by
    simp only [βL, eulerStatePtWaveSpeedLeft_def, show k + N - 1 = k - 1 + N by omega, hAvg, hPt]
  have hβR : ∀ k : ℤ, βR (k + N) = βR k := fun k ↦ by
    simp only [βR, eulerStatePtWaveSpeedRight_def, hPt, hAvg]
  have hstar : ∀ k : ℤ, eulerRiemannInterm γ (α (k + N)) (u.1 (k + N - 1)) (u.1 (k + N)) =
      eulerRiemannInterm γ (α k) (u.1 (k - 1)) (u.1 k) := fun k ↦ by
    rw [show k + N - 1 = k - 1 + N by omega, hα k, hAvg (k - 1), hAvg k]
  have hdF : ∀ k : ℤ, eulerFluxDiff γ α u.1 u.2 (k + N) = eulerFluxDiff γ α u.1 u.2 k := fun k ↦ by
    rw [eulerFluxDiff_def, eulerFluxDiff_def, show k + N - 1 = k - 1 + N by omega, hPt k,
      hα k, hAvg (k - 1), hAvg k]
  have hlocMin : ∀ k : ℤ, eulerLocalDensityMin γ α u.1 (k + N) =
      eulerLocalDensityMin γ α u.1 k := fun k ↦ by
    have hs1 := congr_fun (hstar (k + 1)) 0
    rw [add_sub_cancel_right, show k + 1 + N - 1 = k + N by omega] at hs1
    rw [eulerLocalDensityMin_def, eulerLocalDensityMin_def, congr_fun (hAvg k) 0,
      congr_fun (hstar k) 0, show k + N + 1 = k + 1 + N by omega, hs1]
  have hlocMax : ∀ k : ℤ, eulerLocalDensityMax γ α u.1 (k + N) =
      eulerLocalDensityMax γ α u.1 k := fun k ↦ by
    have hs1 := congr_fun (hstar (k + 1)) 0
    rw [add_sub_cancel_right, show k + 1 + N - 1 = k + N by omega] at hs1
    rw [eulerLocalDensityMax_def, eulerLocalDensityMax_def, congr_fun (hAvg k) 0,
      congr_fun (hstar k) 0, show k + N + 1 = k + 1 + N by omega, hs1]
  have hrelBlend : ∀ k : ℤ, eulerRelaxedDensityAvgBlend γ dx α u.1 u.2 (k + N) =
      eulerRelaxedDensityAvgBlend γ dx α u.1 u.2 k := fun k ↦ by
    classical
    unfold eulerRelaxedDensityAvgBlend
    have hsm1 := propext (isSmoothDensityProfile_periodic hdx hAvg hPt k)
    have hsm2 : IsSmoothDensityProfile dx u.1 u.2 (k + N - 1) =
        IsSmoothDensityProfile dx u.1 u.2 (k - 1) := by
      rw [show k + N - 1 = k - 1 + N by omega]
      exact propext (isSmoothDensityProfile_periodic hdx hAvg hPt (k - 1))
    have hm1 : eulerLocalDensityMin γ α u.1 (k + N - 1) = eulerLocalDensityMin γ α u.1 (k - 1) := by
      rw [show k + N - 1 = k - 1 + N by omega, hlocMin (k - 1)]
    have hM1 : eulerLocalDensityMax γ α u.1 (k + N - 1) = eulerLocalDensityMax γ α u.1 (k - 1) := by
      rw [show k + N - 1 = k - 1 + N by omega, hlocMax (k - 1)]
    dsimp only
    rw [congr_fun (hdF k) 0, congr_fun (hstar k) 0, hα k, hlocMin k, hlocMax k, hm1, hM1, hsm1,
      hsm2]
  have hη : ∀ k : ℤ, η (k + N) = η k := fun k ↦ by
    dsimp only [η]
    rw [eulerRelaxedDensityLmpBlendSeq_def, eulerRelaxedDensityLmpBlendSeq_def,
      eulerAvgBlendSeq_def, eulerAvgBlendSeq_def, eulerPosBlend_congr (hα k) (hstar k) (hdF k),
      hrelBlend k]
  have hflux : ∀ k : ℤ, eulerBlendedFlux γ α η u.1 u.2 (k + N) =
      eulerBlendedFlux γ α η u.1 u.2 k := fun k ↦ by
    rw [eulerBlendedFlux_def, eulerBlendedFlux_def, show k + N - 1 = k - 1 + N by omega, hα k,
      hAvg (k - 1), hAvg k, hη k, hdF k]
  have hresR : ∀ k : ℤ, eulerResDiffRight γ βL u.1 u.2 (k + N) =
      eulerResDiffRight γ βL u.1 u.2 k := fun k ↦ by
    rw [eulerResDiffRight_def, eulerResDiffRight_def, eulerHoResRight_def, eulerHoResRight_def,
      show k + N - 1 = k - 1 + N by omega, hPt (k - 1), hAvg (k - 1), hPt k, hβL k]
  have hresL : ∀ k : ℤ, eulerResDiffLeft γ βR u.1 u.2 (k + N) =
      eulerResDiffLeft γ βR u.1 u.2 k := fun k ↦ by
    rw [eulerResDiffLeft_def, eulerResDiffLeft_def, eulerHoResLeft_def, eulerHoResLeft_def,
      show k + N + 1 = k + 1 + N by omega, hPt k, hAvg k, hPt (k + 1), hβR k]
  have hθL : ∀ k : ℤ, θL (k + N) = θL k := fun k ↦ by
    dsimp only [θL]; rw [eulerPtBlendLeftSeq_def, eulerPtBlendLeftSeq_def]
    refine eulerPosBlend_congr (hβL k) ?_ (hresR k)
    rw [show k + N - 1 = k - 1 + N by omega, hβL k, hAvg (k - 1), hPt k]
  have hθR : ∀ k : ℤ, θR (k + N) = θR k := fun k ↦ by
    dsimp only [θR]; rw [eulerPtBlendRightSeq_def, eulerPtBlendRightSeq_def]
    refine eulerPosBlend_congr (hβR k) ?_ (hresL k); rw [hβR k, hPt k, hAvg k]
  rw [forwardEulerStep_eulerPampaRhs_eq hγ hdx dt hAvg_mem hPt_mem]
  refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
  · change eulerBlendedAvgStep γ (dt / dx) α η u.1 u.2 (j + N) =
      eulerBlendedAvgStep γ (dt / dx) α η u.1 u.2 j
    rw [eulerBlendedAvgStep_def, eulerBlendedAvgStep_def, hAvg j,
      show j + N + 1 = j + 1 + N by omega, hflux (j + 1), hflux j]
  · change eulerBlendedPtStep γ (dt / dx) βL βR θL θR u.1 u.2 (j + N) =
      eulerBlendedPtStep γ (dt / dx) βL βR θL θR u.1 u.2 j
    rw [eulerBlendedPtStep_def, eulerBlendedPtStep_def, eulerBlendedResRight_def,
      eulerBlendedResRight_def, eulerBlendedResLeft_def, eulerBlendedResLeft_def,
      show j + N - 1 = j - 1 + N by omega, hAvg (j - 1), hPt j, hAvg j, hβL j, hβR j,
      hθL j, hθR j, hresR j, hresL j]
  · change ∑ j ∈ Finset.Icc a (a + N - 1), eulerBlendedAvgStep γ (dt / dx) α η u.1 u.2 j =
      ∑ j ∈ Finset.Icc a (a + N - 1), u.1 j
    rw [sum_Icc_eulerBlendedAvgStep γ (dt / dx) α η u.1 u.2 (by omega),
      show a + N - 1 + 1 = a + N by omega, hflux a, sub_self, smul_zero, sub_zero]
/-- **3-Stage SSP-RK3 Euler Invariant-Domain Preservation and Periodic Conservation**: for an
$N$-periodic initial profile `u₀` ($N \ge 1$) in `eulerInvariantDomain` satisfying stagewise CFL
bounds across stages $s < 3$, all stages $0 \le i \le 3$ of `shuOsherStages` with
`eulerPampaRhs γ dx` keep cell averages and point values in `eulerInvariantDomain`, remain
$N$-periodic, and conserve discrete mass, momentum, and total energy on `Finset.Icc a (a + N - 1)`.
-/
theorem shuOsherRK3_eulerPampa_conserved {γ dx dt : ℝ} {N : ℤ} (a : ℤ)
    (hN : 1 ≤ N) (hγ : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {u₀ : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hu₀ : ∀ k : ℤ, u₀.1 k ∈ eulerInvariantDomain ∧ u₀.2 k ∈ eulerInvariantDomain)
    (hper₀ : ∀ j : ℤ, u₀.1 (j + N) = u₀.1 j ∧ u₀.2 (j + N) = u₀.2 j)
    (hcfl : ∀ s < 3,
      let us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ s
      ∀ j : ℤ,
        (dt / dx) * (eulerStateAvgWaveSpeed γ us j + eulerStateAvgWaveSpeed γ us (j + 1)) < 1 ∧
        2 * (dt / dx) *
          (eulerStatePtWaveSpeedLeft γ us j + eulerStatePtWaveSpeedRight γ us j) < 1) :
    ∀ i ≤ 3,
      (∀ j : ℤ,
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).1 j ∈
          eulerInvariantDomain ∧
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).2 j ∈
          eulerInvariantDomain) ∧
      (∀ j : ℤ,
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).1 (j + N) =
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).1 j ∧
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).2 (j + N) =
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).2 j) ∧
      ∑ j ∈ Finset.Icc a (a + N - 1),
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).1 j =
      ∑ j ∈ Finset.Icc a (a + N - 1), u₀.1 j := by
  have hmem := shuOsherRK3_eulerPampa_mem_eulerInvariantDomain hγ hdx hdt hu₀ hcfl
  let P (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) : Prop :=
    (∀ j : ℤ, u.1 (j + N) = u.1 j ∧ u.2 (j + N) = u.2 j) ∧
      ∑ j ∈ Finset.Icc a (a + N - 1), u.1 j = ∑ j ∈ Finset.Icc a (a + N - 1), u₀.1 j
  have hcomb : ∀ {u v} {c₀ c₁ : ℝ}, c₀ + c₁ = 1 → P u → P v → P (c₀ • u + c₁ • v) := by
    rintro u v c₀ c₁ hsum ⟨hup, hum⟩ ⟨hvp, hvm⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · change c₀ • u.1 (j + N) + c₁ • v.1 (j + N) = c₀ • u.1 j + c₁ • v.1 j ∧
        c₀ • u.2 (j + N) + c₁ • v.2 (j + N) = c₀ • u.2 j + c₁ • v.2 j
      rw [(hup j).1, (hvp j).1, (hup j).2, (hvp j).2]; exact ⟨rfl, rfl⟩
    · ext m
      simp only [Finset.sum_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hum_m := congr_fun hum m; have hvm_m := congr_fun hvm m
      simp only [Finset.sum_apply] at hum_m hvm_m; rw [hum_m, hvm_m, ← add_mul, hsum, one_mul]
  let us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀
  have hp0 : P (us 0) := by dsimp only [us]; rw [shuOsherStages_zero]; exact ⟨hper₀, rfl⟩
  have hp1 : P (us 1) := by
    dsimp only [us]; rw [eulerShuOsherRK3_stage_one, shuOsherStages_zero]
    exact forwardEulerStep_eulerPampaRhs_periodic_and_conserved a hN hγ hdx.ne' hu₀ hper₀
  have hp2 : P (us 2) := by
    dsimp only [us]; rw [eulerShuOsherRK3_stage_two]
    have hfe1 := forwardEulerStep_eulerPampaRhs_periodic_and_conserved (dt := dt) a hN hγ hdx.ne'
      (hmem 1 (by omega)) hp1.1
    rw [hp1.2] at hfe1; exact hcomb (by norm_num) ⟨hper₀, rfl⟩ hfe1
  have hp3 : P (us 3) := by
    dsimp only [us]; rw [eulerShuOsherRK3_stage_three]
    have hfe2 := forwardEulerStep_eulerPampaRhs_periodic_and_conserved (dt := dt) a hN hγ hdx.ne'
      (hmem 2 (by omega)) hp2.1
    rw [hp2.2] at hfe2; exact hcomb (by norm_num) ⟨hper₀, rfl⟩ hfe2
  intro i hi; interval_cases i <;>
    [exact ⟨hmem 0 hi, hp0.1, hp0.2⟩; exact ⟨hmem 1 hi, hp1.1, hp1.2⟩;
     exact ⟨hmem 2 hi, hp2.1, hp2.2⟩; exact ⟨hmem 3 hi, hp3.1, hp3.2⟩]

/-! ### 4. Boundary-CFL Sharpness Counterexample -/

/-- Explicit ideal-gas Euler counterexample ($\gamma = 7/5$) showing that without strict CFL (`< 1`)
or a safety factor $\sigma < 1$, the unscaled extremal blending formula can place perturbed
intermediate states on $\partial\mathcal{D}$ ($e = 0$) and, at the equality CFL boundary
$\lambda(\alpha_j + \alpha_{j+1}) = 1$, yield an updated cell average outside
`eulerInvariantDomain`. -/
theorem eulerBoundaryCfl_reaches_zero_energy :
    let uAvg : ℤ → Fin 3 → ℝ := fun _ ↦ eulerStateOfPrimitive (7 / 5) 1 0 (5 / 7)
    let uPt : ℤ → Fin 3 → ℝ := fun k ↦
      if k % 2 = 0 then eulerStateOfPrimitive (7 / 5) (1 / 100) (-5) (13 / 28)
      else eulerStateOfPrimitive (7 / 5) (1 / 100) 5 (13 / 28)
    let α : ℤ → ℝ := fun _ ↦ 1
    let lam : ℝ := 1 / 2
    have hAvg : ∀ k : ℤ, uAvg k ∈ eulerInvariantDomain := fun _ ↦
      eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 0
    have hPt : ∀ k : ℤ, uPt k ∈ eulerInvariantDomain := fun k ↦ by
      dsimp only [uPt]; split_ifs
      · exact eulerStateOfPrimitive_mem_eulerInvariantDomain
          (by norm_num) (by norm_num) (by norm_num) (-5)
      · exact eulerStateOfPrimitive_mem_eulerInvariantDomain
          (by norm_num) (by norm_num) (by norm_num) 5
    have hα : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (uAvg (k - 1)) (uAvg k) ≤ α k := fun _ ↦ by
      dsimp only [uAvg, α]; norm_num [eulerWaveSpeed_def, eulerVelocity_def, eulerSoundSpeed_def,
        eulerStateOfPrimitive_def, eulerPressure_def, eulerInternalEnergy_def]
    let η : ℤ → ℝ := eulerAvgBlendSeq (by norm_num : (1 : ℝ) < 7 / 5) α uAvg uPt hAvg hα
    (∀ k : ℤ, uAvg k ∈ eulerInvariantDomain ∧ uPt k ∈ eulerInvariantDomain) ∧
      lam * (α 0 + α 1) = 1 ∧ eulerAvgIntermLeft (7 / 5) α η uAvg uPt 0 ∉ eulerInvariantDomain ∧
      eulerBlendedAvgStep (7 / 5) lam α η uAvg uPt 0 ∉ eulerInvariantDomain := by
  intro uAvg uPt α lam hAvg hPt hα η
  have hstar : ∀ k : ℤ, eulerRiemannInterm (7 / 5) (α k) (uAvg (k - 1)) (uAvg k) =
      ![1, 0, 25 / 14] := fun k ↦ by
    ext i; fin_cases i <;> norm_num [eulerRiemannInterm_def, uAvg, α, eulerStateOfPrimitive_def,
      eulerFlux_def, eulerPressure_def, eulerInternalEnergy_def]
  have hdF0 : eulerFluxDiff (7 / 5) α uAvg uPt 0 = ![-1 / 20, 0, -35 / 4] := by
    ext i; fin_cases i <;> norm_num [eulerFluxDiff_def, eulerLlfFlux_def, uAvg, uPt, α,
      eulerStateOfPrimitive_def, eulerFlux_def, eulerPressure_def, eulerInternalEnergy_def]
  have hdF1 : eulerFluxDiff (7 / 5) α uAvg uPt 1 = ![1 / 20, 0, 35 / 4] := by
    ext i; fin_cases i <;> norm_num [eulerFluxDiff_def, eulerLlfFlux_def, uAvg, uPt, α,
      eulerStateOfPrimitive_def, eulerFlux_def, eulerPressure_def, eulerInternalEnergy_def]
  have he_eval : ∀ s : ℝ, s = -1 ∨ s = 1 → ∀ hB : (quadMatrix 1 0 (25 / 14)).PosDef,
      optimalGqlBlend 1 0 (25 / 14) (s * (1 / 20)) 0 (s * (35 / 4)) hB 1 = 10 / 49 := by
    intro s hs hB
    have hsq : Real.sqrt (9409 : ℝ) = 97 := by
      rw [show (9409 : ℝ) = 97 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq4 : Real.sqrt (400 : ℝ) = 20 := by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [optimalGqlBlend_def, optimalGqlRatio_eq_ite_spectralRadius,
      hermitianSpectralRadius_whitenedMatrix_eq_trace_det
        (isHermitian_quadMatrix (s * (1 / 20)) 0 (s * (35 / 4))) hB,
      trace_inv_quadMatrix_mul_quadMatrix _ _ _ hB, det_quadMatrix, det_quadMatrix]
    rcases hs with rfl | rfl <;> norm_num [hsq, hsq4]
  have hpos_eval : ∀ (uStar δ : Fin 3 → ℝ) (hu : uStar ∈ eulerInvariantDomain) (s : ℝ),
      uStar = ![1, 0, 25 / 14] → δ = ![s * (1 / 20), 0, s * (35 / 4)] →
        (s = -1 ∨ s = 1) → eulerPosBlend 1 uStar δ hu = 10 / 49 := by
    rintro uStar δ hu s rfl rfl hs
    rw [eulerPosBlend_def, eulerDensityBlend_def, eulerEnergyBlend_def]
    have hB := posDef_quadMatrix_of_mem_eulerInvariantDomain hu
    change min (if s * (1 / 20) = 0 then 1 else min 1 ((1 / |s * (1 / 20)|) * 1))
      (optimalGqlBlend 1 0 (25 / 14) (s * (1 / 20)) 0 (s * (35 / 4)) hB 1) = 10 / 49
    rw [he_eval s hs hB]; rcases hs with rfl | rfl <;> norm_num
  have hη0 : η 0 = 10 / 49 :=
    hpos_eval _ _ _ (-1) (hstar 0) (by rw [hdF0]; ext i; fin_cases i <;> norm_num) (Or.inl rfl)
  have hη1 : η 1 = 10 / 49 :=
    hpos_eval _ _ _ 1 (hstar 1) (by rw [hdF1]; ext i; fin_cases i <;> norm_num) (Or.inr rfl)
  refine ⟨fun k ↦ ⟨hAvg k, hPt k⟩, by norm_num [lam, α], fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have hE0 : eulerInternalEnergy (eulerAvgIntermLeft (7 / 5) α η uAvg uPt 0) = 0 := by
      rw [eulerInternalEnergy_def, eulerAvgIntermLeft_def, hstar 0, hdF0, hη0]; norm_num [α]
    linarith [hmem.2]
  · have hE_step : eulerInternalEnergy (eulerBlendedAvgStep (7 / 5) lam α η uAvg uPt 0) = 0 := by
      rw [eulerInternalEnergy_def, eulerBlendedAvgStep_def, eulerBlendedFlux_def,
        eulerBlendedFlux_def, show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
        show (0 : ℤ) - 1 = -1 by norm_num, hdF0, hdF1, hη0, hη1]
      norm_num [eulerLlfFlux_def, uAvg, α, lam, eulerStateOfPrimitive_def, eulerFlux_def,
        eulerPressure_def, eulerInternalEnergy_def]
    linarith [hmem.2]

end Papers.arxiv_2410_14292
