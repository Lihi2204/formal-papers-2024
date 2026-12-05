module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pardeep Kumar, Benjamin Sanderse, Patricio
   I. Rosen Esquivel, R. A. W. M. Henkes, "A new temperature evolution equation that enforces
   thermodynamic vapour-liquid equilibrium in multiphase flows -- application to CO2 modeling",
   arXiv:2408.09164 (v1), https://arxiv.org/abs/2408.09164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09164.GoverningEquations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reduced Algebraic and Differential Vapour-Liquid Equilibrium (VLE) Equations

Formalization of Sections 3.1–3.3 (`paper/sections/reduced_vle.tex`) of
Kumar, Sanderse, Rosen Esquivel, and Henkes (`arXiv:2408.09164v1`):

1. **Reduced single-equation algebraic VLE**:
   elimination of the gas volume fraction $\alpha_g = (\rho_l(T) - \tilde{\rho}) /
   (\rho_l(T) - \rho_g(T))$ from the mixture density equation, reduction of the four-equation
   UV-flash system to the single scalar energy equation
   $\psi_g(\tilde{\rho}, T) + \psi_l(\tilde{\rho}, T) = \tilde{\rho}\tilde{e}$, piecewise
   unification $\psi(\tilde{\rho}, T) =
   \tilde{\rho}\tilde{e}$ across both two-phase (`IsFullTwoPhaseUVFlash`)
   and single-phase (`IsSinglePhaseEquilibrium`) regimes, and instantiation from a Helmholtz
   free-energy potential $\mathcal{A}(\rho, T)$.
2. **Partial derivatives of $\psi$ and source erratum repair**:
   derivatives of $\psi$ in single-phase and two-phase regimes (lifted to `reducedVLEEnergy` on
   the open single-phase and two-phase loci), together with a concrete counterexample and sharp
   repair for equation (32) (`reduced_vle.tex:100`), which omitted the liquid-phase density
   derivative $(\partial \psi_l / \partial \rho)_T$.
3. **Temperature evolution ODE and invariant preservation**:
   derivation of $\frac{\mathrm{d}T}{\mathrm{d}t} = [\frac{\mathrm{d}(\rho e)}{\mathrm{d}t} -
   (\partial \psi / \partial \rho)_T \frac{\mathrm{d}\rho}{\mathrm{d}t}] /
   (\partial \psi / \partial T)_\rho$ via the chain rule, and proof that any differentiable
   trajectory satisfying this ODE on a connected open interval preserves
   $\psi(\rho(t), T(t)) = (\rho e)(t)$ whenever it holds at an initial time $t_0$.

## Main declarations

- `Papers.arxiv_2408_09164.saturationGasFraction`,
  `Papers.arxiv_2408_09164.mixtureDensity_eq_iff_eq_saturationGasFraction`,
  `Papers.arxiv_2408_09164.saturationGasFraction_mem_Ioo_iff`: gas volume fraction recovery on
  the saturation curve.
- `Papers.arxiv_2408_09164.reducedVLEGasEnergy`,
  `Papers.arxiv_2408_09164.reducedVLELiquidEnergy`,
  `Papers.arxiv_2408_09164.reducedVLETwoPhaseEnergy`,
  `Papers.arxiv_2408_09164.reducedVLEEnergy`,
  `Papers.arxiv_2408_09164.IsReducedVLEEquilibrium`,
  `Papers.arxiv_2408_09164.isSinglePhaseEquilibrium_iff_reducedVLE`,
  `Papers.arxiv_2408_09164.isFullTwoPhaseUVFlash_iff_reducedVLE`,
  `Papers.arxiv_2408_09164.isFullTwoPhaseUVFlash_iff_reducedVLE_of_helmholtz`: reduced VLE
  functional and equivalences across both single-phase and two-phase regimes, including
  Helmholtz potential instantiation.
- `Papers.arxiv_2408_09164.singlePhaseDψDρ`, `Papers.arxiv_2408_09164.singlePhaseDψDT`,
  `Papers.arxiv_2408_09164.hasDerivAt_singlePhase_rho`,
  `Papers.arxiv_2408_09164.hasDerivAt_singlePhase_temp`,
  `Papers.arxiv_2408_09164.hasDerivAt_reducedVLEEnergy_rho_of_singlePhase`,
  `Papers.arxiv_2408_09164.hasDerivAt_reducedVLEEnergy_temp_of_singlePhase`,
  `Papers.arxiv_2408_09164.twoPhaseDψgDρ`, `Papers.arxiv_2408_09164.twoPhaseDψlDρ`,
  `Papers.arxiv_2408_09164.twoPhaseDψDρ`,
  `Papers.arxiv_2408_09164.hasDerivAt_reducedVLETwoPhaseEnergy_rho`,
  `Papers.arxiv_2408_09164.hasDerivAt_reducedVLEEnergy_rho_of_twoPhase`,
  `Papers.arxiv_2408_09164.hasDerivAt_reducedVLETwoPhaseEnergy_temp`,
  `Papers.arxiv_2408_09164.erratum_eq32_printed_partial_rho_ne`: exact partial derivatives of
  $\psi$ (both branchwise and lifted to `reducedVLEEnergy`) and counterexample/repair for eq. (32).
- `Papers.arxiv_2408_09164.temperatureEvolutionRhs`,
  `Papers.arxiv_2408_09164.hasDerivAt_temperatureEvolution_of_reducedVLE`,
  `Papers.arxiv_2408_09164.reducedVLE_invariant_of_temperatureEvolution`: forward derivation and
  converse invariant preservation for the temperature evolution ODE.

## Source correspondence

Source file: `paper/sections/reduced_vle.tex` (`arXiv:2408.09164v1`):

- Saturation volume fraction (`\label{subsec:redcued_eqns}`, line 34): `saturationGasFraction`,
  `one_sub_saturationGasFraction`, `mixtureDensity_eq_iff_eq_saturationGasFraction`,
  `saturationGasFraction_mem_Ioo_iff`.
- Reduced VLE equations: `reducedVLEGasEnergy`,
  `reducedVLELiquidEnergy`, `reducedVLETwoPhaseEnergy`, `reducedVLEEnergy`,
  `IsReducedVLEEquilibrium`, `isSinglePhaseEquilibrium_iff_reducedVLE`,
  `isFullTwoPhaseUVFlash_iff_reducedVLE`, `isFullTwoPhaseUVFlash_iff_reducedVLE_of_helmholtz`.
- Partial derivatives (`\label{subsec:ode_derivation}`, lines 94–102): `singlePhaseDψDρ`,
  `singlePhaseDψDρ_def`, `singlePhaseDψDT`, `singlePhaseDψDT_def`, `hasDerivAt_singlePhase_rho`,
  `hasDerivAt_singlePhase_temp`, `hasDerivAt_reducedVLEEnergy_rho_of_singlePhase`,
  `hasDerivAt_reducedVLEEnergy_temp_of_singlePhase`, `twoPhaseDψgDρ`, `twoPhaseDψgDρ_def`,
  `twoPhaseDψlDρ`, `twoPhaseDψlDρ_def`, `twoPhaseDψDρ`, `twoPhaseDψDρ_def`, `twoPhaseDψDρ_eq`,
  `hasDerivAt_reducedVLEGasEnergy_rho`, `hasDerivAt_reducedVLELiquidEnergy_rho`,
  `hasDerivAt_reducedVLETwoPhaseEnergy_rho`, `hasDerivAt_reducedVLEEnergy_rho_of_twoPhase`,
  `hasDerivAt_reducedVLETwoPhaseEnergy_temp`, `erratum_eq32_printed_partial_rho_ne`.
- Temperature evolution ODE (`\label{temp-eqn}`, line 86): `temperatureEvolutionRhs`,
  `hasDerivAt_temperatureEvolution_of_reducedVLE`, `reducedVLE_invariant_of_temperatureEvolution`.

## Formalization Notes

- `paper/sections/reduced_vle.tex:100` (equation 32) prints
  $(\partial \psi / \partial \rho)_T = (\partial \psi_g / \partial \rho)_T$ in the two-phase
  regime, omitting $+ (\partial \psi_l / \partial \rho)_T = \rho_l(T) e_l(T) / (\rho_l(T) -
  \rho_g(T))$. Formalized via `twoPhaseDψDρ`, `hasDerivAt_reducedVLETwoPhaseEnergy_rho`,
  `hasDerivAt_reducedVLEEnergy_rho_of_twoPhase`, and `erratum_eq32_printed_partial_rho_ne`
  (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2408_09164

/-! ### Reduced Algebraic Vapour-Liquid Equilibrium Equation -/

section ReducedAlgebraicVLE

/-- Saturation vapour volume fraction
$\alpha_g(\rho, T) = (\rho_l(T) - \rho) / (\rho_l(T) - \rho_g(T))$
eliminated from the mixture density equation (`\label{subsec:redcued_eqns}`, line 34). -/
noncomputable def saturationGasFraction (ρg ρl ρ : ℝ) : ℝ :=
  (ρl - ρ) / (ρl - ρg)

/-- Unfolding formula for `saturationGasFraction`. -/
lemma saturationGasFraction_def (ρg ρl ρ : ℝ) :
    saturationGasFraction ρg ρl ρ = (ρl - ρ) / (ρl - ρg) :=
  rfl

/-- Complementary liquid volume fraction
$1 - \alpha_g(\rho, T) = (\rho - \rho_g(T)) / (\rho_l(T) - \rho_g(T))$
for distinct phase densities `ρl ≠ ρg`. -/
theorem one_sub_saturationGasFraction {ρg ρl : ℝ} (hρ : ρl ≠ ρg) (ρ : ℝ) :
    1 - saturationGasFraction ρg ρl ρ = (ρ - ρg) / (ρl - ρg) := by
  have hsub : ρl - ρg ≠ 0 := sub_ne_zero.mpr hρ
  rw [saturationGasFraction_def, one_sub_div hsub]
  ring

/-- Equivalence between the mixture density relation
$\alpha_g \rho_g + (1 - \alpha_g) \rho_l = \tilde{\rho}$ and the explicit formula
$\alpha_g = (\rho_l - \tilde{\rho}) / (\rho_l - \rho_g)$ when `ρl ≠ ρg`. -/
theorem mixtureDensity_eq_iff_eq_saturationGasFraction {ρg ρl : ℝ} (hρ : ρl ≠ ρg)
    (αg ρTilde : ℝ) :
    mixtureDensity αg (1 - αg) ρg ρl = ρTilde ↔
      αg = saturationGasFraction ρg ρl ρTilde := by
  have hsub : ρl - ρg ≠ 0 := sub_ne_zero.mpr hρ
  rw [mixtureDensity_def, saturationGasFraction_def]
  constructor
  · intro hm
    have hlin : αg * (ρl - ρg) = ρl - ρTilde := by linarith
    exact (eq_div_iff hsub).mpr hlin
  · intro hα
    have hlin : αg * (ρl - ρg) = ρl - ρTilde := (eq_div_iff hsub).mp hα
    linarith

/-- For $\rho_g < \rho_l$, the saturation gas volume fraction lies strictly in $(0, 1)$
if and only if $\rho_g < \rho < \rho_l$. -/
theorem saturationGasFraction_mem_Ioo_iff {ρg ρl : ℝ} (hρ : ρg < ρl) (ρ : ℝ) :
    saturationGasFraction ρg ρl ρ ∈ Set.Ioo (0 : ℝ) 1 ↔ ρg < ρ ∧ ρ < ρl := by
  have hpos : 0 < ρl - ρg := sub_pos.mpr hρ
  rw [saturationGasFraction_def, Set.mem_Ioo, div_pos_iff_of_pos_right hpos, div_lt_one hpos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Vapour-phase internal energy contribution
$\psi_g(\rho, T) = \frac{\rho_l(T) - \rho}{\rho_l(T) - \rho_g(T)} \rho_g(T) e_g(T)$
(`\label{subsec:redcued_eqns}`, line 48). -/
noncomputable def reducedVLEGasEnergy (ρg ρl eg ρ : ℝ) : ℝ :=
  saturationGasFraction ρg ρl ρ * ρg * eg

/-- Unfolding formula for `reducedVLEGasEnergy`. -/
lemma reducedVLEGasEnergy_def (ρg ρl eg ρ : ℝ) :
    reducedVLEGasEnergy ρg ρl eg ρ = saturationGasFraction ρg ρl ρ * ρg * eg :=
  rfl

/-- Liquid-phase internal energy contribution
$\psi_l(\rho, T) = \frac{\rho - \rho_g(T)}{\rho_l(T) - \rho_g(T)} \rho_l(T) e_l(T)$
(`\label{subsec:redcued_eqns}`, line 49). -/
noncomputable def reducedVLELiquidEnergy (ρg ρl el ρ : ℝ) : ℝ :=
  (1 - saturationGasFraction ρg ρl ρ) * ρl * el

/-- Unfolding formula for `reducedVLELiquidEnergy`. -/
lemma reducedVLELiquidEnergy_def (ρg ρl el ρ : ℝ) :
    reducedVLELiquidEnergy ρg ρl el ρ = (1 - saturationGasFraction ρg ρl ρ) * ρl * el :=
  rfl

/-- Explicit fraction form of `reducedVLELiquidEnergy` (`\label{subsec:redcued_eqns}`, line 49)
for `ρl ≠ ρg`. -/
theorem reducedVLELiquidEnergy_eq_div {ρg ρl : ℝ} (hρ : ρl ≠ ρg) (el ρ : ℝ) :
    reducedVLELiquidEnergy ρg ρl el ρ = ((ρ - ρg) / (ρl - ρg)) * ρl * el := by
  rw [reducedVLELiquidEnergy_def, one_sub_saturationGasFraction hρ ρ]

/-- Two-phase reduced VLE internal energy functional
$\psi_{\mathrm{2ph}}(\rho, T) = \psi_g(\rho, T) + \psi_l(\rho, T)$. -/
noncomputable def reducedVLETwoPhaseEnergy (ρg ρl eg el ρ : ℝ) : ℝ :=
  reducedVLEGasEnergy ρg ρl eg ρ + reducedVLELiquidEnergy ρg ρl el ρ

/-- Unfolding formula for `reducedVLETwoPhaseEnergy`. -/
lemma reducedVLETwoPhaseEnergy_def (ρg ρl eg el ρ : ℝ) :
    reducedVLETwoPhaseEnergy ρg ρl eg el ρ =
      reducedVLEGasEnergy ρg ρl eg ρ + reducedVLELiquidEnergy ρg ρl el ρ :=
  rfl

/-- Unified reduced VLE internal energy function $\psi(\rho, T)$ (`\label{reduced_vle}`,
lines 63–66), returning $\rho e(\rho, T)$ in single-phase states and
$\psi_g(\rho, T) + \psi_l(\rho, T)$ in two-phase states. -/
noncomputable def reducedVLEEnergy (e : ℝ → ℝ → ℝ) (ρgSat ρlSat : ℝ → ℝ) (ρ T : ℝ) : ℝ := by
  classical
  exact if IsTwoPhaseState ρgSat ρlSat ρ T then
    reducedVLETwoPhaseEnergy (ρgSat T) (ρlSat T) (e (ρgSat T) T) (e (ρlSat T) T) ρ
  else
    ρ * e ρ T

/-- Evaluation of `reducedVLEEnergy` in the two-phase regime. -/
lemma reducedVLEEnergy_of_isTwoPhaseState {e : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ} {ρ T : ℝ}
    (h : IsTwoPhaseState ρgSat ρlSat ρ T) :
    reducedVLEEnergy e ρgSat ρlSat ρ T =
      reducedVLETwoPhaseEnergy (ρgSat T) (ρlSat T) (e (ρgSat T) T) (e (ρlSat T) T) ρ := by
  dsimp only [reducedVLEEnergy]
  simp only [h, ↓reduceIte]

/-- Evaluation of `reducedVLEEnergy` in the single-phase regime. -/
lemma reducedVLEEnergy_of_not_isTwoPhaseState {e : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ} {ρ T : ℝ}
    (h : ¬ IsTwoPhaseState ρgSat ρlSat ρ T) :
    reducedVLEEnergy e ρgSat ρlSat ρ T = ρ * e ρ T := by
  dsimp only [reducedVLEEnergy]
  simp only [h, ↓reduceIte]

/-- Single-equation reduced algebraic VLE constraint
$\psi(\tilde{\rho}, T) = \tilde{\rho}\tilde{e}$. -/
def IsReducedVLEEquilibrium (e : ℝ → ℝ → ℝ) (ρgSat ρlSat : ℝ → ℝ)
    (ρTilde eTilde T : ℝ) : Prop :=
  reducedVLEEnergy e ρgSat ρlSat ρTilde T = ρTilde * eTilde

/-- Unfolding formula for `IsReducedVLEEquilibrium`. -/
lemma isReducedVLEEquilibrium_def (e : ℝ → ℝ → ℝ) (ρgSat ρlSat : ℝ → ℝ)
    (ρTilde eTilde T : ℝ) :
    IsReducedVLEEquilibrium e ρgSat ρlSat ρTilde eTilde T =
      (reducedVLEEnergy e ρgSat ρlSat ρTilde T = ρTilde * eTilde) :=
  rfl

/-- Equivalence characterization of `IsReducedVLEEquilibrium`. -/
@[simp, grind =]
lemma isReducedVLEEquilibrium_iff (e : ℝ → ℝ → ℝ) (ρgSat ρlSat : ℝ → ℝ)
    (ρTilde eTilde T : ℝ) :
    IsReducedVLEEquilibrium e ρgSat ρlSat ρTilde eTilde T ↔
      reducedVLEEnergy e ρgSat ρlSat ρTilde T = ρTilde * eTilde :=
  Iff.rfl

/-- **Single-Phase Reduced VLE Equivalence** (`\label{reduced_vle}`, line 64):
in the single-phase regime (`¬ IsTwoPhaseState ρgSat ρlSat ρTilde T`) with nonzero density
`ρTilde ≠ 0`, the single-equation constraint `IsReducedVLEEquilibrium` is equivalent to the
single-phase equilibrium equation `IsSinglePhaseEquilibrium`. -/
theorem isSinglePhaseEquilibrium_iff_reducedVLE {e : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ}
    {ρTilde eTilde T : ℝ} (h1ph : ¬ IsTwoPhaseState ρgSat ρlSat ρTilde T)
    (hρ : ρTilde ≠ 0) :
    IsSinglePhaseEquilibrium e ρTilde eTilde T ↔
      IsReducedVLEEquilibrium e ρgSat ρlSat ρTilde eTilde T := by
  rw [isSinglePhaseEquilibrium_iff, isReducedVLEEquilibrium_iff,
    reducedVLEEnergy_of_not_isTwoPhaseState h1ph]
  constructor
  · intro he
    rw [he]
  · intro hmul
    exact mul_left_cancel₀ hρ hmul

/-- **Full-to-Reduced UV-Flash Equivalence Theorem** (`\label{subsec:redcued_eqns}`, lines 32–56):
given saturation functions $(\rho_g(T), \rho_l(T))$ with $\rho_g(T) < \rho_l(T)$ satisfying
mechanical equilibrium $p(\rho_g(T), T) = p(\rho_l(T), T)$ and chemical/Gibbs equilibrium
$G(\rho_g(T), T) = G(\rho_l(T), T)$, a two-phase state $(\alpha_g, \rho_g(T), \rho_l(T), T)$
solves the four-equation UV-flash system if and only if
$\alpha_g = (\rho_l(T) - \tilde{\rho})/(\rho_l(T) - \rho_g(T))$ and $T$ solves the single
reduced VLE energy equation $\psi(\tilde{\rho}, T) = \tilde{\rho}\tilde{e}$. -/
theorem isFullTwoPhaseUVFlash_iff_reducedVLE {e p G : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ}
    {ρTilde eTilde αg T : ℝ} (hsat : ρgSat T < ρlSat T)
    (h2ph : IsTwoPhaseState ρgSat ρlSat ρTilde T)
    (hp : p (ρgSat T) T = p (ρlSat T) T) (hG : G (ρgSat T) T = G (ρlSat T) T) :
    IsFullTwoPhaseUVFlash e p G ρTilde eTilde αg (ρgSat T) (ρlSat T) T ↔
      αg = saturationGasFraction (ρgSat T) (ρlSat T) ρTilde ∧
        IsReducedVLEEquilibrium e ρgSat ρlSat ρTilde eTilde T := by
  have hne : ρlSat T ≠ ρgSat T := hsat.ne'
  rw [isFullTwoPhaseUVFlash_iff, isReducedVLEEquilibrium_iff,
    reducedVLEEnergy_of_isTwoPhaseState h2ph, reducedVLETwoPhaseEnergy_def,
    reducedVLEGasEnergy_def, reducedVLELiquidEnergy_def]
  constructor
  · rintro ⟨hmass, henergy, _, _⟩
    have hα : αg = saturationGasFraction (ρgSat T) (ρlSat T) ρTilde :=
      (mixtureDensity_eq_iff_eq_saturationGasFraction hne αg ρTilde).mp hmass
    refine ⟨hα, ?_⟩
    rw [← hα]
    exact henergy
  · rintro ⟨hα, henergy⟩
    have hmass : αg * ρgSat T + (1 - αg) * ρlSat T = ρTilde :=
      (mixtureDensity_eq_iff_eq_saturationGasFraction hne αg ρTilde).mpr hα
    refine ⟨hmass, ?_, hp, hG⟩
    rw [hα]
    exact henergy

/-- Helmholtz-potential specialization of `isFullTwoPhaseUVFlash_iff_reducedVLE`: when
$(e, p, G)$ are all generated from a single specific Helmholtz potential $\mathcal{A}(\rho, T)$ via
`helmholtzInternalEnergy`, `helmholtzPressure`, and `helmholtzGibbsEnergy`, the four-equation
UV-flash system on the saturation curve reduces equivalently to $\alpha_g = \alpha_{g,\mathrm{sat}}$
and `IsReducedVLEEquilibrium`. -/
theorem isFullTwoPhaseUVFlash_iff_reducedVLE_of_helmholtz (A : ℝ → ℝ → ℝ)
    {ρgSat ρlSat : ℝ → ℝ} {ρTilde eTilde αg T : ℝ} (hsat : ρgSat T < ρlSat T)
    (h2ph : IsTwoPhaseState ρgSat ρlSat ρTilde T)
    (hp : helmholtzPressure A (ρgSat T) T = helmholtzPressure A (ρlSat T) T)
    (hG : helmholtzGibbsEnergy A (ρgSat T) T = helmholtzGibbsEnergy A (ρlSat T) T) :
    IsFullTwoPhaseUVFlash (helmholtzInternalEnergy A) (helmholtzPressure A)
      (helmholtzGibbsEnergy A) ρTilde eTilde αg (ρgSat T) (ρlSat T) T ↔
      αg = saturationGasFraction (ρgSat T) (ρlSat T) ρTilde ∧
        IsReducedVLEEquilibrium (helmholtzInternalEnergy A) ρgSat ρlSat ρTilde eTilde T :=
  isFullTwoPhaseUVFlash_iff_reducedVLE hsat h2ph hp hG

end ReducedAlgebraicVLE

/-! ### Partial Derivatives of $\psi$ and Source Erratum Repair -/

section PartialDerivatives

/-- Single-phase partial derivative $(\partial \psi / \partial \rho)_T = \rho (\partial e / \partial
\rho)_T + e$ (`\label{subsec:ode_derivation}`, line 95). -/
def singlePhaseDψDρ (e dedρ ρ : ℝ) : ℝ :=
  ρ * dedρ + e

/-- Unfolding formula for `singlePhaseDψDρ`. -/
lemma singlePhaseDψDρ_def (e dedρ ρ : ℝ) :
    singlePhaseDψDρ e dedρ ρ = ρ * dedρ + e :=
  rfl

/-- Single-phase partial derivative $(\partial \psi / \partial T)_\rho = \rho (\partial e / \partial
T)_\rho$ (`\label{subsec:ode_derivation}`, line 96). -/
def singlePhaseDψDT (dedT ρ : ℝ) : ℝ :=
  ρ * dedT

/-- Unfolding formula for `singlePhaseDψDT`. -/
lemma singlePhaseDψDT_def (dedT ρ : ℝ) :
    singlePhaseDψDT dedT ρ = ρ * dedT :=
  rfl

/-- Product-rule derivation of $(\partial (\rho e) / \partial \rho)_T = \rho (\partial e /
\partial \rho)_T + e$ (`\label{subsec:ode_derivation}`, line 95). -/
theorem hasDerivAt_singlePhase_rho {e : ℝ → ℝ → ℝ} {ρ T dedρ : ℝ}
    (he : HasDerivAt (fun r ↦ e r T) dedρ ρ) :
    HasDerivAt (fun r ↦ r * e r T) (singlePhaseDψDρ (e ρ T) dedρ ρ) ρ := by
  have h := (hasDerivAt_id ρ).mul he
  have hfun : (id * fun r ↦ e r T) = fun r ↦ r * e r T := rfl
  have hval : 1 * e ρ T + id ρ * dedρ = singlePhaseDψDρ (e ρ T) dedρ ρ := by
    rw [singlePhaseDψDρ_def, id_eq]
    ring
  rwa [hfun, hval] at h

/-- Constant-multiple derivation of $(\partial (\rho e) / \partial T)_\rho = \rho (\partial e /
\partial T)_\rho$ (`\label{subsec:ode_derivation}`, line 96). -/
theorem hasDerivAt_singlePhase_temp {e : ℝ → ℝ → ℝ} {ρ T dedT : ℝ}
    (he : HasDerivAt (fun t ↦ e ρ t) dedT T) :
    HasDerivAt (fun t ↦ ρ * e ρ t) (singlePhaseDψDT dedT ρ) T := by
  simpa [singlePhaseDψDT_def] using he.const_mul ρ

/-- Lifting `hasDerivAt_singlePhase_rho` onto the piecewise `reducedVLEEnergy` function on any
neighborhood strictly outside the two-phase saturation region (`ρ < ρg(T)` or `ρl(T) < ρ`). -/
theorem hasDerivAt_reducedVLEEnergy_rho_of_singlePhase {e : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ}
    {ρ T dedρ : ℝ} (hsep : ρ < ρgSat T ∨ ρlSat T < ρ)
    (he : HasDerivAt (fun r ↦ e r T) dedρ ρ) :
    HasDerivAt (fun r ↦ reducedVLEEnergy e ρgSat ρlSat r T)
      (singlePhaseDψDρ (e ρ T) dedρ ρ) ρ := by
  have hnot_ev : ∀ᶠ r in nhds ρ, ¬ IsTwoPhaseState ρgSat ρlSat r T := by
    rcases hsep with hlt | hgt
    · exact Filter.mem_of_superset (Iio_mem_nhds hlt) fun r hr h2 ↦ (not_lt.mpr hr.le) h2.1
    · exact Filter.mem_of_superset (Ioi_mem_nhds hgt) fun r hr h2 ↦ (not_lt.mpr hr.le) h2.2
  have heq : (fun r ↦ reducedVLEEnergy e ρgSat ρlSat r T) =ᶠ[nhds ρ] fun r ↦ r * e r T :=
    hnot_ev.mono fun r hr ↦ reducedVLEEnergy_of_not_isTwoPhaseState hr
  exact (hasDerivAt_singlePhase_rho he).congr_of_eventuallyEq heq

/-- Lifting `hasDerivAt_singlePhase_temp` onto the piecewise `reducedVLEEnergy` function on any
neighborhood strictly outside the two-phase saturation region. -/
theorem hasDerivAt_reducedVLEEnergy_temp_of_singlePhase {e : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ}
    {ρ T dedT : ℝ} (hg : ContinuousAt ρgSat T) (hl : ContinuousAt ρlSat T)
    (hsep : ρ < ρgSat T ∨ ρlSat T < ρ)
    (he : HasDerivAt (fun t ↦ e ρ t) dedT T) :
    HasDerivAt (fun t ↦ reducedVLEEnergy e ρgSat ρlSat ρ t) (singlePhaseDψDT dedT ρ) T := by
  have hnot_ev : ∀ᶠ t in nhds T, ¬ IsTwoPhaseState ρgSat ρlSat ρ t := by
    rcases hsep with hlt | hgt
    · exact (hg.eventually (Ioi_mem_nhds hlt)).mono fun t ht h2 ↦ (not_lt.mpr ht.le) h2.1
    · exact (hl.eventually (Iio_mem_nhds hgt)).mono fun t ht h2 ↦ (not_lt.mpr ht.le) h2.2
  have heq : (fun t ↦ reducedVLEEnergy e ρgSat ρlSat ρ t) =ᶠ[nhds T] fun t ↦ ρ * e ρ t :=
    hnot_ev.mono fun t ht ↦ reducedVLEEnergy_of_not_isTwoPhaseState ht
  exact (hasDerivAt_singlePhase_temp he).congr_of_eventuallyEq heq

/-- Two-phase vapour density partial derivative
$(\partial \psi_g / \partial \rho)_T = -(\rho_g e_g) / (\rho_l - \rho_g)$. -/
noncomputable def twoPhaseDψgDρ (ρg ρl eg : ℝ) : ℝ :=
  -(ρg * eg) / (ρl - ρg)

/-- Unfolding formula for `twoPhaseDψgDρ`. -/
lemma twoPhaseDψgDρ_def (ρg ρl eg : ℝ) :
    twoPhaseDψgDρ ρg ρl eg = -(ρg * eg) / (ρl - ρg) :=
  rfl

/-- Two-phase liquid density partial derivative
$(\partial \psi_l / \partial \rho)_T = (\rho_l e_l) / (\rho_l - \rho_g)$. -/
noncomputable def twoPhaseDψlDρ (ρg ρl el : ℝ) : ℝ :=
  (ρl * el) / (ρl - ρg)

/-- Unfolding formula for `twoPhaseDψlDρ`. -/
lemma twoPhaseDψlDρ_def (ρg ρl el : ℝ) :
    twoPhaseDψlDρ ρg ρl el = (ρl * el) / (ρl - ρg) :=
  rfl

/-- Corrected two-phase density partial derivative
$(\partial \psi / \partial \rho)_T = (\partial \psi_g / \partial \rho)_T +
(\partial \psi_l / \partial \rho)_T$. -/
noncomputable def twoPhaseDψDρ (ρg ρl eg el : ℝ) : ℝ :=
  twoPhaseDψgDρ ρg ρl eg + twoPhaseDψlDρ ρg ρl el

/-- Unfolding formula for `twoPhaseDψDρ`. -/
lemma twoPhaseDψDρ_def (ρg ρl eg el : ℝ) :
    twoPhaseDψDρ ρg ρl eg el = twoPhaseDψgDρ ρg ρl eg + twoPhaseDψlDρ ρg ρl el :=
  rfl

/-- Simplified quotient formula $(\partial \psi / \partial \rho)_T = (\rho_l e_l - \rho_g e_g) /
(\rho_l - \rho_g)$ in the two-phase regime. -/
theorem twoPhaseDψDρ_eq (ρg ρl eg el : ℝ) :
    twoPhaseDψDρ ρg ρl eg el = (ρl * el - ρg * eg) / (ρl - ρg) := by
  rw [twoPhaseDψDρ_def, twoPhaseDψgDρ_def, twoPhaseDψlDρ_def]
  ring

/-- Derivative of $\psi_g(\rho, T)$ with respect to $\rho$ at fixed $T$. -/
theorem hasDerivAt_reducedVLEGasEnergy_rho (ρg ρl eg ρ : ℝ) :
    HasDerivAt (fun r ↦ reducedVLEGasEnergy ρg ρl eg r) (twoPhaseDψgDρ ρg ρl eg) ρ := by
  have h1 : HasDerivAt (fun r ↦ (ρl - r) / (ρl - ρg)) (-1 / (ρl - ρg)) ρ := by
    simpa using ((hasDerivAt_const ρ ρl).sub (hasDerivAt_id ρ)).div_const (ρl - ρg)
  have h2 := (h1.mul_const ρg).mul_const eg
  have hfun : (fun r ↦ (ρl - r) / (ρl - ρg) * ρg * eg) =
      fun r ↦ reducedVLEGasEnergy ρg ρl eg r := by
    ext r
    rfl
  have hval : -1 / (ρl - ρg) * ρg * eg = twoPhaseDψgDρ ρg ρl eg := by
    rw [twoPhaseDψgDρ_def]
    ring
  rwa [hfun, hval] at h2

/-- Derivative of $\psi_l(\rho, T)$ with respect to $\rho$ at fixed $T$. -/
theorem hasDerivAt_reducedVLELiquidEnergy_rho (ρg ρl el ρ : ℝ) :
    HasDerivAt (fun r ↦ reducedVLELiquidEnergy ρg ρl el r) (twoPhaseDψlDρ ρg ρl el) ρ := by
  have h1 : HasDerivAt (fun r ↦ (1 - (ρl - r) / (ρl - ρg)) * ρl * el)
      ((0 - -1 / (ρl - ρg)) * ρl * el) ρ := by
    have hsub := ((hasDerivAt_const ρ ρl).sub (hasDerivAt_id ρ)).div_const (ρl - ρg)
    simpa using (((hasDerivAt_const ρ (1 : ℝ)).sub hsub).mul_const ρl).mul_const el
  have hfun : (fun r ↦ (1 - (ρl - r) / (ρl - ρg)) * ρl * el) =
      fun r ↦ reducedVLELiquidEnergy ρg ρl el r := by
    ext r
    rfl
  have hval : (0 - -1 / (ρl - ρg)) * ρl * el = twoPhaseDψlDρ ρg ρl el := by
    rw [twoPhaseDψlDρ_def]
    ring
  rwa [hfun, hval] at h1

/-- **Two-Phase Density Partial Derivative Repair**:
the density partial derivative of $\psi(\rho, T) = \psi_g(\rho, T) + \psi_l(\rho, T)$ in the
two-phase regime equals
$(\partial \psi_g / \partial \rho)_T + (\partial \psi_l / \partial \rho)_T$. -/
theorem hasDerivAt_reducedVLETwoPhaseEnergy_rho (ρg ρl eg el ρ : ℝ) :
    HasDerivAt (fun r ↦ reducedVLETwoPhaseEnergy ρg ρl eg el r)
      (twoPhaseDψDρ ρg ρl eg el) ρ := by
  have h := (hasDerivAt_reducedVLEGasEnergy_rho ρg ρl eg ρ).add
    (hasDerivAt_reducedVLELiquidEnergy_rho ρg ρl el ρ)
  have hfun : ((fun r ↦ reducedVLEGasEnergy ρg ρl eg r) +
      fun r ↦ reducedVLELiquidEnergy ρg ρl el r) =
      fun r ↦ reducedVLETwoPhaseEnergy ρg ρl eg el r := rfl
  rwa [hfun, ← twoPhaseDψDρ_def] at h

/-- Lifting `hasDerivAt_reducedVLETwoPhaseEnergy_rho` onto the piecewise `reducedVLEEnergy`
function on the open two-phase interval $\rho \in (\rho_g(T), \rho_l(T))$. -/
theorem hasDerivAt_reducedVLEEnergy_rho_of_twoPhase {e : ℝ → ℝ → ℝ} {ρgSat ρlSat : ℝ → ℝ}
    {ρ T : ℝ} (h2ph : IsTwoPhaseState ρgSat ρlSat ρ T) :
    HasDerivAt (fun r ↦ reducedVLEEnergy e ρgSat ρlSat r T)
      (twoPhaseDψDρ (ρgSat T) (ρlSat T) (e (ρgSat T) T) (e (ρlSat T) T)) ρ := by
  have hev : ∀ᶠ r in nhds ρ, IsTwoPhaseState ρgSat ρlSat r T := isOpen_Ioo.mem_nhds h2ph
  have heq : (fun r ↦ reducedVLEEnergy e ρgSat ρlSat r T) =ᶠ[nhds ρ]
      fun r ↦ reducedVLETwoPhaseEnergy (ρgSat T) (ρlSat T) (e (ρgSat T) T) (e (ρlSat T) T) r :=
    hev.mono fun r hr ↦ reducedVLEEnergy_of_isTwoPhaseState hr
  exact (hasDerivAt_reducedVLETwoPhaseEnergy_rho
    (ρgSat T) (ρlSat T) (e (ρgSat T) T) (e (ρlSat T) T) ρ).congr_of_eventuallyEq heq

/-- **Source Erratum Counterexample** (`\label{subsec:ode_derivation}`, line 100):
at representative two-phase $\mathrm{CO_2}$ saturation values
$(\rho_g, \rho_l, e_g, e_l) = (100, 800, 400, 200)$ with $\rho_g < \rho_l$, the true density
derivative `twoPhaseDψDρ` disagrees with the printed right-hand side `twoPhaseDψgDρ` because
$(\partial \psi_l / \partial \rho)_T = 1600/7 \ne 0$. -/
theorem erratum_eq32_printed_partial_rho_ne :
    let ρg : ℝ := 100
    let ρl : ℝ := 800
    let eg : ℝ := 400
    let el : ℝ := 200
    ρg < ρl ∧ twoPhaseDψDρ ρg ρl eg el ≠ twoPhaseDψgDρ ρg ρl eg := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  rw [twoPhaseDψDρ_def, twoPhaseDψgDρ_def, twoPhaseDψlDρ_def]
  norm_num

/-- Two-phase temperature derivative
$(\partial \psi / \partial T)_\rho = (\partial \psi_g / \partial T)_\rho +
(\partial \psi_l / \partial T)_\rho$ (`\label{subsec:ode_derivation}`, line 101). -/
theorem hasDerivAt_reducedVLETwoPhaseEnergy_temp {ρgSat ρlSat egSat elSat : ℝ → ℝ}
    {ρ T dψgdT dψldT : ℝ}
    (hg : HasDerivAt (fun t ↦ reducedVLEGasEnergy (ρgSat t) (ρlSat t) (egSat t) ρ) dψgdT T)
    (hl : HasDerivAt (fun t ↦ reducedVLELiquidEnergy (ρgSat t) (ρlSat t) (elSat t) ρ) dψldT T) :
    HasDerivAt (fun t ↦ reducedVLETwoPhaseEnergy (ρgSat t) (ρlSat t) (egSat t) (elSat t) ρ)
      (dψgdT + dψldT) T := by
  have h := hg.add hl
  have hfun : ((fun t ↦ reducedVLEGasEnergy (ρgSat t) (ρlSat t) (egSat t) ρ) +
      fun t ↦ reducedVLELiquidEnergy (ρgSat t) (ρlSat t) (elSat t) ρ) =
      fun t ↦ reducedVLETwoPhaseEnergy (ρgSat t) (ρlSat t) (egSat t) (elSat t) ρ := rfl
  rwa [hfun] at h

end PartialDerivatives

/-! ### Temperature Evolution ODE and Invariant Preservation -/

section TemperatureEvolutionODE

/-- Right-hand side of the new temperature evolution ODE:
$\frac{\mathrm{d}T}{\mathrm{d}t} = \left[\frac{\mathrm{d}(\rho e)}{\mathrm{d}t} -
\left(\frac{\partial \psi}{\partial \rho}\right)_T \frac{\mathrm{d}\rho}{\mathrm{d}t}\right] \Big/
\left(\frac{\partial \psi}{\partial T}\right)_\rho$. -/
noncomputable def temperatureEvolutionRhs (dρedt dρdt dψdρ dψdT : ℝ) : ℝ :=
  (dρedt - dψdρ * dρdt) / dψdT

/-- Unfolding formula for `temperatureEvolutionRhs`. -/
lemma temperatureEvolutionRhs_def (dρedt dρdt dψdρ dψdT : ℝ) :
    temperatureEvolutionRhs dρedt dρdt dψdρ dψdT = (dρedt - dψdρ * dρdt) / dψdT :=
  rfl

/-- Chain-rule time derivative of $t \mapsto \psi(\rho(t), T(t))$ given partial derivatives
$(\psi_\rho, \psi_T)$ at $(\rho(t), T(t))$. -/
theorem hasDerivAt_comp_reducedVLE {ψ : ℝ × ℝ → ℝ} {ρ T : ℝ → ℝ}
    {t dρdt dTdt dψdρ dψdT : ℝ}
    (hψ : HasFDerivAt ψ
      (dψdρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t, T t))
    (hρ : HasDerivAt ρ dρdt t) (hT : HasDerivAt T dTdt t) :
    HasDerivAt (fun s ↦ ψ (ρ s, T s)) (dψdρ * dρdt + dψdT * dTdt) t := by
  have hpair : HasDerivAt (fun s ↦ (ρ s, T s)) (dρdt, dTdt) t := hρ.prodMk hT
  have hcomp := hψ.comp_hasDerivAt t hpair
  simpa [Function.comp_def, smul_eq_mul] using hcomp

/-- **Forward Temperature Evolution ODE Theorem**:
if $\psi(\rho(s), T(s)) = (\rho e)(s)$ holds near $t$ along a differentiable trajectory
$(\rho, \rho e, T)$ with $(\partial \psi / \partial T)_\rho \ne 0$, then $T'(t)$ satisfies the
temperature evolution equation `temperatureEvolutionRhs`. -/
theorem hasDerivAt_temperatureEvolution_of_reducedVLE {ψ : ℝ × ℝ → ℝ} {ρ ρe T : ℝ → ℝ}
    {t dρdt dρedt dTdt dψdρ dψdT : ℝ} (hψT : dψdT ≠ 0)
    (hψ : HasFDerivAt ψ
      (dψdρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t, T t))
    (hρ : HasDerivAt ρ dρdt t) (hρe : HasDerivAt ρe dρedt t) (hT : HasDerivAt T dTdt t)
    (heq : ∀ᶠ s in nhds t, ψ (ρ s, T s) = ρe s) :
    dTdt = temperatureEvolutionRhs dρedt dρdt dψdρ dψdT := by
  have heq' : ρe =ᶠ[nhds t] fun s ↦ ψ (ρ s, T s) := heq.mono fun s hs ↦ hs.symm
  have hcomp := (hasDerivAt_comp_reducedVLE hψ hρ hT).congr_of_eventuallyEq heq'
  have hderivEq : dψdρ * dρdt + dψdT * dTdt = dρedt := hcomp.unique hρe
  rw [temperatureEvolutionRhs_def, eq_div_iff hψT]
  linarith

/-- **Converse VLE Invariant-Preservation Theorem** (`\label{subsec:ode_derivation}`, line 86):
if a differentiable trajectory $(\rho(t), (\rho e)(t), T(t))$ satisfies the temperature evolution
ODE on a connected open time interval $(a, b)$ where $(\partial \psi / \partial T)_\rho \ne 0$,
and satisfies the reduced VLE constraint $\psi(\rho(t_0), T(t_0)) = (\rho e)(t_0)$ at some initial
time $t_0 \in (a, b)$, then $\psi(\rho(t), T(t)) = (\rho e)(t)$ holds for all $t \in (a, b)$. -/
theorem reducedVLE_invariant_of_temperatureEvolution {ψ : ℝ × ℝ → ℝ} {ρ ρe T : ℝ → ℝ}
    {dρdt dρedt dTdt dψdρ dψdT : ℝ → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hψT : ∀ t ∈ Set.Ioo a b, dψdT t ≠ 0)
    (hψ : ∀ t ∈ Set.Ioo a b, HasFDerivAt ψ
      (dψdρ t • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT t • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t, T t))
    (hρ : ∀ t ∈ Set.Ioo a b, HasDerivAt ρ (dρdt t) t)
    (hρe : ∀ t ∈ Set.Ioo a b, HasDerivAt ρe (dρedt t) t)
    (hT : ∀ t ∈ Set.Ioo a b, HasDerivAt T (dTdt t) t)
    (hode : ∀ t ∈ Set.Ioo a b,
      dTdt t = temperatureEvolutionRhs (dρedt t) (dρdt t) (dψdρ t) (dψdT t))
    (hinit : ψ (ρ t₀, T t₀) = ρe t₀) :
    ∀ t ∈ Set.Ioo a b, ψ (ρ t, T t) = ρe t := by
  let r : ℝ → ℝ := fun s ↦ ψ (ρ s, T s) - ρe s
  have hr_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt r 0 t := by
    intro t ht
    have hcomp := hasDerivAt_comp_reducedVLE (hψ t ht) (hρ t ht) (hT t ht)
    have hsub := hcomp.sub (hρe t ht)
    have hzero : dψdρ t * dρdt t + dψdT t * dTdt t - dρedt t = 0 := by
      have hmul : dψdT t * dTdt t = dρedt t - dψdρ t * dρdt t := by
        rw [hode t ht, temperatureEvolutionRhs_def, mul_div_cancel₀ _ (hψT t ht)]
      linarith
    rwa [hzero] at hsub
  have hr_diff : DifferentiableOn ℝ r (Set.Ioo a b) := fun t ht ↦
    (hr_deriv t ht).differentiableAt.differentiableWithinAt
  have hr_deriv_eq : Set.EqOn (deriv r) 0 (Set.Ioo a b) := fun t ht ↦
    (hr_deriv t ht).deriv
  intro t ht
  have hconst : r t = r t₀ :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hr_diff hr_deriv_eq ht ht₀
  have hr0 : r t₀ = 0 := sub_eq_zero.mpr hinit
  exact sub_eq_zero.mp (hconst.trans hr0)

end TemperatureEvolutionODE

end Papers.arxiv_2408_09164
