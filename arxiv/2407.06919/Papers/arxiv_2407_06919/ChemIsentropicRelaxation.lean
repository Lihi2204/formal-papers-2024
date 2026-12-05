module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Relaxation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Chemical Potential Relaxation, Isentropic Pressure Relaxation, and Benchmark Calibration

Formalizes Section 5.1.2 two- and three-component chemical potential relaxation (`Algorithm 5.3`,
`Theorem 5.2`, `Algorithm 5.4`, `Theorem 5.3`), Section 5.2 isentropic pressure relaxation
(`Algorithm 5.5` and the overdetermined $p$–$T$ relaxation obstruction), and Section 6.2 material
parameter calibration (`Algorithm 6.1`) together with concrete equilibrium witnesses for the
Tables 1–3 benchmarks of Hantke, Müller, Sikstel, and Thein (`arXiv:2407.06919v1`) under
standard Lean axioms.

## Main declarations

* `chemRelaxTwoCompAlphaSat`, `chemRelaxTwoCompEquilibrium`,
  `chemRelaxTwoCompEquilibrium_mass_and_pressure`, `chemRelaxTwoCompEquilibrium_unique`,
  `chemRelaxTwoComp_neg_pressure_witness`, `chemRelaxTwoCompEquilibrium_pos`: two-component
  chemical potential relaxation (`Algorithm 5.3`, `Theorem 5.2`), negative-pressure witness, and
  sharp positivity theorem.
* `chemRelaxThreeCompPressure`, `chemRelaxThreeCompResidual`,
  `continuousOn_chemRelaxThreeCompResidual`, `hasDerivAt_chemRelaxThreeCompResidual`,
  `strictMonoOn_chemRelaxThreeCompResidual`, `existsUnique_chemRelaxThreeCompEquilibrium`:
  three-component chemical potential relaxation (`Algorithm 5.4`, `Theorem 5.3`).
* `isentropic_pT_relax_overdetermined`, `isentropicPressureResidual`,
  `isentropicPressureResidual_zero`, `isentropicPressureResidual_one_pos`,
  `continuousOn_isentropicPressureResidual`, `strictMonoOn_isentropicPressureResidual`,
  `existsUnique_isentropicPressureEquilibrium`: isentropic $p$–$T$ overdetermination and
  isentropic stiffened-gas pressure relaxation (`Algorithm 5.5`).
* `calibrateVaporParams`, `calibrateLiquidParams`, `calibrateVaporParams_eq_table1`,
  `calibrateLiquidParams_eq_table1`, and benchmark equilibrium theorems for
  `table2VaporCompressionLeft`, `table3LeftPrim`, and `table3RightPrim`.

## Formalization Notes

* In Section 5.1.2, `Theorem 5.2` (lines 3090–3093 of `baer-nunziato-barotrop-arXiv-v1.tex`,
  `arXiv:2407.06919v1`) claims unconditionally that `Algorithm 5.3` yields a positive equilibrium
  pressure. In Case (iii), clamping $\alpha_2^\infty := \varepsilon$ yields $p^\infty < 0$ and
  $\rho_1^\infty < 0$ whenever $\varepsilon \pi_2 > c_2^2 M$ (witnessed at the paper's
  $T_{\mathrm{ref}} = 363.15\,\mathrm{K}$ water parameters with $\varepsilon = 10^{-8}$,
  $\alpha_1^0 = 1 - 10^{-12}$, $\alpha_2^0 = 10^{-12}$, and $p_1^0 = p_2^0 = 1 > 0$ in
  `chemRelaxTwoComp_neg_pressure_witness`). Adding the sharp positivity threshold
  $(1 - \varepsilon)\pi_2 < c_2^2 M$ in Case (ii) and $\varepsilon \pi_2 < c_2^2 M$ in Case (iii)
  restores positivity (`chemRelaxTwoCompEquilibrium_pos`).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Section 5.1.2: Two-component chemical potential relaxation (Algorithm 5.3, Theorem 5.2) -/

section ChemRelaxTwoComp

/-- Saturation volume fraction $\alpha_1^{\mathrm{sat}} = (M - \rho_{\mathrm{ref},2}) /
(\rho_{\mathrm{ref},1} - \rho_{\mathrm{ref},2})$ solving two-component mass conservation at
coexistence densities. -/
def chemRelaxTwoCompAlphaSat (M ρref₀ ρref₁ : ℝ) : ℝ :=
  (M - ρref₁) / (ρref₀ - ρref₁)

theorem chemRelaxTwoCompAlphaSat_def (M ρref₀ ρref₁ : ℝ) :
    chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ = (M - ρref₁) / (ρref₀ - ρref₁) := rfl

/-- Boundary pressure-equilibrium state at prescribed vapor volume fraction $\alpha_0^\infty$
used in the total condensation and total evaporation branches of two-component chemical
relaxation. -/
def chemRelaxTwoCompBoundary (C₀ C₁ π₀ π₁ M α₀ : ℝ) :
    ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let α₁ := 1 - α₀
  let ρ₀ := (C₁ * M - α₁ * (π₁ - π₀)) / (α₁ * C₀ + α₀ * C₁)
  let ρ₁ := (M - α₀ * ρ₀) / α₁
  (C₀ * ρ₀ - π₀, ![α₀, α₁], ![ρ₀, ρ₁])

theorem chemRelaxTwoCompBoundary_def (C₀ C₁ π₀ π₁ M α₀ : ℝ) :
    chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M α₀ =
      let α₁ := 1 - α₀
      let ρ₀ := (C₁ * M - α₁ * (π₁ - π₀)) / (α₁ * C₀ + α₀ * C₁)
      let ρ₁ := (M - α₀ * ρ₀) / α₁
      (C₀ * ρ₀ - π₀, ![α₀, α₁], ![ρ₀, ρ₁]) := rfl

/-- Two-component isothermal chemical-potential relaxation output $(p^\infty, \alpha^\infty,
\rho^\infty)$ covering coexistence, total condensation ($\alpha_0^\infty = \varepsilon$), and
total evaporation ($\alpha_1^\infty = \varepsilon$). -/
def chemRelaxTwoCompEquilibrium (C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε : ℝ) :
    ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := by
  classical
  let αsat := chemRelaxTwoCompAlphaSat M ρref₀ ρref₁
  exact if 0 < αsat ∧ αsat < 1 then
    (pref, ![αsat, 1 - αsat], ![ρref₀, ρref₁])
  else if αsat ≤ 0 then
    chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M ε
  else
    chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M (1 - ε)

theorem chemRelaxTwoCompEquilibrium_of_coex {C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε : ℝ}
    (h : 0 < chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ ∧
      chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ < 1) :
    chemRelaxTwoCompEquilibrium C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε =
      (pref, ![chemRelaxTwoCompAlphaSat M ρref₀ ρref₁,
        1 - chemRelaxTwoCompAlphaSat M ρref₀ ρref₁], ![ρref₀, ρref₁]) := by
  dsimp only [chemRelaxTwoCompEquilibrium]; split_ifs; rfl

theorem chemRelaxTwoCompEquilibrium_of_cond {C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε : ℝ}
    (h : chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ ≤ 0) :
    chemRelaxTwoCompEquilibrium C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε =
      chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M ε := by
  dsimp only [chemRelaxTwoCompEquilibrium]; split_ifs with h1
  · linarith [h1.1]
  · rfl

theorem chemRelaxTwoCompEquilibrium_of_evap {C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε : ℝ}
    (h : 1 ≤ chemRelaxTwoCompAlphaSat M ρref₀ ρref₁) :
    chemRelaxTwoCompEquilibrium C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε =
      chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M (1 - ε) := by
  dsimp only [chemRelaxTwoCompEquilibrium]; split_ifs with h1 h2
  · linarith [h1.2]
  · linarith
  · rfl

private theorem chemRelaxTwoCompBoundary_props {C₀ C₁ π₀ π₁ M α₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hα₀ : 0 < α₀) (hα₁ : α₀ < 1) :
    let res := chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M α₀
    IsSaturated res.2.1 ∧ res.2.1 0 * res.2.2 0 + res.2.1 1 * res.2.2 1 = M ∧
      C₀ * res.2.2 0 - π₀ = res.1 ∧ C₁ * res.2.2 1 - π₁ = res.1 := by
  dsimp only [chemRelaxTwoCompBoundary]
  have h1m : 0 < 1 - α₀ := sub_pos.2 hα₁
  have hden : 0 < (1 - α₀) * C₀ + α₀ * C₁ := by positivity
  refine ⟨(isSaturated_iff _).2 ⟨by simp [Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> simp <;> constructor <;> linarith⟩, ?_, rfl, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [h1m.ne', hden.ne']; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [h1m.ne', hden.ne']; ring

/-- Mass conservation, volume-fraction saturation, and mechanical pressure equilibrium for all
three branches of two-component chemical potential relaxation. -/
theorem chemRelaxTwoCompEquilibrium_mass_and_pressure
    {C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hρne : ρref₀ ≠ ρref₁)
    (hsat₀ : C₀ * ρref₀ - π₀ = pref) (hsat₁ : C₁ * ρref₁ - π₁ = pref)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    let res := chemRelaxTwoCompEquilibrium C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε
    IsSaturated res.2.1 ∧ res.2.1 0 * res.2.2 0 + res.2.1 1 * res.2.2 1 = M ∧
      C₀ * res.2.2 0 - π₀ = res.1 ∧ C₁ * res.2.2 1 - π₁ = res.1 := by
  dsimp only [chemRelaxTwoCompEquilibrium]; set αsat := chemRelaxTwoCompAlphaSat M ρref₀ ρref₁
  split_ifs with h1 h2
  · refine ⟨(isSaturated_iff _).2 ⟨by simp [Fin.sum_univ_two],
        fun k ↦ by fin_cases k <;> simp <;> constructor <;> linarith [h1.1, h1.2]⟩,
      ?_, by simpa using hsat₀, by simpa using hsat₁⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, αsat, chemRelaxTwoCompAlphaSat_def]
    field_simp [(sub_ne_zero.2 hρne)]; ring
  · exact chemRelaxTwoCompBoundary_props hC₀ hC₁ hε₀ (by linarith)
  · exact chemRelaxTwoCompBoundary_props hC₀ hC₁ (by linarith) (by linarith)

/-- In the coexistence branch of two-component chemical potential relaxation for stiffened gases
at common saturation pressure, the Gibbs free energies equalize ($g_0^\infty = g_1^\infty = 0$). -/
theorem chemRelaxTwoCompEquilibrium_gibbs_coexistence
    (sg₀ sg₁ : StiffenedGasParams) {M ε : ℝ}
    (hsat₀ : isothermalPressure sg₀ sg₀.rhoref = sg₀.pref)
    (hsat₁ : isothermalPressure sg₁ sg₁.rhoref = sg₁.pref)
    (hcoex : 0 < chemRelaxTwoCompAlphaSat M sg₀.rhoref sg₁.rhoref ∧
      chemRelaxTwoCompAlphaSat M sg₀.rhoref sg₁.rhoref < 1) :
    let res := chemRelaxTwoCompEquilibrium (isothermalSoundSpeed sg₀ ^ 2)
      (isothermalSoundSpeed sg₁ ^ 2) sg₀.pi sg₁.pi sg₀.rhoref sg₁.rhoref sg₀.pref M ε
    isothermalGibbsFreeEnergy sg₀ (res.2.2 0) = 0 ∧
      isothermalGibbsFreeEnergy sg₁ (res.2.2 1) = 0 ∧
      isothermalGibbsFreeEnergy sg₀ (res.2.2 0) = isothermalGibbsFreeEnergy sg₁ (res.2.2 1) := by
  dsimp only; rw [chemRelaxTwoCompEquilibrium_of_coex hcoex]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hg₀ : isothermalGibbsFreeEnergy sg₀ sg₀.rhoref = 0 := by
    rw [isothermalGibbsFreeEnergy_def, hsat₀,
      div_self (add_pos_of_pos_of_nonneg sg₀.pref_pos sg₀.pi_nonneg).ne', Real.log_one, mul_zero]
  have hg₁ : isothermalGibbsFreeEnergy sg₁ sg₁.rhoref = 0 := by
    rw [isothermalGibbsFreeEnergy_def, hsat₁,
      div_self (add_pos_of_pos_of_nonneg sg₁.pref_pos sg₁.pi_nonneg).ne', Real.log_one, mul_zero]
  exact ⟨hg₀, hg₁, hg₀.trans hg₁.symm⟩

private theorem chemRelaxTwoCompBoundary_unique {C₀ C₁ π₀ π₁ M α₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hα₀ : 0 < α₀) (hα₁ : α₀ < 1)
    {p' : ℝ} {α' ρ' : Fin 2 → ℝ} (hα'₀ : α' 0 = α₀) (hsum : α' 0 + α' 1 = 1)
    (hmass : α' 0 * ρ' 0 + α' 1 * ρ' 1 = M)
    (hp₀ : C₀ * ρ' 0 - π₀ = p') (hp₁ : C₁ * ρ' 1 - π₁ = p') :
    (p', α', ρ') = chemRelaxTwoCompBoundary C₀ C₁ π₀ π₁ M α₀ := by
  have hα'₁ : α' 1 = 1 - α₀ := by linarith
  have h1m : 0 < 1 - α₀ := sub_pos.2 hα₁
  have hden : 0 < (1 - α₀) * C₀ + α₀ * C₁ := by positivity
  have hmass' : α₀ * ρ' 0 + (1 - α₀) * ρ' 1 = M := by rwa [hα'₀, hα'₁] at hmass
  have hρ₀ : ρ' 0 = (C₁ * M - (1 - α₀) * (π₁ - π₀)) / ((1 - α₀) * C₀ + α₀ * C₁) :=
    eq_div_of_mul_eq hden.ne' (by linear_combination C₁ * hmass' + (1 - α₀) * (hp₀ - hp₁))
  have hρ₁ : ρ' 1 = (M - α₀ * ρ' 0) / (1 - α₀) := eq_div_of_mul_eq h1m.ne' (by linarith)
  dsimp only [chemRelaxTwoCompBoundary]
  refine Prod.ext (by rw [← hp₀, hρ₀]) (Prod.ext (by ext k; fin_cases k <;> simp [hα'₀, hα'₁]) ?_)
  ext k; fin_cases k <;> simp [hρ₀, hρ₁]

/-- Uniqueness of the two-component chemical potential relaxation output in each branch
(coexistence at saturation densities, total condensation at $\alpha_0^\infty = \varepsilon$, or
total evaporation at $\alpha_1^\infty = \varepsilon$). -/
theorem chemRelaxTwoCompEquilibrium_unique
    {C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hρne : ρref₀ ≠ ρref₁)
    (hsat₀ : C₀ * ρref₀ - π₀ = pref) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {p' : ℝ} {α' ρ' : Fin 2 → ℝ} (hsum : α' 0 + α' 1 = 1) (hmass : α' 0 * ρ' 0 + α' 1 * ρ' 1 = M)
    (hp₀ : C₀ * ρ' 0 - π₀ = p') (hp₁ : C₁ * ρ' 1 - π₁ = p')
    (hbranch :
      (0 < chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ ∧
        chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ < 1 → ρ' 0 = ρref₀ ∧ ρ' 1 = ρref₁) ∧
      (chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ ≤ 0 → α' 0 = ε) ∧
      (1 ≤ chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ → α' 1 = ε)) :
    (p', α', ρ') = chemRelaxTwoCompEquilibrium C₀ C₁ π₀ π₁ ρref₀ ρref₁ pref M ε := by
  dsimp only [chemRelaxTwoCompEquilibrium]; set αsat := chemRelaxTwoCompAlphaSat M ρref₀ ρref₁
  split_ifs with h1 h2
  · obtain ⟨hρ₀, hρ₁⟩ := hbranch.1 h1
    have hα₀ : α' 0 = αsat := by
      rw [hρ₀, hρ₁] at hmass; dsimp only [αsat]; rw [chemRelaxTwoCompAlphaSat_def]
      exact eq_div_of_mul_eq (sub_ne_zero.2 hρne) (by linear_combination hmass - ρref₁ * hsum)
    have hα₁ : α' 1 = 1 - αsat := by linarith
    refine Prod.ext (by rw [← hp₀, hρ₀, hsat₀])
      (Prod.ext (by ext k; fin_cases k <;> simp [hα₀, hα₁])
        (by ext k; fin_cases k <;> simp [hρ₀, hρ₁]))
  · exact chemRelaxTwoCompBoundary_unique hC₀ hC₁ hε₀ (by linarith) (hbranch.2.1 h2)
      hsum hmass hp₀ hp₁
  · have hge : 1 ≤ αsat := by push Not at h1 h2; exact h1 h2
    exact chemRelaxTwoCompBoundary_unique hC₀ hC₁ (by linarith) (by linarith)
      (by linarith [hbranch.2.2 hge]) hsum hmass hp₀ hp₁

/-- Sharp positivity theorem for two-component chemical potential relaxation when the vapor phase
is an ideal gas ($\pi_0 = 0, \pi_1 \ge 0$): equilibrium pressure and both phasic densities are
strictly positive under $p_{\mathrm{ref}}, \rho_{\mathrm{ref},k} > 0$ in coexistence,
$(1 - \varepsilon)\pi_1 < C_1 M$ in total condensation, and $\varepsilon \pi_1 < C_1 M$ in total
evaporation. -/
theorem chemRelaxTwoCompEquilibrium_pos
    {C₀ C₁ π₁ ρref₀ ρref₁ pref M ε : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hπ₁ : 0 ≤ π₁)
    (hρref₀ : 0 < ρref₀) (hρref₁ : 0 < ρref₁) (hpref : 0 < pref)
    (hM : 0 < M) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcond : chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ ≤ 0 → (1 - ε) * π₁ < C₁ * M)
    (hevap : 1 ≤ chemRelaxTwoCompAlphaSat M ρref₀ ρref₁ → ε * π₁ < C₁ * M) :
    let res := chemRelaxTwoCompEquilibrium C₀ C₁ 0 π₁ ρref₀ ρref₁ pref M ε
    0 < res.1 ∧ 0 < res.2.2 0 ∧ 0 < res.2.2 1 := by
  dsimp only [chemRelaxTwoCompEquilibrium]; set αsat := chemRelaxTwoCompAlphaSat M ρref₀ ρref₁
  have hbd : ∀ α₀, 0 < α₀ → α₀ < 1 → (1 - α₀) * π₁ < C₁ * M →
      let res := chemRelaxTwoCompBoundary C₀ C₁ 0 π₁ M α₀
      0 < res.1 ∧ 0 < res.2.2 0 ∧ 0 < res.2.2 1 := by
    intro α₀ hα₀ hα₁ hthr; dsimp only [chemRelaxTwoCompBoundary]
    have h1m : 0 < 1 - α₀ := sub_pos.2 hα₁
    have hden : 0 < (1 - α₀) * C₀ + α₀ * C₁ := by positivity
    have hρ₀ : 0 < (C₁ * M - (1 - α₀) * (π₁ - 0)) / ((1 - α₀) * C₀ + α₀ * C₁) :=
      div_pos (by linarith) hden
    have hρ₁ : 0 < (M - α₀ * ((C₁ * M - (1 - α₀) * (π₁ - 0)) / ((1 - α₀) * C₀ + α₀ * C₁))) /
        (1 - α₀) := by
      rw [show (M - α₀ * ((C₁ * M - (1 - α₀) * (π₁ - 0)) / ((1 - α₀) * C₀ + α₀ * C₁))) /
          (1 - α₀) = (C₀ * M + α₀ * π₁) / ((1 - α₀) * C₀ + α₀ * C₁) by
        field_simp [h1m.ne', hden.ne']; ring]
      exact div_pos (by positivity) hden
    exact ⟨by rw [sub_zero]; exact mul_pos hC₀ hρ₀, by simpa using hρ₀, by simpa using hρ₁⟩
  split_ifs with h1 h2
  · exact ⟨hpref, by simpa using hρref₀, by simpa using hρref₁⟩
  · exact hbd ε hε₀ (by linarith) (hcond h2)
  · have hge : 1 ≤ αsat := by push Not at h1 h2; exact h1 h2
    exact hbd (1 - ε) (by linarith) (by linarith) (by simpa using hevap hge)

/-- Counterexample showing that clamping $\alpha_2^\infty := \varepsilon$ in the total
evaporation branch of two-component chemical potential relaxation can produce negative equilibrium
pressure and negative vapor density from positive-pressure initial data at the physical water
parameters ($T_{\mathrm{ref}} = 363.15\,\mathrm{K}$). -/
theorem chemRelaxTwoComp_neg_pressure_witness :
    let sg₀ := table1VaporParams
    let sg₁ := table1LiquidParams
    let C₀ := isothermalSoundSpeed sg₀ ^ 2
    let C₁ := isothermalSoundSpeed sg₁ ^ 2
    let ε : ℝ := (10 : ℝ) ^ (-8 : ℤ)
    let α₀ : ℝ := 1 - (10 : ℝ) ^ (-12 : ℤ)
    let α₁ : ℝ := (10 : ℝ) ^ (-12 : ℤ)
    let ρ₀ : ℝ := (1 + sg₀.pi) / C₀
    let ρ₁ : ℝ := (1 + sg₁.pi) / C₁
    let M : ℝ := α₀ * ρ₀ + α₁ * ρ₁
    let res := chemRelaxTwoCompEquilibrium C₀ C₁ sg₀.pi sg₁.pi sg₀.rhoref sg₁.rhoref
      sg₀.pref M ε
    isothermalPressure sg₀ ρ₀ = 1 ∧ isothermalPressure sg₁ ρ₁ = 1 ∧
      0 < ρ₀ ∧ 0 < ρ₁ ∧ 0 < M ∧
      1 ≤ chemRelaxTwoCompAlphaSat M sg₀.rhoref sg₁.rhoref ∧
      res.1 < 0 ∧ res.2.2 0 < 0 := by
  intro sg₀ sg₁ C₀ C₁ ε α₀ α₁ ρ₀ ρ₁ M res
  have hC₀_pos : 0 < C₀ := sq_pos_of_pos (isothermalSoundSpeed_pos sg₀)
  have hC₁_pos : 0 < C₁ := sq_pos_of_pos (isothermalSoundSpeed_pos sg₁)
  have hC₀_val : C₀ = 70182.4 * 2.35915 := by
    dsimp only [C₀, sg₀]; rw [sq_isothermalSoundSpeed]
    change 363.15 * 1530.4 * (1 + 70182.4 / (1 / 2.35915 * 1530.4 * 363.15) - 1) = _
    ring
  set R : ℝ := Real.sqrt (1 / 4 + 1552.7 ^ 2 / (3818.8 * 363.15))
  have hR_lo : (1.4 : ℝ) < R := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR_hi : R < 1.42 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hC₁_eq : C₁ = 363.15 * 3818.8 * (R - 1 / 2) := by
    dsimp only [C₁, sg₁]; rw [sq_isothermalSoundSpeed]
    change 363.15 * 3818.8 * (1 / 2 + R - 1) = _; ring
  have hC₁_lo : (1.2e6 : ℝ) < C₁ := by rw [hC₁_eq]; linarith
  have hC₁_hi : C₁ < 1.3e6 := by rw [hC₁_eq]; linarith
  have hπ₀ : sg₀.pi = 0 := rfl
  have hπ₁_eq : sg₁.pi = (1 / 0.00103594) * C₁ - 70182.4 := by
    rw [hC₁_eq]; change 1 / 0.00103594 * (1 / 2 + R - 1) * 3818.8 * 363.15 - 70182.4 = _; ring
  have hπ₁_lo : (1.1e9 : ℝ) < sg₁.pi := by rw [hπ₁_eq]; linarith
  have hπ₁_hi : sg₁.pi < 1.3e9 := by rw [hπ₁_eq]; linarith
  have hp₀ : isothermalPressure sg₀ ρ₀ = 1 := by
    rw [isothermalPressure_def]; dsimp only [ρ₀]; field_simp [hC₀_pos.ne']; ring
  have hp₁ : isothermalPressure sg₁ ρ₁ = 1 := by
    rw [isothermalPressure_def]; dsimp only [ρ₁]; field_simp [hC₁_pos.ne']; ring
  have hρ₀_pos : 0 < ρ₀ := div_pos (by linarith [sg₀.pi_nonneg]) hC₀_pos
  have hρ₁_pos : 0 < ρ₁ := div_pos (by linarith [sg₁.pi_nonneg]) hC₁_pos
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; norm_num
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; norm_num
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hC₁M : C₁ * M = α₀ * (C₁ / C₀) + α₁ * (1 + sg₁.pi) := by
    dsimp only [M, ρ₀, ρ₁]; rw [hπ₀, add_zero]; field_simp [hC₀_pos.ne', hC₁_pos.ne']
  have hC₁M_hi : C₁ * M < 10 := by
    rw [hC₁M]
    have hrat : C₁ / C₀ < 8 := by rw [div_lt_iff₀ hC₀_pos, hC₀_val]; linarith
    have hα₀_le : α₀ ≤ 1 := by dsimp only [α₀]; norm_num
    have h1 : α₀ * (C₁ / C₀) < 8 := by nlinarith
    have h2 : α₁ * (1 + sg₁.pi) < 1 := by
      have : α₁ = (10 : ℝ) ^ (-12 : ℤ) := rfl; rw [this]; norm_num at *; linarith
    linarith
  have hsat_ge : 1 ≤ chemRelaxTwoCompAlphaSat M sg₀.rhoref sg₁.rhoref := by
    rw [chemRelaxTwoCompAlphaSat_def]
    have href₀ : sg₀.rhoref = 1 / 2.35915 := rfl
    have href₁ : sg₁.rhoref = 1 / 0.00103594 := rfl
    rw [href₀, href₁, one_le_div_of_neg (by norm_num)]; nlinarith
  have hres_eq := chemRelaxTwoCompEquilibrium_of_evap (C₀ := C₀) (C₁ := C₁) (π₀ := sg₀.pi)
    (π₁ := sg₁.pi) (pref := sg₀.pref) (ε := ε) hsat_ge
  have hε_val : ε = 1 / 100000000 := by dsimp only [ε]; norm_num
  have hden_pos : 0 < ε * C₀ + (1 - ε) * C₁ := by rw [hε_val]; positivity
  have hρ₀Inf_neg : res.2.2 0 < 0 := by
    rw [show res = _ from hres_eq]; dsimp only [chemRelaxTwoCompBoundary]
    simp only [Matrix.cons_val_zero, sub_sub_cancel, hπ₀, sub_zero]
    exact div_neg_of_neg_of_pos (by rw [hε_val]; linarith) hden_pos
  have hpInf_neg : res.1 < 0 := by
    rw [show res = _ from hres_eq]; dsimp only [chemRelaxTwoCompBoundary]
    simp only [sub_sub_cancel, hπ₀, sub_zero]
    exact mul_neg_of_pos_of_neg hC₀_pos (div_neg_of_neg_of_pos (by rw [hε_val]; linarith) hden_pos)
  exact ⟨hp₀, hp₁, hρ₀_pos, hρ₁_pos, hM_pos, hsat_ge, hpInf_neg, hρ₀Inf_neg⟩

end ChemRelaxTwoComp

/-! ### Section 5.1.2: Three-component chemical potential relaxation (Algorithm 5.4, Theorem 5.3) -/

section ChemRelaxThreeComp

/-- Unique positive isothermal pressure-relaxation equilibrium pressure $p^\infty(m_0)$ for a
three-component vapor–liquid–inert mixture ($\pi_0 = \pi_2 = 0$, $\pi_1 \ge 0$) with conserved
total water mass $M = m_0 + m_1$ and inert gas mass $m_2$. -/
def chemRelaxThreeCompPressure (C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ) : ℝ :=
  let S := m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂
  ((S - π₁) + Real.sqrt ((S - π₁) ^ 2 + 4 * (m₀ * C₀ + m₂ * C₂) * π₁)) / 2

theorem chemRelaxThreeCompPressure_def (C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ) :
    chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀ =
      let S := m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂
      ((S - π₁) + Real.sqrt ((S - π₁) ^ 2 + 4 * (m₀ * C₀ + m₂ * C₂) * π₁)) / 2 := rfl

private theorem chemRelaxThreeComp_disc_pos {C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let S := m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂
    0 < (S - π₁) ^ 2 + 4 * (m₀ * C₀ + m₂ * C₂) * π₁ := by
  dsimp only; set A := m₀ * C₀ + m₂ * C₂; set B := (M - m₀) * C₁
  have hA : 0 < A := by positivity
  have hB : 0 < B := mul_pos (sub_pos.2 hm₁) hC₁
  rw [show (m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂ - π₁) ^ 2 + 4 * A * π₁ =
    (A - B + π₁) ^ 2 + 4 * A * B by ring]
  have h4 : 0 < 4 * A * B := by positivity
  positivity

/-- The three-component pressure-relaxation equilibrium pressure $p^\infty(m_0)$ is strictly
positive for every admissible vapor partial mass $m_0 \in (0, M)$. -/
theorem chemRelaxThreeCompPressure_pos {C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    0 < chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀ := by
  rw [chemRelaxThreeCompPressure_def]
  set S := m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂; set A := m₀ * C₀ + m₂ * C₂
  have hA : 0 < A := by positivity
  have hB : 0 < (M - m₀) * C₁ := mul_pos (sub_pos.2 hm₁) hC₁
  have hS : 0 < S := by dsimp only [S]; linarith
  have hD := chemRelaxThreeComp_disc_pos (π₁ := π₁) hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  by_cases hsign : 0 ≤ S - π₁
  · linarith [Real.sqrt_pos.2 hD]
  · push Not at hsign
    have habs : |S - π₁| < Real.sqrt ((S - π₁) ^ 2 + 4 * A * π₁) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [(abs_lt.1 habs).1]

private theorem chemRelaxThreeCompPressure_quad {C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let S := m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
    p ^ 2 - (S - π₁) * p - (m₀ * C₀ + m₂ * C₂) * π₁ = 0 := by
  dsimp only; set S := m₀ * C₀ + (M - m₀) * C₁ + m₂ * C₂; set A := m₀ * C₀ + m₂ * C₂
  set p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  have hD := chemRelaxThreeComp_disc_pos (π₁ := π₁) hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hlin : 2 * p - (S - π₁) = Real.sqrt ((S - π₁) ^ 2 + 4 * A * π₁) := by
    dsimp only [p, chemRelaxThreeCompPressure]; ring
  have h4 : (2 * p - (S - π₁)) ^ 2 = (S - π₁) ^ 2 + 4 * A * π₁ := by
    rw [hlin, Real.sq_sqrt hD.le]
  linarith

/-- Saturation identity satisfied by `chemRelaxThreeCompPressure`: the equilibrium volume
fractions $m_0 C_0 / p^\infty$, $(M - m_0) C_1 / (p^\infty + \pi_1)$, and $m_2 C_2 / p^\infty$
sum to $1$. -/
theorem chemRelaxThreeCompPressure_sum_alpha {C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
    m₀ * C₀ / p + (M - m₀) * C₁ / (p + π₁) + m₂ * C₂ / p = 1 := by
  dsimp only; set p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  have hp : 0 < p := chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hpπ : 0 < p + π₁ := by linarith
  have hq := chemRelaxThreeCompPressure_quad (π₁ := π₁) hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  field_simp [hp.ne', hpπ.ne']; linear_combination -hq

/-- Uniqueness of the positive pressure satisfying the three-component saturation equation. -/
theorem chemRelaxThreeCompPressure_eq_of_sum_alpha {C₀ C₁ C₂ π₁ M m₂ m₀ p : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) (hp : 0 < p)
    (hsum : m₀ * C₀ / p + (M - m₀) * C₁ / (p + π₁) + m₂ * C₂ / p = 1) :
    p = chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀ := by
  set pInf := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  have hpInf : 0 < pInf := chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hsumInf := chemRelaxThreeCompPressure_sum_alpha hC₀ hC₁ hC₂ hπ₁ hm₂ hm₀ hm₁
  have hm₀C₀ : 0 < m₀ * C₀ := mul_pos hm₀ hC₀
  have hm₁C₁ : 0 < (M - m₀) * C₁ := mul_pos (sub_pos.2 hm₁) hC₁
  have hm₂C₂ : 0 < m₂ * C₂ := mul_pos hm₂ hC₂
  rcases lt_trichotomy p pInf with hlt | heq | hgt
  · linarith [div_lt_div_of_pos_left hm₀C₀ hp hlt,
      div_lt_div_of_pos_left hm₁C₁ (by linarith : 0 < p + π₁) (by linarith : p + π₁ < pInf + π₁),
      div_lt_div_of_pos_left hm₂C₂ hp hlt]
  · exact heq
  · linarith [div_lt_div_of_pos_left hm₀C₀ hpInf hgt,
      div_lt_div_of_pos_left hm₁C₁ (by linarith : 0 < pInf + π₁) (by linarith : pInf + π₁ < p + π₁),
      div_lt_div_of_pos_left hm₂C₂ hpInf hgt]

/-- Derivative of the three-component pressure-relaxation equilibrium pressure $p^\infty(m_0)$
with respect to vapor partial mass $m_0 \in (0, M)$. -/
theorem hasDerivAt_chemRelaxThreeCompPressure {C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
    HasDerivAt (chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂)
      ((C₀ / p - C₁ / (p + π₁)) /
        ((m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2)) m₀ := by
  dsimp only
  set S : ℝ → ℝ := fun x ↦ x * C₀ + (M - x) * C₁ + m₂ * C₂
  set A : ℝ → ℝ := fun x ↦ x * C₀ + m₂ * C₂; set D : ℝ → ℝ := fun x ↦ (S x - π₁) ^ 2 + 4 * A x * π₁
  set p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  have hp : 0 < p := chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hpπ : 0 < p + π₁ := by linarith
  have hD_pos : 0 < D m₀ := chemRelaxThreeComp_disc_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hrt_pos : 0 < Real.sqrt (D m₀) := Real.sqrt_pos.2 hD_pos
  have hS' : HasDerivAt (fun x ↦ S x - π₁) (C₀ - C₁) m₀ := by
    have h1 := ((hasDerivAt_id m₀).mul_const C₀).add
      (((hasDerivAt_const m₀ M).sub (hasDerivAt_id m₀)).mul_const C₁)
    refine ((h1.add_const (m₂ * C₂)).sub_const π₁).congr_deriv ?_; ring
  have hA' : HasDerivAt A C₀ m₀ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id m₀).mul_const C₀).add_const (m₂ * C₂)
  have hD' : HasDerivAt D (2 * (S m₀ - π₁) * (C₀ - C₁) + 4 * C₀ * π₁) m₀ := by
    refine ((hS'.pow 2).add ((hA'.const_mul 4).mul_const π₁)).congr_deriv ?_; ring
  have hp' := (hS'.add (hD'.sqrt hD_pos.ne')).div_const 2
  refine hp'.congr_deriv ?_
  have hlin : Real.sqrt (D m₀) = 2 * p - (S m₀ - π₁) := by
    dsimp only [p, chemRelaxThreeCompPressure, S, A, D]; ring
  have hq := chemRelaxThreeCompPressure_quad (π₁ := π₁) hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hden_pos : 0 < (m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2 := by
    have hB : 0 < (M - m₀) * C₁ := mul_pos (sub_pos.2 hm₁) hC₁; positivity
  have hkey : p * (p + π₁) * ((m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2) =
      Real.sqrt (D m₀) := by
    rw [hlin]; dsimp only [S]; field_simp [hp.ne', hpπ.ne']
    linear_combination -π₁ * hq - 2 * p * hq
  have hnum : (C₀ - C₁) + (2 * (S m₀ - π₁) * (C₀ - C₁) + 4 * C₀ * π₁) / (2 * Real.sqrt (D m₀)) =
      2 * (C₀ * (p + π₁) - C₁ * p) / Real.sqrt (D m₀) := by
    field_simp [hrt_pos.ne']
    have hlin' : Real.sqrt (D m₀) + (S m₀ - π₁) = 2 * p := by linarith
    linear_combination 2 * (C₀ - C₁) * hlin'
  rw [hnum, ← hkey]; field_simp [hp.ne', hpπ.ne', hden_pos.ne']

/-- Scalar chemical-potential equilibrium residual $f_\mu(m_0) = \mu_1^\infty(m_0) -
g_2^\infty(m_0)$ for a three-component vapor–liquid–inert mixture ($\pi_0 = \pi_2 = 0$,
$\pi_1 \ge 0$). -/
def chemRelaxThreeCompResidual (C₀ C₁ C₂ π₁ pref M m₂ m₀ : ℝ) : ℝ :=
  let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  C₀ * Real.log (p / pref) + C₀ * Real.log (m₀ * C₀ / (m₀ * C₀ + m₂ * C₂)) -
    C₁ * Real.log ((p + π₁) / (pref + π₁))

theorem chemRelaxThreeCompResidual_def (C₀ C₁ C₂ π₁ pref M m₂ m₀ : ℝ) :
    chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂ m₀ =
      let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
      C₀ * Real.log (p / pref) + C₀ * Real.log (m₀ * C₀ / (m₀ * C₀ + m₂ * C₂)) -
        C₁ * Real.log ((p + π₁) / (pref + π₁)) := rfl

/-- Exact agreement between `chemRelaxThreeCompResidual` and the difference
$\mu_1^\infty - g_2^\infty$ of the ideal-gas mixture chemical potential and liquid Gibbs free
energy at the pressure-relaxed equilibrium state. -/
theorem chemRelaxThreeCompResidual_eq_chemPotential_sub_gibbs
    (sg₀ sg₁ sg₂ : StiffenedGasParams) {M m₂ m₀ : ℝ}
    (hπ₀ : sg₀.pi = 0) (hπ₂ : sg₂.pi = 0) (hpref : sg₀.pref = sg₁.pref)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let C₀ := isothermalSoundSpeed sg₀ ^ 2; let C₁ := isothermalSoundSpeed sg₁ ^ 2
    let C₂ := isothermalSoundSpeed sg₂ ^ 2
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ sg₁.pi M m₂ m₀
    let ρ₀ := p / C₀; let ρ₁ := (p + sg₁.pi) / C₁; let ρ₂ := p / C₂
    idealGasMixtureChemPotential sg₀ sg₂ (m₀ / ρ₀) ρ₀ (m₂ / ρ₂) ρ₂ -
        isothermalGibbsFreeEnergy sg₁ ρ₁ =
      chemRelaxThreeCompResidual C₀ C₁ C₂ sg₁.pi sg₀.pref M m₂ m₀ := by
  intro C₀ C₁ C₂ p ρ₀ ρ₁ ρ₂
  have hC₀ : 0 < C₀ := sq_pos_of_pos (isothermalSoundSpeed_pos sg₀)
  have hC₁ : 0 < C₁ := sq_pos_of_pos (isothermalSoundSpeed_pos sg₁)
  have hC₂ : 0 < C₂ := sq_pos_of_pos (isothermalSoundSpeed_pos sg₂)
  have hp : 0 < p := chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hp₀ : isothermalPressure sg₀ ρ₀ = p := by
    rw [isothermalPressure_def, hπ₀, sub_zero]; exact mul_div_cancel₀ p hC₀.ne'
  have hp₁ : isothermalPressure sg₁ ρ₁ = p := by
    rw [isothermalPressure_def]; dsimp only [ρ₁]; rw [mul_div_cancel₀ _ hC₁.ne']; ring
  have hp₂ : isothermalPressure sg₂ ρ₂ = p := by
    rw [isothermalPressure_def, hπ₂, sub_zero]; exact mul_div_cancel₀ p hC₂.ne'
  have hC₀_eq : (sg₀.gamma - 1) * sg₀.cv * sg₀.Tref = C₀ := by
    dsimp only [C₀]; rw [sq_isothermalSoundSpeed]; ring
  have hC₁_eq : (sg₁.gamma - 1) * sg₁.cv * sg₁.Tref = C₁ := by
    dsimp only [C₁]; rw [sq_isothermalSoundSpeed]; ring
  have hα₀p : m₀ / ρ₀ * p = m₀ * C₀ := by dsimp only [ρ₀]; field_simp [hp.ne', hC₀.ne']
  have hα₂p : m₂ / ρ₂ * p = m₂ * C₂ := by dsimp only [ρ₂]; field_simp [hp.ne', hC₂.ne']
  rw [idealGasMixtureChemPotential_def, isothermalGibbsFreeEnergy_def,
    isothermalGibbsFreeEnergy_def, chemRelaxThreeCompResidual_def, hp₀, hp₁, hp₂,
    hπ₀, add_zero, add_zero, ← hpref, hC₀_eq, hC₁_eq, hα₀p, hα₂p]

/-- Unconditional positive derivative formula for the three-component chemical-potential residual
$f_\mu'(m_0) > 0$ on $(0, M)$. -/
theorem hasDerivAt_chemRelaxThreeCompResidual {C₀ C₁ C₂ π₁ pref M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁) (hpref : 0 < pref)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
    HasDerivAt (chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂)
      (C₀ * m₂ * C₂ / (m₀ * (m₀ * C₀ + m₂ * C₂)) +
        (C₀ / p - C₁ / (p + π₁)) ^ 2 /
          ((m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2)) m₀ := by
  dsimp only
  set p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  set dp := (C₀ / p - C₁ / (p + π₁)) /
    ((m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2)
  have hp : 0 < p := chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hpπ : 0 < p + π₁ := by linarith
  have hprefπ : 0 < pref + π₁ := by linarith
  have hp' : HasDerivAt (chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂) dp m₀ :=
    hasDerivAt_chemRelaxThreeCompPressure hC₀ hC₁ hC₂ hπ₁ hm₂ hm₀ hm₁
  have ht1 := ((hp'.div_const pref).log (div_pos hp hpref).ne').const_mul C₀
  have hA_pos : 0 < m₀ * C₀ + m₂ * C₂ := by positivity
  have hnum' : HasDerivAt (fun x ↦ x * C₀) C₀ m₀ := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id m₀).mul_const C₀
  have ht2 := ((hnum'.div (hnum'.add_const (m₂ * C₂)) hA_pos.ne').log
    (div_pos (mul_pos hm₀ hC₀) hA_pos).ne').const_mul C₀
  have ht3 := (((hp'.add_const π₁).div_const (pref + π₁)).log
    (div_pos hpπ hprefπ).ne').const_mul C₁
  refine ((ht1.add ht2).sub ht3).congr_deriv ?_
  have hden_dp : 0 < (m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2 := by
    have hB : 0 < (M - m₀) * C₁ := mul_pos (sub_pos.2 hm₁) hC₁; positivity
  have h1 : C₀ * ((dp / pref) / (p / pref)) -
      C₁ * ((dp / (pref + π₁)) / ((p + π₁) / (pref + π₁))) =
      (C₀ / p - C₁ / (p + π₁)) ^ 2 /
        ((m₀ * C₀ + m₂ * C₂) / p ^ 2 + (M - m₀) * C₁ / (p + π₁) ^ 2) := by
    dsimp only [dp]; field_simp [hpref.ne', hprefπ.ne', hp.ne', hpπ.ne', hden_dp.ne']
  have h2 : C₀ * (((C₀ * (m₀ * C₀ + m₂ * C₂) - m₀ * C₀ * C₀) / (m₀ * C₀ + m₂ * C₂) ^ 2) /
      (m₀ * C₀ / (m₀ * C₀ + m₂ * C₂))) = C₀ * m₂ * C₂ / (m₀ * (m₀ * C₀ + m₂ * C₂)) := by
    field_simp [hm₀.ne', hC₀.ne', hA_pos.ne']; ring
  dsimp only [Pi.div_apply]; linarith

/-- Continuity of the three-component chemical-potential residual $f_\mu$ on $(0, M)$. -/
theorem continuousOn_chemRelaxThreeCompResidual {C₀ C₁ C₂ π₁ pref M m₂ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hpref : 0 < pref) (hm₂ : 0 < m₂) :
    ContinuousOn (chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂) (Ioo 0 M) :=
  fun _ hm₀ ↦
    (hasDerivAt_chemRelaxThreeCompResidual hC₀ hC₁ hC₂ hπ₁ hpref hm₂ hm₀.1 hm₀.2).continuousAt
      |>.continuousWithinAt

/-- Strict monotonicity of the three-component chemical-potential residual $f_\mu$ on $(0, M)$,
holding unconditionally for all positive material and mass parameters and all $\pi_1 \ge 0$. -/
theorem strictMonoOn_chemRelaxThreeCompResidual {C₀ C₁ C₂ π₁ pref M m₂ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hpref : 0 < pref) (hm₂ : 0 < m₂) :
    StrictMonoOn (chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂) (Ioo 0 M) := by
  let f' : ℝ → ℝ := fun x ↦
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ x
    C₀ * m₂ * C₂ / (x * (x * C₀ + m₂ * C₂)) +
      (C₀ / p - C₁ / (p + π₁)) ^ 2 /
        ((x * C₀ + m₂ * C₂) / p ^ 2 + (M - x) * C₁ / (p + π₁) ^ 2)
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioo 0 M)
    (continuousOn_chemRelaxThreeCompResidual hC₀ hC₁ hC₂ hπ₁ hpref hm₂)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx
      exact (hasDerivAt_chemRelaxThreeCompResidual hC₀ hC₁ hC₂ hπ₁ hpref hm₂ hx.1 hx.2)
        |>.hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hp : 0 < chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ x :=
    chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hx.1 hx.2
  have hB : 0 < (M - x) * C₁ := mul_pos (sub_pos.2 hx.2) hC₁
  have hx1 := hx.1
  dsimp only [f']
  have ht1 : 0 < C₀ * m₂ * C₂ / (x * (x * C₀ + m₂ * C₂)) := by positivity
  have ht2 : 0 ≤ (C₀ / chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ x -
      C₁ / (chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ x + π₁)) ^ 2 /
      ((x * C₀ + m₂ * C₂) / chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ x ^ 2 +
        (M - x) * C₁ / (chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ x + π₁) ^ 2) := by positivity
  linarith

/-- Specification of the output $(m_0^\infty, p^\infty, \alpha^\infty, \rho^\infty)$ produced by
the three-component chemical potential relaxation procedure on $[\mathrm{tol}, M - \mathrm{tol}]$,
covering exact equilibrium, condensation with root (i-a), nearly total condensation (i-b),
evaporation with root (ii-a), and nearly total evaporation (ii-b). -/
def IsChemRelaxThreeCompOutput (C₀ C₁ C₂ π₁ pref M m₂ tol m₀Init : ℝ)
    (sol : ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Prop :=
  let m₀Inf := sol.1; let pInf := sol.2.1; let αInf := sol.2.2.1; let ρInf := sol.2.2.2
  let f := chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂
  (0 < pInf) ∧ (∀ k, 0 < ρInf k) ∧ IsSaturated αInf ∧
    (αInf 0 * ρInf 0 = m₀Inf ∧ αInf 1 * ρInf 1 = M - m₀Inf ∧ αInf 2 * ρInf 2 = m₂) ∧
    (C₀ * ρInf 0 = pInf ∧ C₁ * ρInf 1 - π₁ = pInf ∧ C₂ * ρInf 2 = pInf) ∧
    (tol ≤ m₀Inf ∧ m₀Inf ≤ M - tol) ∧
    (f m₀Init = 0 → m₀Inf = m₀Init) ∧
    (0 < f m₀Init → f tol < 0 → tol < m₀Inf ∧ m₀Inf < m₀Init ∧ f m₀Inf = 0) ∧
    (0 < f m₀Init → 0 ≤ f tol → m₀Inf = tol) ∧
    (f m₀Init < 0 → 0 < f (M - tol) → m₀Init < m₀Inf ∧ m₀Inf < M - tol ∧ f m₀Inf = 0) ∧
    (f m₀Init < 0 → f (M - tol) ≤ 0 → m₀Inf = M - tol)

theorem isChemRelaxThreeCompOutput_def (C₀ C₁ C₂ π₁ pref M m₂ tol m₀Init : ℝ)
    (sol : ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    IsChemRelaxThreeCompOutput C₀ C₁ C₂ π₁ pref M m₂ tol m₀Init sol ↔
      let f := chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂
      0 < sol.2.1 ∧ (∀ k, 0 < sol.2.2.2 k) ∧ IsSaturated sol.2.2.1 ∧
        (sol.2.2.1 0 * sol.2.2.2 0 = sol.1 ∧ sol.2.2.1 1 * sol.2.2.2 1 = M - sol.1 ∧
          sol.2.2.1 2 * sol.2.2.2 2 = m₂) ∧
        (C₀ * sol.2.2.2 0 = sol.2.1 ∧ C₁ * sol.2.2.2 1 - π₁ = sol.2.1 ∧
          C₂ * sol.2.2.2 2 = sol.2.1) ∧ (tol ≤ sol.1 ∧ sol.1 ≤ M - tol) ∧
        (f m₀Init = 0 → sol.1 = m₀Init) ∧
        (0 < f m₀Init → f tol < 0 → tol < sol.1 ∧ sol.1 < m₀Init ∧ f sol.1 = 0) ∧
        (0 < f m₀Init → 0 ≤ f tol → sol.1 = tol) ∧
        (f m₀Init < 0 → 0 < f (M - tol) → m₀Init < sol.1 ∧ sol.1 < M - tol ∧ f sol.1 = 0) ∧
        (f m₀Init < 0 → f (M - tol) ≤ 0 → sol.1 = M - tol) := Iff.rfl

private theorem chemRelaxThreeComp_state_of_mass {C₀ C₁ C₂ π₁ M m₂ m₀ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hm₂ : 0 < m₂) (hm₀ : 0 < m₀) (hm₁ : m₀ < M) :
    let p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
    let ρ : Fin 3 → ℝ := ![p / C₀, (p + π₁) / C₁, p / C₂]
    let α : Fin 3 → ℝ := ![m₀ * C₀ / p, (M - m₀) * C₁ / (p + π₁), m₂ * C₂ / p]
    0 < p ∧ (∀ k, 0 < ρ k) ∧ IsSaturated α ∧
      (α 0 * ρ 0 = m₀ ∧ α 1 * ρ 1 = M - m₀ ∧ α 2 * ρ 2 = m₂) ∧
      (C₀ * ρ 0 = p ∧ C₁ * ρ 1 - π₁ = p ∧ C₂ * ρ 2 = p) := by
  dsimp only; set p := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ m₀
  have hp : 0 < p := chemRelaxThreeCompPressure_pos hC₀ hC₁ hC₂ hm₂ hm₀ hm₁
  have hpπ : 0 < p + π₁ := by linarith
  have hsum := chemRelaxThreeCompPressure_sum_alpha hC₀ hC₁ hC₂ hπ₁ hm₂ hm₀ hm₁
  have hα₀ : 0 < m₀ * C₀ / p := by positivity
  have hα₁ : 0 < (M - m₀) * C₁ / (p + π₁) := div_pos (mul_pos (sub_pos.2 hm₁) hC₁) hpπ
  have hα₂ : 0 < m₂ * C₂ / p := by positivity
  refine ⟨hp, fun k ↦ by fin_cases k <;> simp [div_pos hp hC₀, div_pos hpπ hC₁, div_pos hp hC₂],
    (isSaturated_iff _).2 ⟨by simpa [Fin.sum_univ_three] using hsum,
      fun k ↦ by fin_cases k <;> dsimp <;> constructor <;> linarith⟩,
    ⟨by dsimp; field_simp [hp.ne', hC₀.ne'], by dsimp; field_simp [hpπ.ne', hC₁.ne'],
      by dsimp; field_simp [hp.ne', hC₂.ne']⟩,
    ⟨by dsimp; exact mul_div_cancel₀ _ hC₀.ne',
      by dsimp; rw [mul_div_cancel₀ _ hC₁.ne']; ring,
      by dsimp; exact mul_div_cancel₀ _ hC₂.ne'⟩⟩

/-- Existence, uniqueness, and positivity of the equilibrium state produced by the three-component
chemical potential relaxation procedure across all branches. -/
theorem existsUnique_chemRelaxThreeCompEquilibrium
    {C₀ C₁ C₂ π₁ pref M m₂ tol m₀Init : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hπ₁ : 0 ≤ π₁)
    (hpref : 0 < pref) (hm₂ : 0 < m₂) (htol₀ : 0 < tol) (htol₁ : tol < M / 2)
    (hinit₀ : tol ≤ m₀Init) (hinit₁ : m₀Init ≤ M - tol) :
    ∃! sol : ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ),
      IsChemRelaxThreeCompOutput C₀ C₁ C₂ π₁ pref M m₂ tol m₀Init sol := by
  set f := chemRelaxThreeCompResidual C₀ C₁ C₂ π₁ pref M m₂
  have hCont := continuousOn_chemRelaxThreeCompResidual (M := M) hC₀ hC₁ hC₂ hπ₁ hpref hm₂
  have hMono := strictMonoOn_chemRelaxThreeCompResidual (M := M) hC₀ hC₁ hC₂ hπ₁ hpref hm₂
  obtain ⟨mStar, hmStar_lo, hmStar_hi, hEq0, hia, hib, hiia, hiib⟩ :
      ∃ mStar : ℝ, tol ≤ mStar ∧ mStar ≤ M - tol ∧ (f m₀Init = 0 → mStar = m₀Init) ∧
        (0 < f m₀Init → f tol < 0 → tol < mStar ∧ mStar < m₀Init ∧ f mStar = 0) ∧
        (0 < f m₀Init → 0 ≤ f tol → mStar = tol) ∧
        (f m₀Init < 0 → 0 < f (M - tol) → m₀Init < mStar ∧ mStar < M - tol ∧ f mStar = 0) ∧
        (f m₀Init < 0 → f (M - tol) ≤ 0 → mStar = M - tol) := by
    rcases lt_trichotomy (f m₀Init) 0 with hlt | heq | hgt
    · by_cases hhi : 0 < f (M - tol)
      · have hinit_lt : m₀Init < M - tol :=
          lt_of_le_of_ne hinit₁ fun heq' ↦ by rw [heq'] at hlt; linarith
        obtain ⟨m, hm, hm_eq⟩ := intermediate_value_Ioo hinit_lt.le
          (hCont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ⟨hlt, hhi⟩
        exact ⟨m, by linarith [hm.1], hm.2.le, fun h ↦ by linarith, fun h _ ↦ by linarith,
          fun h _ ↦ by linarith, fun _ _ ↦ ⟨hm.1, hm.2, hm_eq⟩, fun _ h ↦ by linarith⟩
      · push Not at hhi
        exact ⟨M - tol, by linarith, le_rfl, fun h ↦ by linarith, fun h _ ↦ by linarith,
          fun h _ ↦ by linarith, fun _ h ↦ by linarith, fun _ _ ↦ rfl⟩
    · exact ⟨m₀Init, hinit₀, hinit₁, fun _ ↦ rfl, fun h _ ↦ by linarith,
        fun h _ ↦ by linarith, fun h _ ↦ by linarith, fun h _ ↦ by linarith⟩
    · by_cases hlo : f tol < 0
      · have htol_lt : tol < m₀Init :=
          lt_of_le_of_ne hinit₀ fun heq' ↦ by rw [← heq'] at hgt; linarith
        obtain ⟨m, hm, hm_eq⟩ := intermediate_value_Ioo htol_lt.le
          (hCont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ⟨hlo, hgt⟩
        exact ⟨m, hm.1.le, by linarith [hm.2], fun h ↦ by linarith,
          fun _ _ ↦ ⟨hm.1, hm.2, hm_eq⟩, fun _ h ↦ by linarith,
          fun h _ ↦ by linarith, fun h _ ↦ by linarith⟩
      · push Not at hlo
        exact ⟨tol, le_rfl, by linarith, fun h ↦ by linarith, fun _ h ↦ by linarith,
          fun _ _ ↦ rfl, fun h _ ↦ by linarith, fun h _ ↦ by linarith⟩
  have hmStar_mem : mStar ∈ Ioo 0 M := ⟨by linarith, by linarith⟩
  set pStar := chemRelaxThreeCompPressure C₀ C₁ C₂ π₁ M m₂ mStar
  let ρStar : Fin 3 → ℝ := ![pStar / C₀, (pStar + π₁) / C₁, pStar / C₂]
  let αStar : Fin 3 → ℝ :=
    ![mStar * C₀ / pStar, (M - mStar) * C₁ / (pStar + π₁), m₂ * C₂ / pStar]
  have hst := chemRelaxThreeComp_state_of_mass hC₀ hC₁ hC₂ hπ₁ hm₂ hmStar_mem.1 hmStar_mem.2
  refine ⟨(mStar, pStar, αStar, ρStar),
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, ⟨hmStar_lo, hmStar_hi⟩,
      hEq0, hia, hib, hiia, hiib⟩, ?_⟩
  rintro ⟨m', p', α', ρ'⟩ ⟨hp', hρ', hα', hmass', hpres', ⟨hm'_lo, hm'_hi⟩,
    hEq0', hia', hib', hiia', hiib'⟩
  have hm'_mem : m' ∈ Ioo 0 M := ⟨by linarith, by linarith⟩
  have hm'_eq : m' = mStar := by
    rcases lt_trichotomy (f m₀Init) 0 with hlt | heq | hgt
    · by_cases hhi : 0 < f (M - tol)
      · exact hMono.injOn hm'_mem hmStar_mem ((hiia' hlt hhi).2.2.trans (hiia hlt hhi).2.2.symm)
      · push Not at hhi; exact (hiib' hlt hhi).trans (hiib hlt hhi).symm
    · exact (hEq0' heq).trans (hEq0 heq).symm
    · by_cases hlo : f tol < 0
      · exact hMono.injOn hm'_mem hmStar_mem ((hia' hgt hlo).2.2.trans (hia hgt hlo).2.2.symm)
      · push Not at hlo; exact (hib' hgt hlo).trans (hib hgt hlo).symm
  subst hm'_eq
  have hρ'₀ : ρ' 0 = p' / C₀ := eq_div_of_mul_eq hC₀.ne' (by linarith [hpres'.1])
  have hρ'₁ : ρ' 1 = (p' + π₁) / C₁ := eq_div_of_mul_eq hC₁.ne' (by linarith [hpres'.2.1])
  have hρ'₂ : ρ' 2 = p' / C₂ := eq_div_of_mul_eq hC₂.ne' (by linarith [hpres'.2.2])
  have hp'π : 0 < p' + π₁ := by linarith
  dsimp only at hmass'
  have hα'₀ : α' 0 = m' * C₀ / p' := by
    have h1 := hmass'.1; rw [hρ'₀] at h1; field_simp [hp'.ne', hC₀.ne'] at h1 ⊢; linarith
  have hα'₁ : α' 1 = (M - m') * C₁ / (p' + π₁) := by
    have h1 := hmass'.2.1; rw [hρ'₁] at h1; field_simp [hp'π.ne', hC₁.ne'] at h1 ⊢; linarith
  have hα'₂ : α' 2 = m₂ * C₂ / p' := by
    have h1 := hmass'.2.2; rw [hρ'₂] at h1; field_simp [hp'.ne', hC₂.ne'] at h1 ⊢; linarith
  have hp'_eq : p' = pStar :=
    chemRelaxThreeCompPressure_eq_of_sum_alpha hC₀ hC₁ hC₂ hπ₁ hm₂ hmStar_mem.1 hmStar_mem.2 hp'
      (by rw [← hα'₀, ← hα'₁, ← hα'₂]; simpa [Fin.sum_univ_three] using hα'.1)
  subst hp'_eq
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · ext k; fin_cases k <;> simp [αStar, hα'₀, hα'₁, hα'₂]
  · ext k; fin_cases k <;> simp [ρStar, hρ'₀, hρ'₁, hρ'₂]

end ChemRelaxThreeComp

/-! ### Section 5.2: Isentropic pressure relaxation (Algorithm 5.5) -/

section IsentropicPressureRelaxation

/-- Overdetermination of simultaneous pressure–temperature relaxation for two isentropic ideal
gases with distinct adiabatic exponents $\gamma_1 \ne \gamma_2$: the equilibrium conditions
$A_1 \rho_1^{\gamma_1} = A_2 \rho_2^{\gamma_2}$ and
$B_1 \rho_1^{\gamma_1 - 1} = B_2 \rho_2^{\gamma_2 - 1}$ uniquely determine
$(\rho_1^\infty, \rho_2^\infty)$ independently of initial states, violating saturation for
generic initial data. -/
theorem isentropic_pT_relax_overdetermined {A₁ A₂ B₁ B₂ γ₁ γ₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hγne : γ₁ ≠ γ₂) :
    (∀ ρ₁ ρ₂, 0 < ρ₁ → 0 < ρ₂ →
      A₁ * ρ₁ ^ γ₁ = A₂ * ρ₂ ^ γ₂ → B₁ * ρ₁ ^ (γ₁ - 1) = B₂ * ρ₂ ^ (γ₂ - 1) →
      ρ₁ ^ (γ₂ - γ₁) = (A₂ / A₁) ^ (γ₂ - 1) * (B₁ / B₂) ^ γ₂ ∧
        ρ₂ = (A₁ * B₂) / (A₂ * B₁) * ρ₁) ∧
    (∃ ρ₁Star ρ₂Star : ℝ, 0 < ρ₁Star ∧ 0 < ρ₂Star ∧
      (∀ ρ₁ ρ₂, 0 < ρ₁ → 0 < ρ₂ →
        A₁ * ρ₁ ^ γ₁ = A₂ * ρ₂ ^ γ₂ → B₁ * ρ₁ ^ (γ₁ - 1) = B₂ * ρ₂ ^ (γ₂ - 1) →
        ρ₁ = ρ₁Star ∧ ρ₂ = ρ₂Star) ∧
      ∃ α₀ ρ₀ : Fin 2 → ℝ, IsSaturated α₀ ∧ (∀ k, 0 < ρ₀ k) ∧
        ¬∃ αInf ρInf : Fin 2 → ℝ, IsSaturated αInf ∧ (∀ k, 0 < ρInf k) ∧
          (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧
          A₁ * ρInf 0 ^ γ₁ = A₂ * ρInf 1 ^ γ₂ ∧
          B₁ * ρInf 0 ^ (γ₁ - 1) = B₂ * ρInf 1 ^ (γ₂ - 1)) := by
  have hrel : ∀ ρ₁ ρ₂, 0 < ρ₁ → 0 < ρ₂ →
      A₁ * ρ₁ ^ γ₁ = A₂ * ρ₂ ^ γ₂ → B₁ * ρ₁ ^ (γ₁ - 1) = B₂ * ρ₂ ^ (γ₂ - 1) →
      ρ₁ ^ (γ₂ - γ₁) = (A₂ / A₁) ^ (γ₂ - 1) * (B₁ / B₂) ^ γ₂ ∧
        ρ₂ = (A₁ * B₂) / (A₂ * B₁) * ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hρ₂ hp hT
    have hlogp : Real.log A₁ + γ₁ * Real.log ρ₁ = Real.log A₂ + γ₂ * Real.log ρ₂ := by
      have h := congr_arg Real.log hp
      rwa [Real.log_mul hA₁.ne' (Real.rpow_pos_of_pos hρ₁ _).ne',
        Real.log_mul hA₂.ne' (Real.rpow_pos_of_pos hρ₂ _).ne',
        Real.log_rpow hρ₁, Real.log_rpow hρ₂] at h
    have hlogT : Real.log B₁ + (γ₁ - 1) * Real.log ρ₁ = Real.log B₂ + (γ₂ - 1) * Real.log ρ₂ := by
      have h := congr_arg Real.log hT
      rwa [Real.log_mul hB₁.ne' (Real.rpow_pos_of_pos hρ₁ _).ne',
        Real.log_mul hB₂.ne' (Real.rpow_pos_of_pos hρ₂ _).ne',
        Real.log_rpow hρ₁, Real.log_rpow hρ₂] at h
    have hpow : ρ₁ ^ (γ₂ - γ₁) = (A₂ / A₁) ^ (γ₂ - 1) * (B₁ / B₂) ^ γ₂ := by
      apply Real.log_injOn_pos (Real.rpow_pos_of_pos hρ₁ _)
        (show 0 < (A₂ / A₁) ^ (γ₂ - 1) * (B₁ / B₂) ^ γ₂ by positivity)
      rw [Real.log_rpow hρ₁, Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow (by positivity),
        Real.log_div hA₂.ne' hA₁.ne', Real.log_div hB₁.ne' hB₂.ne']
      linear_combination (γ₂ - 1) * hlogp - γ₂ * hlogT
    refine ⟨hpow, Real.log_injOn_pos hρ₂ (show 0 < A₁ * B₂ / (A₂ * B₁) * ρ₁ by positivity) ?_⟩
    rw [Real.log_mul (by positivity) hρ₁.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul hA₁.ne' hB₂.ne', Real.log_mul hA₂.ne' hB₁.ne']
    linear_combination hlogT - hlogp
  refine ⟨hrel, ?_⟩
  set c := ((A₂ / A₁) ^ (γ₂ - 1) * (B₁ / B₂) ^ γ₂) ^ (1 / (γ₂ - γ₁))
  have hc : 0 < c := by positivity
  set d := (A₁ * B₂) / (A₂ * B₁) * c
  have hd : 0 < d := by positivity
  have huniq : ∀ ρ₁ ρ₂, 0 < ρ₁ → 0 < ρ₂ →
      A₁ * ρ₁ ^ γ₁ = A₂ * ρ₂ ^ γ₂ → B₁ * ρ₁ ^ (γ₁ - 1) = B₂ * ρ₂ ^ (γ₂ - 1) →
      ρ₁ = c ∧ ρ₂ = d := by
    intro ρ₁ ρ₂ hρ₁ hρ₂ hp hT
    obtain ⟨hpow, hρ₂eq⟩ := hrel ρ₁ ρ₂ hρ₁ hρ₂ hp hT
    have hρ₁eq : ρ₁ = c := by
      calc ρ₁ = (ρ₁ ^ (γ₂ - γ₁)) ^ (1 / (γ₂ - γ₁)) := by
            rw [← Real.rpow_mul hρ₁.le, mul_one_div_cancel (sub_ne_zero.2 hγne.symm), Real.rpow_one]
        _ = c := by rw [hpow]
    exact ⟨hρ₁eq, by rw [hρ₂eq, hρ₁eq]⟩
  refine ⟨c, d, hc, hd, huniq, ![1 / 2, 1 / 2], ![2 * c, 2 * d],
    (isSaturated_iff _).2 ⟨by simp [Fin.sum_univ_two]; norm_num,
      fun k ↦ by fin_cases k <;> simp <;> norm_num⟩,
    fun k ↦ by fin_cases k <;> simp [hc, hd], ?_⟩
  rintro ⟨αInf, ρInf, hαInf, hρInf, hmass, hp, hT⟩
  obtain ⟨h0, _⟩ := huniq (ρInf 0) (ρInf 1) (hρInf 0) (hρInf 1) hp hT
  have hm := hmass 0; simp only [Matrix.cons_val_zero, h0] at hm
  have hα0 : αInf 0 = 1 := mul_right_cancel₀ hc.ne' (by linarith)
  linarith [(hαInf.2 0).2]

/-- Witness to the exponent sign in Section 5.2 (`baer-nunziato-barotrop-arXiv-v1.tex`, line 3311):
for $A_1 = 1, A_2 = 4, B_1 = 1, B_2 = 2, \gamma_1 = 2, \gamma_2 = 3$ and positive densities
$\rho_1 = 2, \rho_2 = 1$ satisfying both pressure and temperature equilibrium,
$\rho_1^{\gamma_1 - \gamma_2} = 1/2 \ne 2 = (A_2 / A_1)^{\gamma_2 - 1} (B_1 / B_2)^{\gamma_2}$. -/
theorem isentropic_pT_relax_printed_exponent_ne :
    let A₁ : ℝ := 1; let A₂ : ℝ := 4; let B₁ : ℝ := 1; let B₂ : ℝ := 2
    let γ₁ : ℝ := 2; let γ₂ : ℝ := 3; let ρ₁ : ℝ := 2; let ρ₂ : ℝ := 1
    0 < A₁ ∧ 0 < A₂ ∧ 0 < B₁ ∧ 0 < B₂ ∧ 1 < γ₁ ∧ 1 < γ₂ ∧ γ₁ ≠ γ₂ ∧
      0 < ρ₁ ∧ 0 < ρ₂ ∧
      A₁ * ρ₁ ^ γ₁ = A₂ * ρ₂ ^ γ₂ ∧
      B₁ * ρ₁ ^ (γ₁ - 1) = B₂ * ρ₂ ^ (γ₂ - 1) ∧
      ρ₁ ^ (γ₁ - γ₂) ≠ (A₂ / A₁) ^ (γ₂ - 1) * (B₁ / B₂) ^ γ₂ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · have h1 : (2 : ℝ) ^ ((2 : ℝ) - 3) = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [show (2 : ℝ) - 3 = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have h2 : ((4 : ℝ) / 1) ^ ((3 : ℝ) - 1) = (4 : ℝ) ^ (2 : ℕ) := by
      rw [div_one, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : ((1 : ℝ) / 2) ^ (3 : ℝ) = ((1 : ℝ) / 2) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2, h3]; norm_num

/-- Equilibrium volume fraction $\alpha_k^\infty(\alpha_0)$ of component $k$ expressed as a
function of the first component's volume fraction $\alpha_0$ in isentropic stiffened-gas pressure
relaxation. -/
def isentropicAlphaK {K : ℕ} (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ) (k : Fin K) (α : ℝ) : ℝ :=
  ((A k * (α₀ k * ρ₀ k) ^ γ k * α ^ γ ⟨0, by omega⟩) /
    (A ⟨0, by omega⟩ * (α₀ ⟨0, by omega⟩ * ρ₀ ⟨0, by omega⟩) ^ γ ⟨0, by omega⟩ +
      (π k - π ⟨0, by omega⟩) * α ^ γ ⟨0, by omega⟩)) ^ (1 / γ k)

theorem isentropicAlphaK_def {K : ℕ} (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ) (k : Fin K)
    (α : ℝ) : isentropicAlphaK hK A γ π α₀ ρ₀ k α =
      ((A k * (α₀ k * ρ₀ k) ^ γ k * α ^ γ ⟨0, by omega⟩) /
        (A ⟨0, by omega⟩ * (α₀ ⟨0, by omega⟩ * ρ₀ ⟨0, by omega⟩) ^ γ ⟨0, by omega⟩ +
          (π k - π ⟨0, by omega⟩) * α ^ γ ⟨0, by omega⟩)) ^ (1 / γ k) := rfl

/-- Scalar saturation residual $F(\alpha_0)$ for isentropic stiffened-gas pressure relaxation
with $K \ge 2$ components ordered so that $\pi_0 = \min_k \pi_k$. -/
def isentropicPressureResidual (K : ℕ) (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ) (α : ℝ) : ℝ :=
  α + (∑ k ∈ Finset.univ.filter (· ≠ ⟨0, by omega⟩), isentropicAlphaK hK A γ π α₀ ρ₀ k α) - 1

theorem isentropicPressureResidual_def (K : ℕ) (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ) (α : ℝ) :
    isentropicPressureResidual K hK A γ π α₀ ρ₀ α =
      α + (∑ k ∈ Finset.univ.filter (· ≠ ⟨0, by omega⟩),
        isentropicAlphaK hK A γ π α₀ ρ₀ k α) - 1 := rfl

/-- At $\alpha_0 = 0$, the isentropic pressure-relaxation residual evaluates to $-1 < 0$. -/
theorem isentropicPressureResidual_zero {K : ℕ} (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ)
    (hγ : ∀ k, 1 < γ k) : isentropicPressureResidual K hK A γ π α₀ ρ₀ 0 = -1 := by
  rw [isentropicPressureResidual_def]
  have hγ0 : (0 : ℝ) < γ ⟨0, by omega⟩ := zero_lt_one.trans (hγ ⟨0, by omega⟩)
  have hsum : (∑ k ∈ Finset.univ.filter (· ≠ ⟨0, by omega⟩),
      isentropicAlphaK hK A γ π α₀ ρ₀ k 0) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [isentropicAlphaK_def, Real.zero_rpow hγ0.ne', mul_zero, zero_div,
      Real.zero_rpow (one_div_pos.2 (zero_lt_one.trans (hγ k))).ne']
  rw [hsum]; ring

/-- At $\alpha_0 = 1$, the isentropic pressure-relaxation residual is strictly positive. -/
theorem isentropicPressureResidual_one_pos {K : ℕ} (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ)
    (hα₀ : IsSaturated α₀) (hA : ∀ k, 0 < A k) (hρ₀ : ∀ k, 0 < ρ₀ k)
    (hπmin : ∀ k, π ⟨0, by omega⟩ ≤ π k) :
    0 < isentropicPressureResidual K hK A γ π α₀ ρ₀ 1 := by
  rw [isentropicPressureResidual_def, add_sub_cancel_left]
  set k0 : Fin K := ⟨0, by omega⟩
  have hmem : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.filter (· ≠ k0) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ by
      have hval : (1 : ℕ) = 0 := congr_arg Fin.val h; omega⟩
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨1, by omega⟩, hmem⟩
  rw [isentropicAlphaK_def, Real.one_rpow, mul_one, mul_one]
  have hnum : 0 < A k * (α₀ k * ρ₀ k) ^ γ k :=
    mul_pos (hA k) (Real.rpow_pos_of_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) _)
  have hden : 0 < A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 + (π k - π k0) :=
    add_pos_of_pos_of_nonneg (mul_pos (hA k0) (Real.rpow_pos_of_pos
      (mul_pos (hα₀.2 k0).1 (hρ₀ k0)) _)) (sub_nonneg.2 (hπmin k))
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

/-- Continuity of the isentropic pressure-relaxation residual $F$ on $[0, 1]$. -/
theorem continuousOn_isentropicPressureResidual {K : ℕ} (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ)
    (hα₀ : IsSaturated α₀) (hA : ∀ k, 0 < A k) (hγ : ∀ k, 1 < γ k) (hρ₀ : ∀ k, 0 < ρ₀ k)
    (hπmin : ∀ k, π ⟨0, by omega⟩ ≤ π k) :
    ContinuousOn (isentropicPressureResidual K hK A γ π α₀ ρ₀) (Icc 0 1) := by
  set k0 : Fin K := ⟨0, by omega⟩
  have hd0 : 0 < A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 :=
    mul_pos (hA k0) (Real.rpow_pos_of_pos (mul_pos (hα₀.2 k0).1 (hρ₀ k0)) _)
  have hrpow0 : ContinuousOn (fun α : ℝ ↦ α ^ γ k0) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans (hγ k0)).le
  refine (continuousOn_id.add (continuousOn_finsetSum _ fun k _ ↦ ?_)).sub continuousOn_const
  refine ((continuousOn_const.mul hrpow0).div
    (continuousOn_const.add (continuousOn_const.mul hrpow0)) fun α hα ↦ ?_).rpow_const
    fun _ _ ↦ Or.inr (one_div_pos.2 (zero_lt_one.trans (hγ k))).le
  have hnn : 0 ≤ (π k - π k0) * α ^ γ k0 :=
    mul_nonneg (sub_nonneg.2 (hπmin k)) (Real.rpow_nonneg hα.1 _)
  exact ne_of_gt (add_pos_of_pos_of_nonneg hd0 hnn)

/-- Strict monotonicity of the isentropic pressure-relaxation residual $F$ on $[0, 1]$. -/
theorem strictMonoOn_isentropicPressureResidual {K : ℕ} (hK : 2 ≤ K) (A γ π α₀ ρ₀ : Fin K → ℝ)
    (hα₀ : IsSaturated α₀) (hA : ∀ k, 0 < A k) (hγ : ∀ k, 1 < γ k) (hρ₀ : ∀ k, 0 < ρ₀ k)
    (hπmin : ∀ k, π ⟨0, by omega⟩ ≤ π k) :
    StrictMonoOn (isentropicPressureResidual K hK A γ π α₀ ρ₀) (Icc 0 1) := by
  set k0 : Fin K := ⟨0, by omega⟩
  have hd0 : 0 < A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 :=
    mul_pos (hA k0) (Real.rpow_pos_of_pos (mul_pos (hα₀.2 k0).1 (hρ₀ k0)) _)
  intro x hx y hy hxy
  rw [isentropicPressureResidual_def, isentropicPressureResidual_def]
  have hxpow : x ^ γ k0 < y ^ γ k0 := Real.rpow_lt_rpow hx.1 hxy (zero_lt_one.trans (hγ k0))
  have hsum_le : (∑ k ∈ Finset.univ.filter (· ≠ k0), isentropicAlphaK hK A γ π α₀ ρ₀ k x) ≤
      ∑ k ∈ Finset.univ.filter (· ≠ k0), isentropicAlphaK hK A γ π α₀ ρ₀ k y := by
    refine Finset.sum_le_sum fun k _ ↦ le_of_lt ?_
    rw [isentropicAlphaK_def, isentropicAlphaK_def]
    set ck := A k * (α₀ k * ρ₀ k) ^ γ k; set d0 := A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0
    set dk := π k - π k0
    have hck : 0 < ck := mul_pos (hA k) (Real.rpow_pos_of_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) _)
    have hdk : 0 ≤ dk := sub_nonneg.2 (hπmin k)
    have hdx : 0 < d0 + dk * x ^ γ k0 :=
      add_pos_of_pos_of_nonneg hd0 (mul_nonneg hdk (Real.rpow_nonneg hx.1 _))
    have hdy : 0 < d0 + dk * y ^ γ k0 :=
      add_pos_of_pos_of_nonneg hd0 (mul_nonneg hdk (Real.rpow_nonneg hy.1 _))
    have hq_lt : ck * x ^ γ k0 / (d0 + dk * x ^ γ k0) < ck * y ^ γ k0 / (d0 + dk * y ^ γ k0) := by
      rw [div_lt_div_iff₀ hdx hdy]
      have hpos : 0 < ck * d0 * (y ^ γ k0 - x ^ γ k0) :=
        mul_pos (mul_pos hck hd0) (sub_pos.2 hxpow)
      nlinarith
    exact Real.rpow_lt_rpow (div_nonneg (mul_nonneg hck.le (Real.rpow_nonneg hx.1 _)) hdx.le)
      hq_lt (one_div_pos.2 (zero_lt_one.trans (hγ k)))
  linarith

/-- Admissible isentropic stiffened-gas pressure equilibrium for $K$ components: positive phasic
densities, saturated volume fractions, phasic mass conservation, and uniform pressure
$A_k (\rho_k^\infty)^{\gamma_k} - \pi_k = p^\infty$. -/
def IsIsentropicPressureEquilibrium (K : ℕ) (A γ π α₀ ρ₀ : Fin K → ℝ)
    (pInf : ℝ) (αInf ρInf : Fin K → ℝ) : Prop :=
  (∀ k, 0 < ρInf k) ∧ IsSaturated αInf ∧
    (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧ (∀ k, A k * ρInf k ^ γ k - π k = pInf)

theorem isIsentropicPressureEquilibrium_def (K : ℕ) (A γ π α₀ ρ₀ : Fin K → ℝ)
    (pInf : ℝ) (αInf ρInf : Fin K → ℝ) :
    IsIsentropicPressureEquilibrium K A γ π α₀ ρ₀ pInf αInf ρInf ↔
      (∀ k, 0 < ρInf k) ∧ IsSaturated αInf ∧
        (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧ (∀ k, A k * ρInf k ^ γ k - π k = pInf) := Iff.rfl

private theorem sum_fin_split_zero {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ) :
    ∑ k : Fin K, g k = g ⟨0, by omega⟩ + ∑ k ∈ Finset.univ.filter (· ≠ ⟨0, by omega⟩), g k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
  congr 1; apply Finset.sum_congr
  · ext k; simp [Finset.mem_erase, Finset.mem_filter]
  · intro _ _; rfl

/-- Existence, uniqueness, and sharp min–max pressure bounds for isentropic stiffened-gas
pressure relaxation with $K \ge 2$ components ordered so that $\pi_0 = \min_k \pi_k$. -/
theorem existsUnique_isentropicPressureEquilibrium (K : ℕ) (hK : 2 ≤ K)
    (A γ π α₀ ρ₀ : Fin K → ℝ) (hα₀ : IsSaturated α₀)
    (hA : ∀ k, 0 < A k) (hγ : ∀ k, 1 < γ k) (hρ₀ : ∀ k, 0 < ρ₀ k)
    (hπmin : ∀ k, π ⟨0, by omega⟩ ≤ π k) :
    ∃! sol : ℝ × (Fin K → ℝ) × (Fin K → ℝ),
      IsIsentropicPressureEquilibrium K A γ π α₀ ρ₀ sol.1 sol.2.1 sol.2.2 ∧
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ A k * ρ₀ k ^ γ k - π k) ≤
        sol.1 ∧
      sol.1 ≤
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ A k * ρ₀ k ^ γ k - π k) := by
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set k0 : Fin K := ⟨0, by omega⟩
  have hCont := continuousOn_isentropicPressureResidual hK A γ π α₀ ρ₀ hα₀ hA hγ hρ₀ hπmin
  have hMono := strictMonoOn_isentropicPressureResidual hK A γ π α₀ ρ₀ hα₀ hA hγ hρ₀ hπmin
  have hF0 : isentropicPressureResidual K hK A γ π α₀ ρ₀ 0 < 0 := by
    rw [isentropicPressureResidual_zero hK A γ π α₀ ρ₀ hγ]; norm_num
  have hF1 := isentropicPressureResidual_one_pos hK A γ π α₀ ρ₀ hα₀ hA hρ₀ hπmin
  obtain ⟨a0, ha0_mem, ha0_root⟩ :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hCont ⟨hF0, hF1⟩
  have ha0_pos : 0 < a0 := ha0_mem.1
  let αInf : Fin K → ℝ := fun k ↦ if k = k0 then a0 else isentropicAlphaK hK A γ π α₀ ρ₀ k a0
  let ρInf : Fin K → ℝ := fun k ↦ (α₀ k * ρ₀ k) / αInf k
  let pInf : ℝ := A k0 * (α₀ k0 * ρ₀ k0 / a0) ^ γ k0 - π k0
  have hαInf_pos : ∀ k, 0 < αInf k := fun k ↦ by
    dsimp only [αInf]; split_ifs
    · exact ha0_pos
    · rw [isentropicAlphaK_def]
      have hnum : 0 < A k * (α₀ k * ρ₀ k) ^ γ k * a0 ^ γ k0 :=
        mul_pos (mul_pos (hA k) (Real.rpow_pos_of_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) _))
          (Real.rpow_pos_of_pos ha0_pos _)
      have hden : 0 < A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 + (π k - π k0) * a0 ^ γ k0 :=
        add_pos_of_pos_of_nonneg (mul_pos (hA k0) (Real.rpow_pos_of_pos
          (mul_pos (hα₀.2 k0).1 (hρ₀ k0)) _))
          (mul_nonneg (sub_nonneg.2 (hπmin k)) (Real.rpow_nonneg ha0_pos.le _))
      exact Real.rpow_pos_of_pos (div_pos hnum hden) _
  have hαInf_sum : ∑ k : Fin K, αInf k = 1 := by
    rw [sum_fin_split_zero hK αInf]
    have h0 : αInf k0 = a0 := by simp [αInf]
    have hrest : ∑ k ∈ Finset.univ.filter (· ≠ k0), αInf k =
        ∑ k ∈ Finset.univ.filter (· ≠ k0), isentropicAlphaK hK A γ π α₀ ρ₀ k a0 :=
      Finset.sum_congr rfl fun k hk ↦ by simp [αInf, (Finset.mem_filter.1 hk).2]
    rw [h0, hrest]; exact sub_eq_zero.1 ha0_root
  have hαInf_lt : ∀ k, αInf k < 1 := fun k ↦ by
    obtain ⟨j, hj⟩ : ∃ j : Fin K, j ≠ k := by
      by_cases hk0 : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have hval : (1 : ℕ) = k.val := congr_arg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hk0 (congr_arg Fin.val h).symm⟩
    have h2 := Finset.add_le_sum (fun i _ ↦ (hαInf_pos i).le) (Finset.mem_univ k)
      (Finset.mem_univ j) hj.symm
    linarith [hαInf_pos j]
  have hρInf_pos : ∀ k, 0 < ρInf k :=
    fun k ↦ div_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) (hαInf_pos k)
  have hpres : ∀ k, A k * ρInf k ^ γ k - π k = pInf := fun k ↦ by
    by_cases hk : k = k0
    · subst hk; simp [ρInf, αInf, pInf]
    · have hαk : αInf k = isentropicAlphaK hK A γ π α₀ ρ₀ k a0 := by simp [αInf, hk]
      have hmk : 0 < α₀ k * ρ₀ k := mul_pos (hα₀.2 k).1 (hρ₀ k)
      have hm0 : 0 < α₀ k0 * ρ₀ k0 := mul_pos (hα₀.2 k0).1 (hρ₀ k0)
      have hnum_pos : 0 < A k * (α₀ k * ρ₀ k) ^ γ k * a0 ^ γ k0 :=
        mul_pos (mul_pos (hA k) (Real.rpow_pos_of_pos hmk _)) (Real.rpow_pos_of_pos ha0_pos _)
      have hden : 0 < A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 + (π k - π k0) * a0 ^ γ k0 :=
        add_pos_of_pos_of_nonneg (mul_pos (hA k0) (Real.rpow_pos_of_pos hm0 _))
          (mul_nonneg (sub_nonneg.2 (hπmin k)) (Real.rpow_nonneg ha0_pos.le _))
      have hpow : αInf k ^ γ k = (A k * (α₀ k * ρ₀ k) ^ γ k * a0 ^ γ k0) /
          (A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 + (π k - π k0) * a0 ^ γ k0) := by
        rw [hαk, isentropicAlphaK_def, ← Real.rpow_mul (div_nonneg hnum_pos.le hden.le),
          one_div_mul_cancel (zero_lt_one.trans (hγ k)).ne', Real.rpow_one]
      rw [show ρInf k ^ γ k = (α₀ k * ρ₀ k) ^ γ k / αInf k ^ γ k from
        Real.div_rpow hmk.le (hαInf_pos k).le (γ k), hpow]
      dsimp only [pInf]; rw [Real.div_rpow hm0.le ha0_pos.le (γ k0)]
      have h1 : A k * (α₀ k * ρ₀ k) ^ γ k ≠ 0 := (mul_pos (hA k) (Real.rpow_pos_of_pos hmk _)).ne'
      have h2 : a0 ^ γ k0 ≠ 0 := (Real.rpow_pos_of_pos ha0_pos _).ne'
      field_simp [(hA k).ne', h1, h2, hden.ne']; ring
  have hEq : IsIsentropicPressureEquilibrium K A γ π α₀ ρ₀ pInf αInf ρInf :=
    ⟨hρInf_pos, (isSaturated_iff αInf).2 ⟨hαInf_sum, fun k ↦ ⟨hαInf_pos k, hαInf_lt k⟩⟩,
      fun k ↦ mul_div_cancel₀ _ (hαInf_pos k).ne', hpres⟩
  have hbounds : ∀ p' α' ρ', IsIsentropicPressureEquilibrium K A γ π α₀ ρ₀ p' α' ρ' →
      Finset.univ.inf' hK_ne (fun k ↦ A k * ρ₀ k ^ γ k - π k) ≤ p' ∧
        p' ≤ Finset.univ.sup' hK_ne (fun k ↦ A k * ρ₀ k ^ γ k - π k) := by
    intro p' α' ρ' ⟨hρ', hα', hmass', hpres'⟩
    constructor
    · by_contra hlt; push Not at hlt
      have hα_lt : ∀ k : Fin K, α₀ k < α' k := fun k ↦ by
        have hpk := lt_of_lt_of_le hlt (Finset.inf'_le (fun j ↦ A j * ρ₀ j ^ γ j - π j)
          (Finset.mem_univ k))
        have hrpow_lt : ρ' k ^ γ k < ρ₀ k ^ γ k := by
          have := hpres' k; have := hA k; nlinarith
        have hρ_lt : ρ' k < ρ₀ k := lt_of_not_ge fun hge ↦
          not_le.2 hrpow_lt (Real.rpow_le_rpow (hρ₀ k).le hge (zero_lt_one.trans (hγ k)).le)
        exact lt_of_not_ge fun hle ↦
          not_lt.2 (by linarith [hmass' k] : α₀ k * ρ₀ k ≤ α' k * ρ' k)
            (mul_lt_mul' hle hρ_lt (hρ' k).le (hα₀.2 k).1)
      linarith [Finset.sum_lt_sum_of_nonempty hK_ne fun k _ ↦ hα_lt k, hα₀.1, hα'.1]
    · by_contra hgt; push Not at hgt
      have hα_gt : ∀ k : Fin K, α' k < α₀ k := fun k ↦ by
        have hpk := lt_of_le_of_lt (Finset.le_sup' (fun j ↦ A j * ρ₀ j ^ γ j - π j)
          (Finset.mem_univ k)) hgt
        have hrpow_gt : ρ₀ k ^ γ k < ρ' k ^ γ k := by
          have := hpres' k; have := hA k; nlinarith
        have hρ_gt : ρ₀ k < ρ' k := lt_of_not_ge fun hle ↦
          not_le.2 hrpow_gt (Real.rpow_le_rpow (hρ' k).le hle (zero_lt_one.trans (hγ k)).le)
        exact lt_of_not_ge fun hle ↦
          not_lt.2 (by linarith [hmass' k] : α' k * ρ' k ≤ α₀ k * ρ₀ k)
            (mul_lt_mul' hle hρ_gt (hρ₀ k).le (hα'.2 k).1)
      linarith [Finset.sum_lt_sum_of_nonempty hK_ne fun k _ ↦ hα_gt k, hα₀.1, hα'.1]
  refine ⟨⟨pInf, αInf, ρInf⟩, ⟨hEq, hbounds pInf αInf ρInf hEq⟩, ?_⟩
  rintro ⟨p', α', ρ'⟩ ⟨⟨hρ', hα', hmass', hpres'⟩, _⟩
  have hα'_k : ∀ k, k ≠ k0 → α' k = isentropicAlphaK hK A γ π α₀ ρ₀ k (α' k0) := fun k _ ↦ by
    have hmk : 0 < α₀ k * ρ₀ k := mul_pos (hα₀.2 k).1 (hρ₀ k)
    have hm0 : 0 < α₀ k0 * ρ₀ k0 := mul_pos (hα₀.2 k0).1 (hρ₀ k0)
    have hα0p : 0 < α' k0 := (hα'.2 k0).1; have hαkp : 0 < α' k := (hα'.2 k).1
    have hρk_eq : ρ' k = (α₀ k * ρ₀ k) / α' k := eq_div_of_mul_eq hαkp.ne' (by linarith [hmass' k])
    have hρ0_eq : ρ' k0 = (α₀ k0 * ρ₀ k0) / α' k0 :=
      eq_div_of_mul_eq hα0p.ne' (by linarith [hmass' k0])
    have heq_p : A k * (α₀ k * ρ₀ k) ^ γ k / α' k ^ γ k - π k =
        A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 / α' k0 ^ γ k0 - π k0 := by
      have h1 := (hpres' k).trans (hpres' k0).symm
      dsimp only at h1
      rw [hρk_eq, hρ0_eq, Real.div_rpow hmk.le hαkp.le, Real.div_rpow hm0.le hα0p.le] at h1
      simpa [mul_div_assoc] using h1
    have hden : 0 < A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 + (π k - π k0) * α' k0 ^ γ k0 :=
      add_pos_of_pos_of_nonneg (mul_pos (hA k0) (Real.rpow_pos_of_pos hm0 _))
        (mul_nonneg (sub_nonneg.2 (hπmin k)) (Real.rpow_nonneg hα0p.le _))
    have hpow_eq : α' k ^ γ k = (A k * (α₀ k * ρ₀ k) ^ γ k * α' k0 ^ γ k0) /
        (A k0 * (α₀ k0 * ρ₀ k0) ^ γ k0 + (π k - π k0) * α' k0 ^ γ k0) := by
      have h1 : α' k ^ γ k ≠ 0 := (Real.rpow_pos_of_pos hαkp _).ne'
      have h2 : α' k0 ^ γ k0 ≠ 0 := (Real.rpow_pos_of_pos hα0p _).ne'
      field_simp [h1, h2] at heq_p
      exact eq_div_of_mul_eq hden.ne' (by linear_combination -heq_p)
    rw [isentropicAlphaK_def, ← hpow_eq, ← Real.rpow_mul hαkp.le,
      mul_one_div_cancel (zero_lt_one.trans (hγ k)).ne', Real.rpow_one]
  have hF' : isentropicPressureResidual K hK A γ π α₀ ρ₀ (α' k0) = 0 := by
    rw [isentropicPressureResidual_def, sub_eq_zero]
    have hrest : ∑ k ∈ Finset.univ.filter (· ≠ k0), α' k =
        ∑ k ∈ Finset.univ.filter (· ≠ k0), isentropicAlphaK hK A γ π α₀ ρ₀ k (α' k0) :=
      Finset.sum_congr rfl fun k hk ↦ hα'_k k (Finset.mem_filter.1 hk).2
    rw [← hrest, ← sum_fin_split_zero hK α', hα'.1]
  have hα'0_eq : α' k0 = a0 :=
    hMono.injOn ⟨(hα'.2 k0).1.le, (hα'.2 k0).2.le⟩ ⟨ha0_mem.1.le, ha0_mem.2.le⟩
      (hF'.trans ha0_root.symm)
  have hα'_eq : α' = αInf := by
    ext k; dsimp only [αInf]; split_ifs with hk
    · rw [hk, hα'0_eq]
    · rw [hα'_k k hk, hα'0_eq]
  subst hα'_eq
  have hρ'_eq : ρ' = ρInf :=
    funext fun k ↦ eq_div_of_mul_eq (hαInf_pos k).ne' (by linarith [hmass' k])
  subst hρ'_eq
  have hp'_eq : p' = pInf := (hpres' k0).symm.trans (hpres k0)
  subst hp'_eq; rfl

end IsentropicPressureRelaxation

/-! ### Section 6.2: Material parameter calibration (Algorithm 6.1) and benchmark equilibria -/

section CalibrationAndBenchmarks

/-- Material parameter calibration for an ideal-gas vapor phase ($\pi = 0$) from reference
saturation data $(T_{\mathrm{ref}}, p_{\mathrm{ref}}, \rho_{\mathrm{ref}}, c_v, s_0)$. -/
def calibrateVaporParams (Tref pref rhoref cv s0 : ℝ) (hTref : 0 < Tref) (hpref : 0 < pref)
    (hrhoref : 0 < rhoref) (hcv : 0 < cv) : StiffenedGasParams where
  cv := cv; gamma := 1 + pref / (rhoref * cv * Tref); pi := 0; q := (s0 - cv) * Tref
  Tref := Tref; pref := pref; rhoref := rhoref
  cv_pos := hcv; one_lt_gamma := lt_add_of_pos_right 1 (by positivity)
  pi_nonneg := le_rfl; Tref_pos := hTref; pref_pos := hpref; rhoref_pos := hrhoref

/-- Exact saturation-state calibration properties for `calibrateVaporParams`: $\pi = 0$, both
isothermal and general stiffened-gas pressure equal $p_{\mathrm{ref}}$ at $(\rho_{\mathrm{ref}},
T_{\mathrm{ref}})$, and both isothermal and general specific entropy equal $s_0$. -/
theorem calibrateVaporParams_spec {Tref pref rhoref cv s0 : ℝ} (hTref : 0 < Tref)
    (hpref : 0 < pref) (hrhoref : 0 < rhoref) (hcv : 0 < cv) :
    let sg := calibrateVaporParams Tref pref rhoref cv s0 hTref hpref hrhoref hcv
    sg.pi = 0 ∧ isothermalPressure sg rhoref = pref ∧
      stiffenedGasPressure sg rhoref Tref = pref ∧
      isothermalEntropy sg rhoref = s0 ∧ stiffenedGasEntropy sg rhoref Tref = s0 := by
  intro sg
  have hp_iso : isothermalPressure sg rhoref = pref := by
    rw [isothermalPressure_def, sq_isothermalSoundSpeed]; simp only [sg, calibrateVaporParams]
    field_simp [hrhoref.ne', hcv.ne', hTref.ne']; ring
  refine ⟨rfl, hp_iso, ?_, ?_, ?_⟩
  · rw [stiffenedGasPressure_def]; simp only [sg, calibrateVaporParams]
    field_simp [hrhoref.ne', hcv.ne', hTref.ne']; ring
  · rw [isothermalEntropy_def, hp_iso]; simp only [sg, calibrateVaporParams, add_zero,
      div_self hpref.ne', Real.log_one, mul_zero, zero_add]; field_simp [hTref.ne']; ring
  · rw [stiffenedGasEntropy_def]; simp only [sg, calibrateVaporParams, div_self hTref.ne',
      div_self hrhoref.ne', Real.log_one, mul_zero, add_zero, sub_zero, zero_div]
    field_simp [hTref.ne']; ring

/-- Evaluating `calibrateVaporParams` at the saturation steam data for
$T_{\mathrm{ref}} = 363.15\,\mathrm{K}$ recovers `table1VaporParams`. -/
theorem calibrateVaporParams_eq_table1 :
    calibrateVaporParams 363.15 70182.4 (1 / 2.35915) 1530.4 7478.1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) = table1VaporParams := rfl

/-- Material parameter calibration for a stiffened-gas liquid phase from reference saturation data
$(T_{\mathrm{ref}}, p_{\mathrm{ref}}, \rho_{\mathrm{ref}}, c_v, c_2, s_0)$. -/
def calibrateLiquidParams (Tref pref rhoref cv c2 s0 : ℝ) (hTref : 0 < Tref) (hpref : 0 < pref)
    (hrhoref : 0 < rhoref) (hcv : 0 < cv) (hc2 : 0 < c2)
    (hpi : 0 ≤ rhoref * (1 / 2 + Real.sqrt (1 / 4 + c2 ^ 2 / (cv * Tref)) - 1) * cv * Tref -
      pref) : StiffenedGasParams where
  cv := cv; gamma := 1 / 2 + Real.sqrt (1 / 4 + c2 ^ 2 / (cv * Tref))
  pi := rhoref * (1 / 2 + Real.sqrt (1 / 4 + c2 ^ 2 / (cv * Tref)) - 1) * cv * Tref - pref
  q := (s0 - cv) * Tref; Tref := Tref; pref := pref; rhoref := rhoref; cv_pos := hcv
  one_lt_gamma := by
    have hpos : 0 < c2 ^ 2 / (cv * Tref) := by positivity
    have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + c2 ^ 2 / (cv * Tref)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  pi_nonneg := hpi; Tref_pos := hTref; pref_pos := hpref; rhoref_pos := hrhoref

/-- Exact saturation-state calibration properties for `calibrateLiquidParams`: adiabatic sound
speed squared equals $c_2^2$ at $T_{\mathrm{ref}}$, isothermal and general pressures equal
$p_{\mathrm{ref}}$ at $(\rho_{\mathrm{ref}}, T_{\mathrm{ref}})$, and isothermal specific entropy
equals $s_0$. -/
theorem calibrateLiquidParams_spec {Tref pref rhoref cv c2 s0 : ℝ} (hTref : 0 < Tref)
    (hpref : 0 < pref) (hrhoref : 0 < rhoref) (hcv : 0 < cv) (hc2 : 0 < c2)
    (hpi : 0 ≤ rhoref * (1 / 2 + Real.sqrt (1 / 4 + c2 ^ 2 / (cv * Tref)) - 1) * cv * Tref -
      pref) :
    let sg := calibrateLiquidParams Tref pref rhoref cv c2 s0 hTref hpref hrhoref hcv hc2 hpi
    stiffenedGasSoundSpeedSq sg Tref = c2 ^ 2 ∧ isothermalPressure sg rhoref = pref ∧
      stiffenedGasPressure sg rhoref Tref = pref ∧ isothermalEntropy sg rhoref = s0 := by
  intro sg
  have hp_iso : isothermalPressure sg rhoref = pref := by
    rw [isothermalPressure_def, sq_isothermalSoundSpeed]
    simp only [sg, calibrateLiquidParams]; ring
  refine ⟨?_, hp_iso, ?_, ?_⟩
  · rw [stiffenedGasSoundSpeedSq_def]; simp only [sg, calibrateLiquidParams]
    set R := Real.sqrt (1 / 4 + c2 ^ 2 / (cv * Tref))
    have hsq : R ^ 2 = 1 / 4 + c2 ^ 2 / (cv * Tref) := Real.sq_sqrt (by positivity)
    have hprod : (1 / 2 + R) * (1 / 2 + R - 1) = c2 ^ 2 / (cv * Tref) := by nlinarith
    rw [show (1 / 2 + R) * Tref * cv * (1 / 2 + R - 1) =
      ((1 / 2 + R) * (1 / 2 + R - 1)) * (cv * Tref) by ring, hprod]
    field_simp [hcv.ne', hTref.ne']
  · rw [stiffenedGasPressure_def]; simp only [sg, calibrateLiquidParams]; ring
  · rw [isothermalEntropy_def, hp_iso]
    have hden : 0 < sg.pref + sg.pi := add_pos_of_pos_of_nonneg sg.pref_pos sg.pi_nonneg
    have hpref_eq : sg.pref = pref := rfl
    rw [← hpref_eq, div_self hden.ne', Real.log_one, mul_zero, zero_add]
    simp only [sg, calibrateLiquidParams]; field_simp [hTref.ne']; ring

/-- Evaluating `calibrateLiquidParams` at the saturation liquid water data for
$T_{\mathrm{ref}} = 363.15\,\mathrm{K}$ recovers `table1LiquidParams`. -/
theorem calibrateLiquidParams_eq_table1 :
    calibrateLiquidParams 363.15 70182.4 (1 / 0.00103594) 3818.8 1552.7 1192.7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      table1LiquidParams.pi_nonneg = table1LiquidParams := rfl

private theorem uniform_prim_equilibrium_aux {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveState K d)
    (sg : Fin K → StiffenedGasParams) (v₀ : EuclideanSpace ℝ (Fin d)) (p₀ : ℝ)
    (hα : IsSaturated w.alpha) (hρ : ∀ k, 0 < w.rho k) (hvel : ∀ k, w.vel k = v₀)
    (hp : ∀ k, isothermalPressure (sg k) (w.rho k) = p₀) :
    velocityRelaxEquilibrium w = w ∧
      IsIsothermalPressureEquilibrium K (fun k ↦ isothermalSoundSpeed (sg k) ^ 2)
        (fun k ↦ (sg k).pi) w.alpha w.rho p₀ w.alpha w.rho ∧
      ∀ p' α' ρ', IsIsothermalPressureEquilibrium K (fun k ↦ isothermalSoundSpeed (sg k) ^ 2)
        (fun k ↦ (sg k).pi) w.alpha w.rho p' α' ρ' → p' = p₀ ∧ α' = w.alpha ∧ ρ' = w.rho := by
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hρmix : 0 < mixtureDensity w := by
    rw [mixtureDensity_def]; exact Finset.sum_pos (fun k _ ↦ mul_pos (hα.2 k).1 (hρ k)) hK_ne
  have hv_eq : velocityRelaxEquilibrium w = w := by
    have hmv : mixtureVelocity w = v₀ := mixtureVelocity_eq_const hρmix.ne' hvel
    cases w; rw [velocityRelaxEquilibrium_def, hmv]; congr; funext k; exact (hvel k).symm
  refine ⟨hv_eq, (isIsothermalPressureEquilibrium_stiffenedGas_iff sg w.alpha w.rho p₀ w.alpha
    w.rho).2 ⟨hρ, hα, fun _ ↦ rfl, hp⟩, fun p' α' ρ' hEq' ↦ ?_⟩
  obtain ⟨hρ', hα', hmass', hp'⟩ :=
    (isIsothermalPressureEquilibrium_stiffenedGas_iff sg w.alpha w.rho p' α' ρ').1 hEq'
  have hp_eq : p' = p₀ := by
    rcases lt_trichotomy p' p₀ with hlt | heq | hgt
    · have hα_lt : ∀ k, w.alpha k < α' k := fun k ↦ by
        have hC := sq_pos_of_pos (isothermalSoundSpeed_pos (sg k))
        have h1 := hp' k; have h2 := hp k; rw [isothermalPressure_def] at h1 h2
        exact lt_of_not_ge fun hle ↦ not_lt.2 (by linarith [hmass' k] : w.alpha k * w.rho k ≤
          α' k * ρ' k) (mul_lt_mul' hle (by nlinarith) (hρ' k).le (hα.2 k).1)
      linarith [Finset.sum_lt_sum_of_nonempty hK_ne fun k _ ↦ hα_lt k, hα.1, hα'.1]
    · exact heq
    · have hα_gt : ∀ k, α' k < w.alpha k := fun k ↦ by
        have hC := sq_pos_of_pos (isothermalSoundSpeed_pos (sg k))
        have h1 := hp' k; have h2 := hp k; rw [isothermalPressure_def] at h1 h2
        exact lt_of_not_ge fun hle ↦ not_lt.2 (by linarith [hmass' k] : α' k * ρ' k ≤
          w.alpha k * w.rho k) (mul_lt_mul' hle (by nlinarith) (hρ k).le (hα'.2 k).1)
      linarith [Finset.sum_lt_sum_of_nonempty hK_ne fun k _ ↦ hα_gt k, hα.1, hα'.1]
  have hρ_eq : ρ' = w.rho := funext fun k ↦ by
    have hC := sq_pos_of_pos (isothermalSoundSpeed_pos (sg k))
    have h1 := hp' k; have h2 := hp k
    rw [isothermalPressure_def, hp_eq] at h1; rw [isothermalPressure_def] at h2; nlinarith
  exact ⟨hp_eq, funext fun k ↦ mul_right_cancel₀ (hρ k).ne' (by simpa [hρ_eq] using hmass' k),
    hρ_eq⟩

/-- Mechanical equilibrium fixed-point and uniqueness witness for the left initial state
`table2VaporCompressionLeft` of the two-phase vapor–vapor compression benchmark at uniform
velocity $2.7\,\mathrm{m/s}$ and uniform pressure $69985.63\,\mathrm{Pa}$. -/
theorem table2VaporCompressionLeft_equilibrium :
    let sg : Fin 2 → StiffenedGasParams := ![table1VaporParams, table1LiquidParams]
    velocityRelaxEquilibrium table2VaporCompressionLeft = table2VaporCompressionLeft ∧
      IsIsothermalPressureEquilibrium 2 (fun k ↦ isothermalSoundSpeed (sg k) ^ 2)
        (fun k ↦ (sg k).pi) table2VaporCompressionLeft.alpha table2VaporCompressionLeft.rho
        69985.63 table2VaporCompressionLeft.alpha table2VaporCompressionLeft.rho ∧
      ∀ p' α' ρ', IsIsothermalPressureEquilibrium 2 (fun k ↦ isothermalSoundSpeed (sg k) ^ 2)
        (fun k ↦ (sg k).pi) table2VaporCompressionLeft.alpha table2VaporCompressionLeft.rho
        p' α' ρ' → p' = 69985.63 ∧ α' = table2VaporCompressionLeft.alpha ∧
          ρ' = table2VaporCompressionLeft.rho := by
  intro sg
  refine uniform_prim_equilibrium_aux (by decide) table2VaporCompressionLeft sg
    ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 2.7)) 69985.63
    isSaturated_table2VaporCompressionLeft table2VaporCompressionLeft_rho_pos (fun _ ↦ rfl)
    fun k ↦ ?_
  fin_cases k
  · change isothermalPressure table1VaporParams
      ((69985.63 + table1VaporParams.pi) / isothermalSoundSpeed table1VaporParams ^ 2) = 69985.63
    rw [isothermalPressure_def, mul_div_cancel₀ _ (sq_pos_of_pos
      (isothermalSoundSpeed_pos table1VaporParams)).ne', add_sub_cancel_right]
  · change isothermalPressure table1LiquidParams
      ((69985.63 + table1LiquidParams.pi) / isothermalSoundSpeed table1LiquidParams ^ 2) = 69985.63
    rw [isothermalPressure_def, mul_div_cancel₀ _ (sq_pos_of_pos
      (isothermalSoundSpeed_pos table1LiquidParams)).ne', add_sub_cancel_right]

/-- Mechanical equilibrium fixed-point and uniqueness witness for the left initial state
`table3LeftPrim` of the four-component isothermal ideal-gas benchmark at uniform velocity
$60\,\mathrm{m/s}$ and uniform pressure $10^5\,\mathrm{Pa}$. -/
theorem table3LeftPrim_equilibrium :
    velocityRelaxEquilibrium table3LeftPrim = table3LeftPrim ∧
      IsIsothermalPressureEquilibrium 4 (fun k ↦ isothermalSoundSpeed (table3Params k) ^ 2)
        (fun k ↦ (table3Params k).pi) table3LeftPrim.alpha table3LeftPrim.rho
        100000 table3LeftPrim.alpha table3LeftPrim.rho ∧
      ∀ p' α' ρ', IsIsothermalPressureEquilibrium 4
        (fun k ↦ isothermalSoundSpeed (table3Params k) ^ 2) (fun k ↦ (table3Params k).pi)
        table3LeftPrim.alpha table3LeftPrim.rho p' α' ρ' →
        p' = 100000 ∧ α' = table3LeftPrim.alpha ∧ ρ' = table3LeftPrim.rho :=
  uniform_prim_equilibrium_aux (by decide) table3LeftPrim table3Params
    ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 60)) 100000
    isSaturated_table3LeftPrim table3LeftPrim_rho_pos table3LeftPrim_vel
    table3LeftPrim_pressure_eq

/-- Mechanical equilibrium fixed-point and uniqueness witness for the right initial state
`table3RightPrim` of the four-component isothermal ideal-gas benchmark at uniform velocity
$-50\,\mathrm{m/s}$ and uniform pressure $1.1 \times 10^5\,\mathrm{Pa}$. -/
theorem table3RightPrim_equilibrium :
    velocityRelaxEquilibrium table3RightPrim = table3RightPrim ∧
      IsIsothermalPressureEquilibrium 4 (fun k ↦ isothermalSoundSpeed (table3Params k) ^ 2)
        (fun k ↦ (table3Params k).pi) table3RightPrim.alpha table3RightPrim.rho
        110000 table3RightPrim.alpha table3RightPrim.rho ∧
      ∀ p' α' ρ', IsIsothermalPressureEquilibrium 4
        (fun k ↦ isothermalSoundSpeed (table3Params k) ^ 2) (fun k ↦ (table3Params k).pi)
        table3RightPrim.alpha table3RightPrim.rho p' α' ρ' →
        p' = 110000 ∧ α' = table3RightPrim.alpha ∧ ρ' = table3RightPrim.rho :=
  uniform_prim_equilibrium_aux (by decide) table3RightPrim table3Params
    ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ -50)) 110000
    isSaturated_table3RightPrim table3RightPrim_rho_pos table3RightPrim_vel
    table3RightPrim_pressure_eq

end CalibrationAndBenchmarks

end Papers.arxiv_2407_06919
