module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter-Space Geometry and Fourier Symbol Analysis for 2D Roll Waves

This module formalizes the admissible parameter region $\mathfrak{E}$ and its symmetric image
$\mathfrak{E} \cup (-\mathfrak{E})$, the minimal wave speed $\gamma_{\min}(\kappa)$, the
auxiliary functions $\rho$, $\chi$, and period lengths $\mathfrak{l}$, the kernel frequency set
$V(\gamma, \kappa)$ and integer mode set $V_{\mathbb{Z}}(\gamma, \kappa)$, and the exact
zero-set and asymptotic analysis of the reduced linearized Fourier symbol $q_{\gamma, \kappa}$ for
periodic gravity-capillary roll wave solutions to the inclined viscous shallow water equations in
two dimensions.

## Main declarations

- **Admissible parameter regions and minimal wave speed**:
  `Papers.arxiv_2407_03478.admissibleRegion`,
  `Papers.arxiv_2407_03478.symmAdmissibleRegion`,
  `Papers.arxiv_2407_03478.IsBorderParam`, `Papers.arxiv_2407_03478.IsInteriorParam`,
  `Papers.arxiv_2407_03478.existsUnique_gammaMin`, `Papers.arxiv_2407_03478.gammaMin`,
  `Papers.arxiv_2407_03478.mem_admissibleRegion_iff_gammaMin`,
  `Papers.arxiv_2407_03478.not_mem_symmAdmissibleRegion_of_abs_kappa_le_one`,
  `Papers.arxiv_2407_03478.not_mem_symmAdmissibleRegion_of_uphill`.
- **Auxiliary functions and period lengths**:
  `Papers.arxiv_2407_03478.rho`, `Papers.arxiv_2407_03478.chi`,
  `Papers.arxiv_2407_03478.periodLengths`, `Papers.arxiv_2407_03478.periodVec`,
  `Papers.arxiv_2407_03478.rho_pos`, `Papers.arxiv_2407_03478.chi_pos`,
  `Papers.arxiv_2407_03478.chi_le_one`, `Papers.arxiv_2407_03478.chi_eq_one_iff`,
  `Papers.arxiv_2407_03478.periodVec_pos`.
- **Kernel frequencies, integer modes, and Fourier symbol**:
  `Papers.arxiv_2407_03478.latticeFreq`, `Papers.arxiv_2407_03478.kernelFreqSet`,
  `Papers.arxiv_2407_03478.kernelModes`,
  `Papers.arxiv_2407_03478.latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes`,
  `Papers.arxiv_2407_03478.qSymbol`,
  `Papers.arxiv_2407_03478.qSymbol_eq_zero_iff_of_mem_admissibleRegion`,
  `Papers.arxiv_2407_03478.qSymbol_latticeFreq_eq_zero_iff`,
  `Papers.arxiv_2407_03478.qSymbol_ne_zero_of_not_mem_symmAdmissibleRegion`,
  `Papers.arxiv_2407_03478.exists_lower_bound_qSymbol_large`,
  `Papers.arxiv_2407_03478.tendsto_biharmonic_div_qSymbol`,
  `Papers.arxiv_2407_03478.exists_uniform_bound_biharmonic_div_qSymbol`.
- **Concrete non-vacuity witnesses**:
  `Papers.arxiv_2407_03478.interior_witness_mem_admissibleRegion`,
  `Papers.arxiv_2407_03478.border_witness_mem_admissibleRegion`,
  `Papers.arxiv_2407_03478.neg_witness_mem_symmAdmissibleRegion`,
  `Papers.arxiv_2407_03478.zero_not_mem_symmAdmissibleRegion`,
  `Papers.arxiv_2407_03478.small_tilt_not_mem_symmAdmissibleRegion`,
  `Papers.arxiv_2407_03478.uphill_not_mem_symmAdmissibleRegion`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\label{the set of interesting parameter values}`: `admissibleRegion`, `symmAdmissibleRegion`.
- `\label{equivalent formulation for the set of interesting parameter values}`:
  `existsUnique_gammaMin`, `gammaMin`, `mem_admissibleRegion_iff_gammaMin`.
- `\label{the helper functions}` and `\label{the period lengths}`:
  `rho`, `chi`, `periodLengths`, `periodVec`.
- `\label{the frequencies of the kernel}`, `\label{the sets Z}`:
  `kernelFreqSet`, `kernelModes`, `qSymbol`, `qSymbol_eq_zero_iff_of_mem_admissibleRegion`,
  `qSymbol_ne_zero_of_not_mem_symmAdmissibleRegion`, `tendsto_biharmonic_div_qSymbol`,
  `exists_uniform_bound_biharmonic_div_qSymbol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_03478

open Filter Topology

/-! ### Admissible parameter region and symmetric region -/

/-- The admissible parameter region $\mathfrak{E} \subset (1, \infty)^2$ of non-dimensional
relative wave speed and incline strength tuples $(\gamma, \kappa)$ for fixed inverse Reynolds
number $\mu$ and inverse Bond number $\sigma$. -/
def admissibleRegion (μ σ : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ∧ 1 < p.2 ∧ 0 < p.2 - p.1 ∧ p.2 - p.1 ≤ 4 * μ / σ * p.1 * (p.1 ^ 2 - 1)}

/-- Definitional unfolding of `admissibleRegion`. -/
theorem admissibleRegion_def (μ σ : ℝ) :
    admissibleRegion μ σ =
      {p | 1 < p.1 ∧ 1 < p.2 ∧ 0 < p.2 - p.1 ∧ p.2 - p.1 ≤ 4 * μ / σ * p.1 * (p.1 ^ 2 - 1)} :=
  rfl

@[simp, grind =]
theorem mem_admissibleRegion {μ σ : ℝ} {p : ℝ × ℝ} :
    p ∈ admissibleRegion μ σ ↔
      1 < p.1 ∧ 1 < p.2 ∧ 0 < p.2 - p.1 ∧ p.2 - p.1 ≤ 4 * μ / σ * p.1 * (p.1 ^ 2 - 1) :=
  Iff.rfl

/-- The symmetric admissible parameter region $\mathfrak{E} \cup (-\mathfrak{E})$. -/
def symmAdmissibleRegion (μ σ : ℝ) : Set (ℝ × ℝ) :=
  admissibleRegion μ σ ∪ {p | (-p.1, -p.2) ∈ admissibleRegion μ σ}

/-- Definitional unfolding of `symmAdmissibleRegion`. -/
theorem symmAdmissibleRegion_def (μ σ : ℝ) :
    symmAdmissibleRegion μ σ =
      admissibleRegion μ σ ∪ {p | (-p.1, -p.2) ∈ admissibleRegion μ σ} :=
  rfl

@[simp, grind =]
theorem mem_symmAdmissibleRegion {μ σ : ℝ} {p : ℝ × ℝ} :
    p ∈ symmAdmissibleRegion μ σ ↔
      p ∈ admissibleRegion μ σ ∨ (-p.1, -p.2) ∈ admissibleRegion μ σ :=
  Iff.rfl

/-- For every $\mu > 0$ and $\sigma > 0$, the admissible region $\mathfrak{E}$ is nonempty. -/
theorem admissibleRegion_nonempty {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    (admissibleRegion μ σ).Nonempty := by
  refine ⟨(2, 2 + 24 * μ / σ), ?_⟩
  have hpos : 0 < 24 * μ / σ := by positivity
  simp only [mem_admissibleRegion]
  refine ⟨by norm_num, by linarith, by linarith, ?_⟩
  ring_nf
  exact le_rfl

/-- Negating both parameters preserves membership in the symmetric admissible region. -/
theorem neg_mem_symmAdmissibleRegion_iff {μ σ : ℝ} {p : ℝ × ℝ} :
    (-p.1, -p.2) ∈ symmAdmissibleRegion μ σ ↔ p ∈ symmAdmissibleRegion μ σ := by
  simp only [mem_symmAdmissibleRegion, neg_neg, Prod.mk.eta, or_comm]

/-- Taking componentwise absolute values maps any point of the symmetric admissible region into the
positive admissible region. -/
theorem abs_mem_admissibleRegion_of_mem_symmAdmissibleRegion {μ σ γ κ : ℝ}
    (h : (γ, κ) ∈ symmAdmissibleRegion μ σ) :
    (|γ|, |κ|) ∈ admissibleRegion μ σ := by
  rw [mem_symmAdmissibleRegion] at h
  rcases h with hpos | hneg
  · have hγ : 0 < γ := by linarith [hpos.1]
    have hκ : 0 < κ := by linarith [hpos.2.1]
    simpa only [abs_of_pos hγ, abs_of_pos hκ] using hpos
  · have hγ : γ < 0 := by linarith [hneg.1]
    have hκ : κ < 0 := by linarith [hneg.2.1]
    simpa only [abs_of_neg hγ, abs_of_neg hκ] using hneg

/-- The admissible region $\mathfrak{E}$ and its reflection $-\mathfrak{E}$ are disjoint. -/
theorem disjoint_admissibleRegion_neg (μ σ : ℝ) :
    Disjoint (admissibleRegion μ σ) {p | (-p.1, -p.2) ∈ admissibleRegion μ σ} := by
  rw [Set.disjoint_left]
  intro p hp hneg
  simp only [mem_admissibleRegion] at hp
  simp only [Set.mem_ofPred_eq, mem_admissibleRegion] at hneg
  linarith [hp.1, hneg.1]

/-- Border parameter predicate: $(\gamma, \kappa) \in \mathfrak{E}$ achieves equality in the upper
bound $\kappa - \gamma = \frac{4\mu}{\sigma}\gamma(\gamma^2 - 1)$. -/
def IsBorderParam (μ σ γ κ : ℝ) : Prop :=
  (γ, κ) ∈ admissibleRegion μ σ ∧ κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1)

/-- Definitional unfolding of `IsBorderParam`. -/
theorem isBorderParam_def (μ σ γ κ : ℝ) :
    IsBorderParam μ σ γ κ ↔
      (γ, κ) ∈ admissibleRegion μ σ ∧ κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) :=
  Iff.rfl

@[simp, grind =]
theorem isBorderParam_iff {μ σ γ κ : ℝ} :
    IsBorderParam μ σ γ κ ↔
      (γ, κ) ∈ admissibleRegion μ σ ∧ κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) :=
  Iff.rfl

/-- Interior parameter predicate: $(\gamma, \kappa) \in \mathfrak{E}$ satisfies the strict
inequality $\kappa - \gamma < \frac{4\mu}{\sigma}\gamma(\gamma^2 - 1)$. -/
def IsInteriorParam (μ σ γ κ : ℝ) : Prop :=
  (γ, κ) ∈ admissibleRegion μ σ ∧ κ - γ < 4 * μ / σ * γ * (γ ^ 2 - 1)

/-- Definitional unfolding of `IsInteriorParam`. -/
theorem isInteriorParam_def (μ σ γ κ : ℝ) :
    IsInteriorParam μ σ γ κ ↔
      (γ, κ) ∈ admissibleRegion μ σ ∧ κ - γ < 4 * μ / σ * γ * (γ ^ 2 - 1) :=
  Iff.rfl

@[simp, grind =]
theorem isInteriorParam_iff {μ σ γ κ : ℝ} :
    IsInteriorParam μ σ γ κ ↔
      (γ, κ) ∈ admissibleRegion μ σ ∧ κ - γ < 4 * μ / σ * γ * (γ ^ 2 - 1) :=
  Iff.rfl

/-- Every point of the admissible region is either a border parameter or an interior parameter. -/
theorem isBorderParam_or_isInteriorParam {μ σ γ κ : ℝ}
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    IsBorderParam μ σ γ κ ∨ IsInteriorParam μ σ γ κ := by
  rcases eq_or_lt_of_le h.2.2.2 with heq | hlt
  · exact Or.inl ⟨h, heq⟩
  · exact Or.inr ⟨h, hlt⟩

/-! ### Minimal wave speed $\gamma_{\min}(\kappa)$ -/

private lemma gammaMinAux_strictMono {μ σ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hκ : 0 < κ) :
    StrictMonoOn (fun γ : ℝ ↦ γ ^ 2 - (1 + σ / (4 * μ) * (κ / γ - 1))) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : a ^ 2 < b ^ 2 := by nlinarith
  have h2 : κ / b < κ / a := div_lt_div_of_pos_left hκ ha0 hab
  have h3 : 0 < σ / (4 * μ) := by positivity
  nlinarith

/-- For $\mu > 0$, $\sigma > 0$, and $\kappa > 1$, there exists a unique $\gamma \in (1, \kappa)$
satisfying $\gamma^2 = 1 + \frac{\sigma}{4\mu}(\kappa/\gamma - 1)$. -/
theorem existsUnique_gammaMin {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) {κ : ℝ} (hκ : 1 < κ) :
    ∃! γ, γ ∈ Set.Ioo 1 κ ∧ γ ^ 2 = 1 + σ / (4 * μ) * (κ / γ - 1) := by
  let f : ℝ → ℝ := fun γ ↦ γ ^ 2 - (1 + σ / (4 * μ) * (κ / γ - 1))
  have hf_cont : ContinuousOn f (Set.Icc 1 κ) := by
    have hinv : ContinuousOn (fun γ : ℝ ↦ κ / γ) (Set.Icc 1 κ) :=
      continuousOn_const.div continuousOn_id (fun x hx ↦ by linarith [hx.1])
    exact (continuousOn_id.pow 2).sub
      (continuousOn_const.add (continuousOn_const.mul (hinv.sub continuousOn_const)))
  have hf1 : f 1 < 0 := by
    have hcoeff : 0 < σ / (4 * μ) := by positivity
    dsimp [f]; rw [div_one]; nlinarith
  have hfκ : 0 < f κ := by
    have hκ0 : κ ≠ 0 := by linarith
    dsimp [f]; rw [div_self hκ0]; nlinarith
  obtain ⟨γ, hγ_mem, hγ_eq⟩ :=
    intermediate_value_Icc (le_of_lt hκ) hf_cont ⟨le_of_lt hf1, le_of_lt hfκ⟩
  have hγ_Ioo : γ ∈ Set.Ioo 1 κ := by
    refine ⟨lt_of_le_of_ne hγ_mem.1 ?_, lt_of_le_of_ne hγ_mem.2 ?_⟩
    · intro h1; rw [← h1] at hγ_eq; linarith
    · intro h2; rw [h2] at hγ_eq; linarith
  have hγ_sq : γ ^ 2 = 1 + σ / (4 * μ) * (κ / γ - 1) := sub_eq_zero.mp hγ_eq
  refine ⟨γ, ⟨hγ_Ioo, hγ_sq⟩, ?_⟩
  intro γ' ⟨hγ'_Ioo, hγ'_sq⟩
  have hmono := gammaMinAux_strictMono hμ hσ (by linarith : (0 : ℝ) < κ)
  have hγ_pos : γ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hγ_Ioo.1])
  have hγ'_pos : γ' ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hγ'_Ioo.1])
  have hval : f γ' = f γ := by dsimp [f]; rw [hγ_sq, hγ'_sq, sub_self, sub_self]
  exact hmono.injOn hγ'_pos hγ_pos hval

/-- The minimal wave speed $\gamma_{\min}(\kappa) \in (1, \kappa)$ for fixed $\mu, \sigma > 0$
and $\kappa > 1$, defined as the unique solution in $(1, \kappa)$ of
$\gamma^2 = 1 + \frac{\sigma}{4\mu}(\kappa/\gamma - 1)$ (and $0$ outside the domain). -/
noncomputable def gammaMin (μ σ κ : ℝ) : ℝ := by
  classical
  exact if h : 0 < μ ∧ 0 < σ ∧ 1 < κ then
    (existsUnique_gammaMin h.1 h.2.1 h.2.2).choose
  else 0

/-- Definitional unfolding of `gammaMin`. -/
theorem gammaMin_def (μ σ κ : ℝ) :
    gammaMin μ σ κ = by
      classical
      exact if h : 0 < μ ∧ 0 < σ ∧ 1 < κ then
        (existsUnique_gammaMin h.1 h.2.1 h.2.2).choose
      else 0 :=
  rfl

/-- For $\mu > 0$, $\sigma > 0$, and $\kappa > 1$, $\gamma_{\min}(\kappa)$ lies in $(1, \kappa)$.
-/
theorem gammaMin_mem_Ioo {μ σ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hκ : 1 < κ) :
    gammaMin μ σ κ ∈ Set.Ioo 1 κ := by
  classical
  rw [gammaMin_def, dite_eq_left ⟨hμ, hσ, hκ⟩]
  exact (existsUnique_gammaMin hμ hσ hκ).choose_spec.1.1

/-- For $\mu > 0$, $\sigma > 0$, and $\kappa > 1$, $\gamma_{\min}(\kappa)$ satisfies the defining
cubic equation $\gamma^2 = 1 + \frac{\sigma}{4\mu}(\kappa/\gamma - 1)$. -/
theorem gammaMin_sq_eq {μ σ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hκ : 1 < κ) :
    gammaMin μ σ κ ^ 2 = 1 + σ / (4 * μ) * (κ / gammaMin μ σ κ - 1) := by
  classical
  rw [gammaMin_def, dite_eq_left ⟨hμ, hσ, hκ⟩]
  exact (existsUnique_gammaMin hμ hσ hκ).choose_spec.1.2

/-- Uniqueness characterization of `gammaMin`: any $\gamma \in (1, \kappa)$ solving the defining
equation equals $\gamma_{\min}(\kappa)$. -/
theorem gammaMin_eq_of_sq_eq {μ σ κ γ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hκ : 1 < κ)
    (hγ : γ ∈ Set.Ioo 1 κ) (hsq : γ ^ 2 = 1 + σ / (4 * μ) * (κ / γ - 1)) :
    gammaMin μ σ κ = γ := by
  classical
  rw [gammaMin_def, dite_eq_left ⟨hμ, hσ, hκ⟩]
  exact ((existsUnique_gammaMin hμ hσ hκ).choose_spec.2 γ ⟨hγ, hsq⟩).symm

private lemma upperBound_iff_gammaMinAux_nonneg {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hγ : 0 < γ) :
    κ - γ ≤ 4 * μ / σ * γ * (γ ^ 2 - 1) ↔
      0 ≤ γ ^ 2 - (1 + σ / (4 * μ) * (κ / γ - 1)) := by
  have h4μ : 0 < 4 * μ := by positivity
  have hident :
      4 * μ * γ * (γ ^ 2 - (1 + σ / (4 * μ) * (κ / γ - 1))) =
        σ * (4 * μ / σ * γ * (γ ^ 2 - 1) - (κ - γ)) := by
    field_simp; ring
  constructor
  · intro h
    have hprod : 0 ≤ 4 * μ * γ * (γ ^ 2 - (1 + σ / (4 * μ) * (κ / γ - 1))) := by
      rw [hident]; exact mul_nonneg (le_of_lt hσ) (sub_nonneg.mpr h)
    exact nonneg_of_mul_nonneg_right hprod (by positivity)
  · intro h
    have hprod : 0 ≤ σ * (4 * μ / σ * γ * (γ ^ 2 - 1) - (κ - γ)) := by
      rw [← hident]; exact mul_nonneg (by positivity) h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hσ)

/-- Equivalent formulation of the admissible region $\mathfrak{E}$ in terms of the minimal wave
speed: for $1 < \gamma$ and $1 < \kappa$,
$(\gamma, \kappa) \in \mathfrak{E} \iff \gamma_{\min}(\kappa) \le \gamma < \kappa$. -/
theorem mem_admissibleRegion_iff_gammaMin {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hγ : 1 < γ) (hκ : 1 < κ) :
    (γ, κ) ∈ admissibleRegion μ σ ↔ gammaMin μ σ κ ≤ γ ∧ γ < κ := by
  have hmono := gammaMinAux_strictMono hμ hσ (by linarith : (0 : ℝ) < κ)
  have hm_mem := gammaMin_mem_Ioo hμ hσ hκ
  have hm_sq := gammaMin_sq_eq hμ hσ hκ
  have hγ_pos : 0 < γ := by linarith
  have hm_pos : 0 < gammaMin μ σ κ := by linarith [hm_mem.1]
  have hineq := upperBound_iff_gammaMinAux_nonneg (κ := κ) hμ hσ hγ_pos
  have hm_zero :
      gammaMin μ σ κ ^ 2 - (1 + σ / (4 * μ) * (κ / gammaMin μ σ κ - 1)) = 0 := by linarith
  have hle_iff :
      gammaMin μ σ κ ≤ γ ↔ 0 ≤ γ ^ 2 - (1 + σ / (4 * μ) * (κ / γ - 1)) := by
    rw [← hm_zero]
    exact (hmono.le_iff_le hm_pos hγ_pos).symm
  simp only [mem_admissibleRegion]
  constructor
  · intro ⟨_, _, hsub, hle⟩
    exact ⟨hle_iff.mpr (hineq.mp hle), by linarith⟩
  · intro ⟨hgm, hlt⟩
    exact ⟨hγ, hκ, by linarith, hineq.mpr (hle_iff.mp hgm)⟩

/-! ### Physical nonexistence regions -/

/-- No small roll wave parameter pair lies in $\mathfrak{E} \cup (-\mathfrak{E})$ when the tilt
strength satisfies $|\kappa| \le 1$. -/
theorem not_mem_symmAdmissibleRegion_of_abs_kappa_le_one {μ σ γ κ : ℝ} (hκ : |κ| ≤ 1) :
    (γ, κ) ∉ symmAdmissibleRegion μ σ := by
  intro h
  have habs := abs_mem_admissibleRegion_of_mem_symmAdmissibleRegion h
  linarith [habs.2.1]

/-- No small roll wave parameter pair lies in $\mathfrak{E} \cup (-\mathfrak{E})$ when the
traveling wave moves uphill, i.e., $(\gamma + \kappa) \kappa < 0$. -/
theorem not_mem_symmAdmissibleRegion_of_uphill {μ σ γ κ : ℝ} (hup : (γ + κ) * κ < 0) :
    (γ, κ) ∉ symmAdmissibleRegion μ σ := by
  intro h
  rw [mem_symmAdmissibleRegion] at h
  rcases h with hpos | hneg
  · have h1 : 1 < γ := hpos.1
    have h2 : 1 < κ := hpos.2.1
    nlinarith
  · have h1 : 1 < -γ := hneg.1
    have h2 : 1 < -κ := hneg.2.1
    nlinarith

/-! ### Auxiliary functions $\rho$, $\chi$, and period lengths $\mathfrak{l}$ -/

/-- The kernel frequency radius
$\rho(\gamma, \kappa) = \sqrt{\frac{\kappa/\gamma - 1}{16\pi^2\mu}}$. -/
noncomputable def rho (μ γ κ : ℝ) : ℝ :=
  Real.sqrt ((κ / γ - 1) / (16 * Real.pi ^ 2 * μ))

/-- Definitional unfolding of `rho`. -/
theorem rho_def (μ γ κ : ℝ) :
    rho μ γ κ = Real.sqrt ((κ / γ - 1) / (16 * Real.pi ^ 2 * μ)) :=
  rfl

/-- The directional cosine parameter
$\chi(\gamma, \kappa) = \frac{1}{\gamma}\sqrt{1 + \frac{\sigma}{4\mu}(\kappa/\gamma - 1)}$. -/
noncomputable def chi (μ σ γ κ : ℝ) : ℝ :=
  (1 / γ) * Real.sqrt (1 + σ / (4 * μ) * (κ / γ - 1))

/-- Definitional unfolding of `chi`. -/
theorem chi_def (μ σ γ κ : ℝ) :
    chi μ σ γ κ = (1 / γ) * Real.sqrt (1 + σ / (4 * μ) * (κ / γ - 1)) :=
  rfl

/-- The spatial period lengths $\mathfrak{l}(\gamma, \kappa) \in (\mathbb{R}^+)^2$ adapted to
the admissible parameter pair $(\gamma, \kappa)$. -/
noncomputable def periodLengths (μ σ γ κ : ℝ) : ℝ × ℝ := by
  classical
  exact if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
    (1 / rho μ γ κ, 1 / rho μ γ κ)
  else
    (1 / (rho μ γ κ * chi μ σ γ κ),
      1 / (rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2)))

/-- Definitional unfolding of `periodLengths`. -/
theorem periodLengths_def (μ σ γ κ : ℝ) :
    periodLengths μ σ γ κ = by
      classical
      exact if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
        (1 / rho μ γ κ, 1 / rho μ γ κ)
      else
        (1 / (rho μ γ κ * chi μ σ γ κ),
          1 / (rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2))) :=
  rfl

/-- The period lengths packaged as a `Fin 2 → ℝ` vector. -/
noncomputable def periodVec (μ σ γ κ : ℝ) : Fin 2 → ℝ :=
  ![(periodLengths μ σ γ κ).1, (periodLengths μ σ γ κ).2]

/-- Definitional unfolding of `periodVec`. -/
theorem periodVec_def (μ σ γ κ : ℝ) :
    periodVec μ σ γ κ = ![(periodLengths μ σ γ κ).1, (periodLengths μ σ γ κ).2] :=
  rfl

@[simp, grind =]
theorem periodVec_zero (μ σ γ κ : ℝ) :
    periodVec μ σ γ κ 0 = (periodLengths μ σ γ κ).1 :=
  rfl

@[simp, grind =]
theorem periodVec_one (μ σ γ κ : ℝ) :
    periodVec μ σ γ κ 1 = (periodLengths μ σ γ κ).2 :=
  rfl

private lemma kappa_div_gamma_sub_one_pos {μ σ γ κ : ℝ} (h : (γ, κ) ∈ admissibleRegion μ σ) :
    0 < κ / γ - 1 := by
  have hγ : 0 < γ := by linarith [h.1]
  rw [sub_pos, one_lt_div hγ]
  linarith [h.2.2.1]

private lemma radicand_chi_pos {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    0 < 1 + σ / (4 * μ) * (κ / γ - 1) := by
  have hrat := kappa_div_gamma_sub_one_pos h
  have hcoeff : 0 < σ / (4 * μ) := by positivity
  nlinarith

/-- For $\mu > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$, $\rho(\gamma, \kappa) > 0$. -/
theorem rho_pos {μ σ γ κ : ℝ} (hμ : 0 < μ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    0 < rho μ γ κ := by
  rw [rho_def]
  exact Real.sqrt_pos.mpr (div_pos (kappa_div_gamma_sub_one_pos h) (by positivity))

/-- For $\mu > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$,
$\rho(\gamma, \kappa)^2 = \frac{\kappa/\gamma - 1}{16\pi^2\mu}$. -/
theorem rho_sq {μ σ γ κ : ℝ} (hμ : 0 < μ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    rho μ γ κ ^ 2 = (κ / γ - 1) / (16 * Real.pi ^ 2 * μ) := by
  rw [rho_def, Real.sq_sqrt]
  exact le_of_lt (div_pos (kappa_div_gamma_sub_one_pos h) (by positivity))

/-- For $\mu, \sigma > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$, $\chi(\gamma, \kappa) > 0$. -/
theorem chi_pos {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    0 < chi μ σ γ κ := by
  rw [chi_def]
  exact mul_pos (one_div_pos.mpr (by linarith [h.1])) (Real.sqrt_pos.mpr (radicand_chi_pos hμ hσ h))

/-- For $\mu, \sigma > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$,
$\chi(\gamma, \kappa)^2 = \frac{1}{\gamma^2}\bigl(1 + \frac{\sigma}{4\mu}(\kappa/\gamma - 1)\bigr)$.
-/
theorem chi_sq {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    chi μ σ γ κ ^ 2 = (1 / γ ^ 2) * (1 + σ / (4 * μ) * (κ / γ - 1)) := by
  rw [chi_def, mul_pow, Real.sq_sqrt (le_of_lt (radicand_chi_pos hμ hσ h)), one_div_pow]

/-- For $\mu, \sigma > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$, $\chi(\gamma, \kappa) \le 1$. -/
theorem chi_le_one {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    chi μ σ γ κ ≤ 1 := by
  have hγ : 0 < γ := by linarith [h.1]
  have hrad : 1 + σ / (4 * μ) * (κ / γ - 1) ≤ γ ^ 2 := by
    have := (upperBound_iff_gammaMinAux_nonneg hμ hσ hγ).mp h.2.2.2
    linarith
  have hsq : chi μ σ γ κ ^ 2 ≤ 1 := by
    rw [chi_sq hμ hσ h, one_div_mul_eq_div, div_le_one (by positivity)]
    exact hrad
  nlinarith [chi_pos hμ hσ h]

/-- For $\mu, \sigma > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$, $\chi(\gamma, \kappa) = 1$ if
and only if $(\gamma, \kappa)$ lies on the border
$\kappa - \gamma = \frac{4\mu}{\sigma}\gamma(\gamma^2 - 1)$. -/
theorem chi_eq_one_iff {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    chi μ σ γ κ = 1 ↔ κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) := by
  have hγ : 0 < γ := by linarith [h.1]
  have hχ : 0 < chi μ σ γ κ := chi_pos hμ hσ h
  have h1 : chi μ σ γ κ = 1 ↔ chi μ σ γ κ ^ 2 = 1 :=
    ⟨fun heq ↦ by rw [heq, one_pow], fun hsq ↦ by nlinarith⟩
  rw [h1, chi_sq hμ hσ h]
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  constructor
  · intro hsq
    field_simp at hsq ⊢
    linarith
  · intro hbd
    field_simp at hbd ⊢
    linarith

/-- For $\mu, \sigma > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$, $\chi(\gamma, \kappa) < 1$ if
and only if $(\gamma, \kappa)$ is an interior parameter. -/
theorem chi_lt_one_iff {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    chi μ σ γ κ < 1 ↔ κ - γ < 4 * μ / σ * γ * (γ ^ 2 - 1) := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp only [chi_le_one hμ hσ h, h.2.2.2, true_and, ne_eq, chi_eq_one_iff hμ hσ h]

/-- The first period length component $\mathfrak{l}_1(\gamma, \kappa)$ is positive on
$\mathfrak{E}$. -/
theorem periodLengths_fst_pos {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    0 < (periodLengths μ σ γ κ).1 := by
  classical
  rw [periodLengths_def]
  have hρ := rho_pos hμ h
  have hχ := chi_pos hμ hσ h
  split_ifs
  · exact one_div_pos.mpr hρ
  · exact one_div_pos.mpr (mul_pos hρ hχ)

/-- The second period length component $\mathfrak{l}_2(\gamma, \kappa)$ is positive on
$\mathfrak{E}$. -/
theorem periodLengths_snd_pos {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    0 < (periodLengths μ σ γ κ).2 := by
  classical
  rw [periodLengths_def]
  have hρ := rho_pos hμ h
  split_ifs with hbd
  · exact one_div_pos.mpr hρ
  · have hlt : chi μ σ γ κ < 1 := (chi_lt_one_iff hμ hσ h).mpr (lt_of_le_of_ne h.2.2.2 hbd)
    have hχ := chi_pos hμ hσ h
    exact one_div_pos.mpr (mul_pos hρ (Real.sqrt_pos.mpr (by nlinarith)))

/-- Both components of the period vector `periodVec μ σ γ κ` are positive on $\mathfrak{E}$. -/
theorem periodVec_pos {μ σ γ κ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (h : (γ, κ) ∈ admissibleRegion μ σ) :
    ∀ j : Fin 2, 0 < periodVec μ σ γ κ j := by
  intro j
  fin_cases j
  · exact periodLengths_fst_pos hμ hσ h
  · exact periodLengths_snd_pos hμ hσ h

/-- In the border case, $1 / L_1 = \rho(\gamma, \kappa)$. -/
theorem one_div_periodVec_zero_eq_border {μ σ γ κ : ℝ}
    (hbd : κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    1 / periodVec μ σ γ κ 0 = rho μ γ κ := by
  classical
  rw [periodVec_zero, periodLengths_def, ite_eq_left hbd, one_div_one_div]

/-- In the border case, $1 / L_2 = \rho(\gamma, \kappa)$. -/
theorem one_div_periodVec_one_eq_border {μ σ γ κ : ℝ}
    (hbd : κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    1 / periodVec μ σ γ κ 1 = rho μ γ κ := by
  classical
  rw [periodVec_one, periodLengths_def, ite_eq_left hbd, one_div_one_div]

/-- In the interior case, $1 / L_1 = \rho(\gamma, \kappa) \chi(\gamma, \kappa)$. -/
theorem one_div_periodVec_zero_eq_interior {μ σ γ κ : ℝ}
    (hint : κ - γ ≠ 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    1 / periodVec μ σ γ κ 0 = rho μ γ κ * chi μ σ γ κ := by
  classical
  rw [periodVec_zero, periodLengths_def, ite_eq_right hint, one_div_one_div]

/-- In the interior case, $1 / L_2 = \rho(\gamma, \kappa) \sqrt{1 - \chi(\gamma, \kappa)^2}$. -/
theorem one_div_periodVec_one_eq_interior {μ σ γ κ : ℝ}
    (hint : κ - γ ≠ 4 * μ / σ * γ * (γ ^ 2 - 1)) :
    1 / periodVec μ σ γ κ 1 = rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2) := by
  classical
  rw [periodVec_one, periodLengths_def, ite_eq_right hint, one_div_one_div]

/-! ### Kernel frequency set $V(\gamma, \kappa)$ and integer modes $V_{\mathbb{Z}}(\gamma, \kappa)$
-/

/-- The scaled Fourier frequency $\xi = (k_0 / L_0, k_1 / L_1) \in (\mathbb{Z}/L_0) \times
(\mathbb{Z}/L_1)$ associated to a period vector $L$ and integer mode $k$. -/
noncomputable def latticeFreq (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) : ℝ × ℝ :=
  ((k 0 : ℝ) / L 0, (k 1 : ℝ) / L 1)

/-- Definitional unfolding of `latticeFreq`. -/
theorem latticeFreq_def (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    latticeFreq L k = ((k 0 : ℝ) / L 0, (k 1 : ℝ) / L 1) :=
  rfl

@[simp, grind =]
theorem latticeFreq_fst (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    (latticeFreq L k).1 = (k 0 : ℝ) / L 0 :=
  rfl

@[simp, grind =]
theorem latticeFreq_snd (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    (latticeFreq L k).2 = (k 1 : ℝ) / L 1 :=
  rfl

/-- The kernel frequency set
$V(\gamma, \kappa) = \{\rho(\gamma,\kappa)(s_1 \chi(\gamma,\kappa),
s_2\sqrt{1 - \chi(\gamma,\kappa)^2}) : s_1, s_2 \in \{-1, 1\}\}$. -/
def kernelFreqSet (μ σ γ κ : ℝ) : Set (ℝ × ℝ) :=
  {ξ | ∃ s₁ ∈ ({(-1 : ℝ), 1} : Set ℝ), ∃ s₂ ∈ ({(-1 : ℝ), 1} : Set ℝ),
    ξ = (rho μ γ κ * (s₁ * chi μ σ γ κ),
      rho μ γ κ * (s₂ * Real.sqrt (1 - chi μ σ γ κ ^ 2)))}

/-- Definitional unfolding of `kernelFreqSet`. -/
theorem kernelFreqSet_def (μ σ γ κ : ℝ) :
    kernelFreqSet μ σ γ κ =
      {ξ | ∃ s₁ ∈ ({(-1 : ℝ), 1} : Set ℝ), ∃ s₂ ∈ ({(-1 : ℝ), 1} : Set ℝ),
        ξ = (rho μ γ κ * (s₁ * chi μ σ γ κ),
          rho μ γ κ * (s₂ * Real.sqrt (1 - chi μ σ γ κ ^ 2)))} :=
  rfl

@[simp, grind =]
theorem mem_kernelFreqSet {μ σ γ κ : ℝ} {ξ : ℝ × ℝ} :
    ξ ∈ kernelFreqSet μ σ γ κ ↔
      ∃ s₁ ∈ ({(-1 : ℝ), 1} : Set ℝ), ∃ s₂ ∈ ({(-1 : ℝ), 1} : Set ℝ),
        ξ = (rho μ γ κ * (s₁ * chi μ σ γ κ),
          rho μ γ κ * (s₂ * Real.sqrt (1 - chi μ σ γ κ ^ 2))) :=
  Iff.rfl

/-- The integer mode set $V_{\mathbb{Z}}(\gamma, \kappa) \subset \mathbb{Z}^2$ corresponding to
the kernel frequencies $V(\gamma, \kappa)$ on the adapted torus $\mathbb{T}^2_{\mathfrak{l}}$. -/
noncomputable def kernelModes (μ σ γ κ : ℝ) : Finset (Fin 2 → ℤ) := by
  classical
  exact if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
    {![1, 0], ![-1, 0]}
  else
    {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}

/-- Definitional unfolding of `kernelModes`. -/
theorem kernelModes_def (μ σ γ κ : ℝ) :
    kernelModes μ σ γ κ = by
      classical
      exact if κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1) then
        {![1, 0], ![-1, 0]}
      else
        {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} :=
  rfl

private lemma fin2_int_eq_iff (k : Fin 2 → ℤ) (a b : ℤ) :
    k = ![a, b] ↔ k 0 = a ∧ k 1 = b := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption

/-- Exact correspondence between lattice frequencies in $V(\gamma, \kappa)$ and integer modes in
`kernelModes μ σ γ κ` for $(\gamma, \kappa) \in \mathfrak{E}$ and adapted periods
$L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) (k : Fin 2 → ℤ) :
    latticeFreq (periodVec μ σ γ κ) k ∈ kernelFreqSet μ σ γ κ ↔
      k ∈ kernelModes μ σ γ κ := by
  classical
  have hρ0 : rho μ γ κ ≠ 0 := ne_of_gt (rho_pos hμ h)
  have hχ0 : chi μ σ γ κ ≠ 0 := ne_of_gt (chi_pos hμ hσ h)
  by_cases hbd : κ - γ = 4 * μ / σ * γ * (γ ^ 2 - 1)
  · have hχ1 : chi μ σ γ κ = 1 := (chi_eq_one_iff hμ hσ h).mpr hbd
    have hfreq0 : (k 0 : ℝ) / periodVec μ σ γ κ 0 = (k 0 : ℝ) * rho μ γ κ := by
      rw [div_eq_mul_one_div, one_div_periodVec_zero_eq_border hbd]
    have hfreq1 : (k 1 : ℝ) / periodVec μ σ γ κ 1 = (k 1 : ℝ) * rho μ γ κ := by
      rw [div_eq_mul_one_div, one_div_periodVec_one_eq_border hbd]
    rw [kernelModes_def, ite_eq_left hbd, mem_kernelFreqSet]
    simp only [latticeFreq_def, hfreq0, hfreq1, hχ1, one_pow, sub_self, Real.sqrt_zero,
      mul_zero, mul_one, Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton, fin2_int_eq_iff]
    constructor
    · rintro ⟨s₁, hs₁, _, _, h0, h1⟩
      have hk1Z : k 1 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hρ0)
      have hk0 : (k 0 : ℝ) = s₁ := mul_right_cancel₀ hρ0 (by linarith)
      rcases hs₁ with rfl | rfl
      · right; exact ⟨by exact_mod_cast hk0, hk1Z⟩
      · left; exact ⟨by exact_mod_cast hk0, hk1Z⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · refine ⟨1, by simp, 1, by simp, ?_, ?_⟩ <;> simp [h0, h1]
      · refine ⟨-1, by simp, 1, by simp, ?_, ?_⟩ <;> simp [h0, h1]
  · have hχlt : chi μ σ γ κ < 1 := (chi_lt_one_iff hμ hσ h).mpr (lt_of_le_of_ne h.2.2.2 hbd)
    have hχpos := chi_pos hμ hσ h
    have ha0 : rho μ γ κ * chi μ σ γ κ ≠ 0 := mul_ne_zero hρ0 hχ0
    have hb0 : rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2) ≠ 0 :=
      mul_ne_zero hρ0 (ne_of_gt (Real.sqrt_pos.mpr (by nlinarith)))
    have hfreq0 :
        (k 0 : ℝ) / periodVec μ σ γ κ 0 = (k 0 : ℝ) * (rho μ γ κ * chi μ σ γ κ) := by
      rw [div_eq_mul_one_div, one_div_periodVec_zero_eq_interior hbd]
    have hfreq1 :
        (k 1 : ℝ) / periodVec μ σ γ κ 1 =
          (k 1 : ℝ) * (rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2)) := by
      rw [div_eq_mul_one_div, one_div_periodVec_one_eq_interior hbd]
    rw [kernelModes_def, ite_eq_right hbd, mem_kernelFreqSet]
    simp only [latticeFreq_def, hfreq0, hfreq1, Prod.mk.injEq, Finset.mem_insert,
      Finset.mem_singleton, fin2_int_eq_iff]
    constructor
    · rintro ⟨s₁, hs₁, s₂, hs₂, h0, h1⟩
      have hk0 : (k 0 : ℝ) = s₁ := mul_right_cancel₀ ha0 (by linarith)
      have hk1 : (k 1 : ℝ) = s₂ := mul_right_cancel₀ hb0 (by linarith)
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · right; right; right; exact ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
      · right; right; left; exact ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
      · right; left; exact ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
      · left; exact ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨1, by simp, 1, by simp, by simp [h0], by simp [h1]⟩
      · exact ⟨1, by simp, -1, by simp, by simp [h0], by simp [h1]⟩
      · exact ⟨-1, by simp, 1, by simp, by simp [h0], by simp [h1]⟩
      · exact ⟨-1, by simp, -1, by simp, by simp [h0], by simp [h1]⟩

/-- The integer mode set `kernelModes` is closed under negation $k \mapsto -k$. -/
theorem kernelModes_neg_mem {μ σ γ κ : ℝ} {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    -k ∈ kernelModes μ σ γ κ := by
  classical
  rw [kernelModes_def] at hk ⊢
  split_ifs at hk ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, fin2_int_eq_iff, Pi.neg_apply] at hk ⊢
  · rcases hk with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; omega
    · left; omega
  · rcases hk with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; right; right; omega
    · right; right; left; omega
    · right; left; omega
    · left; omega

/-- The integer mode set `kernelModes` is closed under reflection in the second coordinate. -/
theorem kernelModes_reflect_snd_mem {μ σ γ κ : ℝ} {k : Fin 2 → ℤ}
    (hk : k ∈ kernelModes μ σ γ κ) :
    ![k 0, -k 1] ∈ kernelModes μ σ γ κ := by
  classical
  rw [kernelModes_def] at hk ⊢
  split_ifs at hk ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, fin2_int_eq_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk ⊢
  · rcases hk with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; omega
    · right; omega
  · rcases hk with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; left; omega
    · left; omega
    · right; right; right; omega
    · right; right; left; omega

/-- The integer mode set `kernelModes` is closed under reflection in the first coordinate. -/
theorem kernelModes_reflect_fst_mem {μ σ γ κ : ℝ} {k : Fin 2 → ℤ}
    (hk : k ∈ kernelModes μ σ γ κ) :
    ![-k 0, k 1] ∈ kernelModes μ σ γ κ := by
  classical
  rw [kernelModes_def] at hk ⊢
  split_ifs at hk ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, fin2_int_eq_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk ⊢
  · rcases hk with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; omega
    · left; omega
  · rcases hk with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; right; left; omega
    · right; right; right; omega
    · left; omega
    · right; left; omega

/-- The zero mode is never in `kernelModes`. -/
theorem zero_notMem_kernelModes (μ σ γ κ : ℝ) :
    (0 : Fin 2 → ℤ) ∉ kernelModes μ σ γ κ := by
  classical
  rw [kernelModes_def]
  split_ifs <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, fin2_int_eq_iff, Pi.zero_apply] <;>
    omega

/-- Every mode in `kernelModes` has nonzero first component. -/
theorem kernelModes_fst_ne_zero {μ σ γ κ : ℝ} {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    k 0 ≠ 0 := by
  classical
  rw [kernelModes_def] at hk
  split_ifs at hk <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, fin2_int_eq_iff] at hk <;>
    omega

/-- Every mode $k \in V_{\mathbb{Z}}(\gamma, \kappa)$ maps to a frequency on the circle of radius
$\rho(\gamma, \kappa)$. -/
theorem latticeFreq_norm_sq_of_mem_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    (latticeFreq (periodVec μ σ γ κ) k).1 ^ 2 + (latticeFreq (periodVec μ σ γ κ) k).2 ^ 2 =
      rho μ γ κ ^ 2 := by
  rcases (latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes hμ hσ h k).mpr hk with
    ⟨s₁, hs₁, s₂, hs₂, heq⟩
  have hs1 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hsub : 0 ≤ 1 - chi μ σ γ κ ^ 2 := by nlinarith [chi_le_one hμ hσ h, chi_pos hμ hσ h]
  rw [heq]; dsimp only
  calc
    (rho μ γ κ * (s₁ * chi μ σ γ κ)) ^ 2 +
        (rho μ γ κ * (s₂ * Real.sqrt (1 - chi μ σ γ κ ^ 2))) ^ 2
      = rho μ γ κ ^ 2 * (s₁ ^ 2 * chi μ σ γ κ ^ 2 +
          s₂ ^ 2 * Real.sqrt (1 - chi μ σ γ κ ^ 2) ^ 2) := by ring
    _ = rho μ γ κ ^ 2 * (1 * chi μ σ γ κ ^ 2 + 1 * (1 - chi μ σ γ κ ^ 2)) := by
          rw [hs1, hs2, Real.sq_sqrt hsub]
    _ = rho μ γ κ ^ 2 := by ring

/-- Every mode $k \in V_{\mathbb{Z}}(\gamma, \kappa)$ has first frequency component squared equal
to $\rho(\gamma, \kappa)^2 \chi(\gamma, \kappa)^2$. -/
theorem latticeFreq_fst_sq_of_mem_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    (latticeFreq (periodVec μ σ γ κ) k).1 ^ 2 = rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by
  rcases (latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes hμ hσ h k).mpr hk with
    ⟨s₁, hs₁, _, _, heq⟩
  have hs1 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  rw [heq]; dsimp only
  calc
    (rho μ γ κ * (s₁ * chi μ σ γ κ)) ^ 2
      = rho μ γ κ ^ 2 * s₁ ^ 2 * chi μ σ γ κ ^ 2 := by ring
    _ = rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by rw [hs1, mul_one]

/-! ### The reduced Fourier symbol $q_{\gamma, \kappa}(\xi)$ -/

/-- The Fourier symbol $q_{\gamma, \kappa}(\xi)$ of the reduced scalar operator $Q(\gamma, \kappa)$
(up to the biharmonic factor $(4\pi^2 |\xi|^2)^{-2}$):
$$q_{\gamma,\kappa}(\xi) = 2\pi i \xi_1 (\gamma - \kappa + 16\pi^2\mu\gamma|\xi|^2)
  - 4\pi^2(|\xi|^2 - \gamma^2\xi_1^2 + 4\pi^2\sigma|\xi|^4).$$ -/
noncomputable def qSymbol (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) : ℂ :=
  2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
      (((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ) -
    4 * Real.pi ^ 2 *
      (((ξ.1 ^ 2 + ξ.2 ^ 2) - γ ^ 2 * ξ.1 ^ 2 +
        4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `qSymbol`. -/
theorem qSymbol_def (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) :
    qSymbol μ σ γ κ ξ =
      2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
          (((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ) -
        4 * Real.pi ^ 2 *
          (((ξ.1 ^ 2 + ξ.2 ^ 2) - γ ^ 2 * ξ.1 ^ 2 +
            4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Real part of `qSymbol`. -/
@[simp, grind =]
theorem qSymbol_re (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) :
    (qSymbol μ σ γ κ ξ).re =
      -4 * Real.pi ^ 2 *
        ((ξ.1 ^ 2 + ξ.2 ^ 2) - γ ^ 2 * ξ.1 ^ 2 +
          4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2) := by
  have heq :
      qSymbol μ σ γ κ ξ =
        ((-4 * Real.pi ^ 2 *
            ((ξ.1 ^ 2 + ξ.2 ^ 2) - γ ^ 2 * ξ.1 ^ 2 +
              4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2) : ℝ) : ℂ) +
          ((2 * Real.pi * ξ.1 *
            ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2)) : ℝ) : ℂ) * Complex.I := by
    rw [qSymbol_def]
    push_cast
    ring
  rw [heq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

/-- Imaginary part of `qSymbol`. -/
@[simp, grind =]
theorem qSymbol_im (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) :
    (qSymbol μ σ γ κ ξ).im =
      2 * Real.pi * ξ.1 * ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2)) := by
  have heq :
      qSymbol μ σ γ κ ξ =
        ((-4 * Real.pi ^ 2 *
            ((ξ.1 ^ 2 + ξ.2 ^ 2) - γ ^ 2 * ξ.1 ^ 2 +
              4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2) : ℝ) : ℂ) +
          ((2 * Real.pi * ξ.1 *
            ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2)) : ℝ) : ℂ) * Complex.I := by
    rw [qSymbol_def]
    push_cast
    ring
  rw [heq, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

/-- Negating the frequency conjugates the symbol: $q_{\gamma,\kappa}(-\xi) =
\overline{q_{\gamma,\kappa}(\xi)}$. -/
theorem qSymbol_neg_eq_conj (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) :
    qSymbol μ σ γ κ (-ξ.1, -ξ.2) = starRingEnd ℂ (qSymbol μ σ γ κ ξ) := by
  apply Complex.ext
  · simp only [qSymbol_re, Complex.conj_re]; ring
  · simp only [qSymbol_im, Complex.conj_im]; ring

/-- The symbol is even in the second frequency variable. -/
theorem qSymbol_reflect_snd (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) :
    qSymbol μ σ γ κ (ξ.1, -ξ.2) = qSymbol μ σ γ κ ξ := by
  apply Complex.ext
  · simp only [qSymbol_re]; ring
  · simp only [qSymbol_im]; ring

/-- Reflecting both parameters and the first frequency leaves the symbol invariant:
$q_{-\gamma,-\kappa}(-\xi_1, \xi_2) = q_{\gamma,\kappa}(\xi_1, \xi_2)$. -/
theorem qSymbol_neg_params_reflect_fst (μ σ γ κ : ℝ) (ξ : ℝ × ℝ) :
    qSymbol μ σ (-γ) (-κ) (-ξ.1, ξ.2) = qSymbol μ σ γ κ ξ := by
  apply Complex.ext
  · simp only [qSymbol_re]; ring
  · simp only [qSymbol_im]; ring

private lemma qSymbol_eq_zero_iff_parts {μ σ γ κ : ℝ} {ξ : ℝ × ℝ} :
    qSymbol μ σ γ κ ξ = 0 ↔
      ((ξ.1 ^ 2 + ξ.2 ^ 2) - γ ^ 2 * ξ.1 ^ 2 +
          4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 = 0) ∧
        (ξ.1 * ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2)) = 0) := by
  rw [Complex.ext_iff]
  simp only [qSymbol_re, qSymbol_im, Complex.zero_re, Complex.zero_im]
  constructor
  · intro ⟨hre, him⟩
    refine ⟨(mul_eq_zero.mp hre).resolve_left (by positivity), ?_⟩
    have him' : (2 * Real.pi) *
        (ξ.1 * ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2))) = 0 := by linarith
    exact (mul_eq_zero.mp him').resolve_left (by positivity)
  · intro ⟨h1, h2⟩
    exact ⟨by rw [h1, mul_zero], by
      calc
        2 * Real.pi * ξ.1 * ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2))
          = 2 * Real.pi *
              (ξ.1 * ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2))) := by ring
        _ = 0 := by rw [h2, mul_zero]⟩

private lemma xi_fst_ne_zero_of_qSymbol_eq_zero {μ σ γ κ : ℝ} (hσ : 0 < σ)
    {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) (hq : qSymbol μ σ γ κ ξ = 0) :
    ξ.1 ≠ 0 := by
  intro h1
  have hre := (qSymbol_eq_zero_iff_parts.mp hq).1
  rw [h1] at hre
  have h2 : ξ.2 ≠ 0 := fun h2 ↦ hξ (Prod.ext h1 h2)
  have h2sq : 0 < ξ.2 ^ 2 := sq_pos_of_ne_zero h2
  have h4 : 0 < 4 * Real.pi ^ 2 * σ * (0 ^ 2 + ξ.2 ^ 2) ^ 2 := by positivity
  nlinarith

/-- For $\mu, \sigma > 0$ and $(\gamma, \kappa) \in \mathfrak{E}$, a nonzero frequency
$\xi \in \mathbb{R}^2 \setminus \{0\}$ is a zero of $q_{\gamma, \kappa}$ if and only if
$\xi \in V(\gamma, \kappa)$. -/
theorem qSymbol_eq_zero_iff_of_mem_admissibleRegion {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    qSymbol μ σ γ κ ξ = 0 ↔ ξ ∈ kernelFreqSet μ σ γ κ := by
  have hγ : 0 < γ := by linarith [h.1]
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hρsq := rho_sq hμ h
  have hχsq := chi_sq hμ hσ h
  have hsub_nn : 0 ≤ 1 - chi μ σ γ κ ^ 2 := by nlinarith [chi_le_one hμ hσ h, chi_pos hμ hσ h]
  constructor
  · intro hq
    have hξ1 : ξ.1 ≠ 0 := xi_fst_ne_zero_of_qSymbol_eq_zero hσ hξ hq
    obtain ⟨hre, him⟩ := qSymbol_eq_zero_iff_parts.mp hq
    have him' : (γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) = 0 :=
      (mul_eq_zero.mp him).resolve_left hξ1
    have hnorm : ξ.1 ^ 2 + ξ.2 ^ 2 = rho μ γ κ ^ 2 := by
      rw [hρsq]; field_simp; linarith
    have hfst_sq : ξ.1 ^ 2 = rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by
      have hre' : γ ^ 2 * ξ.1 ^ 2 =
          rho μ γ κ ^ 2 * (1 + 4 * Real.pi ^ 2 * σ * rho μ γ κ ^ 2) := by
        rw [← hnorm]; linarith
      have h4 : 4 * Real.pi ^ 2 * σ * rho μ γ κ ^ 2 = σ / (4 * μ) * (κ / γ - 1) := by
        rw [hρsq]; field_simp; ring
      rw [h4] at hre'
      rw [hχsq]
      have hmul :
          γ ^ 2 * ξ.1 ^ 2 =
            γ ^ 2 * (rho μ γ κ ^ 2 * (1 / γ ^ 2 * (1 + σ / (4 * μ) * (κ / γ - 1)))) := by
        rw [hre']; field_simp
      exact mul_left_cancel₀ (pow_ne_zero 2 hγ0) hmul
    have hsnd_sq : ξ.2 ^ 2 = rho μ γ κ ^ 2 * (1 - chi μ σ γ κ ^ 2) := by linarith
    have hfst_abs : ξ.1 = rho μ γ κ * chi μ σ γ κ ∨ ξ.1 = -(rho μ γ κ * chi μ σ γ κ) := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [mul_pow, hfst_sq]
    have hsnd_abs :
        ξ.2 = rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2) ∨
          ξ.2 = -(rho μ γ κ * Real.sqrt (1 - chi μ σ γ κ ^ 2)) := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [mul_pow, Real.sq_sqrt hsub_nn, hsnd_sq]
    rw [mem_kernelFreqSet]
    rcases hfst_abs with h1 | h1 <;> rcases hsnd_abs with h2 | h2
    · exact ⟨1, by simp, 1, by simp, Prod.ext (by rw [h1]; ring) (by rw [h2]; ring)⟩
    · exact ⟨1, by simp, -1, by simp, Prod.ext (by rw [h1]; ring) (by rw [h2]; ring)⟩
    · exact ⟨-1, by simp, 1, by simp, Prod.ext (by rw [h1]; ring) (by rw [h2]; ring)⟩
    · exact ⟨-1, by simp, -1, by simp, Prod.ext (by rw [h1]; ring) (by rw [h2]; ring)⟩
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    have hs1 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hs2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
    have hnorm :
        (rho μ γ κ * (s₁ * chi μ σ γ κ)) ^ 2 +
          (rho μ γ κ * (s₂ * Real.sqrt (1 - chi μ σ γ κ ^ 2))) ^ 2 = rho μ γ κ ^ 2 := by
      calc
        (rho μ γ κ * (s₁ * chi μ σ γ κ)) ^ 2 +
            (rho μ γ κ * (s₂ * Real.sqrt (1 - chi μ σ γ κ ^ 2))) ^ 2
          = rho μ γ κ ^ 2 * (s₁ ^ 2 * chi μ σ γ κ ^ 2 +
              s₂ ^ 2 * Real.sqrt (1 - chi μ σ γ κ ^ 2) ^ 2) := by ring
        _ = rho μ γ κ ^ 2 * (1 * chi μ σ γ κ ^ 2 + 1 * (1 - chi μ σ γ κ ^ 2)) := by
              rw [hs1, hs2, Real.sq_sqrt hsub_nn]
        _ = rho μ γ κ ^ 2 := by ring
    have hfst : (rho μ γ κ * (s₁ * chi μ σ γ κ)) ^ 2 = rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by
      calc
        (rho μ γ κ * (s₁ * chi μ σ γ κ)) ^ 2 = rho μ γ κ ^ 2 * s₁ ^ 2 * chi μ σ γ κ ^ 2 := by ring
        _ = rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by rw [hs1, mul_one]
    rw [qSymbol_eq_zero_iff_parts]; dsimp only
    rw [hnorm, hfst, hχsq, hρsq]
    constructor
    · field_simp; ring
    · suffices h0 :
          γ - κ + 16 * Real.pi ^ 2 * μ * γ * ((κ / γ - 1) / (16 * Real.pi ^ 2 * μ)) = 0 by
        rw [h0, mul_zero]
      field_simp; ring

/-- For $\mu, \sigma > 0$, $(\gamma, \kappa) \in \mathfrak{E}$, and adapted periods
$L = \mathfrak{l}(\gamma, \kappa)$, a nonzero integer mode $k \ne 0$ satisfies
$q_{\gamma, \kappa}(\mathrm{latticeFreq}\; L\; k) = 0$ if and only if
$k \in V_{\mathbb{Z}}(\gamma, \kappa)$. -/
theorem qSymbol_latticeFreq_eq_zero_iff {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    qSymbol μ σ γ κ (latticeFreq (periodVec μ σ γ κ) k) = 0 ↔ k ∈ kernelModes μ σ γ κ := by
  have hL := periodVec_pos hμ hσ h
  have hξ : latticeFreq (periodVec μ σ γ κ) k ≠ 0 := by
    intro h0; apply hk; funext j
    have h0' := Prod.mk.inj h0
    fin_cases j
    · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h0'.1).resolve_right (ne_of_gt (hL 0)))
    · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h0'.2).resolve_right (ne_of_gt (hL 1)))
  rw [qSymbol_eq_zero_iff_of_mem_admissibleRegion hμ hσ h hξ,
    latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes hμ hσ h k]

private lemma mem_admissibleRegion_of_qSymbol_eq_zero_of_pos {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hγ : 0 < γ)
    {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) (hq : qSymbol μ σ γ κ ξ = 0) :
    (γ, κ) ∈ admissibleRegion μ σ := by
  have hξ1 : ξ.1 ≠ 0 := xi_fst_ne_zero_of_qSymbol_eq_zero hσ hξ hq
  obtain ⟨hre, him⟩ := qSymbol_eq_zero_iff_parts.mp hq
  have him' : (γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) = 0 :=
    (mul_eq_zero.mp him).resolve_left hξ1
  have hnorm_pos : 0 < ξ.1 ^ 2 + ξ.2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hξ1, sq_nonneg ξ.2]
  have hκ_gt_γ : 0 < κ - γ := by
    have hterm : 0 < 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) := by positivity
    linarith
  have hγ_gt_one : 1 < γ := by
    have h4 : 0 < 4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 := by positivity
    have h3 : ξ.1 ^ 2 < γ ^ 2 * ξ.1 ^ 2 := by linarith [sq_nonneg ξ.2]
    have hγ2 : 1 < γ ^ 2 := by nlinarith [sq_pos_of_ne_zero hξ1]
    nlinarith
  have hbd : κ - γ ≤ 4 * μ / σ * γ * (γ ^ 2 - 1) := by
    have hre' : (ξ.1 ^ 2 + ξ.2 ^ 2) * (1 + 4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2)) =
        γ ^ 2 * ξ.1 ^ 2 := by linarith
    have hle1 : (ξ.1 ^ 2 + ξ.2 ^ 2) * (1 + 4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2)) ≤
        γ ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2) := by
      nlinarith [sq_nonneg γ, sq_nonneg ξ.2]
    have hmul : 4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤ γ ^ 2 - 1 := by nlinarith
    have heq : κ - γ = 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) := by linarith
    rw [heq]
    have hσ0 : σ ≠ 0 := ne_of_gt hσ
    have hmul' := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 * μ / σ * γ by positivity)
    have hident :
        4 * μ / σ * γ * (4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2)) =
          16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) := by field_simp; ring
    linarith
  exact ⟨hγ_gt_one, by linarith, hκ_gt_γ, hbd⟩

/-- If $(\gamma, \kappa) \notin \mathfrak{E} \cup (-\mathfrak{E})$, then $q_{\gamma, \kappa}(\xi)$
never vanishes on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem qSymbol_ne_zero_of_not_mem_symmAdmissibleRegion {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ)
    {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    qSymbol μ σ γ κ ξ ≠ 0 := by
  intro hq
  apply hnot
  have hξ1 : ξ.1 ≠ 0 := xi_fst_ne_zero_of_qSymbol_eq_zero hσ hξ hq
  obtain ⟨hre, him⟩ := qSymbol_eq_zero_iff_parts.mp hq
  have him' : (γ - κ) + 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) = 0 :=
    (mul_eq_zero.mp him).resolve_left hξ1
  have hnorm_pos : 0 < ξ.1 ^ 2 + ξ.2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hξ1, sq_nonneg ξ.2]
  have hγ0 : γ ≠ 0 := by
    intro h0; rw [h0] at hre
    have h4 : 0 < 4 * Real.pi ^ 2 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 := by positivity
    nlinarith
  have hκ0 : κ ≠ 0 := by
    intro h0; rw [h0, sub_zero] at him'
    have hfac : 0 < 1 + 16 * Real.pi ^ 2 * μ * (ξ.1 ^ 2 + ξ.2 ^ 2) := by positivity
    have hprod : γ * (1 + 16 * Real.pi ^ 2 * μ * (ξ.1 ^ 2 + ξ.2 ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact hγ0 h1
    · linarith
  rcases lt_or_gt_of_ne hγ0 with hγneg | hγpos <;> rcases lt_or_gt_of_ne hκ0 with hκneg | hκpos
  · right
    have hξ' : (-ξ.1, ξ.2) ≠ 0 := by
      intro h0
      have h0' := Prod.mk.inj h0
      exact hξ (Prod.ext (neg_eq_zero.mp h0'.1) h0'.2)
    have hq' : qSymbol μ σ (-γ) (-κ) (-ξ.1, ξ.2) = 0 := by
      rw [qSymbol_neg_params_reflect_fst, hq]
    exact mem_admissibleRegion_of_qSymbol_eq_zero_of_pos hμ hσ (by linarith) hξ' hq'
  · exfalso
    have hpos : 0 < 16 * Real.pi ^ 2 * μ * (ξ.1 ^ 2 + ξ.2 ^ 2) := by positivity
    nlinarith
  · exfalso
    have hterm : 0 < 16 * Real.pi ^ 2 * μ * γ * (ξ.1 ^ 2 + ξ.2 ^ 2) := by positivity
    linarith
  · left
    exact mem_admissibleRegion_of_qSymbol_eq_zero_of_pos hμ hσ hγpos hξ hq

/-! ### Large-frequency asymptotics and uniform inverse symbol bound -/

/-- For $\sigma > 0$ and arbitrary $(\gamma, \kappa) \in \mathbb{R}^2$, there exists a radius
$R > 0$ such that for all $\xi \in \mathbb{R}^2$ with $|\xi|^2 \ge R$,
$\|q_{\gamma, \kappa}(\xi)\| \ge 8\pi^4 \sigma |\xi|^4$. -/
theorem exists_lower_bound_qSymbol_large {μ σ : ℝ} (hσ : 0 < σ) (γ κ : ℝ) :
    ∃ R > 0, ∀ ξ : ℝ × ℝ, R ≤ ξ.1 ^ 2 + ξ.2 ^ 2 →
      8 * Real.pi ^ 4 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 ≤ ‖qSymbol μ σ γ κ ξ‖ := by
  refine ⟨max 1 ((1 + γ ^ 2) / (2 * Real.pi ^ 2 * σ)), by positivity, ?_⟩
  intro ξ hR
  set r := ξ.1 ^ 2 + ξ.2 ^ 2
  have hr_ge : (1 + γ ^ 2) / (2 * Real.pi ^ 2 * σ) ≤ r := le_trans (le_max_right _ _) hR
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
  have h1 : 1 + γ ^ 2 ≤ 2 * Real.pi ^ 2 * σ * r := by
    have hden : 0 < 2 * Real.pi ^ 2 * σ := by positivity
    have := mul_le_mul_of_nonneg_left hr_ge (le_of_lt hden)
    have hmul : 2 * Real.pi ^ 2 * σ * ((1 + γ ^ 2) / (2 * Real.pi ^ 2 * σ)) = 1 + γ ^ 2 := by
      field_simp
    linarith
  have hlower : -(γ ^ 2 * r) ≤ r - γ ^ 2 * ξ.1 ^ 2 := by
    have : γ ^ 2 * ξ.1 ^ 2 ≤ γ ^ 2 * r :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ξ.2]) (sq_nonneg γ)
    linarith
  have hpart :
      2 * Real.pi ^ 2 * σ * r ^ 2 ≤ r - γ ^ 2 * ξ.1 ^ 2 + 4 * Real.pi ^ 2 * σ * r ^ 2 := by
    nlinarith [sq_nonneg γ]
  have hre_bound : 8 * Real.pi ^ 4 * σ * r ^ 2 ≤ -(qSymbol μ σ γ κ ξ).re := by
    rw [qSymbol_re]
    have hpi2 : 0 < 4 * Real.pi ^ 2 := by positivity
    nlinarith
  calc
    8 * Real.pi ^ 4 * σ * r ^ 2 ≤ -(qSymbol μ σ γ κ ξ).re := hre_bound
    _ ≤ |(qSymbol μ σ γ κ ξ).re| := neg_le_abs _
    _ ≤ ‖qSymbol μ σ γ κ ξ‖ := Complex.abs_re_le_norm _

/-- Large-frequency limit of the reduced multiplier:
$(4\pi^2|\xi|^2)^2 / q_{\gamma, \kappa}(\xi) \to -1/\sigma$ as $|\xi|^2 \to \infty$. -/
theorem tendsto_biharmonic_div_qSymbol {μ σ : ℝ} (hσ : 0 < σ) (γ κ : ℝ) :
    Tendsto
      (fun ξ : ℝ × ℝ ↦
        (((4 * Real.pi ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ 2 : ℝ) : ℂ) / qSymbol μ σ γ κ ξ)
      (comap (fun ξ : ℝ × ℝ ↦ ξ.1 ^ 2 + ξ.2 ^ 2) atTop)
      (𝓝 ((-1 / σ : ℝ) : ℂ)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  have hq_div :
      Tendsto
        (fun ξ : ℝ × ℝ ↦
          qSymbol μ σ γ κ ξ / (((4 * Real.pi ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ 2 : ℝ) : ℂ))
        (comap (fun ξ : ℝ × ℝ ↦ ξ.1 ^ 2 + ξ.2 ^ 2) atTop)
        (𝓝 ((-σ : ℝ) : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    set C : ℝ :=
      (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ| + 2 * Real.pi * (1 + γ ^ 2)) / (8 * Real.pi ^ 3)
    have hC_nn : 0 ≤ C := by positivity
    refine Filter.eventually_atTop.mpr ⟨max 1 ((C + 1) / ε) ^ 2, ?_⟩
    intro r hr ξ hξr
    have hr1 : 1 ≤ r := by nlinarith [le_max_left (1 : ℝ) ((C + 1) / ε)]
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hsqrt_ge : (C + 1) / ε ≤ Real.sqrt r := by
      have hmax_nn : 0 ≤ max 1 ((C + 1) / ε) := le_trans zero_le_one (le_max_left _ _)
      have hle : max 1 ((C + 1) / ε) ≤ Real.sqrt r := by
        rw [← Real.sqrt_sq hmax_nn]; exact Real.sqrt_le_sqrt hr
      exact le_trans (le_max_right _ _) hle
    have hξ1_abs : |ξ.1| ≤ Real.sqrt r := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ.2])
    have hre_diff :
        (qSymbol μ σ γ κ ξ / (((4 * Real.pi ^ 2 * r) ^ 2 : ℝ) : ℂ) - ((-σ : ℝ) : ℂ)).re =
          -((r - γ ^ 2 * ξ.1 ^ 2) / (4 * Real.pi ^ 2 * r ^ 2)) := by
      rw [Complex.sub_re, Complex.div_ofReal_re, qSymbol_re, hξr, Complex.ofReal_re]
      field_simp; ring
    have him_diff :
        (qSymbol μ σ γ κ ξ / (((4 * Real.pi ^ 2 * r) ^ 2 : ℝ) : ℂ) - ((-σ : ℝ) : ℂ)).im =
          (ξ.1 * ((γ - κ) + 16 * Real.pi ^ 2 * μ * γ * r)) / (8 * Real.pi ^ 3 * r ^ 2) := by
      rw [Complex.sub_im, Complex.div_ofReal_im, qSymbol_im, hξr, Complex.ofReal_im]
      field_simp; ring
    have hre_le :
        |(qSymbol μ σ γ κ ξ / (((4 * Real.pi ^ 2 * r) ^ 2 : ℝ) : ℂ) - ((-σ : ℝ) : ℂ)).re| ≤
          (1 + γ ^ 2) / (4 * Real.pi ^ 2 * Real.sqrt r) := by
      rw [hre_diff, abs_neg, abs_div, abs_of_pos (show 0 < 4 * Real.pi ^ 2 * r ^ 2 by positivity)]
      have hnum : |r - γ ^ 2 * ξ.1 ^ 2| ≤ (1 + γ ^ 2) * r := by
        have h1 : γ ^ 2 * ξ.1 ^ 2 ≤ γ ^ 2 * r :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ξ.2]) (sq_nonneg γ)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg γ, sq_nonneg ξ.1]
      have hle_r : |r - γ ^ 2 * ξ.1 ^ 2| / (4 * Real.pi ^ 2 * r ^ 2) ≤
          (1 + γ ^ 2) / (4 * Real.pi ^ 2 * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos_fac : 0 < 4 * Real.pi ^ 2 * r := by positivity
        have hmul := mul_le_mul_of_nonneg_right hnum (le_of_lt hpos_fac)
        linarith
      have hsqrt_le_r : Real.sqrt r ≤ r := by
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr_pos)
        have h1 : 1 ≤ Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
        nlinarith
      exact le_trans hle_r (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [sq_pos_of_ne_zero hpi]))
    have him_le :
        |(qSymbol μ σ γ κ ξ / (((4 * Real.pi ^ 2 * r) ^ 2 : ℝ) : ℂ) - ((-σ : ℝ) : ℂ)).im| ≤
          (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) / (8 * Real.pi ^ 3 * Real.sqrt r) := by
      rw [him_diff, abs_div, abs_of_pos (show 0 < 8 * Real.pi ^ 3 * r ^ 2 by positivity), abs_mul]
      have hlin : |(γ - κ) + 16 * Real.pi ^ 2 * μ * γ * r| ≤
          (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) * r := by
        have hterm : |16 * Real.pi ^ 2 * μ * γ * r| = 16 * Real.pi ^ 2 * |μ * γ| * r := by
          have heq : 16 * Real.pi ^ 2 * μ * γ * r = (16 * Real.pi ^ 2 * r) * (μ * γ) := by ring
          rw [heq, abs_mul, abs_of_pos (show 0 < 16 * Real.pi ^ 2 * r by positivity)]
          ring
        calc
          |(γ - κ) + 16 * Real.pi ^ 2 * μ * γ * r|
            ≤ |γ - κ| + |16 * Real.pi ^ 2 * μ * γ * r| := abs_add_le _ _
          _ = |γ - κ| + 16 * Real.pi ^ 2 * |μ * γ| * r := by rw [hterm]
          _ ≤ |γ - κ| * r + 16 * Real.pi ^ 2 * |μ * γ| * r := by nlinarith [abs_nonneg (γ - κ)]
          _ = (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) * r := by ring
      have hprod := mul_le_mul hξ1_abs hlin (abs_nonneg _) (le_of_lt hsqrt_pos)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr_pos)
      calc
        |ξ.1| * |(γ - κ) + 16 * Real.pi ^ 2 * μ * γ * r| * (8 * Real.pi ^ 3 * Real.sqrt r)
          ≤ Real.sqrt r * ((|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) * r) *
              (8 * Real.pi ^ 3 * Real.sqrt r) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) *
              (8 * Real.pi ^ 3 * r * (Real.sqrt r * Real.sqrt r)) := by ring
        _ = (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) * (8 * Real.pi ^ 3 * r ^ 2) := by
            rw [hsq]; ring
    rw [dist_eq_norm, hξr]
    set z : ℂ := qSymbol μ σ γ κ ξ / (((4 * Real.pi ^ 2 * r) ^ 2 : ℝ) : ℂ) - ((-σ : ℝ) : ℂ)
    have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hsum_eq :
        (1 + γ ^ 2) / (4 * Real.pi ^ 2 * Real.sqrt r) +
          (|γ - κ| + 16 * Real.pi ^ 2 * |μ * γ|) / (8 * Real.pi ^ 3 * Real.sqrt r) =
          C / Real.sqrt r := by dsimp only [C]; field_simp; ring
    have hlt_eps : C / Real.sqrt r < ε := by
      rw [div_lt_iff₀ hsqrt_pos]
      have := (div_le_iff₀ hε).mp hsqrt_ge
      linarith
    linarith
  have hinv := hq_div.inv₀ (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hσ0))
  have hlim : (((-σ : ℝ) : ℂ))⁻¹ = ((-1 / σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]; congr 1; field_simp
  rw [hlim] at hinv
  exact hinv.congr (fun ξ ↦ inv_div _ _)

private lemma int_mem_Icc_of_div_sq_lt {L R : ℝ} (hL : 0 < L) {m : ℤ}
    (hm : ((m : ℝ) / L) ^ 2 < R) :
    m ∈ Finset.Icc (-(⌈L * Real.sqrt R⌉ + 1)) (⌈L * Real.sqrt R⌉ + 1) := by
  have habs : |(m : ℝ)| ≤ L * Real.sqrt R := by
    have h1 : |(m : ℝ) / L| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_of_lt hm)
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h1
    linarith
  have hle : |(m : ℝ)| ≤ ((⌈L * Real.sqrt R⌉ + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.le_ceil (L * Real.sqrt R)]
  rw [abs_le] at hle
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

/-- Uniform bound on the inverse multiplier across all nonzero integer modes where the symbol does
not vanish: for any $\sigma > 0$, any period vector $L$ with $L_j > 0$, and any
$(\gamma, \kappa) \in \mathbb{R}^2$, there exists $C > 0$ such that
$\|(4\pi^2|\xi|^2)^2 / q_{\gamma,\kappa}(\xi)\| \le C$ for every $k \ne 0$ with
$q_{\gamma,\kappa}(\xi) \ne 0$ ($\xi = \mathrm{latticeFreq}\; L\; k$). -/
theorem exists_uniform_bound_biharmonic_div_qSymbol {μ σ : ℝ} (hσ : 0 < σ)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) :
    ∃ C > 0, ∀ k : Fin 2 → ℤ, k ≠ 0 → qSymbol μ σ γ κ (latticeFreq L k) ≠ 0 →
      ‖(((4 * Real.pi ^ 2 *
        ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) : ℂ) /
        qSymbol μ σ γ κ (latticeFreq L k)‖ ≤ C := by
  classical
  obtain ⟨R, hRpos, hRbound⟩ := exists_lower_bound_qSymbol_large (μ := μ) hσ γ κ
  set B₀ : ℤ := ⌈L 0 * Real.sqrt R⌉ + 1
  set B₁ : ℤ := ⌈L 1 * Real.sqrt R⌉ + 1
  let S : Finset (Fin 2 → ℤ) :=
    (Finset.Icc (-B₀) B₀ ×ˢ Finset.Icc (-B₁) B₁).image (fun p : ℤ × ℤ ↦ ![p.1, p.2])
  let g : (Fin 2 → ℤ) → ℝ := fun k ↦
    if qSymbol μ σ γ κ (latticeFreq L k) = 0 then 0
    else
      ‖(((4 * Real.pi ^ 2 *
        ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) : ℂ) /
        qSymbol μ σ γ κ (latticeFreq L k)‖
  have hS_ne : S.Nonempty := by
    refine ⟨![0, 0], Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · have h0 : (0 : ℤ) ≤ ⌈L 0 * Real.sqrt R⌉ :=
        Int.ceil_nonneg (mul_nonneg (le_of_lt (hL 0)) (Real.sqrt_nonneg R))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have h1 : (0 : ℤ) ≤ ⌈L 1 * Real.sqrt R⌉ :=
        Int.ceil_nonneg (mul_nonneg (le_of_lt (hL 1)) (Real.sqrt_nonneg R))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨max (2 / σ) (S.sup' hS_ne g),
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / σ) (le_max_left _ _), ?_⟩
  intro k _ hq
  set ξ := latticeFreq L k
  by_cases hlarge : R ≤ ξ.1 ^ 2 + ξ.2 ^ 2
  · have hqlow := hRbound ξ hlarge
    have hr_pos : 0 < ξ.1 ^ 2 + ξ.2 ^ 2 := lt_of_lt_of_le hRpos hlarge
    have hden_pos : 0 < 8 * Real.pi ^ 4 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 := by positivity
    have hnum_nn : 0 ≤ (4 * Real.pi ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ 2 := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnum_nn]
    have hle := div_le_div_of_nonneg_left hnum_nn hden_pos hqlow
    have hsimp :
        (4 * Real.pi ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ 2 /
          (8 * Real.pi ^ 4 * σ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2) = 2 / σ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hσ0 : σ ≠ 0 := ne_of_gt hσ
      have hr0 : ξ.1 ^ 2 + ξ.2 ^ 2 ≠ 0 := ne_of_gt hr_pos
      field_simp; ring
    exact le_trans (by linarith) (le_max_left _ _)
  · push Not at hlarge
    have hk_mem : k ∈ S := by
      refine Finset.mem_image.mpr ⟨(k 0, k 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact int_mem_Icc_of_div_sq_lt (hL 0) (by
          change ξ.1 ^ 2 < R; linarith [sq_nonneg ξ.2])
      · exact int_mem_Icc_of_div_sq_lt (hL 1) (by
          change ξ.2 ^ 2 < R; linarith [sq_nonneg ξ.1])
      · funext j; fin_cases j <;> rfl
    have hgk : g k =
        ‖(((4 * Real.pi ^ 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ^ 2 : ℝ) : ℂ) / qSymbol μ σ γ κ ξ‖ := by
      dsimp only [g, ξ]
      exact ite_eq_right hq
    exact le_trans (hgk ▸ Finset.le_sup' g hk_mem) (le_max_right _ _)

/-! ### Concrete numerical non-vacuity witnesses ($\mu = 3/20$, $\sigma = 2$) -/

/-- Interior non-vacuity witness matching the physical plot parameters $\mu = 3/20$, $\sigma = 2$:
$(5, 10) \in \mathfrak{E}$ is an interior parameter. -/
theorem interior_witness_mem_admissibleRegion :
    IsInteriorParam (3 / 20) 2 5 10 := by
  simp only [isInteriorParam_iff, mem_admissibleRegion]
  norm_num

/-- Border non-vacuity witness for $\mu = 3/20$, $\sigma = 2$:
$(2, 19/5) \in \mathfrak{E}$ lies on the boundary
$\kappa - \gamma = \frac{4\mu}{\sigma}\gamma(\gamma^2 - 1)$. -/
theorem border_witness_mem_admissibleRegion :
    IsBorderParam (3 / 20) 2 2 (19 / 5) := by
  simp only [isBorderParam_iff, mem_admissibleRegion]
  norm_num

/-- Negative symmetric witness for $\mu = 3/20$, $\sigma = 2$:
$(-5, -10) \in \mathfrak{E} \cup (-\mathfrak{E})$. -/
theorem neg_witness_mem_symmAdmissibleRegion :
    ((-5 : ℝ), (-10 : ℝ)) ∈ symmAdmissibleRegion (3 / 20) 2 := by
  rw [← neg_mem_symmAdmissibleRegion_iff]
  simp only [neg_neg, mem_symmAdmissibleRegion]
  exact Or.inl interior_witness_mem_admissibleRegion.1

/-- Non-admissible witness at the origin: $(0, 0) \notin \mathfrak{E} \cup (-\mathfrak{E})$. -/
theorem zero_not_mem_symmAdmissibleRegion :
    ((0 : ℝ), (0 : ℝ)) ∉ symmAdmissibleRegion (3 / 20) 2 := by
  apply not_mem_symmAdmissibleRegion_of_abs_kappa_le_one
  norm_num

/-- Non-admissible small-tilt witness: $(2, 1/2) \notin \mathfrak{E} \cup (-\mathfrak{E})$. -/
theorem small_tilt_not_mem_symmAdmissibleRegion :
    ((2 : ℝ), (1 / 2 : ℝ)) ∉ symmAdmissibleRegion (3 / 20) 2 := by
  apply not_mem_symmAdmissibleRegion_of_abs_kappa_le_one
  norm_num

/-- Non-admissible uphill-wave witness: $(-2, 1) \notin \mathfrak{E} \cup (-\mathfrak{E})$. -/
theorem uphill_not_mem_symmAdmissibleRegion :
    ((-2 : ℝ), (1 : ℝ)) ∉ symmAdmissibleRegion (3 / 20) 2 := by
  apply not_mem_symmAdmissibleRegion_of_uphill
  norm_num

end Papers.arxiv_2407_03478

end
