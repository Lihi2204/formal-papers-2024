/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Tikko, "Introduction: Swarm-based
   gradient descent for non convex optimization", arXiv:2404.00005,
   https://arxiv.org/abs/2404.00005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00005.BandConvergence

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flatness Classification and SBGD Convergence Rates

Formalization of Section 5.3 of `Thesis.tex` (`arXiv:2404.00005`),
establishing the local Łojasiewicz inequality (`\eqref{eg:toj}`), its reduction to the
Polyak–Łojasiewicz inequality (`\eqref{eg:pol}`) at flatness exponent `β = 2`, the discrete
Riccati decay inequality (`\eqref{eg:5.3.4}`), and both branches of Theorem 5.4:
linear/exponential convergence for `β = 2` and algebraic
`O(k ^ (-β / (2 - β)))` convergence for `β ∈ (1, 2)` in the canonical regime where the active
minimizer coincides with the heaviest agent.

## Main declarations

* `HasLojasiewiczOn`, `HasPolyakLojasiewiczOn`,
  `hasPolyakLojasiewiczOn_of_lojasiewicz_two`: local Łojasiewicz (`\eqref{eg:toj}`) and
  Polyak–Łojasiewicz (`\eqref{eg:pol}`) flatness conditions and the `β = 2` reduction.
* `canonicalMinStep`, `lojasiewiczRateConstant`: canonical minimum step length
  `h_- = (2 γ / L) (1 - λ)` and sharp sublinear rate constant
  `C(γ, λ, μ, β) = ((β / (2 - β)) L / (2 γ λ (1 - λ))) ^ (β / (2 - β)) (1 / μ) ^ (2 / (2 - β))`.
* `sbgdMinVal_canonical_step_decrease`, `sbgdMinVal_pl_one_step`, `sbgdMinVal_pl_linear_rate`,
  `sbgdMinVal_pl_linear_rate_subseq`: canonical one-step decrease and the `β = 2` exponential
  convergence rate in Theorem 5.4.
* `riccati_rpow_decay_bound`, `sbgdMinVal_lojasiewicz_sublinear_rate`,
  `sbgdMinVal_lojasiewicz_sublinear_rate_subseq`: discrete Riccati decay bound and the
  `β ∈ (1, 2)` algebraic convergence rate in Theorem 5.4.

## Source correspondence

From `Thesis.tex` (`arXiv:2404.00005`), Section 5.3:

* Łojasiewicz condition (`\eqref{eg:toj}`): `HasLojasiewiczOn`.
* Polyak–Łojasiewicz condition (`\eqref{eg:pol}`): `HasPolyakLojasiewiczOn`,
  `hasPolyakLojasiewiczOn_of_lojasiewicz_two`.
* Theorem 5.4: `canonicalMinStep`, `lojasiewiczRateConstant`,
  `sbgdMinVal_canonical_step_decrease`, `sbgdMinVal_pl_linear_rate`,
  `sbgdMinVal_pl_linear_rate_subseq`, `riccati_rpow_decay_bound`,
  `sbgdMinVal_lojasiewicz_sublinear_rate`, `sbgdMinVal_lojasiewicz_sublinear_rate_subseq`.

## Formalization Notes

In `Thesis.tex:982–984` (proof of Theorem 5.4 for `β ∈ (1, 2)`), the Riccati constant omits the
factor `(β / (2 - β)) ^ (β / (2 - β))` arising from `β' = β / (2 - β) > 1`; see
`README.md#formalization-notes` and `errata_thm54_riccati_constant_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00005

open Filter Finset

section FlatnessConditions

variable {E : Type*} [NormedAddCommGroup E]

/-- Local Łojasiewicz inequality (`\eqref{eg:toj}`) at `xStar` on `NStar`:
`μ * |F x - F xStar| ≤ ‖g x‖ ^ β` for all `x ∈ NStar`. -/
def HasLojasiewiczOn (F : E → ℝ) (g : E → E) (xStar : E) (μ β : ℝ) (NStar : Set E) : Prop :=
  ∀ x ∈ NStar, μ * |F x - F xStar| ≤ ‖g x‖ ^ β

/-- Defining equality for `HasLojasiewiczOn`. -/
theorem hasLojasiewiczOn_def (F : E → ℝ) (g : E → E) (xStar : E) (μ β : ℝ) (NStar : Set E) :
    HasLojasiewiczOn F g xStar μ β NStar =
      (∀ x ∈ NStar, μ * |F x - F xStar| ≤ ‖g x‖ ^ β) := by
  unfold HasLojasiewiczOn; rfl

/-- Unfolding characterization of `HasLojasiewiczOn`. -/
@[simp, grind =]
theorem hasLojasiewiczOn_iff {F : E → ℝ} {g : E → E} {xStar : E} {μ β : ℝ} {NStar : Set E} :
    HasLojasiewiczOn F g xStar μ β NStar ↔
      ∀ x ∈ NStar, μ * |F x - F xStar| ≤ ‖g x‖ ^ β := by
  unfold HasLojasiewiczOn; rfl

/-- Local Polyak–Łojasiewicz inequality (`\eqref{eg:pol}`) at `xStar` on `NStar`:
`μ * (F x - F xStar) ≤ ‖g x‖ ^ 2` for all `x ∈ NStar`. -/
def HasPolyakLojasiewiczOn (F : E → ℝ) (g : E → E) (xStar : E) (μ : ℝ)
    (NStar : Set E) : Prop :=
  ∀ x ∈ NStar, μ * (F x - F xStar) ≤ ‖g x‖ ^ 2

/-- Defining equality for `HasPolyakLojasiewiczOn`. -/
theorem hasPolyakLojasiewiczOn_def (F : E → ℝ) (g : E → E) (xStar : E) (μ : ℝ)
    (NStar : Set E) :
    HasPolyakLojasiewiczOn F g xStar μ NStar =
      (∀ x ∈ NStar, μ * (F x - F xStar) ≤ ‖g x‖ ^ 2) := by
  unfold HasPolyakLojasiewiczOn; rfl

/-- Unfolding characterization of `HasPolyakLojasiewiczOn`. -/
@[simp, grind =]
theorem hasPolyakLojasiewiczOn_iff {F : E → ℝ} {g : E → E} {xStar : E} {μ : ℝ}
    {NStar : Set E} :
    HasPolyakLojasiewiczOn F g xStar μ NStar ↔
      ∀ x ∈ NStar, μ * (F x - F xStar) ≤ ‖g x‖ ^ 2 := by
  unfold HasPolyakLojasiewiczOn; rfl

/-- At flatness exponent `β = 2` with `0 ≤ μ`, the Łojasiewicz inequality (`\eqref{eg:toj}`)
implies the Polyak–Łojasiewicz inequality (`\eqref{eg:pol}`). -/
theorem hasPolyakLojasiewiczOn_of_lojasiewicz_two {F : E → ℝ} {g : E → E} {xStar : E} {μ : ℝ}
    {NStar : Set E} (hμ : 0 ≤ μ) (hloj : HasLojasiewiczOn F g xStar μ 2 NStar) :
    HasPolyakLojasiewiczOn F g xStar μ NStar := by
  rw [hasPolyakLojasiewiczOn_iff]
  intro x hx
  have h1 := hloj x hx
  rw [Real.rpow_two] at h1
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hμ).trans h1

end FlatnessConditions

section Theorem54

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Canonical minimum step length `h_- := (2 γ / L) (1 - λ)` (`Thesis.tex:960`) when the active
minimizer coincides with the heaviest agent. -/
def canonicalMinStep (L γ lam : ℝ) : ℝ :=
  (2 * γ / L) * (1 - lam)

/-- Defining formula for `canonicalMinStep`. -/
theorem canonicalMinStep_def (L γ lam : ℝ) :
    canonicalMinStep L γ lam = (2 * γ / L) * (1 - lam) := by
  unfold canonicalMinStep; rfl

/-- `canonicalMinStep L γ lam` is strictly positive whenever `0 < L`, `0 < γ`, and `lam < 1`. -/
theorem canonicalMinStep_pos {L γ lam : ℝ} (hL : 0 < L) (hγ0 : 0 < γ) (hlam1 : lam < 1) :
    0 < canonicalMinStep L γ lam := by
  rw [canonicalMinStep_def]
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  positivity

/-- Sharp rate constant
`C(γ, λ, μ, β) := ((β / (2 - β)) * (L / (2 γ λ (1 - λ)))) ^ (β / (2 - β)) * (1 / μ) ^ (2 / (2 - β))`
governing the algebraic convergence rate in Theorem 5.4 for `β ∈ (1, 2)`. -/
def lojasiewiczRateConstant (L γ lam μ β : ℝ) : ℝ :=
  ((β / (2 - β)) * (L / (2 * γ * lam * (1 - lam)))) ^ (β / (2 - β)) *
    (1 / μ) ^ (2 / (2 - β))

/-- Defining formula for `lojasiewiczRateConstant`. -/
theorem lojasiewiczRateConstant_def (L γ lam μ β : ℝ) :
    lojasiewiczRateConstant L γ lam μ β =
      ((β / (2 - β)) * (L / (2 * γ * lam * (1 - lam)))) ^ (β / (2 - β)) *
        (1 / μ) ^ (2 / (2 - β)) := by
  unfold lojasiewiczRateConstant; rfl

/-- `lojasiewiczRateConstant` is strictly positive for valid parameters `0 < L, γ, μ`,
`0 < lam < 1`, and `1 < β < 2`. -/
theorem lojasiewiczRateConstant_pos {L γ lam μ β : ℝ} (hL : 0 < L) (hγ0 : 0 < γ) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hμ : 0 < μ) (hβ1 : 1 < β) (hβ2 : β < 2) :
    0 < lojasiewiczRateConstant L γ lam μ β := by
  rw [lojasiewiczRateConstant_def]
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  have h2β : 0 < 2 - β := sub_pos.2 hβ2
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hb1 : 0 < (β / (2 - β)) * (L / (2 * γ * lam * (1 - lam))) := by positivity
  have hb2 : 0 < 1 / μ := one_div_pos.2 hμ
  exact mul_pos (Real.rpow_pos_of_pos hb1 _) (Real.rpow_pos_of_pos hb2 _)

/-- **Canonical one-step decrease (`Thesis.tex:960`):** whenever the active minimizer `i_n`
attains maximum mass after mass redistribution (`relMass m^{n+1} i_n = 1`),
`F(X_-^{n+1}) ≤ F(X_-^n) - λ h_- ‖∇F(X_-^n)‖²` with `h_- = (2 γ / L) (1 - λ)`. -/
theorem sbgdMinVal_canonical_step_decrease {L γ lam : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (x₀ : ι → E) (n : ℕ)
    (hcanon :
      let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      let hm := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      relMass (sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1)).mass
        (chosenMinIdx F s hm) = 1) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤
      sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
        lam * canonicalMinStep L γ lam *
          ‖g (sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n)‖ ^ 2 := by
  dsimp only at hcanon
  let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
  have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
  let iStar := chosenMinIdx F s hm
  let s' := sbgdStep F g L γ lam 1 1 s hm
  have hsucc_eq : sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1) = s' :=
    sbgdRun_succ F g L γ lam 1 1 zero_lt_one x₀ n
  have hdesc := sbgdStep_agent_descent hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one
    s hm iStar
  dsimp only at hdesc
  have hrm : relMass s'.mass iStar = 1 := by rwa [hsucc_eq] at hcanon
  rw [hrm, stepModulation_at_one, mul_one] at hdesc
  have hiStar_pos : 0 < s'.mass iStar := by
    change 0 < (sbgdStep F g L γ lam 1 1 s hm).mass iStar
    rw [sbgdStep_mass]
    exact massUpdate_min_pos F s.pos (isSimplexMass_iff.1 hm).1
      (activeAgents_nonempty_of_isSimplexMass hm) (chosenMinIdx_mass_pos F s hm) 1
  have hnext_le : sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤ F (s'.pos iStar) := by
    have hle := sbgdMinVal_le_apply F g L γ lam 1 1 zero_lt_one x₀ (n + 1)
      (by rw [hsucc_eq]; exact hiStar_pos)
    rwa [hsucc_eq] at hle
  have hpos_i : s.pos iStar = sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n :=
    (sbgdMinPos_def F g L γ lam 1 1 zero_lt_one x₀ n).symm
  rw [hpos_i, ← sbgdMinVal_def F g L γ lam 1 1 zero_lt_one x₀ n] at hdesc
  have hcoeff : lam * canonicalMinStep L γ lam = (2 * γ / L) * (1 - lam) * lam := by
    rw [canonicalMinStep_def]; ring
  rw [hcoeff]
  linarith

/-- One-step Polyak–Łojasiewicz contraction (`Thesis.tex:969–970`): in the canonical regime inside
a Polyak–Łojasiewicz neighborhood `NStar`, the optimality gap contracts by
`1 - 2 μ γ λ (1 - λ) / L`. -/
theorem sbgdMinVal_pl_one_step {L γ lam μ : ℝ} {F : E → ℝ} {g : E → E} {xStar : E}
    {NStar : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hpl : HasPolyakLojasiewiczOn F g xStar μ NStar) (x₀ : ι → E) (n : ℕ)
    (hmem : sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n ∈ NStar)
    (hcanon :
      let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      let hm := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      relMass (sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1)).mass
        (chosenMinIdx F s hm) = 1) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) - F xStar ≤
      (1 - 2 * μ * γ * lam * (1 - lam) / L) *
        (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n - F xStar) := by
  have hdec := sbgdMinVal_canonical_step_decrease hsmooth hL hγ0 hγ1 hlam0 hlam1 x₀ n hcanon
  have hpl_n : μ * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n - F xStar) ≤
      ‖g (sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n)‖ ^ 2 := by
    rw [sbgdMinVal_def]
    exact hpl _ hmem
  have hcoeff_nonneg : 0 ≤ lam * canonicalMinStep L γ lam :=
    mul_nonneg hlam0.le (canonicalMinStep_pos hL hγ0 hlam1).le
  have hmul := mul_le_mul_of_nonneg_left hpl_n hcoeff_nonneg
  have hrew : (lam * canonicalMinStep L γ lam) *
      (μ * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n - F xStar)) =
      (2 * μ * γ * lam * (1 - lam) / L) *
        (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n - F xStar) := by
    rw [canonicalMinStep_def]; ring
  linarith

/-- For any global minimizer `xStar` (`∀ y, F xStar ≤ F y`) with a local Polyak–Łojasiewicz
neighborhood `NStar` containing at least one strictly non-optimal point `F xStar < F x`,
the contraction factor `1 - 2 μ γ λ (1 - λ) / L` lies strictly in `(0, 1)`. -/
theorem pl_contraction_factor_bounds {L γ lam μ : ℝ} {F : E → ℝ} {g : E → E} {xStar : E}
    {NStar : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ : 0 < μ)
    (hpl : HasPolyakLojasiewiczOn F g xStar μ NStar) (hlower : ∀ y : E, F xStar ≤ F y)
    (hex : ∃ x ∈ NStar, F xStar < F x) :
    0 < 1 - 2 * μ * γ * lam * (1 - lam) / L ∧ 1 - 2 * μ * γ * lam * (1 - lam) / L < 1 := by
  obtain ⟨x, hxN, hxgt⟩ := hex
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - (1 / L) • g x)
  have hsub : x - (1 / L) • g x - x = (-(1 / L)) • g x := by rw [neg_smul]; abel
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.2 hL)] at hquad
  have hmin : F xStar ≤ F (x - (1 / L) • g x) := hlower _
  have hcomb : (-(1 / L)) * ‖g x‖ ^ 2 + L / 2 * ((1 / L) * ‖g x‖) ^ 2 =
      -(1 / (2 * L)) * ‖g x‖ ^ 2 := by
    field_simp [hL.ne']; ring
  have hgrad_le : ‖g x‖ ^ 2 ≤ 2 * L * (F x - F xStar) := by
    have h1 : (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ F x - F xStar := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L)
    have h3 : (2 * L) * ((1 / (2 * L)) * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 := by field_simp [hL.ne']
    linarith
  have hμ_le : μ ≤ 2 * L := by
    have hpl_x := hpl x hxN
    have hgap : 0 < F x - F xStar := sub_pos.2 hxgt
    nlinarith
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  have hlam_quarter : lam * (1 - lam) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 1 / 2)]
  have hnum_lt : 2 * μ * γ * lam * (1 - lam) < L := by
    have hprod1 : 2 * μ * (lam * (1 - lam)) ≤ 2 * (2 * L) * (1 / 4) := by
      exact mul_le_mul (by linarith) hlam_quarter (by positivity) (by positivity)
    have hprod2 : 2 * μ * (lam * (1 - lam)) * γ ≤ 2 * (2 * L) * (1 / 4) * γ :=
      mul_le_mul_of_nonneg_right hprod1 hγ0.le
    have hrew1 : 2 * μ * γ * lam * (1 - lam) = 2 * μ * (lam * (1 - lam)) * γ := by ring
    have hrew2 : 2 * (2 * L) * (1 / 4) * γ = L * γ := by ring
    nlinarith
  refine ⟨sub_pos.2 ((div_lt_one hL).2 hnum_lt), ?_⟩
  have hpos_term : 0 < 2 * μ * γ * lam * (1 - lam) / L := by positivity
  linarith

/-- **Theorem 5.4, quadratic Polyak–Łojasiewicz branch (`β = 2`):**
for `n ≥ N₀` in the canonical regime inside a Polyak–Łojasiewicz neighborhood `NStar` with
`0 ≤ 1 - 2 μ γ λ (1 - λ) / L`,
`F(X_-^{N₀ + k}) - F(x^*) ≤ (1 - 2 μ γ λ (1 - λ) / L)^k (F(X_-^{N₀}) - F(x^*))`. -/
theorem sbgdMinVal_pl_linear_rate {L γ lam μ : ℝ} {F : E → ℝ} {g : E → E} {xStar : E}
    {NStar : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hpl : HasPolyakLojasiewiczOn F g xStar μ NStar)
    (hr_nonneg : 0 ≤ 1 - 2 * μ * γ * lam * (1 - lam) / L) (x₀ : ι → E) (N₀ : ℕ)
    (hmem : ∀ n : ℕ, N₀ ≤ n → sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n ∈ NStar)
    (hcanon : ∀ n : ℕ, N₀ ≤ n →
      let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      let hm := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      relMass (sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1)).mass
        (chosenMinIdx F s hm) = 1)
    (k : ℕ) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (N₀ + k) - F xStar ≤
      (1 - 2 * μ * γ * lam * (1 - lam) / L) ^ k *
        (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ N₀ - F xStar) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    have hstep := sbgdMinVal_pl_one_step hsmooth hL hγ0 hγ1 hlam0 hlam1 hpl x₀ (N₀ + m)
      (hmem (N₀ + m) (Nat.le_add_right N₀ m)) (hcanon (N₀ + m) (Nat.le_add_right N₀ m))
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hr_nonneg)

/-- **Theorem 5.4, subsequence form for `β = 2`:**
when the canonical regime and Polyak–Łojasiewicz neighborhood condition hold from `N₀ = 0` with
`0 ≤ 1 - 2 μ γ λ (1 - λ) / L`, any strictly monotone subsequence `φ : ℕ → ℕ` satisfies
`F(X_-^{φ(k)}) - F(x^*) ≤ (1 - 2 μ γ λ (1 - λ) / L)^k (F(X_-^0) - F(x^*))`. -/
theorem sbgdMinVal_pl_linear_rate_subseq {L γ lam μ : ℝ} {F : E → ℝ} {g : E → E} {xStar : E}
    {NStar : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hpl : HasPolyakLojasiewiczOn F g xStar μ NStar)
    (hr_nonneg : 0 ≤ 1 - 2 * μ * γ * lam * (1 - lam) / L) (x₀ : ι → E)
    (hmem : ∀ n : ℕ, sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n ∈ NStar)
    (hcanon : ∀ n : ℕ,
      let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      let hm := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      relMass (sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1)).mass
        (chosenMinIdx F s hm) = 1)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (k : ℕ) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (φ k) - F xStar ≤
      (1 - 2 * μ * γ * lam * (1 - lam) / L) ^ k *
        (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - F xStar) := by
  have hanti := sbgdMinVal_antitone hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one x₀
  have hle_k : sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (φ k) ≤
      sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ k := hanti (hφ.id_le k)
  have hrate := sbgdMinVal_pl_linear_rate hsmooth hL hγ0 hγ1 hlam0 hlam1 hpl hr_nonneg x₀ 0
    (fun n _ ↦ hmem n) (fun n _ ↦ hcanon n) k
  rw [Nat.zero_add] at hrate
  linarith

private lemma bernoulli_neg_rpow_aux {α u : ℝ} (hα : 0 < α) (hu1 : u < 1) :
    1 + α * u ≤ (1 - u) ^ (-α) := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have hlog : Real.log (1 - u) ≤ -u := by
    have hlog_le := Real.log_le_sub_one_of_pos h1u
    linarith
  have hpow : (1 - u) ^ α ≤ Real.exp (-(α * u)) := by
    have hexp_le : Real.exp (α * Real.log (1 - u)) ≤ Real.exp (-(α * u)) :=
      Real.exp_le_exp.2 (by nlinarith)
    rwa [Real.rpow_def_of_pos h1u, mul_comm (Real.log (1 - u)) α]
  have hpow_pos : 0 < (1 - u) ^ α := Real.rpow_pos_of_pos h1u α
  have hinv_eq : (1 - u) ^ (-α) = ((1 - u) ^ α)⁻¹ := Real.rpow_neg h1u.le α
  have h1au : 1 + α * u ≤ (Real.exp (-(α * u)))⁻¹ := by
    have hexp_inv : (Real.exp (-(α * u)))⁻¹ = Real.exp (α * u) := by
      rw [← Real.exp_neg, neg_neg]
    rw [hexp_inv]
    have h_exp := Real.add_one_le_exp (α * u)
    linarith
  have hinv_le : (Real.exp (-(α * u)))⁻¹ ≤ ((1 - u) ^ α)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) hpow_pos).2 hpow
  linarith

private lemma riccati_step_inv_rpow {α c e₀ e₁ : ℝ} (hα : 0 < α) (he₀ : 0 < e₀)
    (he₁ : 0 < e₁) (hstep : e₁ ≤ e₀ - c * e₀ ^ (1 + α)) :
    e₀ ^ (-α) + α * c ≤ e₁ ^ (-α) := by
  set u := c * e₀ ^ α
  have hsplit : e₀ ^ (1 + α) = e₀ * e₀ ^ α := by
    rw [Real.rpow_add he₀, Real.rpow_one]
  have he₁_le : e₁ ≤ e₀ * (1 - u) := by
    have heq : e₀ - c * e₀ ^ (1 + α) = e₀ * (1 - u) := by
      rw [hsplit]; dsimp [u]; ring
    linarith
  have h1u_pos : 0 < 1 - u := by
    by_contra hle; push Not at hle
    have hnonpos : e₀ * (1 - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he₀.le hle
    linarith
  have hu1 : u < 1 := sub_pos.1 h1u_pos
  have hbern : 1 + α * u ≤ (1 - u) ^ (-α) := bernoulli_neg_rpow_aux hα hu1
  have hrpow_le : (e₀ * (1 - u)) ^ (-α) ≤ e₁ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos he₁ he₁_le (by linarith)
  have hmul_rpow : (e₀ * (1 - u)) ^ (-α) = e₀ ^ (-α) * (1 - u) ^ (-α) :=
    Real.mul_rpow he₀.le h1u_pos.le
  have hprod : e₀ ^ (-α) * (1 + α * u) ≤ e₀ ^ (-α) * (1 - u) ^ (-α) :=
    mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg he₀.le _)
  have hcancel : e₀ ^ (-α) * (1 + α * u) = e₀ ^ (-α) + α * c := by
    dsimp [u]
    have h1 : e₀ ^ (-α) * (1 + α * (c * e₀ ^ α)) =
        e₀ ^ (-α) + α * c * (e₀ ^ (-α) * e₀ ^ α) := by ring
    have h2 : e₀ ^ (-α) * e₀ ^ α = 1 := by
      rw [← Real.rpow_add he₀, neg_add_cancel, Real.rpow_zero]
    rw [h1, h2, mul_one]
  linarith

/-- **Discrete Riccati decay bound (`Thesis.tex:977–984`):**
for `1 < β < 2`, `0 < c`, and any nonnegative sequence `E : ℕ → ℝ` satisfying
`E (k + 1) ≤ E k - c * (E k) ^ (2 / β)`, every `k ≥ 1` satisfies
`E k ≤ ((β / (2 - β)) / c) ^ (β / (2 - β)) * (1 / k) ^ (β / (2 - β))`. -/
theorem riccati_rpow_decay_bound {β c : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hc : 0 < c)
    {E : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 0 ≤ E k)
    (hrec : ∀ k : ℕ, E (k + 1) ≤ E k - c * (E k) ^ (2 / β)) {k : ℕ} (hk : 1 ≤ k) :
    E k ≤ ((β / (2 - β)) / c) ^ (β / (2 - β)) * (1 / (k : ℝ)) ^ (β / (2 - β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have h2β : 0 < 2 - β := sub_pos.2 hβ2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  set α := (2 - β) / β
  have hα : 0 < α := div_pos h2β hβ0
  have h2divβ : 2 / β = 1 + α := by
    dsimp [α]; field_simp [hβ0.ne']; ring
  rcases eq_or_lt_of_le (hnonneg k) with hek0 | hek_pos
  · rw [← hek0]
    have hb1 : 0 < (β / (2 - β)) / c := by positivity
    have hb2 : 0 < 1 / (k : ℝ) := one_div_pos.2 hk_pos
    exact (mul_pos (Real.rpow_pos_of_pos hb1 _) (Real.rpow_pos_of_pos hb2 _)).le
  · have hback : ∀ d : ℕ, ∀ j : ℕ, 0 < E (j + d) → 0 < E j := by
      intro d
      induction d with
      | zero => intro j hj; simpa using hj
      | succ m ih =>
        intro j hj_succ
        have hj_m : 0 < E (j + m) := by
          have hstep := hrec (j + m)
          have hrpow_nonneg : 0 ≤ c * (E (j + m)) ^ (2 / β) :=
            mul_nonneg hc.le (Real.rpow_nonneg (hnonneg _) _)
          rw [← Nat.add_assoc] at hj_succ
          linarith
        exact ih j hj_m
    have hpos_le : ∀ j : ℕ, j ≤ k → 0 < E j := by
      intro j hj
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      exact hback d j (hd ▸ hek_pos)
    have hlinear : ∀ j : ℕ, j ≤ k → (E 0) ^ (-α) + (j : ℝ) * (α * c) ≤ (E j) ^ (-α) := by
      intro j hj
      induction j with
      | zero => simp
      | succ m ih =>
        have hm_le : m ≤ k := Nat.le_of_succ_le hj
        have hrec_m := hrec m
        rw [h2divβ] at hrec_m
        have hstep := riccati_step_inv_rpow hα (hpos_le m hm_le) (hpos_le (m + 1) hj) hrec_m
        have ih_m := ih hm_le
        push_cast
        linarith
    have hlower_k : (k : ℝ) * (α * c) ≤ (E k) ^ (-α) := by
      have h0 := Real.rpow_nonneg (hnonneg 0) (-α)
      have hlin := hlinear k le_rfl
      linarith
    have hpow_neg : ((E k) ^ (-α)) ^ (-(1 / α)) ≤ ((k : ℝ) * (α * c)) ^ (-(1 / α)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlower_k (by linarith [one_div_pos.2 hα])
    have hEk_id : ((E k) ^ (-α)) ^ (-(1 / α)) = E k := by
      rw [← Real.rpow_mul (hnonneg k)]
      have hexp : (-α) * (-(1 / α)) = 1 := by field_simp [hα.ne']
      rw [hexp, Real.rpow_one]
    have hinvα : 1 / α = β / (2 - β) := by
      dsimp [α]; field_simp [hβ0.ne', h2β.ne']
    have hrhs_eq : ((k : ℝ) * (α * c)) ^ (-(1 / α)) =
        ((β / (2 - β)) / c) ^ (β / (2 - β)) * (1 / (k : ℝ)) ^ (β / (2 - β)) := by
      have hbase : ((k : ℝ) * (α * c)) ^ (-(1 / α)) =
          (1 / ((k : ℝ) * (α * c))) ^ (1 / α) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← one_div]
      have hfrac : 1 / ((k : ℝ) * (α * c)) = ((β / (2 - β)) / c) * (1 / (k : ℝ)) := by
        dsimp [α]; field_simp [hβ0.ne', h2β.ne', hc.ne', hk_pos.ne']
      rw [hbase, hfrac, Real.mul_rpow (by positivity) (by positivity), hinvα]
    linarith

/-- **Theorem 5.4, sublinear Łojasiewicz branch (`β ∈ (1, 2)`):**
for `n ≥ N₀` in the canonical regime inside a Łojasiewicz neighborhood `NStar` with
`F(x^*) ≤ F(X_-^n)`, every `k ≥ 1` satisfies
`F(X_-^{N₀ + k}) - F(x^*) ≤ C(γ, λ, μ, β) * (1 / k) ^ (β / (2 - β))`. -/
theorem sbgdMinVal_lojasiewicz_sublinear_rate {L γ lam μ β : ℝ} {F : E → ℝ} {g : E → E}
    {xStar : E} {NStar : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ : 0 < μ)
    (hβ1 : 1 < β) (hβ2 : β < 2) (hloj : HasLojasiewiczOn F g xStar μ β NStar)
    (x₀ : ι → E) (N₀ : ℕ)
    (hlower : ∀ n : ℕ, N₀ ≤ n → F xStar ≤ sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n)
    (hmem : ∀ n : ℕ, N₀ ≤ n → sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n ∈ NStar)
    (hcanon : ∀ n : ℕ, N₀ ≤ n →
      let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      let hm := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      relMass (sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1)).mass
        (chosenMinIdx F s hm) = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (N₀ + k) - F xStar ≤
      lojasiewiczRateConstant L γ lam μ β * (1 / (k : ℝ)) ^ (β / (2 - β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have h2β : 0 < 2 - β := sub_pos.2 hβ2
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  let Eseq : ℕ → ℝ := fun m ↦ sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m) - F xStar
  let c : ℝ := lam * canonicalMinStep L γ lam * μ ^ (2 / β)
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos hlam0 (canonicalMinStep_pos hL hγ0 hlam1))
      (Real.rpow_pos_of_pos hμ _)
  have hE_nonneg : ∀ m : ℕ, 0 ≤ Eseq m := fun m ↦
    sub_nonneg.2 (hlower (N₀ + m) (Nat.le_add_right N₀ m))
  have hE_rec : ∀ m : ℕ, Eseq (m + 1) ≤ Eseq m - c * (Eseq m) ^ (2 / β) := by
    intro m
    have hdec := sbgdMinVal_canonical_step_decrease hsmooth hL hγ0 hγ1 hlam0 hlam1 x₀ (N₀ + m)
      (hcanon (N₀ + m) (Nat.le_add_right N₀ m))
    have hloj_m := hloj _ (hmem (N₀ + m) (Nat.le_add_right N₀ m))
    rw [← sbgdMinVal_def F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m)] at hloj_m
    have habs : |sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m) - F xStar| = Eseq m :=
      abs_of_nonneg (hE_nonneg m)
    rw [habs] at hloj_m
    have hrpow_le : (μ * Eseq m) ^ (2 / β) ≤
        (‖g (sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m))‖ ^ β) ^ (2 / β) :=
      Real.rpow_le_rpow (mul_nonneg hμ.le (hE_nonneg m)) hloj_m (by positivity)
    have hgrad_sq : (‖g (sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m))‖ ^ β) ^ (2 / β) =
        ‖g (sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m))‖ ^ 2 := by
      rw [← Real.rpow_mul (norm_nonneg _)]
      have hexp : β * (2 / β) = 2 := by field_simp [hβ0.ne']
      rw [hexp, Real.rpow_two]
    have hmul_rpow : (μ * Eseq m) ^ (2 / β) = μ ^ (2 / β) * (Eseq m) ^ (2 / β) :=
      Real.mul_rpow hμ.le (hE_nonneg m)
    have hcoeff_nonneg : 0 ≤ lam * canonicalMinStep L γ lam :=
      mul_nonneg hlam0.le (canonicalMinStep_pos hL hγ0 hlam1).le
    have hle_grad : μ ^ (2 / β) * (Eseq m) ^ (2 / β) ≤
        ‖g (sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ (N₀ + m))‖ ^ 2 := by
      linarith
    have hmul_step := mul_le_mul_of_nonneg_left hle_grad hcoeff_nonneg
    have hrew : (lam * canonicalMinStep L γ lam) * (μ ^ (2 / β) * (Eseq m) ^ (2 / β)) =
        c * (Eseq m) ^ (2 / β) := by
      dsimp [c]; ring
    dsimp [Eseq]
    rw [← Nat.add_assoc]
    linarith
  have hric := riccati_rpow_decay_bound hβ1 hβ2 hc hE_nonneg hE_rec hk
  have hconst_eq : ((β / (2 - β)) / c) ^ (β / (2 - β)) = lojasiewiczRateConstant L γ lam μ β := by
    rw [lojasiewiczRateConstant_def]
    have hbase : (β / (2 - β)) / c =
        ((β / (2 - β)) * (L / (2 * γ * lam * (1 - lam)))) * (1 / μ) ^ (2 / β) := by
      dsimp [c]
      rw [canonicalMinStep_def, one_div, Real.inv_rpow hμ.le]
      field_simp [hL.ne', hγ0.ne', hlam0.ne', h1lam.ne', h2β.ne', hμ.ne']
    rw [hbase, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp : (2 / β) * (β / (2 - β)) = 2 / (2 - β) := by field_simp [hβ0.ne', h2β.ne']
    rw [hexp]
  dsimp [Eseq] at hric
  rwa [hconst_eq] at hric

/-- **Theorem 5.4, subsequence form for `β ∈ (1, 2)`:**
when the canonical regime and Łojasiewicz neighborhood condition hold from `N₀ = 0`, any strictly
monotone subsequence `φ : ℕ → ℕ` satisfies
`F(X_-^{φ(k)}) - F(x^*) ≤ C(γ, λ, μ, β) * (1 / k) ^ (β / (2 - β))` for every `k ≥ 1`. -/
theorem sbgdMinVal_lojasiewicz_sublinear_rate_subseq {L γ lam μ β : ℝ} {F : E → ℝ} {g : E → E}
    {xStar : E} {NStar : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ : 0 < μ)
    (hβ1 : 1 < β) (hβ2 : β < 2) (hloj : HasLojasiewiczOn F g xStar μ β NStar)
    (x₀ : ι → E) (hlower : ∀ n : ℕ, F xStar ≤ sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n)
    (hmem : ∀ n : ℕ, sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n ∈ NStar)
    (hcanon : ∀ n : ℕ,
      let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      let hm := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
      relMass (sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1)).mass
        (chosenMinIdx F s hm) = 1)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {k : ℕ} (hk : 1 ≤ k) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (φ k) - F xStar ≤
      lojasiewiczRateConstant L γ lam μ β * (1 / (k : ℝ)) ^ (β / (2 - β)) := by
  have hanti := sbgdMinVal_antitone hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one x₀
  have hle_k : sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (φ k) ≤
      sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ k := hanti (hφ.id_le k)
  have hrate := sbgdMinVal_lojasiewicz_sublinear_rate hsmooth hL hγ0 hγ1 hlam0 hlam1 hμ hβ1 hβ2
    hloj x₀ 0 (fun n _ ↦ hlower n) (fun n _ ↦ hmem n) (fun n _ ↦ hcanon n) hk
  rw [Nat.zero_add] at hrate
  linarith

end Theorem54

end Papers.arxiv_2404_00005
