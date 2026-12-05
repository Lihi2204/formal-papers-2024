module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Cosmological Definitions for Gravitational Reheating

Core constants, equation-of-state parameters, mode frequencies, inflaton potentials, slow-roll
parameters, and maximum reheating temperature expressions used across the formalization of
`arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds in oscillating backgrounds"
by J. de Haro, L. Aresté Saló, and S. Pan).

## Main declarations

* `conformalCoupling`, `gRehSM`: conformal coupling `1 / 6` and Standard Model relativistic
  degrees of freedom `106.75`.
* `stefanBoltzmannPrefactor`, `reheatingTempPrefactor`: radiation-temperature conversion factors
  `(30 / (π ^ 2 * gReh)) ^ (1 / 4)` and `(90 / (π ^ 2 * gReh)) ^ (1 / 4)`.
* `effectiveEoS`, `bgScalingExponent`: oscillating-background effective equation-of-state parameter
  `(n - 1) / (n + 1)` and energy-density scaling exponent `6 * n / (n + 1)`.
* `modeFreq`: conformally coupled scalar mode frequency `√(k ^ 2 + mχ ^ 2 * a t ^ 2)`.
* `slowRollEpsilon`, `slowRollEta`, `tModelPotential`, `alphaAttractorPotential`, `quadPotential`:
  slow-roll parameters and inflaton potentials.
* `reheatingTempMax`, `reheatingTempMaxInfty`: closed-form maximum gravitational reheating
  temperatures for finite `n` and the stiff-matter limit `n → ∞`.

## Source correspondence

* `main.tex` (arXiv:2411.01671v1), Sections II, III, and V:
  - Eq. `(1)` (`main.tex:141`), Eq. `(5)` (`main.tex:180`), Eq. `(9)` (`main.tex:202`),
  - Eqs. `(20)`, `(29)`, `(30)` (`main.tex:290-296,373-387`),
  - Sections III.A–III.B (`main.tex:487,677`), Section V (`main.tex:1136-1149`).

## Formalization notes

* `alphaAttractorPotential` uses `Mpl ^ 4` in place of the dimensionally misprinted `Mpl` in
  Eq. `(63)` (`main.tex:677`), matching `main.tex:141,709`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01671

/-! ### Physical Constants and Stefan–Boltzmann Prefactors -/

/-- Conformal coupling constant `ξ = 1 / 6` between the massive scalar field and the Ricci
scalar. -/
noncomputable def conformalCoupling : ℝ := (1 : ℝ) / 6

/-- Propositional unfolding of `conformalCoupling`. -/
lemma conformalCoupling_def : conformalCoupling = (1 : ℝ) / 6 := rfl

/-- Evaluation of `conformalCoupling`. -/
@[simp, grind =]
lemma conformalCoupling_apply : conformalCoupling = (1 : ℝ) / 6 := rfl

/-- Effective number of relativistic degrees of freedom in the Standard Model at reheating,
`g_reh = 106.75`. -/
def gRehSM : ℝ := (106.75 : ℝ)

/-- Propositional unfolding of `gRehSM`. -/
lemma gRehSM_def : gRehSM = (106.75 : ℝ) := rfl

/-- Evaluation of `gRehSM`. -/
@[simp, grind =]
lemma gRehSM_apply : gRehSM = (106.75 : ℝ) := rfl

/-- Positivity of `gRehSM`. -/
lemma gRehSM_pos : 0 < gRehSM := by
  rw [gRehSM_apply]
  norm_num

/-- Stefan–Boltzmann prefactor `(30 / (π ^ 2 * gReh)) ^ (1 / 4)` converting radiation energy
density `ρ ^ (1 / 4)` into temperature. -/
noncomputable def stefanBoltzmannPrefactor (gReh : ℝ) : ℝ :=
  (30 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4)

/-- Function-level unfolding of `stefanBoltzmannPrefactor`. -/
lemma stefanBoltzmannPrefactor_def :
    stefanBoltzmannPrefactor = fun gReh ↦ (30 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) := rfl

/-- Pointwise evaluation of `stefanBoltzmannPrefactor`. -/
@[simp, grind =]
lemma stefanBoltzmannPrefactor_apply (gReh : ℝ) :
    stefanBoltzmannPrefactor gReh = (30 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) := rfl

/-- Positivity of `stefanBoltzmannPrefactor gReh` whenever `0 < gReh`. -/
lemma stefanBoltzmannPrefactor_pos {gReh : ℝ} (hg : 0 < gReh) :
    0 < stefanBoltzmannPrefactor gReh := by
  rw [stefanBoltzmannPrefactor_apply]
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos) hg)) _

/-- Reheating-temperature prefactor `(90 / (π ^ 2 * gReh)) ^ (1 / 4)` factoring out `3 ^ (1 / 4)`
from `ρ_{B,END} = 3 H_{END} ^ 2 M_pl ^ 2`. -/
noncomputable def reheatingTempPrefactor (gReh : ℝ) : ℝ :=
  (90 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4)

/-- Function-level unfolding of `reheatingTempPrefactor`. -/
lemma reheatingTempPrefactor_def :
    reheatingTempPrefactor = fun gReh ↦ (90 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) := rfl

/-- Pointwise evaluation of `reheatingTempPrefactor`. -/
@[simp, grind =]
lemma reheatingTempPrefactor_apply (gReh : ℝ) :
    reheatingTempPrefactor gReh = (90 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) := rfl

/-- Positivity of `reheatingTempPrefactor gReh` whenever `0 < gReh`. -/
lemma reheatingTempPrefactor_pos {gReh : ℝ} (hg : 0 < gReh) :
    0 < reheatingTempPrefactor gReh := by
  rw [reheatingTempPrefactor_apply]
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos) hg)) _

/-- Relation `reheatingTempPrefactor gReh = stefanBoltzmannPrefactor gReh * 3 ^ (1 / 4)` for
`0 ≤ gReh`. -/
lemma reheatingTempPrefactor_eq_stefanBoltzmann_mul {gReh : ℝ} (hg : 0 ≤ gReh) :
    reheatingTempPrefactor gReh = stefanBoltzmannPrefactor gReh * (3 : ℝ) ^ ((1 : ℝ) / 4) := by
  have hden : 0 ≤ Real.pi ^ 2 * gReh := mul_nonneg (sq_nonneg _) hg
  have hfrac : 0 ≤ 30 / (Real.pi ^ 2 * gReh) := div_nonneg (by norm_num) hden
  rw [reheatingTempPrefactor_apply, stefanBoltzmannPrefactor_apply,
    show (90 : ℝ) / (Real.pi ^ 2 * gReh) = (30 / (Real.pi ^ 2 * gReh)) * 3 by ring,
    Real.mul_rpow hfrac (by norm_num)]

/-! ### Effective Equation of State and Background Scaling -/

/-- Effective equation-of-state parameter `w_eff = (n - 1) / (n + 1)` of an oscillating inflaton
in a potential behaving like `φ ^ (2 * n)` near its minimum. -/
noncomputable def effectiveEoS (n : ℝ) : ℝ := (n - 1) / (n + 1)

/-- Function-level unfolding of `effectiveEoS`. -/
lemma effectiveEoS_def : effectiveEoS = fun n ↦ (n - 1) / (n + 1) := rfl

/-- Pointwise evaluation of `effectiveEoS`. -/
@[simp, grind =]
lemma effectiveEoS_apply (n : ℝ) : effectiveEoS n = (n - 1) / (n + 1) := rfl

/-- Background energy-density scale-factor exponent `3 * (1 + effectiveEoS n)`. -/
noncomputable def bgScalingExponent (n : ℝ) : ℝ := 3 * (1 + effectiveEoS n)

/-- Function-level unfolding of `bgScalingExponent`. -/
lemma bgScalingExponent_def : bgScalingExponent = fun n ↦ 3 * (1 + effectiveEoS n) := rfl

/-- Pointwise evaluation of `bgScalingExponent`. -/
@[simp, grind =]
lemma bgScalingExponent_apply (n : ℝ) : bgScalingExponent n = 3 * (1 + effectiveEoS n) := rfl

/-- Simplified rational form `bgScalingExponent n = 6 * n / (n + 1)` for `n ≠ -1`. -/
lemma bgScalingExponent_eq {n : ℝ} (hn : n + 1 ≠ 0) :
    bgScalingExponent n = 6 * n / (n + 1) := by
  rw [bgScalingExponent_apply, effectiveEoS_apply]
  field_simp [hn]
  ring

/-! ### Conformally Coupled Scalar Mode Frequency -/

/-- Time-dependent frequency `ω_k(t) = √(k ^ 2 + mχ ^ 2 * a(t) ^ 2)` of the `k`-th Fourier mode
for a conformally coupled scalar field of mass `mχ`. -/
noncomputable def modeFreq (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 + mχ ^ 2 * a t ^ 2)

/-- Function-level unfolding of `modeFreq`. -/
lemma modeFreq_def (k mχ : ℝ) (a : ℝ → ℝ) :
    modeFreq k mχ a = fun t ↦ Real.sqrt (k ^ 2 + mχ ^ 2 * a t ^ 2) := rfl

/-- Pointwise evaluation of `modeFreq`. -/
@[simp, grind =]
lemma modeFreq_apply (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    modeFreq k mχ a t = Real.sqrt (k ^ 2 + mχ ^ 2 * a t ^ 2) := rfl

/-- Nonnegativity of `modeFreq`. -/
lemma modeFreq_nonneg (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) : 0 ≤ modeFreq k mχ a t :=
  Real.sqrt_nonneg _

/-- Squared mode frequency identity `modeFreq k mχ a t ^ 2 = k ^ 2 + mχ ^ 2 * a t ^ 2`. -/
lemma modeFreq_sq (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    modeFreq k mχ a t ^ 2 = k ^ 2 + mχ ^ 2 * a t ^ 2 := by
  rw [modeFreq_apply, Real.sq_sqrt (by positivity)]

/-- Positivity of `modeFreq` when either `k ≠ 0` or `mχ ≠ 0 ∧ a t ≠ 0`. -/
lemma modeFreq_pos {k mχ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (h : k ≠ 0 ∨ (mχ ≠ 0 ∧ a t ≠ 0)) : 0 < modeFreq k mχ a t := by
  rw [modeFreq_apply, Real.sqrt_pos]
  rcases h with hk | ⟨hm, ha⟩
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (by positivity)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hm)
      (sq_pos_of_ne_zero ha))

/-- Mass-scale lower bound `|mχ * a t| ≤ modeFreq k mχ a t`. -/
lemma abs_mass_mul_le_modeFreq (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    |mχ * a t| ≤ modeFreq k mχ a t := by
  rw [modeFreq_apply, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg k]

/-- Wave-number lower bound `|k| ≤ modeFreq k mχ a t`. -/
lemma abs_k_le_modeFreq (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    |k| ≤ modeFreq k mχ a t := by
  rw [modeFreq_apply, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg mχ, sq_nonneg (a t)]

/-- AM–GM lower bound `2 * |k| * |mχ * a t| ≤ modeFreq k mχ a t ^ 2`. -/
lemma two_mul_abs_le_modeFreq_sq (k mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    2 * |k| * |mχ * a t| ≤ modeFreq k mχ a t ^ 2 := by
  rw [modeFreq_sq]
  have h : 0 ≤ (|k| - |mχ * a t|) ^ 2 := sq_nonneg _
  have h1 : |k| ^ 2 = k ^ 2 := sq_abs k
  have h2 : |mχ * a t| ^ 2 = mχ ^ 2 * a t ^ 2 := by rw [sq_abs]; ring
  nlinarith

/-! ### Inflaton Potentials and Slow-Roll Parameters -/

/-- First potential slow-roll parameter `ε = (M_pl ^ 2 / 2) * (V' φ / V φ) ^ 2`. -/
noncomputable def slowRollEpsilon (Mpl : ℝ) (V V' : ℝ → ℝ) (φ : ℝ) : ℝ :=
  Mpl ^ 2 / 2 * (V' φ / V φ) ^ 2

/-- Function-level unfolding of `slowRollEpsilon`. -/
lemma slowRollEpsilon_def (Mpl : ℝ) (V V' : ℝ → ℝ) :
    slowRollEpsilon Mpl V V' = fun φ ↦ Mpl ^ 2 / 2 * (V' φ / V φ) ^ 2 := rfl

/-- Pointwise evaluation of `slowRollEpsilon`. -/
@[simp, grind =]
lemma slowRollEpsilon_apply (Mpl : ℝ) (V V' : ℝ → ℝ) (φ : ℝ) :
    slowRollEpsilon Mpl V V' φ = Mpl ^ 2 / 2 * (V' φ / V φ) ^ 2 := rfl

/-- Second potential slow-roll parameter `η = M_pl ^ 2 * (V'' φ / V φ)`. -/
noncomputable def slowRollEta (Mpl : ℝ) (V V'' : ℝ → ℝ) (φ : ℝ) : ℝ :=
  Mpl ^ 2 * (V'' φ / V φ)

/-- Function-level unfolding of `slowRollEta`. -/
lemma slowRollEta_def (Mpl : ℝ) (V V'' : ℝ → ℝ) :
    slowRollEta Mpl V V'' = fun φ ↦ Mpl ^ 2 * (V'' φ / V φ) := rfl

/-- Pointwise evaluation of `slowRollEta`. -/
@[simp, grind =]
lemma slowRollEta_apply (Mpl : ℝ) (V V'' : ℝ → ℝ) (φ : ℝ) :
    slowRollEta Mpl V V'' φ = Mpl ^ 2 * (V'' φ / V φ) := rfl

/-- T-model / exponential inflationary potential
`V_n(φ) = λ * M_pl ^ 4 * (1 - exp (-√(2 / 3) * φ / M_pl)) ^ (2 * n)`. -/
noncomputable def tModelPotential (lam Mpl : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  lam * Mpl ^ 4 * (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n)

/-- Function-level unfolding of `tModelPotential`. -/
lemma tModelPotential_def (lam Mpl : ℝ) (n : ℕ) :
    tModelPotential lam Mpl n =
      fun φ ↦ lam * Mpl ^ 4 * (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n) := rfl

/-- Pointwise evaluation of `tModelPotential`. -/
@[simp, grind =]
lemma tModelPotential_apply (lam Mpl : ℝ) (n : ℕ) (φ : ℝ) :
    tModelPotential lam Mpl n φ =
      lam * Mpl ^ 4 * (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n) := rfl

/-- Hyperbolic-tangent `α`-attractor inflationary potential
`V_n(φ) = λ * M_pl ^ 4 * (√6 * tanh (φ / (√6 * M_pl))) ^ (2 * n)`. -/
noncomputable def alphaAttractorPotential (lam Mpl : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  lam * Mpl ^ 4 * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n)

/-- Function-level unfolding of `alphaAttractorPotential`. -/
lemma alphaAttractorPotential_def (lam Mpl : ℝ) (n : ℕ) :
    alphaAttractorPotential lam Mpl n =
      fun φ ↦ lam * Mpl ^ 4 * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n) := rfl

/-- Pointwise evaluation of `alphaAttractorPotential`. -/
@[simp, grind =]
lemma alphaAttractorPotential_apply (lam Mpl : ℝ) (n : ℕ) (φ : ℝ) :
    alphaAttractorPotential lam Mpl n φ =
      lam * Mpl ^ 4 * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n) := rfl

/-- Quadratic inflaton potential `V(φ) = (1 / 2) * mφ ^ 2 * φ ^ 2`. -/
noncomputable def quadPotential (mφ φ : ℝ) : ℝ := (1 / 2 : ℝ) * mφ ^ 2 * φ ^ 2

/-- Function-level unfolding of `quadPotential`. -/
lemma quadPotential_def (mφ : ℝ) :
    quadPotential mφ = fun φ ↦ (1 / 2 : ℝ) * mφ ^ 2 * φ ^ 2 := rfl

/-- Pointwise evaluation of `quadPotential`. -/
@[simp, grind =]
lemma quadPotential_apply (mφ φ : ℝ) :
    quadPotential mφ φ = (1 / 2 : ℝ) * mφ ^ 2 * φ ^ 2 := rfl

/-! ### Maximum Gravitational Reheating Temperature Formulas -/

/-- Maximum gravitational reheating temperature `T_reh^max(n)` for effective EoS index `n > 1`,
attained when heavy-particle decay concludes at the onset of particle domination. -/
noncomputable def reheatingTempMax (gReh Θ₁ H_END Mpl n : ℝ) : ℝ :=
  reheatingTempPrefactor gReh * Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl)

/-- Function-level unfolding of `reheatingTempMax`. -/
lemma reheatingTempMax_def (gReh Θ₁ H_END Mpl : ℝ) :
    reheatingTempMax gReh Θ₁ H_END Mpl =
      fun n ↦ reheatingTempPrefactor gReh * Θ₁ ^ (n / (2 * (n - 1))) *
        Real.sqrt (H_END * Mpl) := rfl

/-- Pointwise evaluation of `reheatingTempMax`. -/
@[simp, grind =]
lemma reheatingTempMax_apply (gReh Θ₁ H_END Mpl n : ℝ) :
    reheatingTempMax gReh Θ₁ H_END Mpl n =
      reheatingTempPrefactor gReh * Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl) := rfl

/-- Stiff-matter (`n → ∞`, `w_eff = 1`) limit of the maximum gravitational reheating temperature:
`T_reh^max(∞) = (90 / (π ^ 2 * gReh)) ^ (1 / 4) * √(Θ₁ * H_END * M_pl)`. -/
noncomputable def reheatingTempMaxInfty (gReh Θ₁ H_END Mpl : ℝ) : ℝ :=
  reheatingTempPrefactor gReh * Real.sqrt (Θ₁ * H_END * Mpl)

/-- Function-level unfolding of `reheatingTempMaxInfty`. -/
lemma reheatingTempMaxInfty_def :
    reheatingTempMaxInfty =
      fun gReh Θ₁ H_END Mpl ↦ reheatingTempPrefactor gReh * Real.sqrt (Θ₁ * H_END * Mpl) := rfl

/-- Pointwise evaluation of `reheatingTempMaxInfty`. -/
@[simp, grind =]
lemma reheatingTempMaxInfty_apply (gReh Θ₁ H_END Mpl : ℝ) :
    reheatingTempMaxInfty gReh Θ₁ H_END Mpl =
      reheatingTempPrefactor gReh * Real.sqrt (Θ₁ * H_END * Mpl) := rfl

end Papers.arxiv_2411_01671
