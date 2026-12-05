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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2411_01671.Defs
public import Papers.arxiv_2411_01671.ErrataCounterexamples
public import Papers.arxiv_2411_01671.ReheatingFormulas

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section V: Analytic Results via the Born Approximation

Formalizes the analytic Born-approximation derivation of gravitational reheating in the T-model
oscillating background (Section V of `arXiv:2411.01671v1`, "Gravitational reheating formulas and
bounds in oscillating backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), under standard
Lean axioms:

* Auxiliary oscillating-envelope scalar field `Φ(t) = Φ_END (a_END / a(t)) ^ (3 / (n + 1))`
  satisfying `Φ̇ = -(3 / (n + 1)) H Φ` (`main.tex:1017–1026`).
* Scale-factor expansion `a(t) ≈ ā(t) (1 - φ² / (4 (n + 1) M_pl²))` and effective quadratic
  mode-frequency shift (`main.tex:1027–1048`).
* Born particle-creation rate Eq. `(102)`, leading oscillation frequency `ω_END`, quadratic
  consistency `ω_END ~ m_φ`, and Born-Boltzmann production fraction `Θ₁` Eq. `(106)`
  (`main.tex:1049–1065, 1118–1135`).
* T-model potential derivatives, exact slow-roll parameters `ε, η`, end-of-inflation formula
  Eq. `(107)`, horizon-crossing asymptotics Eqs. `(108)–(111)`, and closed-form Born formulas
  Eqs. `(112)–(113)` with the repaired exponent `-n (n + 1) / (2 (n - 1))` (`main.tex:1136–1181`).

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`), Section V
  (`main.tex:1014–1189`).

## Formalization notes

* Eq. `(111)` (`main.tex:1160`) omits a factor of `3` in `λ` (verified in
  `erratum_eq111_lambda_factor_false`).
* Eq. `(113)` (`main.tex:1180`) misprints the exponent of `(1 - bornTModelRatio n)` as
  `-n (n + 1) / (n - 1)` instead of `-n (n + 1) / (2 (n - 1))` (verified in
  `erratum_eq113_exponent_false`).
-/

public section

namespace Papers.arxiv_2411_01671

open Filter Topology

/-! ### Auxiliary Scalar Field, Scale-Factor Expansion, and Born Decay Rate -/

/-- Auxiliary envelope field `Φ(t) = Φ_END * (a_END / a(t)) ^ (3 / (n + 1))` defined by
`V_n(Φ(t)) = ρ_B(t)` during inflaton oscillations (`main.tex:1024–1025`). -/
@[expose] noncomputable def bornAuxField (Φ_END a_END n : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Φ_END * (a_END / a t) ^ (3 / (n + 1))

/-- Function-level unfolding of `bornAuxField`. -/
lemma bornAuxField_def (Φ_END a_END n : ℝ) (a : ℝ → ℝ) :
    bornAuxField Φ_END a_END n a = fun t ↦ Φ_END * (a_END / a t) ^ (3 / (n + 1)) := rfl

/-- Pointwise evaluation of `bornAuxField`. -/
@[simp, grind =]
lemma bornAuxField_apply (Φ_END a_END n : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    bornAuxField Φ_END a_END n a t = Φ_END * (a_END / a t) ^ (3 / (n + 1)) := rfl

/-- Time derivative `Φ̇ = -(3 / (n + 1)) H Φ` (`main.tex:1020`) of `bornAuxField` when
`H = a' / a t`. -/
theorem hasDerivAt_bornAuxField {Φ_END a_END n t a' : ℝ} {a : ℝ → ℝ}
    (haEND : 0 < a_END) (hat : 0 < a t) (hn1 : n + 1 ≠ 0) (ha : HasDerivAt a a' t) :
    HasDerivAt (bornAuxField Φ_END a_END n a)
      (-(3 / (n + 1)) * (a' / a t) * bornAuxField Φ_END a_END n a t) t := by
  have hu : HasDerivAt (fun s ↦ a_END / a s) (-a_END * a' / a t ^ 2) t := by
    have hdiv := (hasDerivAt_const t a_END).div ha hat.ne'
    refine hdiv.congr_deriv ?_
    ring
  have hratio_pos : 0 < a_END / a t := div_pos haEND hat
  have hrpow := hu.rpow_const (p := 3 / (n + 1)) (Or.inl hratio_pos.ne')
  have hfull := hrpow.const_mul Φ_END
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (bornAuxField_apply Φ_END a_END n a s).symm)).congr_deriv ?_
  have hsub : (a_END / a t) ^ (3 / (n + 1) - 1) =
      (a_END / a t) ^ (3 / (n + 1)) * (a t / a_END) := by
    rw [Real.rpow_sub hratio_pos, Real.rpow_one, div_eq_mul_inv, inv_div]
  rw [hsub, bornAuxField_apply]
  field_simp [haEND.ne', hat.ne', hn1]

/-- Ema-style oscillating scale-factor approximation
`a(t) ≈ a_bar * (1 - φ ^ 2 / (4 (n + 1) M_pl ^ 2))` (`main.tex:1029–1031`). -/
@[expose] noncomputable def bornScaleApprox (a_bar φ Mpl n : ℝ) : ℝ :=
  a_bar * (1 - φ ^ 2 / (4 * (n + 1) * Mpl ^ 2))

/-- Function-level unfolding of `bornScaleApprox`. -/
lemma bornScaleApprox_def :
    bornScaleApprox = fun a_bar φ Mpl n ↦ a_bar * (1 - φ ^ 2 / (4 * (n + 1) * Mpl ^ 2)) := rfl

/-- Pointwise evaluation of `bornScaleApprox`. -/
@[simp, grind =]
lemma bornScaleApprox_apply (a_bar φ Mpl n : ℝ) :
    bornScaleApprox a_bar φ Mpl n = a_bar * (1 - φ ^ 2 / (4 * (n + 1) * Mpl ^ 2)) := rfl

/-- Exact square of `bornScaleApprox` separating the first-order term
`a_bar ^ 2 * (1 - φ ^ 2 / (2 (n + 1) M_pl ^ 2))` (`main.tex:1036–1037`). -/
theorem bornScaleApprox_sq {a_bar φ Mpl n : ℝ} (hn1 : n + 1 ≠ 0) (hM : Mpl ≠ 0) :
    bornScaleApprox a_bar φ Mpl n ^ 2 =
      a_bar ^ 2 * (1 - φ ^ 2 / (2 * (n + 1) * Mpl ^ 2)) +
        a_bar ^ 2 * (φ ^ 2 / (4 * (n + 1) * Mpl ^ 2)) ^ 2 := by
  rw [bornScaleApprox_apply]
  field_simp [hn1, hM]
  ring

/-- First-order squared mode frequency identity (`main.tex:1039–1047`): replacing `a^2` by
`a_END^2 (1 - φ^2 / (2 (n + 1) M_pl^2))` yields the quadratic inflaton-`χ` interaction term
`-(a_END^2 m_χ^2 / (2 (n + 1))) (φ^2 / M_pl^2)`. -/
theorem bornModeFreqSq_approx_eq {k mχ a_END φ Mpl n : ℝ} (hn1 : n + 1 ≠ 0) (hM : Mpl ≠ 0) :
    k ^ 2 + mχ ^ 2 * (a_END ^ 2 * (1 - φ ^ 2 / (2 * (n + 1) * Mpl ^ 2))) =
      k ^ 2 + a_END ^ 2 * mχ ^ 2 -
        a_END ^ 2 * mχ ^ 2 / (2 * (n + 1)) * (φ ^ 2 / Mpl ^ 2) := by
  field_simp [hn1, hM]
  ring

/-- Born creation rate Eq. `(102)` (`main.tex:1050–1051`):
`Γ_χ(t) = m_χ ^ 4 / (16 π (n + 1) ^ 2 ω(t) M_pl ^ 4) * Φ(t) ^ 2`. -/
@[expose] noncomputable def bornDecayRate (mχ ω Mpl n Φ : ℝ) : ℝ :=
  mχ ^ 4 / (16 * Real.pi * (n + 1) ^ 2 * ω * Mpl ^ 4) * Φ ^ 2

/-- Function-level unfolding of `bornDecayRate`. -/
lemma bornDecayRate_def :
    bornDecayRate = fun mχ ω Mpl n Φ ↦
      mχ ^ 4 / (16 * Real.pi * (n + 1) ^ 2 * ω * Mpl ^ 4) * Φ ^ 2 := rfl

/-- Pointwise evaluation of `bornDecayRate`. -/
@[simp, grind =]
lemma bornDecayRate_apply (mχ ω Mpl n Φ : ℝ) :
    bornDecayRate mχ ω Mpl n Φ =
      mχ ^ 4 / (16 * Real.pi * (n + 1) ^ 2 * ω * Mpl ^ 4) * Φ ^ 2 := rfl

/-- Leading inflaton oscillation frequency `ω(t) = √ρ_B(t) / Φ(t)` (`main.tex:1055`). -/
@[expose] noncomputable def bornLeadFreq (ρB Φ : ℝ) : ℝ := Real.sqrt ρB / Φ

/-- Function-level unfolding of `bornLeadFreq`. -/
lemma bornLeadFreq_def : bornLeadFreq = fun ρB Φ ↦ Real.sqrt ρB / Φ := rfl

/-- Pointwise evaluation of `bornLeadFreq`. -/
@[simp, grind =]
lemma bornLeadFreq_apply (ρB Φ : ℝ) : bornLeadFreq ρB Φ = Real.sqrt ρB / Φ := rfl

/-- End-of-inflation leading frequency `ω_END = √3 H_END M_pl / φ_END` (`main.tex:1057–1058`) from
`ρ_{B,END} = 3 H_END ^ 2 M_pl ^ 2` and `Φ_END = φ_END`. -/
theorem bornLeadFreq_end_eq {H_END Mpl φ_END : ℝ} (hH : 0 ≤ H_END) (hM : 0 ≤ Mpl) :
    bornLeadFreq (3 * H_END ^ 2 * Mpl ^ 2) φ_END = Real.sqrt 3 * H_END * Mpl / φ_END := by
  rw [bornLeadFreq_apply,
    show 3 * H_END ^ 2 * Mpl ^ 2 = 3 * (H_END * Mpl) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hH hM), mul_assoc]

/-- Quadratic-potential consistency check (`main.tex:1063–1064`): for `V(Φ) = (1/2) m_φ² Φ²`,
`bornLeadFreq (quadPotential mφ Φ) Φ = m_φ / √2` (order `m_φ`). -/
theorem bornLeadFreq_quad_eq {mφ Φ : ℝ} (hm : 0 ≤ mφ) (hΦ : 0 < Φ) :
    bornLeadFreq (quadPotential mφ Φ) Φ = mφ / Real.sqrt 2 := by
  rw [bornLeadFreq_apply, quadPotential_apply,
    show (1 / 2 : ℝ) * mφ ^ 2 * Φ ^ 2 = (mφ * Φ) ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hm hΦ.le)]
  field_simp [hΦ.ne']

/-- Born energy-density ratio Eq. `(106)` (`main.tex:1130–1134`):
`Θ₁ = 1 / (16 √3 π (n + 1) ^ 2) * (m_χ / M_pl) ^ 4 * (φ_END ^ 3 / (H_END ^ 2 * M_pl))`. -/
@[expose] noncomputable def bornThetaOne (mχ φ_END H_END Mpl n : ℝ) : ℝ :=
  1 / (16 * Real.sqrt 3 * Real.pi * (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
    (φ_END ^ 3 / (H_END ^ 2 * Mpl))

/-- Function-level unfolding of `bornThetaOne`. -/
lemma bornThetaOne_def :
    bornThetaOne = fun mχ φ_END H_END Mpl n ↦
      1 / (16 * Real.sqrt 3 * Real.pi * (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
        (φ_END ^ 3 / (H_END ^ 2 * Mpl)) := rfl

/-- Pointwise evaluation of `bornThetaOne`. -/
@[simp, grind =]
lemma bornThetaOne_apply (mχ φ_END H_END Mpl n : ℝ) :
    bornThetaOne mχ φ_END H_END Mpl n =
      1 / (16 * Real.sqrt 3 * Real.pi * (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
        (φ_END ^ 3 / (H_END ^ 2 * Mpl)) := rfl

/-- Substituting `ω_END = √3 H_END M_pl / φ_END` and `Φ_END = φ_END` into `Γ_χ / H_END`
yields Eq. `(106)` (`bornThetaOne`, `main.tex:1130–1134`). -/
theorem bornThetaOne_eq_decayRate_div_hubble {mχ φ_END H_END Mpl n : ℝ}
    (hH : H_END ≠ 0) (hM : Mpl ≠ 0) (hn1 : n + 1 ≠ 0) :
    bornDecayRate mχ (Real.sqrt 3 * H_END * Mpl / φ_END) Mpl n φ_END / H_END =
      bornThetaOne mχ φ_END H_END Mpl n := by
  by_cases hφ : φ_END = 0
  · simp [hφ]
  · rw [bornDecayRate_apply, bornThetaOne_apply]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hH, hM, hn1, hs3, Real.pi_ne_zero, hφ]

/-- From the Born-Boltzmann approximation `⟨ρ_END⟩ = (Γ_{χ,END} / H_END) * ρ_{B,END}`
(`main.tex:1125–1134`), `⟨ρ_END⟩ / ρ_{B,END} = bornThetaOne mχ φ_END H_END Mpl n`. -/
theorem born_boltzmann_thetaOne_eq {ρ_prod ρ_B mχ φ_END H_END Mpl n : ℝ}
    (hρB : ρ_B ≠ 0) (hH : H_END ≠ 0) (hM : Mpl ≠ 0) (hn1 : n + 1 ≠ 0)
    (hprod : ρ_prod =
      bornDecayRate mχ (Real.sqrt 3 * H_END * Mpl / φ_END) Mpl n φ_END / H_END * ρ_B) :
    ρ_prod / ρ_B = bornThetaOne mχ φ_END H_END Mpl n := by
  rw [hprod, mul_div_cancel_right₀ _ hρB,
    bornThetaOne_eq_decayRate_div_hubble hH hM hn1]

/-! ### T-Model Potential Derivatives, End of Inflation Eq. (107), and Slow-Roll Eqs. (108)–(111) -/

/-- First derivative of `tModelPotential lam Mpl n` (`n ≥ 1`, `M_pl ≠ 0`). -/
theorem hasDerivAt_tModelPotential {lam Mpl : ℝ} {n : ℕ} (hn : 1 ≤ n) (hM : Mpl ≠ 0) (φ : ℝ) :
    HasDerivAt (tModelPotential lam Mpl n)
      (2 * n * Real.sqrt (2 / 3) * lam * Mpl ^ 3 * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl) *
        (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n - 1)) φ := by
  have hu : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt (2 / 3) * x / Mpl))
      ((-Real.sqrt (2 / 3) / Mpl) * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) φ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -Real.sqrt (2 / 3) * x / Mpl)
        (-Real.sqrt (2 / 3) / Mpl) φ :=
      (((hasDerivAt_id φ).const_mul (-Real.sqrt (2 / 3))).div_const Mpl).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have h1u : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-Real.sqrt (2 / 3) * x / Mpl))
      ((Real.sqrt (2 / 3) / Mpl) * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) φ :=
    ((hasDerivAt_const φ (1 : ℝ)).fun_sub hu).congr_deriv (by ring)
  have hpow := (h1u.pow (2 * n)).const_mul (lam * Mpl ^ 4)
  refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (tModelPotential_apply lam Mpl n x).symm)).congr_deriv ?_
  have hn0 : (2 * n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  push_cast
  field_simp [hM]

/-- Pointwise `deriv` of `tModelPotential lam Mpl n`. -/
theorem deriv_tModelPotential {lam Mpl : ℝ} {n : ℕ} (hn : 1 ≤ n) (hM : Mpl ≠ 0) (φ : ℝ) :
    deriv (tModelPotential lam Mpl n) φ =
      2 * n * Real.sqrt (2 / 3) * lam * Mpl ^ 3 * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl) *
        (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n - 1) :=
  (hasDerivAt_tModelPotential hn hM φ).deriv

/-- Second derivative `iteratedDeriv 2 (tModelPotential lam Mpl n) φ` (`n ≥ 1`, `M_pl ≠ 0`). -/
theorem iteratedDeriv_two_tModelPotential {lam Mpl : ℝ} {n : ℕ} (hn : 1 ≤ n) (hM : Mpl ≠ 0)
    (φ : ℝ) :
    iteratedDeriv 2 (tModelPotential lam Mpl n) φ =
      (4 * n / 3) * lam * Mpl ^ 2 * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl) *
        (2 * n * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl) - 1) *
        (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n - 2) := by
  have hfun : deriv (tModelPotential lam Mpl n) = fun x ↦
      (2 * n * Real.sqrt (2 / 3) * lam * Mpl ^ 3) *
        (Real.exp (-Real.sqrt (2 / 3) * x / Mpl) *
          (1 - Real.exp (-Real.sqrt (2 / 3) * x / Mpl)) ^ (2 * n - 1)) := by
    ext x
    rw [deriv_tModelPotential hn hM x]
    ring
  have hu : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt (2 / 3) * x / Mpl))
      ((-Real.sqrt (2 / 3) / Mpl) * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) φ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -Real.sqrt (2 / 3) * x / Mpl)
        (-Real.sqrt (2 / 3) / Mpl) φ :=
      (((hasDerivAt_id φ).const_mul (-Real.sqrt (2 / 3))).div_const Mpl).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have h1u : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-Real.sqrt (2 / 3) * x / Mpl))
      ((Real.sqrt (2 / 3) / Mpl) * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) φ :=
    ((hasDerivAt_const φ (1 : ℝ)).fun_sub hu).congr_deriv (by ring)
  have hpow :
      HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-Real.sqrt (2 / 3) * x / Mpl)) ^ (2 * n - 1))
        (↑(2 * n - 1) * (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)) ^ (2 * n - 1 - 1) *
          (Real.sqrt (2 / 3) / Mpl * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl))) φ :=
    (h1u.pow (2 * n - 1)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hprod := (hu.fun_mul hpow).const_mul (2 * n * Real.sqrt (2 / 3) * lam * Mpl ^ 3)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun, hprod.deriv]
  set u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
  have hpow_split : (1 - u) ^ (2 * n - 1) = (1 - u) * (1 - u) ^ (2 * n - 2) := by
    have h1 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [h1, pow_succ']
  have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    have hle : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have hsub : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  rw [hcast, hpow_split, hsub]
  have hrhs :
      (2 * n * Real.sqrt (2 / 3) * lam * Mpl ^ 3) *
          (((-Real.sqrt (2 / 3) / Mpl * u) * ((1 - u) * (1 - u) ^ (2 * n - 2))) +
            u * ((2 * (n : ℝ) - 1) * (1 - u) ^ (2 * n - 2) *
              (Real.sqrt (2 / 3) / Mpl * u))) =
        2 * n * lam * Mpl ^ 3 / Mpl * Real.sqrt (2 / 3) ^ 2 *
          u * (2 * n * u - 1) * (1 - u) ^ (2 * n - 2) := by ring
  rw [hrhs, hsq23]
  field_simp [hM]; ring

/-- Exact first slow-roll parameter `ε` for `tModelPotential lam Mpl n` (`n ≥ 1`, `0 < φ`):
`ε = (4 n² / 3) * (exp (-√(2 / 3) φ / M_pl) / (1 - exp (-√(2 / 3) φ / M_pl))) ^ 2`. -/
theorem tModel_slowRollEpsilon {lam Mpl φ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : lam ≠ 0)
    (hM : 0 < Mpl) (hφ : 0 < φ) :
    slowRollEpsilon Mpl (tModelPotential lam Mpl n) (deriv (tModelPotential lam Mpl n)) φ =
      4 * (n : ℝ) ^ 2 / 3 *
        (Real.exp (-Real.sqrt (2 / 3) * φ / Mpl) /
          (1 - Real.exp (-Real.sqrt (2 / 3) * φ / Mpl))) ^ 2 := by
  rw [slowRollEpsilon_apply, deriv_tModelPotential hn hM.ne' φ, tModelPotential_apply]
  set u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
  have hu_lt : u < 1 := by
    dsimp only [u]
    rw [Real.exp_lt_one_iff]
    have hs : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hφ) hM
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  have hpow_split : (1 - u) ^ (2 * n) = (1 - u) ^ (2 * n - 1) * (1 - u) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h2n, pow_succ]
  have hpow_ne : (1 - u) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ h1u_ne
  rw [hpow_split]
  have hsq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hratio :
      (2 * (n : ℝ) * Real.sqrt (2 / 3) * lam * Mpl ^ 3 * u * (1 - u) ^ (2 * n - 1)) /
        (lam * Mpl ^ 4 * ((1 - u) ^ (2 * n - 1) * (1 - u))) =
        2 * n * Real.sqrt (2 / 3) / Mpl * (u / (1 - u)) := by
    field_simp [hlam, hM.ne', h1u_ne, hpow_ne]
  rw [hratio, mul_pow, div_pow, mul_pow, mul_pow, div_pow, hsq]
  field_simp [hM.ne', h1u_ne]; ring

/-- Exact second slow-roll parameter `η` for `tModelPotential lam Mpl n` (`n ≥ 1`, `0 < φ`):
`η = (4 n / 3) * u * (2 n u - 1) / (1 - u) ^ 2`, where `u = exp (-√(2 / 3) φ / M_pl)`. -/
theorem tModel_slowRollEta {lam Mpl φ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : lam ≠ 0)
    (hM : 0 < Mpl) (hφ : 0 < φ) :
    let u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
    slowRollEta Mpl (tModelPotential lam Mpl n) (iteratedDeriv 2 (tModelPotential lam Mpl n)) φ =
      (4 * (n : ℝ) / 3) * u * (2 * n * u - 1) / (1 - u) ^ 2 := by
  intro u
  have hu_lt : u < 1 := by
    dsimp only [u]
    rw [Real.exp_lt_one_iff]
    have hs : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hφ) hM
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  have hpow_split : (1 - u) ^ (2 * n) = (1 - u) ^ (2 * n - 2) * (1 - u) ^ 2 := by
    have h2n : 2 * n = (2 * n - 2) + 2 := by omega
    conv_lhs => rw [h2n, pow_add]
  have hpow_ne : (1 - u) ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ h1u_ne
  rw [slowRollEta_apply, iteratedDeriv_two_tModelPotential hn hM.ne' φ, tModelPotential_apply]
  change Mpl ^ 2 *
      ((4 * (n : ℝ) / 3 * lam * Mpl ^ 2 * u * (2 * n * u - 1) * (1 - u) ^ (2 * n - 2)) /
        (lam * Mpl ^ 4 * (1 - u) ^ (2 * n))) = _
  rw [hpow_split]
  field_simp [hlam, hM.ne', h1u_ne, hpow_ne]

/-- Exact end-of-inflation field value Eq. `(107)` (`main.tex:1138`): for `n ≥ 1`, `M_pl > 0`,
`φ > 0`, `ε(φ) = 1 ↔ φ = -√(3 / 2) * ln(bornTModelRatio n) * M_pl`. -/
theorem tModel_end_phi_iff {lam Mpl φ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : lam ≠ 0)
    (hM : 0 < Mpl) (hφ : 0 < φ) :
    slowRollEpsilon Mpl (tModelPotential lam Mpl n) (deriv (tModelPotential lam Mpl n)) φ = 1 ↔
      φ = -Real.sqrt (3 / 2) * Real.log (bornTModelRatio (n : ℝ)) * Mpl := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨hr0, hr1⟩ := one_sub_bornTModelRatio_mem_Ioo hn_ge1
  have hr_pos : 0 < bornTModelRatio (n : ℝ) := by linarith
  set u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 := by
    dsimp only [u]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) hφ) hM
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have hratio_pos : 0 < 2 * (n : ℝ) / Real.sqrt 3 * (u / (1 - u)) := by positivity
  have hε_sq : slowRollEpsilon Mpl (tModelPotential lam Mpl n)
      (deriv (tModelPotential lam Mpl n)) φ =
      (2 * (n : ℝ) / Real.sqrt 3 * (u / (1 - u))) ^ 2 := by
    rw [tModel_slowRollEpsilon hn hlam hM hφ, mul_pow, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hrat : (2 * Real.sqrt 3 * (n : ℝ) - 3) / (4 * (n : ℝ) ^ 2 - 3) =
      Real.sqrt 3 / (2 * (n : ℝ) + Real.sqrt 3) := by
    have hden1 : 4 * (n : ℝ) ^ 2 - 3 ≠ 0 := by nlinarith
    have hden2 : 2 * (n : ℝ) + Real.sqrt 3 ≠ 0 := by positivity
    rw [div_eq_div_iff hden1 hden2]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (2 * Real.sqrt 3 * (n : ℝ) - 3) * (2 * (n : ℝ) + Real.sqrt 3)
        = 4 * (n : ℝ) ^ 2 * Real.sqrt 3 + 2 * (n : ℝ) * (Real.sqrt 3 ^ 2) - 6 * n -
            3 * Real.sqrt 3 := by ring
      _ = Real.sqrt 3 * (4 * (n : ℝ) ^ 2 - 3) := by rw [hsq3]; ring
  have hsq23 : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs23_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  calc slowRollEpsilon Mpl (tModelPotential lam Mpl n) (deriv (tModelPotential lam Mpl n)) φ = 1
      ↔ (2 * (n : ℝ) / Real.sqrt 3 * (u / (1 - u))) ^ 2 = 1 ^ 2 := by rw [hε_sq, one_pow]
    _ ↔ 2 * (n : ℝ) / Real.sqrt 3 * (u / (1 - u)) = 1 := by
        constructor
        · intro h
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h2
          · exact h1
          · linarith
        · intro h; rw [h]
    _ ↔ u = Real.sqrt 3 / (2 * (n : ℝ) + Real.sqrt 3) := by
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hden : 2 * (n : ℝ) + Real.sqrt 3 ≠ 0 := by positivity
        constructor
        · intro h
          rw [eq_div_iff hden]
          field_simp [hs3, h1u_pos.ne'] at h
          linarith
        · intro h
          rw [h]
          have h1u : 1 - Real.sqrt 3 / (2 * (n : ℝ) + Real.sqrt 3) =
              2 * (n : ℝ) / (2 * (n : ℝ) + Real.sqrt 3) := by
            field_simp [hden]; ring
          rw [h1u]
          field_simp [hs3, hden, (by positivity : (n : ℝ) ≠ 0)]
    _ ↔ u = bornTModelRatio (n : ℝ) := by rw [bornTModelRatio_apply, hrat]
    _ ↔ -Real.sqrt (2 / 3) * φ / Mpl = Real.log (bornTModelRatio (n : ℝ)) := by
        dsimp only [u]
        rw [← Real.exp_log hr_pos, Real.exp_eq_exp, Real.exp_log hr_pos]
    _ ↔ φ = -Real.sqrt (3 / 2) * Real.log (bornTModelRatio (n : ℝ)) * Mpl := by
        constructor
        · intro h
          calc φ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * φ * (Mpl / Mpl) := by
                rw [hsq23, div_self hM.ne']; ring
            _ = -Real.sqrt (3 / 2) * (-Real.sqrt (2 / 3) * φ / Mpl) * Mpl := by ring
            _ = -Real.sqrt (3 / 2) * Real.log (bornTModelRatio (n : ℝ)) * Mpl := by rw [h]
        · intro h
          calc -Real.sqrt (2 / 3) * φ / Mpl
              = -Real.sqrt (2 / 3) *
                  (-Real.sqrt (3 / 2) * Real.log (bornTModelRatio (n : ℝ)) * Mpl) / Mpl := by rw [h]
            _ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) *
                  Real.log (bornTModelRatio (n : ℝ)) * (Mpl / Mpl) := by ring
            _ = Real.log (bornTModelRatio (n : ℝ)) := by rw [hsq23, div_self hM.ne']; ring

/-- Exact end-of-inflation Hubble rate Eq. `(107)` (`main.tex:1141–1142`):
`H_END = √(λ / 2) * (1 - bornTModelRatio n) ^ n * M_pl`. -/
theorem tModel_end_hubble_eq {lam Mpl H_END : ℝ} {n : ℕ} (hlam : 0 ≤ lam) (hM : 0 < Mpl)
    (hH_nn : 0 ≤ H_END) (hn : 1 ≤ n)
    (hH_sq : H_END ^ 2 =
      tModelPotential lam Mpl n (-Real.sqrt (3 / 2) * Real.log (bornTModelRatio (n : ℝ)) * Mpl) /
        (2 * Mpl ^ 2)) :
    H_END = Real.sqrt (lam / 2) * (1 - bornTModelRatio (n : ℝ)) ^ n * Mpl := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨hr0, hr1⟩ := one_sub_bornTModelRatio_mem_Ioo hn_ge1
  have hr_pos : 0 < bornTModelRatio (n : ℝ) := by linarith
  have hsq23 : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have harg : -Real.sqrt (2 / 3) *
      (-Real.sqrt (3 / 2) * Real.log (bornTModelRatio (n : ℝ)) * Mpl) / Mpl =
      Real.log (bornTModelRatio (n : ℝ)) := by
    calc _ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) *
            Real.log (bornTModelRatio (n : ℝ)) * (Mpl / Mpl) := by ring
      _ = Real.log (bornTModelRatio (n : ℝ)) := by rw [hsq23, div_self hM.ne']; ring
  rw [tModelPotential_apply, harg, Real.exp_log hr_pos] at hH_sq
  have hH_sq' : H_END ^ 2 =
      (Real.sqrt (lam / 2) * (1 - bornTModelRatio (n : ℝ)) ^ n * Mpl) ^ 2 := by
    rw [hH_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    field_simp [hM.ne']
    ring_nf
  rw [← Real.sqrt_sq hH_nn, hH_sq', Real.sqrt_sq (by positivity)]

/-- Horizon-crossing Hubble rate (`main.tex:1145`):
`H_* ^ 2 = (λ / 3) * M_pl ^ 2 → H_* = √(λ / 3) * M_pl`. -/
theorem tModel_hubble_star_eq {H_star lam Mpl : ℝ} (hH : 0 ≤ H_star) (hlam : 0 ≤ lam)
    (hM : 0 ≤ Mpl) (hsq : H_star ^ 2 = lam / 3 * Mpl ^ 2) :
    H_star = Real.sqrt (lam / 3) * Mpl := by
  have hrhs : H_star ^ 2 = (Real.sqrt (lam / 3) * Mpl) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlam (by norm_num))]; exact hsq
  rw [← Real.sqrt_sq hH, hrhs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hM)]

/-- Exact T-model spectral-tilt combination `6 ε - 2 η` and its leading-order limit `1` relative
to `(8 n / 3) exp (-√(2 / 3) φ / M_pl)` as `φ → ∞` (`main.tex:1147–1152`). -/
theorem tModel_spectralTilt_eq_and_tendsto {lam Mpl : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hM : 0 < Mpl) :
    (∀ {φ : ℝ}, 0 < φ →
      let u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
      6 * slowRollEpsilon Mpl (tModelPotential lam Mpl n)
            (deriv (tModelPotential lam Mpl n)) φ -
          2 * slowRollEta Mpl (tModelPotential lam Mpl n)
            (iteratedDeriv 2 (tModelPotential lam Mpl n)) φ =
        (8 * (n : ℝ) / 3 * u + 8 * (n : ℝ) ^ 2 / 3 * u ^ 2) / (1 - u) ^ 2) ∧
    Filter.Tendsto
      (fun φ ↦ (6 * slowRollEpsilon Mpl (tModelPotential lam Mpl n)
            (deriv (tModelPotential lam Mpl n)) φ -
          2 * slowRollEta Mpl (tModelPotential lam Mpl n)
            (iteratedDeriv 2 (tModelPotential lam Mpl n)) φ) /
        (8 * (n : ℝ) / 3 * Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)))
      atTop (nhds 1) := by
  have hform : ∀ {φ : ℝ}, 0 < φ →
      let u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
      6 * slowRollEpsilon Mpl (tModelPotential lam Mpl n)
            (deriv (tModelPotential lam Mpl n)) φ -
          2 * slowRollEta Mpl (tModelPotential lam Mpl n)
            (iteratedDeriv 2 (tModelPotential lam Mpl n)) φ =
        (8 * (n : ℝ) / 3 * u + 8 * (n : ℝ) ^ 2 / 3 * u ^ 2) / (1 - u) ^ 2 := by
    intro φ hφ u
    rw [tModel_slowRollEpsilon hn hlam hM hφ, tModel_slowRollEta hn hlam hM hφ]
    change 6 * (4 * (n : ℝ) ^ 2 / 3 * (u / (1 - u)) ^ 2) -
        2 * (4 * (n : ℝ) / 3 * u * (2 * n * u - 1) / (1 - u) ^ 2) = _
    rw [div_pow]; ring
  refine ⟨hform, ?_⟩
  have hu_tend : Filter.Tendsto (fun φ : ℝ ↦ Real.exp (-Real.sqrt (2 / 3) * φ / Mpl))
      atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hcoeff : -Real.sqrt (2 / 3) / Mpl < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) hM
    have hfun : (fun φ : ℝ ↦ -Real.sqrt (2 / 3) * φ / Mpl) =
        fun φ ↦ (-Real.sqrt (2 / 3) / Mpl) * φ := by ext φ; ring
    rw [hfun]
    exact Filter.Tendsto.const_mul_atTop_of_neg hcoeff tendsto_id
  have hlim_u : Filter.Tendsto
      (fun u : ℝ ↦ (1 + (n : ℝ) * u) / (1 - u) ^ 2) (nhds 0) (nhds 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (1 + (n : ℝ) * u) / (1 - u) ^ 2) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto
  refine (hlim_u.comp hu_tend).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with φ hφ
  set u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
  have hu_pos : 0 < u := Real.exp_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hform hφ]
  dsimp only [Function.comp_def, u]
  field_simp [hu_pos.ne', hn_pos.ne']

/-- Asymptotic ratio `ε / ((3 / 16) * (6 ε - 2 η)^2) → 1` as `φ → ∞` (`main.tex:1152–1155`). -/
theorem tModel_epsilon_star_tendsto {lam Mpl : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hM : 0 < Mpl) :
    Filter.Tendsto
      (fun φ ↦ slowRollEpsilon Mpl (tModelPotential lam Mpl n)
            (deriv (tModelPotential lam Mpl n)) φ /
          ((3 / 16 : ℝ) *
            (6 * slowRollEpsilon Mpl (tModelPotential lam Mpl n)
                  (deriv (tModelPotential lam Mpl n)) φ -
                2 * slowRollEta Mpl (tModelPotential lam Mpl n)
                  (iteratedDeriv 2 (tModelPotential lam Mpl n)) φ) ^ 2))
      atTop (nhds 1) := by
  have hu_tend : Filter.Tendsto (fun φ : ℝ ↦ Real.exp (-Real.sqrt (2 / 3) * φ / Mpl))
      atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hcoeff : -Real.sqrt (2 / 3) / Mpl < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) hM
    have hfun : (fun φ : ℝ ↦ -Real.sqrt (2 / 3) * φ / Mpl) =
        fun φ ↦ (-Real.sqrt (2 / 3) / Mpl) * φ := by ext φ; ring
    rw [hfun]
    exact Filter.Tendsto.const_mul_atTop_of_neg hcoeff tendsto_id
  have hlim_u : Filter.Tendsto
      (fun u : ℝ ↦ (1 - u) ^ 2 / (1 + (n : ℝ) * u) ^ 2) (nhds 0) (nhds 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ 2 / (1 + (n : ℝ) * u) ^ 2) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto
  refine (hlim_u.comp hu_tend).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with φ hφ
  set u := Real.exp (-Real.sqrt (2 / 3) * φ / Mpl)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 := by
    dsimp only [u]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) hφ) hM
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1nu_ne : 1 + (n : ℝ) * u ≠ 0 := by positivity
  rw [(tModel_spectralTilt_eq_and_tendsto hn hlam hM).1 hφ, tModel_slowRollEpsilon hn hlam hM hφ]
  dsimp only [Function.comp_def, u]
  rw [div_pow]
  field_simp [hu_pos.ne', h1u_ne, hn_pos.ne', h1nu_ne]
  ring

/-- Leading-order algebraic derivation of Eqs. `(108)–(111)` (`main.tex:1146–1161`):
`1 - n_s = (8 n / 3) * u_*` and `ε_* = (4 n² / 3) * u_*²` imply `ε_* = (3 / 16) (1 - n_s)²`,
and combining with `H_*² = (λ / 3) M_pl²` and `P_ζ = H_*² / (8 π² ε_* M_pl²)` gives
`λ = (9 / 2) π² P_ζ (1 - n_s)²` (which equals `9 π² (1 - n_s)² × 10^{-9}` at `P_ζ = 2 × 10^{-9}`).
-/
theorem tModel_leading_lambda_eq {n u_star ns eps_star H_star lam Mpl Pζ : ℝ}
    (hn : n ≠ 0) (hM : Mpl ≠ 0) (hns : ns ≠ 1)
    (htilt : 1 - ns = 8 * n / 3 * u_star) (heps : eps_star = 4 * n ^ 2 / 3 * u_star ^ 2)
    (hH : H_star ^ 2 = lam / 3 * Mpl ^ 2)
    (hP : Pζ = H_star ^ 2 / (8 * Real.pi ^ 2 * eps_star * Mpl ^ 2)) :
    eps_star = 3 / 16 * (1 - ns) ^ 2 ∧
      lam = 9 / 2 * Real.pi ^ 2 * Pζ * (1 - ns) ^ 2 := by
  have hns0 : 1 - ns ≠ 0 := sub_ne_zero.mpr hns.symm
  have heps' : eps_star = 3 / 16 * (1 - ns) ^ 2 := by
    rw [htilt, heps]; field_simp [hn]; ring
  have hlam : lam = 9 / 2 * Real.pi ^ 2 * Pζ * (1 - ns) ^ 2 := by
    rw [hP, hH, heps']
    field_simp [hM, Real.pi_ne_zero, hns0]
    ring
  exact ⟨heps', hlam⟩

/-! ### Exact Closed-Form Born Expressions Eqs. (112)–(113) -/

/-- Exact closed-form Born `Θ₁` for the T-model (`main.tex:1164–1169`), keeping the exact
dimensionless coefficient `3 / (16 √2 π λ)` in place of the rounded `10^9`. -/
@[expose] noncomputable def bornTModelThetaOneExact (lam mχ Mpl n : ℝ) : ℝ :=
  3 / (16 * Real.sqrt 2 * Real.pi * lam) * (1 / (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
    Real.log (1 / bornTModelRatio n) ^ 3 * (1 - bornTModelRatio n) ^ (-2 * n)

/-- Function-level unfolding of `bornTModelThetaOneExact`. -/
lemma bornTModelThetaOneExact_def :
    bornTModelThetaOneExact = fun lam mχ Mpl n ↦
      3 / (16 * Real.sqrt 2 * Real.pi * lam) * (1 / (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
        Real.log (1 / bornTModelRatio n) ^ 3 * (1 - bornTModelRatio n) ^ (-2 * n) := rfl

/-- Pointwise evaluation of `bornTModelThetaOneExact`. -/
@[simp, grind =]
lemma bornTModelThetaOneExact_apply (lam mχ Mpl n : ℝ) :
    bornTModelThetaOneExact lam mχ Mpl n =
      3 / (16 * Real.sqrt 2 * Real.pi * lam) * (1 / (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
        Real.log (1 / bornTModelRatio n) ^ 3 * (1 - bornTModelRatio n) ^ (-2 * n) := rfl

/-- Positivity of `Real.log (1 / bornTModelRatio n)` for `1 ≤ n`. -/
lemma log_one_div_bornTModelRatio_pos {n : ℝ} (hn : 1 ≤ n) :
    0 < Real.log (1 / bornTModelRatio n) := by
  obtain ⟨hr0, hr1⟩ := one_sub_bornTModelRatio_mem_Ioo hn
  have hr_pos : 0 < bornTModelRatio n := by linarith
  have hr_lt : bornTModelRatio n < 1 := by linarith
  rw [Real.log_pos_iff (div_pos one_pos hr_pos).le, one_lt_div hr_pos]
  exact hr_lt

/-- Exact identity `(4 n^2 - 3) / (2 √3 n - 3) = 1 / bornTModelRatio n`. -/
lemma bornTModelRatio_inv_eq (n : ℝ) :
    (4 * n ^ 2 - 3) / (2 * Real.sqrt 3 * n - 3) = 1 / bornTModelRatio n := by
  rw [bornTModelRatio_apply, one_div_div]

/-- Exact substitution of Eq. `(107)` (`φ_END`, `H_END`) into Eq. `(106)` (`bornThetaOne`) gives
`bornTModelThetaOneExact` (Eq. `(112)`, `main.tex:1164–1169`). -/
theorem bornThetaOne_tModel_eq {lam mχ Mpl n : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hM : 0 < Mpl) :
    let φ_end := -Real.sqrt (3 / 2) * Real.log (bornTModelRatio n) * Mpl
    let H_end := Real.sqrt (lam / 2) * (1 - bornTModelRatio n) ^ n * Mpl
    bornThetaOne mχ φ_end H_end Mpl n = bornTModelThetaOneExact lam mχ Mpl n := by
  intro φ_end H_end
  obtain ⟨hr0, _⟩ := one_sub_bornTModelRatio_mem_Ioo hn
  have hr_pos : 0 < bornTModelRatio n := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlog : -Real.log (bornTModelRatio n) = Real.log (1 / bornTModelRatio n) := by
    rw [one_div, Real.log_inv]
  have hφ_eq : φ_end = Real.sqrt (3 / 2) * Real.log (1 / bornTModelRatio n) * Mpl := by
    dsimp only [φ_end]
    rw [← hlog]
    ring
  have hs32_cube : Real.sqrt (3 / 2) ^ 3 = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) := by
    have hsq32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hdiv : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 := Real.sqrt_div (by norm_num) 2
    rw [show Real.sqrt (3 / 2) ^ 3 = Real.sqrt (3 / 2) ^ 2 * Real.sqrt (3 / 2) by ring,
      hsq32, hdiv]
    ring
  have hH_sq : H_end ^ 2 = (lam / 2) * (1 - bornTModelRatio n) ^ (2 * n) * Mpl ^ 2 := by
    dsimp only [H_end]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hr0.le, Nat.cast_ofNat, show n * 2 = 2 * n by ring]
  have hrpow_inv : ((1 - bornTModelRatio n) ^ (2 * n))⁻¹ =
      (1 - bornTModelRatio n) ^ (-2 * n) := by
    rw [← Real.rpow_neg hr0.le, show -(2 * n) = -2 * n by ring]
  have hpow_ne : (1 - bornTModelRatio n) ^ (2 * n) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
  rw [bornThetaOne_apply, hφ_eq, hH_sq, bornTModelThetaOneExact_apply]
  rw [show (Real.sqrt (3 / 2) * Real.log (1 / bornTModelRatio n) * Mpl) ^ 3 =
      Real.sqrt (3 / 2) ^ 3 * Real.log (1 / bornTModelRatio n) ^ 3 * Mpl ^ 3 by ring,
    hs32_cube]
  calc 1 / (16 * Real.sqrt 3 * Real.pi * (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
        (3 * Real.sqrt 3 / (2 * Real.sqrt 2) * Real.log (1 / bornTModelRatio n) ^ 3 * Mpl ^ 3 /
          (lam / 2 * (1 - bornTModelRatio n) ^ (2 * n) * Mpl ^ 2 * Mpl))
      = 3 / (16 * Real.sqrt 2 * Real.pi * lam) * (1 / (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
          Real.log (1 / bornTModelRatio n) ^ 3 * ((1 - bornTModelRatio n) ^ (2 * n))⁻¹ := by
        field_simp [hs2, hs3, Real.pi_ne_zero, hn1, hlam.ne', hM.ne', hpow_ne]
    _ = 3 / (16 * Real.sqrt 2 * Real.pi * lam) * (1 / (n + 1) ^ 2) * (mχ / Mpl) ^ 4 *
          Real.log (1 / bornTModelRatio n) ^ 3 * (1 - bornTModelRatio n) ^ (-2 * n) := by
        rw [hrpow_inv]

/-- Exact closed-form Born maximum reheating temperature Eq. `(113)` (`main.tex:1172–1181`), with
the repaired exponent `-n (n + 1) / (2 (n - 1))` and exact dimensionless prefactor. -/
theorem bornTModelReheatingTempMax_eq {gReh lam mχ Mpl n : ℝ}
    (hlam : 0 < lam) (hm : 0 ≤ mχ) (hM : 0 < Mpl) (hn : 1 < n) :
    let r := bornTModelRatio n
    let C₀ := 3 / (16 * Real.sqrt 2 * Real.pi * lam)
    reheatingTempMax gReh (bornTModelThetaOneExact lam mχ Mpl n)
        (Real.sqrt (lam / 2) * (1 - r) ^ n * Mpl) Mpl n =
      reheatingTempPrefactor gReh * C₀ ^ (n / (2 * (n - 1))) * (lam / 2) ^ ((1 : ℝ) / 4) *
        (1 / (n + 1) ^ (n / (n - 1))) * (mχ / Mpl) ^ (2 * n / (n - 1)) *
        Real.log (1 / r) ^ (3 * n / (2 * (n - 1))) *
        (1 - r) ^ (-(n * (n + 1)) / (2 * (n - 1))) * Mpl := by
  intro r C₀
  obtain ⟨hr0, _⟩ := one_sub_bornTModelRatio_mem_Ioo hn.le
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_bornTModelRatio_pos hn.le
  have hnm1 : n - 1 ≠ 0 := sub_ne_zero.mpr hn.ne'
  have hn1 : 0 < n + 1 := by linarith
  let A : ℝ := C₀ * (1 / (n + 1) ^ 2) * (mχ / Mpl) ^ 4 * Real.log (1 / r) ^ 3
  have hΘ : bornTModelThetaOneExact lam mχ Mpl n = A * (1 - r) ^ (-2 * n) := by
    rw [bornTModelThetaOneExact_apply]
  by_cases hm0 : mχ = 0
  · have hp_pos : 0 < n / (2 * (n - 1)) := div_pos (by linarith) (mul_pos two_pos (sub_pos.mpr hn))
    have hm_pos : 0 < 2 * n / (n - 1) := div_pos (by linarith) (sub_pos.mpr hn)
    simp [bornTModelThetaOneExact_apply, reheatingTempMax_apply, hm0,
      Real.zero_rpow hp_pos.ne', Real.zero_rpow hm_pos.ne']
  · have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hmain := reheatingTempMax_bornTModel_scaling (gReh := gReh) (C₁ := A)
      (C₂ := Real.sqrt (lam / 2) * Mpl) (Mpl := Mpl) (n := n)
      hn hA_pos (by positivity) hM
    dsimp only at hmain
    rw [show Real.sqrt (lam / 2) * Mpl * (1 - r) ^ n =
        Real.sqrt (lam / 2) * (1 - r) ^ n * Mpl by ring] at hmain
    rw [← hΘ] at hmain
    rw [hmain]
    have hexp_n1 : 2 * (n / (2 * (n - 1))) = n / (n - 1) := by field_simp [hnm1]
    have hexp_m : 4 * (n / (2 * (n - 1))) = 2 * n / (n - 1) := by field_simp [hnm1]; ring
    have hexp_l : 3 * (n / (2 * (n - 1))) = 3 * n / (2 * (n - 1)) := by ring
    have hpowA : A ^ (n / (2 * (n - 1))) =
        C₀ ^ (n / (2 * (n - 1))) * (1 / (n + 1) ^ (n / (n - 1))) *
          (mχ / Mpl) ^ (2 * n / (n - 1)) * Real.log (1 / r) ^ (3 * n / (2 * (n - 1))) := by
      dsimp only [A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₀_pos.le (by positivity),
        one_div, Real.inv_rpow (sq_nonneg _), ← one_div,
        ← Real.rpow_natCast (n + 1) 2, ← Real.rpow_mul hn1.le, Nat.cast_ofNat, hexp_n1,
        ← Real.rpow_natCast (mχ / Mpl) 4, ← Real.rpow_mul (div_nonneg hm hM.le),
        Nat.cast_ofNat, hexp_m,
        ← Real.rpow_natCast (Real.log (1 / r)) 3, ← Real.rpow_mul hlog_pos.le,
        Nat.cast_ofNat, hexp_l]
    have hsqrt_lam : Real.sqrt (Real.sqrt (lam / 2) * Mpl * Mpl) =
        (lam / 2) ^ ((1 : ℝ) / 4) * Mpl := by
      rw [mul_assoc, ← sq, Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq hM.le,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 by norm_num]
    rw [hpowA, hsqrt_lam]
    ring

end Papers.arxiv_2411_01671
