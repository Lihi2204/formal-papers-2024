module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Belhaj, S. E. Ennadifi, L. Jebli,
   "Probing Quantum Entanglement from Quantum Correction to Newtonian Potential Energy",
   arXiv:2401.14342 (v1), https://arxiv.org/abs/2401.14342. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantum Correction to Newtonian Potential Energy and Entanglement Force

Formalization of Section 2 and the entanglement energy and force relations of Belhaj, Ennadifi,
and Jebli (`arXiv:2401.14342v1`), under standard Lean axioms.

## Main declarations

- `newtonianPotential`, `newtonianPotential_neg`, `hasDerivAt_newtonianPotential`: classical
  Newtonian gravitational potential energy, negativity, and spatial derivative.
- `sizeDependentPotential`, `sizePotentialSecondOrder`, `linearDisplacementTerm`,
  `reducedSizePotential`, `sizeDependentPotential_sub_secondOrder`,
  `abs_sizeDependentPotential_sub_secondOrder_le`,
  `isBigO_sizeDependentPotential_sub_secondOrder`,
  `sizeDependentPotential_sub_linearDisplacement`,
  `isBigO_sizeDependentPotential_sub_linear_reduced`: size-dependent gravitational potential,
  second-order expansion, and cubic remainder asymptotics.
- `oscillatorDisplacement`, `quantumCorrectionPotential`, `quantumCorrectedPotential`,
  `reducedSizePotential_oscillator_eq`, `quantumCorrectionPotential_neg`: harmonic-oscillator
  position uncertainty and the resulting quantum-corrected gravitational potential.
- `entanglementEnergy`, `spatialEntanglementForce`, `hasDerivAt_neg_entanglementEnergy_dist`,
  `repairedFreqEntanglementForce`, `hasDerivAt_neg_entanglementEnergy_omega₁`,
  `hasDerivAt_neg_entanglementEnergy_omega₂`, `deriv_neg_entanglementEnergy_omega_sum`,
  `printedEntanglementForce`, `printedEntanglementForce_ne_repaired`,
  `exists_printedEntanglementForce_counterexample`: gravitational entanglement energy, spatial
  and frequency derivatives, and verification of the index discrepancy in the printed
  entanglement force expression.

## Source correspondence

- Classical Newtonian potential: `\label{eq0}` (`newtonianPotential`).
- Size-dependent potential and expansions: `\label{eq1}` (`sizeDependentPotential`),
  `\label{eq2}` (`sizePotentialSecondOrder`), `\label{eq3}` (`reducedSizePotential`).
- Oscillator position displacements and quantum-corrected potential: `\label{eq7}`
  (`oscillatorDisplacement`), `\label{eq8}` (`quantumCorrectedPotential`), `\label{eq9}`
  (`quantumCorrectionPotential`).
- Entanglement energy and force: `\label{eq28}` (`entanglementEnergy`) and the unnumbered
  entanglement force equation immediately following `\label{eq28}` (`printedEntanglementForce`,
  repaired in `repairedFreqEntanglementForce`).

## Formalization Notes

In `arXiv:2401.14342v1` (Section 3, unnumbered equation immediately following `\label{eq28}`),
the printed entanglement force writes `1 / (m₁ * ω₂ ^ 2)` in the second bracketed term instead
of `1 / (m₂ * ω₂ ^ 2)`, and carries a positive sign matching
`\partial_{\omega_1} E_{\mathrm{entg}} + \partial_{\omega_2} E_{\mathrm{entg}}` rather than
`-\partial_{\omega_1} E_{\mathrm{entg}} - \partial_{\omega_2} E_{\mathrm{entg}}`. For any
positive parameters with `m₁ ≠ m₂` (such as `(1, 1, 1, 2, 10, 1, 1)`),
`printedEntanglementForce` differs from `repairedFreqEntanglementForce`
(`printedEntanglementForce_ne_repaired`, `exists_printedEntanglementForce_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2401_14342

open scoped Topology

/-! ### Classical Newtonian potential -/

/-- Classical Newtonian gravitational potential energy between two point masses `m₁` and `m₂`
separated by distance `d`, with gravitational constant `G`. -/
noncomputable def newtonianPotential (G m₁ m₂ d : ℝ) : ℝ := -(G * m₁ * m₂ / d)

/-- Definitional unfolding lemma for `newtonianPotential`. -/
theorem newtonianPotential_def (G m₁ m₂ d : ℝ) :
    newtonianPotential G m₁ m₂ d = -(G * m₁ * m₂ / d) := rfl

/-- The classical Newtonian gravitational potential energy is strictly negative for positive
gravitational constant, masses, and separation distance. -/
theorem newtonianPotential_neg {G m₁ m₂ d : ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d) :
    newtonianPotential G m₁ m₂ d < 0 := by
  rw [newtonianPotential_def, neg_lt_zero]
  positivity

/-- Derivative of the classical Newtonian gravitational potential energy with respect to the
separation distance `d` for `d ≠ 0`. -/
theorem hasDerivAt_newtonianPotential (G m₁ m₂ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun x ↦ newtonianPotential G m₁ m₂ x) (G * m₁ * m₂ / d ^ 2) d := by
  have h := (hasDerivAt_inv hd).const_mul (-(G * m₁ * m₂))
  have hcongr :
      (fun x : ℝ ↦ -(G * m₁ * m₂) * x⁻¹) = (fun x : ℝ ↦ newtonianPotential G m₁ m₂ x) := by
    ext x
    rw [newtonianPotential_def]
    ring
  rw [hcongr] at h
  convert h using 1
  ring

/-! ### Size-dependent gravitational potential and second-order expansion -/

/-- Size-dependent gravitational potential energy for two masses `m₁`, `m₂` separated by `d` with
radial size shifts `δr₁`, `δr₂`. -/
noncomputable def sizeDependentPotential (G m₁ m₂ d δr₁ δr₂ : ℝ) : ℝ :=
  -(G * m₁ * m₂ / (d + (δr₁ + δr₂)))

/-- Definitional unfolding lemma for `sizeDependentPotential`. -/
theorem sizeDependentPotential_def (G m₁ m₂ d δr₁ δr₂ : ℝ) :
    sizeDependentPotential G m₁ m₂ d δr₁ δr₂ = -(G * m₁ * m₂ / (d + (δr₁ + δr₂))) := rfl

/-- At zero size shifts, `sizeDependentPotential` reduces to `newtonianPotential`. -/
@[simp, grind =]
theorem sizeDependentPotential_zero_shift (G m₁ m₂ d : ℝ) :
    sizeDependentPotential G m₁ m₂ d 0 0 = newtonianPotential G m₁ m₂ d := by
  rw [sizeDependentPotential_def, newtonianPotential_def, add_zero, add_zero]

/-- Second-order Taylor approximation of `sizeDependentPotential` in `(δr₁ + δr₂) / d`. -/
noncomputable def sizePotentialSecondOrder (G m₁ m₂ d δr₁ δr₂ : ℝ) : ℝ :=
  -(G * m₁ * m₂ / d) * (1 - (δr₁ + δr₂) / d + (δr₁ + δr₂) ^ 2 / d ^ 2)

/-- Definitional unfolding lemma for `sizePotentialSecondOrder`. -/
theorem sizePotentialSecondOrder_def (G m₁ m₂ d δr₁ δr₂ : ℝ) :
    sizePotentialSecondOrder G m₁ m₂ d δr₁ δr₂ =
      -(G * m₁ * m₂ / d) * (1 - (δr₁ + δr₂) / d + (δr₁ + δr₂) ^ 2 / d ^ 2) := rfl

/-- Exact algebraic remainder between `sizeDependentPotential` and `sizePotentialSecondOrder`. -/
theorem sizeDependentPotential_sub_secondOrder (G m₁ m₂ : ℝ) {d δr₁ δr₂ : ℝ}
    (hd : d ≠ 0) (hdδ : d + (δr₁ + δr₂) ≠ 0) :
    sizeDependentPotential G m₁ m₂ d δr₁ δr₂ - sizePotentialSecondOrder G m₁ m₂ d δr₁ δr₂ =
      G * m₁ * m₂ * (δr₁ + δr₂) ^ 3 / (d ^ 3 * (d + (δr₁ + δr₂))) := by
  rw [sizeDependentPotential_def, sizePotentialSecondOrder_def]
  field_simp
  ring

/-- Quantitative cubic upper bound on `sizeDependentPotential - sizePotentialSecondOrder` when
`0 < d` and `|δr₁ + δr₂| ≤ d / 2`. -/
theorem abs_sizeDependentPotential_sub_secondOrder_le (G m₁ m₂ : ℝ) {d δr₁ δr₂ : ℝ}
    (hd : 0 < d) (hδ : |δr₁ + δr₂| ≤ d / 2) :
    |sizeDependentPotential G m₁ m₂ d δr₁ δr₂ - sizePotentialSecondOrder G m₁ m₂ d δr₁ δr₂| ≤
      2 * |G * m₁ * m₂| / d ^ 4 * |δr₁ + δr₂| ^ 3 := by
  have hlow : d / 2 ≤ d + (δr₁ + δr₂) := by
    have hneg : -(d / 2) ≤ δr₁ + δr₂ := neg_le_of_abs_le hδ
    linarith
  have hdδ_pos : 0 < d + (δr₁ + δr₂) := by linarith
  rw [sizeDependentPotential_sub_secondOrder G m₁ m₂ hd.ne' hdδ_pos.ne']
  simp only [abs_div, abs_mul, abs_pow, abs_of_pos hd, abs_of_pos hdδ_pos]
  have hmul : d ^ 4 / 2 ≤ d ^ 3 * (d + (δr₁ + δr₂)) := by
    have h1 : d ^ 3 * (d / 2) ≤ d ^ 3 * (d + (δr₁ + δr₂)) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    linarith
  have hdiv :
      |G| * |m₁| * |m₂| * |δr₁ + δr₂| ^ 3 / (d ^ 3 * (d + (δr₁ + δr₂))) ≤
        |G| * |m₁| * |m₂| * |δr₁ + δr₂| ^ 3 / (d ^ 4 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
  refine hdiv.trans_eq ?_
  ring

/-- Asymptotic cubic remainder estimate for `sizeDependentPotential - sizePotentialSecondOrder` as
the displacement `Δ` approaches `0`, for any `d ≠ 0`. -/
theorem isBigO_sizeDependentPotential_sub_secondOrder (G m₁ m₂ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (fun Δ : ℝ ↦ sizeDependentPotential G m₁ m₂ d Δ 0 - sizePotentialSecondOrder G m₁ m₂ d Δ 0)
      =O[𝓝 0] fun Δ ↦ Δ ^ 3 := by
  refine Asymptotics.IsBigO.of_bound (2 * |G * m₁ * m₂| / |d| ^ 4) ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨|d| / 2, half_pos (abs_pos.mpr hd), fun Δ hΔ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hΔ
  have hd_abs : 0 < |d| := abs_pos.mpr hd
  have hdΔ_abs : |d| / 2 ≤ |d + Δ| := by
    have htri : |d| - |Δ| ≤ |d + Δ| := by
      have h := abs_sub_abs_le_abs_sub d (-Δ)
      simpa [sub_neg_eq_add] using h
    linarith
  have hdΔ_pos : 0 < |d + Δ| := by linarith
  have hdΔ_ne : d + (Δ + 0) ≠ 0 := by
    rw [add_zero]
    exact abs_pos.mp hdΔ_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [sizeDependentPotential_sub_secondOrder G m₁ m₂ hd hdΔ_ne, add_zero]
  simp only [abs_div, abs_mul, abs_pow]
  have hmul : |d| ^ 4 / 2 ≤ |d| ^ 3 * |d + Δ| := by
    have h1 : |d| ^ 3 * (|d| / 2) ≤ |d| ^ 3 * |d + Δ| :=
      mul_le_mul_of_nonneg_left hdΔ_abs (by positivity)
    linarith
  have hdiv :
      |G| * |m₁| * |m₂| * |Δ| ^ 3 / (|d| ^ 3 * |d + Δ|) ≤
        |G| * |m₁| * |m₂| * |Δ| ^ 3 / (|d| ^ 4 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
  refine hdiv.trans_eq ?_
  ring

/-- Linear displacement contribution absorbed in the reduced size-dependent potential expansion. -/
noncomputable def linearDisplacementTerm (G m₁ m₂ d δr₁ δr₂ : ℝ) : ℝ :=
  G * m₁ * m₂ * (δr₁ + δr₂) / d ^ 2

/-- Definitional unfolding lemma for `linearDisplacementTerm`. -/
theorem linearDisplacementTerm_def (G m₁ m₂ d δr₁ δr₂ : ℝ) :
    linearDisplacementTerm G m₁ m₂ d δr₁ δr₂ = G * m₁ * m₂ * (δr₁ + δr₂) / d ^ 2 := rfl

/-- Reduced size-dependent gravitational potential retaining zeroth- and second-order terms after
absorbing the linear displacement term. -/
noncomputable def reducedSizePotential (G m₁ m₂ d δr₁ δr₂ : ℝ) : ℝ :=
  -(G * m₁ * m₂ / d) * (1 + (δr₁ + δr₂) ^ 2 / d ^ 2)

/-- Definitional unfolding lemma for `reducedSizePotential`. -/
theorem reducedSizePotential_def (G m₁ m₂ d δr₁ δr₂ : ℝ) :
    reducedSizePotential G m₁ m₂ d δr₁ δr₂ =
      -(G * m₁ * m₂ / d) * (1 + (δr₁ + δr₂) ^ 2 / d ^ 2) := rfl

/-- Exact algebraic relation after subtracting `linearDisplacementTerm` from
`sizeDependentPotential`, yielding `reducedSizePotential` up to the cubic remainder. -/
theorem sizeDependentPotential_sub_linearDisplacement (G m₁ m₂ : ℝ) {d δr₁ δr₂ : ℝ}
    (hd : d ≠ 0) (hdδ : d + (δr₁ + δr₂) ≠ 0) :
    sizeDependentPotential G m₁ m₂ d δr₁ δr₂ - linearDisplacementTerm G m₁ m₂ d δr₁ δr₂ =
      reducedSizePotential G m₁ m₂ d δr₁ δr₂ +
        G * m₁ * m₂ * (δr₁ + δr₂) ^ 3 / (d ^ 3 * (d + (δr₁ + δr₂))) := by
  have hsub := sizeDependentPotential_sub_secondOrder G m₁ m₂ hd hdδ
  have halg :
      sizePotentialSecondOrder G m₁ m₂ d δr₁ δr₂ - linearDisplacementTerm G m₁ m₂ d δr₁ δr₂ =
        reducedSizePotential G m₁ m₂ d δr₁ δr₂ := by
    rw [sizePotentialSecondOrder_def, linearDisplacementTerm_def, reducedSizePotential_def]
    ring
  linarith

/-- Asymptotic cubic remainder estimate for
`sizeDependentPotential - linearDisplacementTerm - reducedSizePotential` as the displacement `Δ`
approaches `0`, for any `d ≠ 0`. -/
theorem isBigO_sizeDependentPotential_sub_linear_reduced (G m₁ m₂ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (fun Δ : ℝ ↦
      sizeDependentPotential G m₁ m₂ d Δ 0 - linearDisplacementTerm G m₁ m₂ d Δ 0 -
        reducedSizePotential G m₁ m₂ d Δ 0)
      =O[𝓝 0] fun Δ ↦ Δ ^ 3 := by
  have hcongr :
      (fun Δ : ℝ ↦
        sizeDependentPotential G m₁ m₂ d Δ 0 - linearDisplacementTerm G m₁ m₂ d Δ 0 -
          reducedSizePotential G m₁ m₂ d Δ 0) =
      (fun Δ : ℝ ↦
        sizeDependentPotential G m₁ m₂ d Δ 0 - sizePotentialSecondOrder G m₁ m₂ d Δ 0) := by
    ext Δ
    rw [sizePotentialSecondOrder_def, linearDisplacementTerm_def, reducedSizePotential_def]
    ring
  rw [hcongr]
  exact isBigO_sizeDependentPotential_sub_secondOrder G m₁ m₂ hd

/-! ### Oscillator displacements and quantum-corrected gravitational potential -/

/-- Characteristic quantum harmonic-oscillator position uncertainty `√(ℏ / (m * ω))` for mass `m`,
vibrational frequency `ω`, and reduced Planck constant `ℏ`. -/
noncomputable def oscillatorDisplacement (ℏ m ω : ℝ) : ℝ := Real.sqrt (ℏ / (m * ω))

/-- Definitional unfolding lemma for `oscillatorDisplacement`. -/
theorem oscillatorDisplacement_def (ℏ m ω : ℝ) :
    oscillatorDisplacement ℏ m ω = Real.sqrt (ℏ / (m * ω)) := rfl

/-- Positivity of `oscillatorDisplacement` when `ℏ`, `m`, and `ω` are strictly positive. -/
theorem oscillatorDisplacement_pos {ℏ m ω : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hω : 0 < ω) :
    0 < oscillatorDisplacement ℏ m ω := by
  rw [oscillatorDisplacement_def, Real.sqrt_pos]
  positivity

/-- Square of `oscillatorDisplacement` for nonnegative `ℏ`, `m`, and `ω`. -/
@[simp, grind =]
theorem oscillatorDisplacement_sq {ℏ m ω : ℝ} (hℏ : 0 ≤ ℏ) (hm : 0 ≤ m) (hω : 0 ≤ ω) :
    oscillatorDisplacement ℏ m ω ^ 2 = ℏ / (m * ω) := by
  rw [oscillatorDisplacement_def]
  exact Real.sq_sqrt (div_nonneg hℏ (mul_nonneg hm hω))

/-- Leading-order quantum correction `δV_g` to the Newtonian gravitational potential energy for two
masses `m₁`, `m₂` with vibrational frequencies `ω₁`, `ω₂` separated by `d`. -/
noncomputable def quantumCorrectionPotential (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) : ℝ :=
  -(ℏ * G * m₁ * m₂ / d ^ 3) *
    (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂))

/-- Definitional unfolding lemma for `quantumCorrectionPotential`. -/
theorem quantumCorrectionPotential_def (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂ =
      -(ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := rfl

/-- Total quantum-corrected gravitational potential energy `V_g` up to linear order in `ℏ`. -/
noncomputable def quantumCorrectedPotential (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) : ℝ :=
  -(G * m₁ * m₂ / d) *
    (1 + (ℏ / d ^ 2) * (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)))

/-- Definitional unfolding lemma for `quantumCorrectedPotential`. -/
theorem quantumCorrectedPotential_def (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂ =
      -(G * m₁ * m₂ / d) *
        (1 + (ℏ / d ^ 2) *
          (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂))) := rfl

/-- Decomposition of `quantumCorrectedPotential` into the classical `newtonianPotential` plus
`quantumCorrectionPotential`. -/
@[simp, grind =]
theorem quantumCorrectedPotential_eq_newtonian_add_correction (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂ =
      newtonianPotential G m₁ m₂ d + quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂ := by
  rw [quantumCorrectedPotential_def, newtonianPotential_def, quantumCorrectionPotential_def]
  ring

/-- Substituting the harmonic-oscillator displacements `oscillatorDisplacement ℏ m₁ ω₁` and
`oscillatorDisplacement ℏ m₂ ω₂` into `reducedSizePotential` yields `quantumCorrectedPotential`
for all nonnegative `ℏ`, `m₁`, `m₂`, `ω₁`, `ω₂`. -/
@[simp, grind =]
theorem reducedSizePotential_oscillator_eq (G : ℝ) {ℏ m₁ m₂ : ℝ} (d : ℝ) {ω₁ ω₂ : ℝ}
    (hℏ : 0 ≤ ℏ) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) :
    reducedSizePotential G m₁ m₂ d
        (oscillatorDisplacement ℏ m₁ ω₁) (oscillatorDisplacement ℏ m₂ ω₂) =
      quantumCorrectedPotential G ℏ m₁ m₂ d ω₁ ω₂ := by
  have hsq1 : oscillatorDisplacement ℏ m₁ ω₁ ^ 2 = ℏ / (m₁ * ω₁) :=
    oscillatorDisplacement_sq hℏ hm₁ hω₁
  have hsq2 : oscillatorDisplacement ℏ m₂ ω₂ ^ 2 = ℏ / (m₂ * ω₂) :=
    oscillatorDisplacement_sq hℏ hm₂ hω₂
  have hprod :
      oscillatorDisplacement ℏ m₁ ω₁ * oscillatorDisplacement ℏ m₂ ω₂ =
        ℏ / Real.sqrt (m₁ * m₂ * ω₁ * ω₂) := by
    rw [oscillatorDisplacement_def, oscillatorDisplacement_def]
    rw [← Real.sqrt_mul (div_nonneg hℏ (mul_nonneg hm₁ hω₁))]
    have hmul :
        (ℏ / (m₁ * ω₁)) * (ℏ / (m₂ * ω₂)) = ℏ ^ 2 / (m₁ * m₂ * ω₁ * ω₂) := by
      ring
    rw [hmul, Real.sqrt_div (sq_nonneg ℏ), Real.sqrt_sq hℏ]
  rw [reducedSizePotential_def, quantumCorrectedPotential_def]
  have hsum_sq :
      (oscillatorDisplacement ℏ m₁ ω₁ + oscillatorDisplacement ℏ m₂ ω₂) ^ 2 =
        ℏ * (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := by
    calc
      (oscillatorDisplacement ℏ m₁ ω₁ + oscillatorDisplacement ℏ m₂ ω₂) ^ 2
        = oscillatorDisplacement ℏ m₁ ω₁ ^ 2 + oscillatorDisplacement ℏ m₂ ω₂ ^ 2 +
            2 * (oscillatorDisplacement ℏ m₁ ω₁ * oscillatorDisplacement ℏ m₂ ω₂) := by ring
      _ = ℏ / (m₁ * ω₁) + ℏ / (m₂ * ω₂) + 2 * (ℏ / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := by
          rw [hsq1, hsq2, hprod]
      _ = ℏ * (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := by ring
  rw [hsum_sq]
  ring

/-- The leading-order quantum correction `quantumCorrectionPotential` is strictly negative for
strictly positive physical parameters `G`, `ℏ`, `m₁`, `m₂`, `d`, `ω₁`, `ω₂`. -/
theorem quantumCorrectionPotential_neg {G ℏ m₁ m₂ d ω₁ ω₂ : ℝ}
    (hG : 0 < G) (hℏ : 0 < ℏ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hd : 0 < d) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂ < 0 := by
  rw [quantumCorrectionPotential_def]
  have hpre : 0 < ℏ * G * m₁ * m₂ / d ^ 3 := by positivity
  have hsqrt : 0 < Real.sqrt (m₁ * m₂ * ω₁ * ω₂) := Real.sqrt_pos.mpr (by positivity)
  have hbr : 0 < 1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂) := by
    positivity
  nlinarith

/-! ### Entanglement energy, entanglement force, and source erratum -/

/-- Gravitational entanglement energy `E_entg`, identified with the leading-order quantum
correction `quantumCorrectionPotential`. -/
noncomputable def entanglementEnergy (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) : ℝ :=
  quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂

/-- Definitional unfolding lemma for `entanglementEnergy`. -/
theorem entanglementEnergy_def (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    entanglementEnergy G ℏ m₁ m₂ d ω₁ ω₂ =
      quantumCorrectionPotential G ℏ m₁ m₂ d ω₁ ω₂ := rfl

/-- Spatial entanglement force `-∂E_entg / ∂d` obtained by differentiating `-entanglementEnergy`
with respect to the separation distance `d`. -/
noncomputable def spatialEntanglementForce (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) : ℝ :=
  -(3 * ℏ * G * m₁ * m₂ / d ^ 4) *
    (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂))

/-- Definitional unfolding lemma for `spatialEntanglementForce`. -/
theorem spatialEntanglementForce_def (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    spatialEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ =
      -(3 * ℏ * G * m₁ * m₂ / d ^ 4) *
        (1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)) := rfl

/-- Derivative of `-entanglementEnergy` with respect to the separation distance `d` equals
`spatialEntanglementForce` for all `d ≠ 0`. -/
theorem hasDerivAt_neg_entanglementEnergy_dist (G ℏ m₁ m₂ : ℝ) {d : ℝ} (ω₁ ω₂ : ℝ)
    (hd : d ≠ 0) :
    HasDerivAt (fun x ↦ -entanglementEnergy G ℏ m₁ m₂ x ω₁ ω₂)
      (spatialEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂) d := by
  set S : ℝ := 1 / (m₁ * ω₁) + 1 / (m₂ * ω₂) + 2 / Real.sqrt (m₁ * m₂ * ω₁ * ω₂)
  have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ 3)⁻¹) (-(↑3 * d ^ (3 - 1)) / (d ^ 3) ^ 2) d :=
    (hasDerivAt_pow 3 d).inv (pow_ne_zero 3 hd)
  have hmul := hpow.const_mul (ℏ * G * m₁ * m₂ * S)
  have hcongr :
      (fun x : ℝ ↦ ℏ * G * m₁ * m₂ * S * (x ^ 3)⁻¹) =
        (fun x : ℝ ↦ -entanglementEnergy G ℏ m₁ m₂ x ω₁ ω₂) := by
    ext x
    rw [entanglementEnergy_def, quantumCorrectionPotential_def]
    dsimp only [S]
    ring
  rw [hcongr] at hmul
  convert hmul using 1
  rw [spatialEntanglementForce_def]
  dsimp only [S]
  field_simp
  ring

/-- Repaired frequency-derivative entanglement force expression fixing the second term from
`1 / (m₁ * ω₂ ^ 2)` to `1 / (m₂ * ω₂ ^ 2)`. -/
noncomputable def repairedFreqEntanglementForce (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) : ℝ :=
  (ℏ * G * m₁ * m₂ / d ^ 3) *
    (1 / (m₁ * ω₁ ^ 2) + 1 / (m₂ * ω₂ ^ 2) +
      (1 / Real.sqrt (m₁ * m₂)) *
        (1 / Real.sqrt (ω₁ ^ 3 * ω₂) + 1 / Real.sqrt (ω₁ * ω₂ ^ 3)))

/-- Definitional unfolding lemma for `repairedFreqEntanglementForce`. -/
theorem repairedFreqEntanglementForce_def (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    repairedFreqEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ =
      (ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁ ^ 2) + 1 / (m₂ * ω₂ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) *
            (1 / Real.sqrt (ω₁ ^ 3 * ω₂) + 1 / Real.sqrt (ω₁ * ω₂ ^ 3))) := rfl

private lemma hasDerivAt_inv_sqrt {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun x ↦ (Real.sqrt x)⁻¹) (-1 / (2 * Real.sqrt (ω ^ 3))) ω := by
  have hrpow :
      HasDerivAt (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * ω ^ ((-1 / 2 : ℝ) - 1)) ω :=
    Real.hasDerivAt_rpow_const (Or.inl hω.ne')
  have hev : (fun x : ℝ ↦ (Real.sqrt x)⁻¹) =ᶠ[𝓝 ω] (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hω] with x hx
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have hval : (-1 / 2 : ℝ) * ω ^ ((-1 / 2 : ℝ) - 1) = -1 / (2 * Real.sqrt (ω ^ 3)) := by
    have h1 : (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by ring
    have h2 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg hω.le, h2, Real.rpow_mul hω.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  rw [hval] at hrpow
  exact hrpow.congr_of_eventuallyEq hev

private lemma hasDerivAt_inv_const_mul (c : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (fun x ↦ 1 / (c * x)) (-1 / (c * ω ^ 2)) ω := by
  have h := (hasDerivAt_inv hω).const_mul (1 / c)
  have hcongr : (fun x : ℝ ↦ (1 / c) * x⁻¹) = (fun x : ℝ ↦ 1 / (c * x)) := by
    ext x
    ring
  rw [hcongr] at h
  convert h using 1
  ring

/-- Partial derivative of `-entanglementEnergy` with respect to `ω₁` for positive masses and
frequencies. -/
theorem hasDerivAt_neg_entanglementEnergy_omega₁ (G ℏ : ℝ) {m₁ m₂ : ℝ} (d : ℝ) {ω₁ ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    HasDerivAt (fun x ↦ -entanglementEnergy G ℏ m₁ m₂ d x ω₂)
      (-(ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) * (1 / Real.sqrt (ω₁ ^ 3 * ω₂)))) ω₁ := by
  have ht1 : HasDerivAt (fun x ↦ 1 / (m₁ * x)) (-1 / (m₁ * ω₁ ^ 2)) ω₁ :=
    hasDerivAt_inv_const_mul m₁ hω₁.ne'
  have ht2 : HasDerivAt (fun _ : ℝ ↦ 1 / (m₂ * ω₂)) 0 ω₁ :=
    hasDerivAt_const ω₁ (1 / (m₂ * ω₂))
  have ht3 := (hasDerivAt_inv_sqrt hω₁).const_mul (2 / (Real.sqrt (m₁ * m₂) * Real.sqrt ω₂))
  have hsum := ((ht1.fun_add ht2).fun_add ht3).const_mul (ℏ * G * m₁ * m₂ / d ^ 3)
  have hev :
      (fun x ↦ -entanglementEnergy G ℏ m₁ m₂ d x ω₂) =ᶠ[𝓝 ω₁]
      (fun x ↦
        (ℏ * G * m₁ * m₂ / d ^ 3) *
          (1 / (m₁ * x) + 1 / (m₂ * ω₂) +
            2 / (Real.sqrt (m₁ * m₂) * Real.sqrt ω₂) * (Real.sqrt x)⁻¹)) := by
    filter_upwards [eventually_gt_nhds hω₁] with x hx
    rw [entanglementEnergy_def, quantumCorrectionPotential_def]
    have hsqrt :
        Real.sqrt (m₁ * m₂ * x * ω₂) =
          Real.sqrt (m₁ * m₂) * Real.sqrt ω₂ * Real.sqrt x := by
      have hm12 : 0 ≤ m₁ * m₂ := mul_nonneg hm₁.le hm₂.le
      rw [show m₁ * m₂ * x * ω₂ = (m₁ * m₂ * ω₂) * x by ring]
      rw [Real.sqrt_mul (mul_nonneg hm12 hω₂.le), Real.sqrt_mul hm12]
    rw [hsqrt]
    ring
  have hderiv_val :
      (ℏ * G * m₁ * m₂ / d ^ 3) *
        (-1 / (m₁ * ω₁ ^ 2) + 0 +
          2 / (Real.sqrt (m₁ * m₂) * Real.sqrt ω₂) * (-1 / (2 * Real.sqrt (ω₁ ^ 3)))) =
      -(ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) * (1 / Real.sqrt (ω₁ ^ 3 * ω₂))) := by
    have hsqrt : Real.sqrt (ω₁ ^ 3 * ω₂) = Real.sqrt (ω₁ ^ 3) * Real.sqrt ω₂ :=
      Real.sqrt_mul (pow_nonneg hω₁.le 3) ω₂
    rw [hsqrt]
    ring
  rw [hderiv_val] at hsum
  exact hsum.congr_of_eventuallyEq hev

/-- Partial derivative of `-entanglementEnergy` with respect to `ω₂` for positive masses and
frequencies. -/
theorem hasDerivAt_neg_entanglementEnergy_omega₂ (G ℏ : ℝ) {m₁ m₂ : ℝ} (d : ℝ) {ω₁ ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    HasDerivAt (fun y ↦ -entanglementEnergy G ℏ m₁ m₂ d ω₁ y)
      (-(ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₂ * ω₂ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) * (1 / Real.sqrt (ω₁ * ω₂ ^ 3)))) ω₂ := by
  have ht1 : HasDerivAt (fun _ : ℝ ↦ 1 / (m₁ * ω₁)) 0 ω₂ :=
    hasDerivAt_const ω₂ (1 / (m₁ * ω₁))
  have ht2 : HasDerivAt (fun y ↦ 1 / (m₂ * y)) (-1 / (m₂ * ω₂ ^ 2)) ω₂ :=
    hasDerivAt_inv_const_mul m₂ hω₂.ne'
  have ht3 := (hasDerivAt_inv_sqrt hω₂).const_mul (2 / (Real.sqrt (m₁ * m₂) * Real.sqrt ω₁))
  have hsum := ((ht1.fun_add ht2).fun_add ht3).const_mul (ℏ * G * m₁ * m₂ / d ^ 3)
  have hev :
      (fun y ↦ -entanglementEnergy G ℏ m₁ m₂ d ω₁ y) =ᶠ[𝓝 ω₂]
      (fun y ↦
        (ℏ * G * m₁ * m₂ / d ^ 3) *
          (1 / (m₁ * ω₁) + 1 / (m₂ * y) +
            2 / (Real.sqrt (m₁ * m₂) * Real.sqrt ω₁) * (Real.sqrt y)⁻¹)) := by
    filter_upwards [eventually_gt_nhds hω₂] with y hy
    rw [entanglementEnergy_def, quantumCorrectionPotential_def]
    have hsqrt :
        Real.sqrt (m₁ * m₂ * ω₁ * y) =
          Real.sqrt (m₁ * m₂) * Real.sqrt ω₁ * Real.sqrt y := by
      have hm12 : 0 ≤ m₁ * m₂ := mul_nonneg hm₁.le hm₂.le
      rw [show m₁ * m₂ * ω₁ * y = (m₁ * m₂ * ω₁) * y by ring]
      rw [Real.sqrt_mul (mul_nonneg hm12 hω₁.le), Real.sqrt_mul hm12]
    rw [hsqrt]
    ring
  have hderiv_val :
      (ℏ * G * m₁ * m₂ / d ^ 3) *
        (0 + -1 / (m₂ * ω₂ ^ 2) +
          2 / (Real.sqrt (m₁ * m₂) * Real.sqrt ω₁) * (-1 / (2 * Real.sqrt (ω₂ ^ 3)))) =
      -(ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₂ * ω₂ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) * (1 / Real.sqrt (ω₁ * ω₂ ^ 3))) := by
    have hsqrt : Real.sqrt (ω₁ * ω₂ ^ 3) = Real.sqrt ω₁ * Real.sqrt (ω₂ ^ 3) :=
      Real.sqrt_mul hω₁.le (ω₂ ^ 3)
    rw [hsqrt]
    ring
  rw [hderiv_val] at hsum
  exact hsum.congr_of_eventuallyEq hev

/-- Sum of the partial derivatives of `-entanglementEnergy` with respect to `ω₁` and `ω₂` equals
`-repairedFreqEntanglementForce`. -/
theorem deriv_neg_entanglementEnergy_omega_sum
    (G ℏ : ℝ) {m₁ m₂ : ℝ} (d : ℝ) {ω₁ ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    deriv (fun x ↦ -entanglementEnergy G ℏ m₁ m₂ d x ω₂) ω₁ +
      deriv (fun y ↦ -entanglementEnergy G ℏ m₁ m₂ d ω₁ y) ω₂ =
      -repairedFreqEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ := by
  rw [(hasDerivAt_neg_entanglementEnergy_omega₁ G ℏ d hm₁ hm₂ hω₁ hω₂).deriv]
  rw [(hasDerivAt_neg_entanglementEnergy_omega₂ G ℏ d hm₁ hm₂ hω₁ hω₂).deriv]
  rw [repairedFreqEntanglementForce_def]
  ring

/-- Sum of the partial derivatives of `entanglementEnergy` with respect to `ω₁` and `ω₂` equals
`repairedFreqEntanglementForce`. -/
theorem deriv_entanglementEnergy_omega_sum
    (G ℏ : ℝ) {m₁ m₂ : ℝ} (d : ℝ) {ω₁ ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    deriv (fun x ↦ entanglementEnergy G ℏ m₁ m₂ d x ω₂) ω₁ +
      deriv (fun y ↦ entanglementEnergy G ℏ m₁ m₂ d ω₁ y) ω₂ =
      repairedFreqEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ := by
  have hd₁ := (hasDerivAt_neg_entanglementEnergy_omega₁ G ℏ d hm₁ hm₂ hω₁ hω₂).neg
  have hd₂ := (hasDerivAt_neg_entanglementEnergy_omega₂ G ℏ d hm₁ hm₂ hω₁ hω₂).neg
  have h1 : (fun x ↦ entanglementEnergy G ℏ m₁ m₂ d x ω₂) =
      -(fun x ↦ -entanglementEnergy G ℏ m₁ m₂ d x ω₂) := by
    ext x
    simp
  have h2 : (fun y ↦ entanglementEnergy G ℏ m₁ m₂ d ω₁ y) =
      -(fun y ↦ -entanglementEnergy G ℏ m₁ m₂ d ω₁ y) := by
    ext y
    simp
  rw [h1, h2, hd₁.deriv, hd₂.deriv, repairedFreqEntanglementForce_def]
  ring

/-- Printed entanglement force expression from the source paper, containing `m₁ * ω₂ ^ 2` in place
of `m₂ * ω₂ ^ 2` in the second term. -/
noncomputable def printedEntanglementForce (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) : ℝ :=
  (ℏ * G * m₁ * m₂ / d ^ 3) *
    (1 / (m₁ * ω₁ ^ 2) + 1 / (m₁ * ω₂ ^ 2) +
      (1 / Real.sqrt (m₁ * m₂)) *
        (1 / Real.sqrt (ω₁ ^ 3 * ω₂) + 1 / Real.sqrt (ω₁ * ω₂ ^ 3)))

/-- Definitional unfolding lemma for `printedEntanglementForce`. -/
theorem printedEntanglementForce_def (G ℏ m₁ m₂ d ω₁ ω₂ : ℝ) :
    printedEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ =
      (ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁ ^ 2) + 1 / (m₁ * ω₂ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) *
            (1 / Real.sqrt (ω₁ ^ 3 * ω₂) + 1 / Real.sqrt (ω₁ * ω₂ ^ 3))) := rfl

/-- For strictly positive parameters with `m₁ ≠ m₂`, `printedEntanglementForce` differs from
`repairedFreqEntanglementForce`. -/
theorem printedEntanglementForce_ne_repaired {G ℏ m₁ m₂ d ω₁ ω₂ : ℝ}
    (hG : 0 < G) (hℏ : 0 < ℏ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hd : 0 < d) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hm : m₁ ≠ m₂) :
    printedEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ ≠
      repairedFreqEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ := by
  intro heq
  have hdiff :
      printedEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ -
        repairedFreqEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ = 0 := sub_eq_zero.mpr heq
  rw [printedEntanglementForce_def, repairedFreqEntanglementForce_def] at hdiff
  have hfact :
      (ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁ ^ 2) + 1 / (m₁ * ω₂ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) *
            (1 / Real.sqrt (ω₁ ^ 3 * ω₂) + 1 / Real.sqrt (ω₁ * ω₂ ^ 3))) -
      (ℏ * G * m₁ * m₂ / d ^ 3) *
        (1 / (m₁ * ω₁ ^ 2) + 1 / (m₂ * ω₂ ^ 2) +
          (1 / Real.sqrt (m₁ * m₂)) *
            (1 / Real.sqrt (ω₁ ^ 3 * ω₂) + 1 / Real.sqrt (ω₁ * ω₂ ^ 3))) =
      (ℏ * G * m₁ * m₂ / d ^ 3) * ((m₂ - m₁) / (m₁ * m₂ * ω₂ ^ 2)) := by
    field_simp
    ring
  rw [hfact] at hdiff
  rcases mul_eq_zero.mp hdiff with hpre | hrem
  · have hpos : 0 < ℏ * G * m₁ * m₂ / d ^ 3 := by positivity
    exact hpos.ne' hpre
  · have hsub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm.symm
    have hden : m₁ * m₂ * ω₂ ^ 2 ≠ 0 := by positivity
    exact div_ne_zero hsub hden hrem

/-- Explicit positive parameter witness demonstrating that `printedEntanglementForce` disagrees with
`repairedFreqEntanglementForce`. -/
theorem exists_printedEntanglementForce_counterexample :
    ∃ G ℏ m₁ m₂ d ω₁ ω₂ : ℝ,
      0 < G ∧ 0 < ℏ ∧ 0 < m₁ ∧ 0 < m₂ ∧ 0 < d ∧ 0 < ω₁ ∧ 0 < ω₂ ∧
        printedEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ ≠
          repairedFreqEntanglementForce G ℏ m₁ m₂ d ω₁ ω₂ := by
  refine ⟨1, 1, 1, 2, 10, 1, 1, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  exact printedEntanglementForce_ne_repaired
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2401_14342

end
