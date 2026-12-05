module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.LimitCycles

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Forced Bistable Neuronal Oscillators and Lyapunov Derivative Bounds (Section III-B)

This module formalizes the forced bistable oscillator model `\eqref{forced}` and the Lyapunov
time-derivative estimates leading to Theorem 2 of Yuzhen Qin, Ahmed
El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, *"Analytical
Characterization of Epileptic Dynamics in a Bistable System"* (`arXiv:2404.03409v1`):

1. **Forced bistable oscillator system `\eqref{forced}`** (`forcedBistableVectorField`,
   `isGlobalODESolutionIci_forcedBistable_bistableFlow`): the non-autonomous planar system
   $$\dot{x} = -\omega y + x(\sigma + 2 a b (x^2 + y^2) - b (x^2 + y^2)^2) + u_1(t),$$
   $$\dot{y} = \omega x + y(\sigma + 2 a b (x^2 + y^2) - b (x^2 + y^2)^2) + u_2(t),$$
   modeled on `EuclideanSpace ℝ (Fin 2)` with input $u(t) = \mathrm{col}(u_1(t), u_2(t))$ and global
   forward solutions characterized by `ODE.IsGlobalODESolutionIci`.
2. **Initial-condition ball $\mathcal{B}_\mu$ `\eqref{bound_initial}` and input supremum norm
   `\eqref{bound_inputs}`** (`issBall`, `inputSupNorm`): the sub-separatrix open ball
   $\mathcal{B}_\mu = \{z \in \mathbb{R}^2 : \|z\|^2 < a - \gamma_\mu\}$ and the input supremum norm
   $\sup_{t \ge 0} \|u(t)\|$ on $[0, \infty)$.
3. **Lyapunov time-derivative inequalities**
   (`hasDerivWithinAt_half_norm_sq_of_forced`, `radialGain_lt_mul_of_mem_issBall`,
   `lyapunovDeriv_le_split_of_mem_issBall`, `lyapunovDeriv_le_neg_of_norm_ge`): along
   $V(z) = \frac{1}{2}\|z\|^2$, the exact time derivative
   $\dot{V} = \|z\|^2 f(\|z\|^2) + \langle z, u(t)\rangle$, the Cauchy–Schwarz upper bound, the
   radial gain bound $f(\|z\|^2) < f(a - \gamma_\mu) = \mu \sigma = -\mu |\sigma|$ on
   $\mathcal{B}_\mu$, the $\varepsilon$-split inequality, and strict dissipativity above
   $\frac{\sup_{t \ge 0} \|u(t)\|}{(1 - \varepsilon)\mu |\sigma|}$.

## Main declarations (in `Papers.arxiv_2404_03409`)

* `forcedBistableVectorField`, `isGlobalODESolutionIci_forcedBistable_bistableFlow`
* `issBall`, `inputSupNorm`
* `hasDerivWithinAt_half_norm_sq_of_forced`, `hasDerivAt_half_norm_sq_of_forced`,
  `radialGain_lt_mul_of_mem_issBall`, `radialGain_le_mul_of_norm_sq_le`,
  `lyapunovDeriv_le_split_of_mem_issBall`, `lyapunovDeriv_le_neg_of_norm_ge`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section III-B, Equation `\eqref{forced}` (lines 257–265):
  `forcedBistableVectorField`, `isGlobalODESolutionIci_forcedBistable_bistableFlow`
  (with trajectories via `ODE.IsGlobalODESolutionIci`).
* Section III-B, Theorem 2 `\label{Theo_ISS}`, `\eqref{bound_initial}` and `\eqref{bound_inputs}`
  (lines 270–279): `issBall`, `inputSupNorm`.
* Section III-B, Proof of Theorem 2 (lines 294–320):
  `hasDerivWithinAt_half_norm_sq_of_forced`, `radialGain_lt_mul_of_mem_issBall`,
  `radialGain_le_mul_of_norm_sq_le`, `lyapunovDeriv_le_split_of_mem_issBall`,
  `lyapunovDeriv_le_neg_of_norm_ge`.

## Formalization Notes

* In the Proof of Theorem 2 (line 315), the unnumbered displayed threshold condition is printed as
  $\sqrt{x^2 + y^2} \ge \frac{1}{(1 - \varepsilon)\mu|\sigma|}$, omitting the factor
  $\sup_{t \ge 0} \|u(t)\|$ in the numerator; the correct threshold used to cancel
  $(1 - \varepsilon)\mu\sigma(x^2 + y^2) + \|u(t)\|\sqrt{x^2 + y^2} \le 0$ and to obtain the
  gain term $\frac{1}{(1 - \varepsilon)\mu|\sigma|} \sup_{t \ge 0} \|u(t)\|$ in
  `\eqref{input_to_state}` (line 282) is
  $\sqrt{x^2 + y^2} \ge \frac{\sup_{t \ge 0} \|u(t)\|}{(1 - \varepsilon)\mu|\sigma|}$, formalized
  in `lyapunovDeriv_le_neg_of_norm_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Forced Bistable Oscillator Model `\eqref{forced}` -/

/-- Time-dependent vector field of the forced planar bistable oscillator on
`EuclideanSpace ℝ (Fin 2)` with external input $u(t) = \mathrm{col}(u_1(t), u_2(t))$:
$$\dot{x} = -\omega y + x(\sigma + 2 a b (x^2 + y^2) - b (x^2 + y^2)^2) + u_1(t),$$
$$\dot{y} = \omega x + y(\sigma + 2 a b (x^2 + y^2) - b (x^2 + y^2)^2) + u_2(t).$$ -/
def forcedBistableVectorField (ω a b σ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  bistableVectorField ω a b σ z + u t

/-- Defining equality for `forcedBistableVectorField`. -/
theorem forcedBistableVectorField_def (ω a b σ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    forcedBistableVectorField ω a b σ u t z = bistableVectorField ω a b σ z + u t :=
  rfl

/-- First coordinate ($x$-component) of `forcedBistableVectorField`. -/
@[simp, grind =]
theorem forcedBistableVectorField_apply_zero (ω a b σ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    forcedBistableVectorField ω a b σ u t z 0 =
      -ω * z 1 + z 0 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2) +
        u t 0 :=
  rfl

/-- Second coordinate ($y$-component) of `forcedBistableVectorField`. -/
@[simp, grind =]
theorem forcedBistableVectorField_apply_one (ω a b σ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    forcedBistableVectorField ω a b σ u t z 1 =
      ω * z 0 + z 1 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2) +
        u t 1 :=
  rfl

/-- With identically zero input `u = 0`, `forcedBistableVectorField` reduces to the unforced
`bistableVectorField`. -/
@[simp]
theorem forcedBistableVectorField_zero_input (ω a b σ : ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    forcedBistableVectorField ω a b σ 0 t z = bistableVectorField ω a b σ z := by
  rw [forcedBistableVectorField_def]
  simp

/-- Inner product of the state `z` with `forcedBistableVectorField`:
$$\langle z, f_{\mathrm{forced}}(t, z)\rangle = \|z\|^2 f(\|z\|^2) + \langle z, u(t)\rangle,$$
where the rotational term $\omega$ cancels identically. -/
theorem inner_self_forcedBistableVectorField (ω a b σ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, forcedBistableVectorField ω a b σ u t z⟫_ℝ =
      ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ⟪z, u t⟫_ℝ := by
  rw [forcedBistableVectorField_def, inner_add_right, inner_self_bistableVectorField]

/-- Symmetric inner product `⟪forcedBistableVectorField ω a b σ u t z, z⟫_ℝ`. -/
theorem inner_forcedBistableVectorField_self (ω a b σ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪forcedBistableVectorField ω a b σ u t z, z⟫_ℝ =
      ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ⟪z, u t⟫_ℝ := by
  rw [real_inner_comm, inner_self_forcedBistableVectorField]

/-- When `0 < a` and `0 < b`, the unforced canonical flow `t ↦ bistableFlow ω a b σ t z₀` is a
global ODE solution on `[0, ∞)` of `forcedBistableVectorField ω a b σ 0` starting at `z₀`. -/
theorem isGlobalODESolutionIci_forcedBistable_bistableFlow {a b : ℝ} (ω σ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ 0) z₀
      (fun t ↦ bistableFlow ω a b σ t z₀) := by
  refine ⟨continuousOn_bistableFlow ω σ ha hb z₀, bistableFlow_zero ω a b σ z₀, fun _ ht ↦ ?_⟩
  rw [forcedBistableVectorField_zero_input]
  exact hasDerivWithinAt_bistableFlow ω σ ha hb z₀ ht

/-! ## 2. Initial-Condition Ball $\mathcal{B}_\mu$ and Input Supremum Norm -/

/-- The sub-separatrix open ball $\mathcal{B}_\mu := \{z \in \mathbb{R}^2 : \|z\|^2 <
a - \gamma_\mu\}$, where $\gamma_\mu = \sqrt{a^2 + (1 - \mu)\sigma / b}$. -/
def issBall (a b σ μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ‖z‖ ^ 2 < a - bistableGamma a b σ μ}

/-- Defining equality for `issBall`. -/
theorem issBall_def (a b σ μ : ℝ) :
    issBall a b σ μ = {z | ‖z‖ ^ 2 < a - bistableGamma a b σ μ} :=
  rfl

/-- Membership characterization for `issBall`. -/
@[simp, grind =]
theorem mem_issBall_iff {a b σ μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ issBall a b σ μ ↔ ‖z‖ ^ 2 < a - bistableGamma a b σ μ :=
  Iff.rfl

/-- In the regime `0 < a`, `0 < b`, `σ < 0`, `μ < 1`, the origin `0` belongs to
`issBall a b σ μ`. -/
theorem zero_mem_issBall {a b σ μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ < 0) (hμ : μ < 1) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ issBall a b σ μ := by
  rw [mem_issBall_iff, norm_zero, sq, zero_mul]
  exact sub_bistableGamma_pos ha hb hσ hμ

/-- Every state in `issBall a b σ μ` has squared norm at most `a`. -/
theorem issBall_subset_Iic_a (a b σ μ : ℝ) :
    issBall a b σ μ ⊆ {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ^ 2 ≤ a} := by
  intro z hz
  rw [mem_issBall_iff] at hz
  exact (hz.trans_le (sub_le_self a (bistableGamma_nonneg a b σ μ))).le

/-- For any `z ∈ issBall a b σ μ`, `‖z‖ ^ 2 ≤ a`. -/
theorem norm_sq_le_a_of_mem_issBall {a b σ μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ issBall a b σ μ) : ‖z‖ ^ 2 ≤ a :=
  issBall_subset_Iic_a a b σ μ hz

/-- In the regime `-a ^ 2 * b < σ < 0` with `μ ∈ (0, 1)`, one has
`-a ^ 2 * b < (1 - μ) * σ`. -/
theorem neg_sq_mul_lt_one_sub_mul {a b σ μ : ℝ} (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) : -a ^ 2 * b < (1 - μ) * σ := by
  have hμσ : μ * σ < 0 := mul_neg_of_pos_of_neg hμ.1 hσ_high
  linarith

/-- The supremum norm $\sup_{t \ge 0} \|u(t)\|$ of an input signal
`u : ℝ → EuclideanSpace ℝ (Fin 2)` on `[0, ∞)`. -/
noncomputable def inputSupNorm (u : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun t ↦ ‖u t‖) '' Ici 0)

/-- Defining equality for `inputSupNorm`. -/
theorem inputSupNorm_def (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    inputSupNorm u = sSup ((fun t ↦ ‖u t‖) '' Ici 0) :=
  rfl

/-- Pointwise upper bound `‖u t‖ ≤ inputSupNorm u` for any `t ≥ 0` and bounded input `u` on
`[0, ∞)`. -/
theorem norm_le_inputSupNorm {u : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hu_bdd : BddAbove ((fun s ↦ ‖u s‖) '' Ici 0)) :
    ‖u t‖ ≤ inputSupNorm u :=
  le_csSup hu_bdd ⟨t, ht, rfl⟩

/-- Nonnegativity of `inputSupNorm u` for any input `u` bounded on `[0, ∞)`. -/
theorem inputSupNorm_nonneg {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0)) :
    0 ≤ inputSupNorm u :=
  (norm_nonneg (u 0)).trans (norm_le_inputSupNorm le_rfl hu_bdd)

/-- The supremum norm of the identically zero input on `[0, ∞)` is `0`. -/
@[simp]
theorem inputSupNorm_zero : inputSupNorm (0 : ℝ → EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [inputSupNorm_def]
  have hset : ((fun t : ℝ ↦ ‖(0 : ℝ → EuclideanSpace ℝ (Fin 2)) t‖) '' Ici 0) = {0} := by
    ext x
    simp
  rw [hset, csSup_singleton]

/-- For a bounded input `u` on `[0, ∞)`, `inputSupNorm u ≤ C` if and only if `‖u t‖ ≤ C` for all
`t ≥ 0`. -/
theorem inputSupNorm_le_iff {u : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ}
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0)) :
    inputSupNorm u ≤ C ↔ ∀ t ≥ 0, ‖u t‖ ≤ C := by
  rw [inputSupNorm_def, csSup_le_iff hu_bdd ⟨‖u 0‖, 0, le_rfl, rfl⟩]
  simp

/-! ## 3. Lyapunov Time-Derivative Inequalities -/

/-- Time derivative of the squared norm along the forced bistable ODE (`HasDerivWithinAt`):
if `z` has derivative `forcedBistableVectorField ω a b σ u t (z t)` within `s` at `t`, then
`τ ↦ ‖z τ‖ ^ 2` has derivative
`2 * (‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2) + ⟪z t, u t⟫_ℝ)` within `s` at `t`. -/
theorem hasDerivWithinAt_norm_sq_of_forced {ω a b σ : ℝ}
    {u z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (forcedBistableVectorField ω a b σ u t (z t)) s t) :
    HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2)
      (2 * (‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2) + ⟪z t, u t⟫_ℝ)) s t := by
  have hsq : HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2)
      (⟪z t, forcedBistableVectorField ω a b σ u t (z t)⟫_ℝ +
        ⟪forcedBistableVectorField ω a b σ u t (z t), z t⟫_ℝ) s t := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hz hz
  refine hsq.congr_deriv ?_
  rw [inner_self_forcedBistableVectorField, inner_forcedBistableVectorField_self]
  ring

/-- Time derivative of the Lyapunov function $V(z) = \frac{1}{2}\|z\|^2$ along the forced
bistable ODE (`HasDerivWithinAt`):
$$\dot{V}(z(t)) = \|z(t)\|^2 f(\|z(t)\|^2) + \langle z(t), u(t)\rangle.$$ -/
theorem hasDerivWithinAt_half_norm_sq_of_forced {ω a b σ : ℝ}
    {u z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (forcedBistableVectorField ω a b σ u t (z t)) s t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖z τ‖ ^ 2)
      (‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2) + ⟪z t, u t⟫_ℝ) s t := by
  refine ((hasDerivWithinAt_norm_sq_of_forced hz).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

/-- Time derivative of the Lyapunov function $V(z) = \frac{1}{2}\|z\|^2$ along the forced
bistable ODE (`HasDerivAt`). -/
theorem hasDerivAt_half_norm_sq_of_forced {ω a b σ : ℝ}
    {u z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (forcedBistableVectorField ω a b σ u t (z t)) t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖z τ‖ ^ 2)
      (‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2) + ⟪z t, u t⟫_ℝ) t := by
  rw [← hasDerivWithinAt_univ] at hz ⊢
  exact hasDerivWithinAt_half_norm_sq_of_forced hz

/-- Cauchy–Schwarz upper bound on the forced Lyapunov derivative:
$$\|z\|^2 f(\|z\|^2) + \langle z, u\rangle \le \|z\|^2 f(\|z\|^2) + \|u\| \|z\|.$$ -/
theorem lyapunovDeriv_le_add_norm_mul_norm (a b σ : ℝ)
    (z u : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ⟪z, u⟫_ℝ ≤
      ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ‖u‖ * ‖z‖ := by
  have hcs : ⟪z, u⟫_ℝ ≤ ‖u‖ * ‖z‖ := by
    rw [mul_comm]
    exact real_inner_le_norm z u
  linarith

/-- Strict radial gain bound on $\mathcal{B}_\mu$: for `0 < b`, `-a ^ 2 * b < σ < 0`,
`μ ∈ (0, 1)`, and `z ∈ issBall a b σ μ`, $f(\|z\|^2) < f(a - \gamma_\mu) = \mu \sigma$. -/
theorem radialGain_lt_mul_of_mem_issBall {a b σ μ : ℝ} (hb : 0 < b)
    (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hμ : μ ∈ Ioo 0 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ issBall a b σ μ) :
    radialGain a b σ (‖z‖ ^ 2) < μ * σ := by
  rw [mem_issBall_iff] at hz
  have hσ_mu : -a ^ 2 * b ≤ (1 - μ) * σ :=
    (neg_sq_mul_lt_one_sub_mul hσ_low hσ_high hμ).le
  have hle_a : a - bistableGamma a b σ μ ≤ a :=
    sub_le_self a (bistableGamma_nonneg a b σ μ)
  have hlt : radialGain a b σ (‖z‖ ^ 2) < radialGain a b σ (a - bistableGamma a b σ μ) :=
    strictMonoOn_radialGain_Iic hb σ (hz.le.trans hle_a) hle_a hz
  rwa [radialGain_sub_bistableGamma hb hσ_mu] at hlt

/-- Radial gain bound on the closed ball $\|z\|^2 \le a - \gamma_\mu$: for `0 < b`,
`-a ^ 2 * b < σ < 0`, `μ ∈ (0, 1)`, and `‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ`,
$f(\|z\|^2) \le \mu \sigma$. -/
theorem radialGain_le_mul_of_norm_sq_le {a b σ μ : ℝ} (hb : 0 < b)
    (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hμ : μ ∈ Ioo 0 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ) :
    radialGain a b σ (‖z‖ ^ 2) ≤ μ * σ := by
  have hσ_mu : -a ^ 2 * b ≤ (1 - μ) * σ :=
    (neg_sq_mul_lt_one_sub_mul hσ_low hσ_high hμ).le
  have hle_a : a - bistableGamma a b σ μ ≤ a :=
    sub_le_self a (bistableGamma_nonneg a b σ μ)
  have hle : radialGain a b σ (‖z‖ ^ 2) ≤ radialGain a b σ (a - bistableGamma a b σ μ) :=
    monotoneOn_radialGain_Iic hb.le σ (hz.trans hle_a) hle_a hz
  rwa [radialGain_sub_bistableGamma hb hσ_mu] at hle

/-- In the regime `σ < 0`, `radialGain a b σ (‖z‖ ^ 2) ≤ -μ * |σ|` whenever
`‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ`. -/
theorem radialGain_le_neg_mul_abs_of_norm_sq_le {a b σ μ : ℝ} (hb : 0 < b)
    (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hμ : μ ∈ Ioo 0 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ) :
    radialGain a b σ (‖z‖ ^ 2) ≤ -μ * |σ| := by
  have hle := radialGain_le_mul_of_norm_sq_le hb hσ_low hσ_high hμ hz
  rw [abs_of_neg hσ_high]
  linarith

/-- $\varepsilon$-split Lyapunov derivative inequality for `‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ`:
$$\|z\|^2 f(\|z\|^2) + \langle z, u\rangle
  \le \varepsilon \mu \sigma \|z\|^2 + (1 - \varepsilon) \mu \sigma \|z\|^2 + \|u\| \|z\|.$$ -/
theorem lyapunovDeriv_le_split_of_norm_sq_le {a b σ μ : ℝ} (ε : ℝ)
    (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hμ : μ ∈ Ioo 0 1)
    {z u : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ) :
    ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ⟪z, u⟫_ℝ ≤
      ε * μ * σ * ‖z‖ ^ 2 + (1 - ε) * μ * σ * ‖z‖ ^ 2 + ‖u‖ * ‖z‖ := by
  have hcs := lyapunovDeriv_le_add_norm_mul_norm a b σ z u
  have hfg := mul_le_mul_of_nonneg_left
    (radialGain_le_mul_of_norm_sq_le hb hσ_low hσ_high hμ hz) (sq_nonneg ‖z‖)
  linarith

/-- $\varepsilon$-split Lyapunov derivative inequality for `z ∈ issBall a b σ μ`:
$$\|z\|^2 f(\|z\|^2) + \langle z, u\rangle
  \le \varepsilon \mu \sigma \|z\|^2 + (1 - \varepsilon) \mu \sigma \|z\|^2 + \|u\| \|z\|.$$ -/
theorem lyapunovDeriv_le_split_of_mem_issBall {a b σ μ : ℝ} (ε : ℝ)
    (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hμ : μ ∈ Ioo 0 1)
    {z u : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ issBall a b σ μ) :
    ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ⟪z, u⟫_ℝ ≤
      ε * μ * σ * ‖z‖ ^ 2 + (1 - ε) * μ * σ * ‖z‖ ^ 2 + ‖u‖ * ‖z‖ :=
  lyapunovDeriv_le_split_of_norm_sq_le ε hb hσ_low hσ_high hμ (mem_issBall_iff.mp hz).le

/-- Dissipativity of the forced Lyapunov derivative above the input threshold: for any `z` with
`‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ` and `‖z‖ ≥ inputSupNorm u / ((1 - ε) * μ * |σ|)` at time
`t ≥ 0`,
$$\|z\|^2 f(\|z\|^2) + \langle z, u(t)\rangle \le -\varepsilon \mu |\sigma| \|z\|^2 \le 0.$$ -/
theorem lyapunovDeriv_le_neg_of_norm_ge {a b σ μ ε : ℝ}
    (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_bdd : BddAbove ((fun s ↦ ‖u s‖) '' Ici 0))
    {t : ℝ} (ht : 0 ≤ t) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ^ 2 ≤ a - bistableGamma a b σ μ)
    (hge : inputSupNorm u / ((1 - ε) * μ * |σ|) ≤ ‖z‖) :
    ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) + ⟪z, u t⟫_ℝ ≤
      -ε * μ * |σ| * ‖z‖ ^ 2 ∧
      -ε * μ * |σ| * ‖z‖ ^ 2 ≤ 0 := by
  have hsplit := lyapunovDeriv_le_split_of_norm_sq_le (u := u t) ε hb hσ_low hσ_high hμ hz
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have habs : 0 < |σ| := abs_pos.mpr hσ_high.ne
  have hdenom : 0 < (1 - ε) * μ * |σ| := mul_pos (mul_pos h1ε hμ.1) habs
  have hut_le : ‖u t‖ ≤ (1 - ε) * μ * |σ| * ‖z‖ := by
    linarith [norm_le_inputSupNorm ht hu_bdd, (div_le_iff₀ hdenom).mp hge]
  have hmul_le : ‖u t‖ * ‖z‖ ≤ (1 - ε) * μ * |σ| * ‖z‖ ^ 2 := by
    calc ‖u t‖ * ‖z‖ ≤ ((1 - ε) * μ * |σ| * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hut_le (norm_nonneg z)
      _ = (1 - ε) * μ * |σ| * ‖z‖ ^ 2 := by ring
  have hcancel : (1 - ε) * μ * σ * ‖z‖ ^ 2 + ‖u t‖ * ‖z‖ ≤ 0 := by
    rw [abs_of_neg hσ_high] at hmul_le
    linarith
  have hrate : ε * μ * σ * ‖z‖ ^ 2 = -ε * μ * |σ| * ‖z‖ ^ 2 := by
    rw [abs_of_neg hσ_high]
    ring
  refine ⟨by linarith, ?_⟩
  have hnonneg : 0 ≤ ε * μ * |σ| * ‖z‖ ^ 2 := by
    have hε_pos : 0 < ε := hε.1
    have hμ_pos : 0 < μ := hμ.1
    positivity
  linarith

end Papers.arxiv_2404_03409
