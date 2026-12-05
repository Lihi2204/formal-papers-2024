module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Mohamed Maghenem, Emmanuel Witrant, "Inverse Optimal Cardano-Lyapunov Feedback for
   PDEs with Convection", arXiv:2404.00370 (v1), https://arxiv.org/abs/2404.00370. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InverseOptimality.Basic
public import PaperLib.Optimization.Control.InverseOptimality.Quadratic

/-!
# Switching Between Inverse Optimal Quadratic CLF Controllers (Section 3)

This module formalizes Section 3 (`\label{further_results}`) of Belhadjoudja, Krstić, Maghenem,
and Witrant, *"Inverse Optimal Cardano-Lyapunov Feedback for PDEs with Convection"*
(`arXiv:2404.00370v1`):

- **Explicit square-root representations** (`switching_explicit_branches`):
  $\kappa_q^* = \frac{\beta}{2} + \frac{m}{2}\sqrt{(\beta/m)^2 + 4\theta}$ and
  $\beta - \kappa_q^* = \frac{\beta}{2} - \frac{m}{2}\sqrt{(\beta/m)^2 + 4\theta}$.
- **Input-modulus comparison and effort reduction** (`switching_modulus_comparison`):
  $|\kappa_s^*(u)| = \min\{|\kappa_q^*(u)|, |\beta(u) - \kappa_q^*(u)|\}$, selecting $\kappa_q^*$
  when $\beta(u) \le 0$ and $\beta(u) - \kappa_q^*$ when $\beta(u) > 0$, with strict modulus
  reduction whenever $\beta(u) \neq 0$.
- **Rationalized closed-form formula and switching-surface values**
  (`switching_rational_formula_and_zero_values`, `\label{ks}`):
  $\kappa_s^*(u) = -\mathrm{sign}(\beta(u)) \frac{2m^2 \theta(u)}{|\beta(u)| +
  \sqrt{\beta(u)^2 + 4m^2 \theta(u)}}$ for $\beta(u) \neq 0$, and optimal branch values
  $\pm m\sqrt{\theta(u)}$ at $\beta(u) = 0$.
- **Regularity away from $\{\beta = 0\}$ and jump discontinuity across $\{\beta = 0\}$**
  (`switching_regularity_and_discontinuity`).
- **Invariance of Lyapunov dissipation, stage penalty, and minimum cost**
  (`switching_dissipation_and_inverse_optimality`):
  all three controllers $\kappa_q^*$, $\beta - \kappa_q^*$, and $\kappa_s^*$ yield identical
  $(\beta - v)^2 v^2 = m^4 \theta^2$, identical Lyapunov dissipation
  $\dot{V} = \phi - m^2(|\phi| + \alpha(V)) \le -\alpha(V)$, and identical minimum cost
  $\mathcal{J}_q^* = 2m V(u(0))$.

## Main declarations

- `Papers.«arxiv-2404.00370».switching_explicit_branches`
- `Papers.«arxiv-2404.00370».switching_modulus_comparison`
- `Papers.«arxiv-2404.00370».switching_rational_formula_and_zero_values`
- `Papers.«arxiv-2404.00370».switching_regularity_and_discontinuity`
- `Papers.«arxiv-2404.00370».switching_dissipation_and_inverse_optimality`

## Source correspondence

- `inverse_opt_V2.tex` (`arXiv:2404.00370v1`),
  Section 3 (`\label{further_results}`, `\label{ks}`, lines 574--640).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_00370

/-- **Explicit branch representations (Section 3, eqs. 577--578)**:
`κ_q* = β / 2 + (m / 2) * √((β / m) ^ 2 + 4 * θ)` and
`β - κ_q* = β / 2 - (m / 2) * √((β / m) ^ 2 + 4 * θ)`. -/
theorem switching_explicit_branches {m : ℝ} (hm : m ≠ 0) (φ β vVal : ℝ) (α : ℝ → ℝ) :
    Dynamics.quadLyapunovOptKappa m φ β vVal α =
        β / 2 + m / 2 * √((β / m) ^ 2 + 4 * Dynamics.quadLyapunovTheta φ vVal α) ∧
      Dynamics.quadLyapunovDualKappa m φ β vVal α =
        β / 2 - m / 2 * √((β / m) ^ 2 + 4 * Dynamics.quadLyapunovTheta φ vVal α) :=
  ⟨Dynamics.quadLyapunovOptKappa_eq_half hm,
    Dynamics.quadLyapunovDualKappa_eq_half hm⟩

/-- **Control-effort modulus comparison (Section 3, eq. 580 & `\label{ks}`)**:
for `m > 0` and `0 ≤ α vVal`:
- `|κ_s*| = min |κ_q*| |β - κ_q*|`;
- `|κ_q*| ≤ |β - κ_q*|` when `β ≤ 0` (strict `<` when `β < 0`);
- `|β - κ_q*| ≤ |κ_q*|` when `0 ≤ β` (strict `<` when `0 < β`). -/
theorem switching_modulus_comparison {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α vVal) :
    |Dynamics.quadLyapunovSwitchKappa m φ β vVal α| =
        min |Dynamics.quadLyapunovOptKappa m φ β vVal α|
          |Dynamics.quadLyapunovDualKappa m φ β vVal α| ∧
      (β ≤ 0 →
        |Dynamics.quadLyapunovOptKappa m φ β vVal α| ≤
          |Dynamics.quadLyapunovDualKappa m φ β vVal α|) ∧
      (0 ≤ β →
        |Dynamics.quadLyapunovDualKappa m φ β vVal α| ≤
          |Dynamics.quadLyapunovOptKappa m φ β vVal α|) ∧
      (β < 0 →
        |Dynamics.quadLyapunovOptKappa m φ β vVal α| <
          |Dynamics.quadLyapunovDualKappa m φ β vVal α|) ∧
      (0 < β →
        |Dynamics.quadLyapunovDualKappa m φ β vVal α| <
          |Dynamics.quadLyapunovOptKappa m φ β vVal α|) := by
  obtain ⟨hmin, hle, hge⟩ := Dynamics.abs_quadLyapunovSwitchKappa_eq_min (φ := φ) (β := β) hm hα
  obtain ⟨hlt, hgt⟩ := Dynamics.abs_quadLyapunovSwitchKappa_strict_lt (φ := φ) (β := β) hm hα
  exact ⟨hmin, hle, hge, hlt, hgt⟩

/-- **Rationalized switching formula `\label{ks}` and `β = 0` values**:
for `β ≠ 0`, `κ_s* = -Real.sign β * (2 * m ^ 2 * θ) / (|β| + √(β ^ 2 + 4 * m ^ 2 * θ))`,
while at `β = 0` the two optimal candidate feedbacks evaluate to `+m * √θ` and `-m * √θ`. -/
theorem switching_rational_formula_and_zero_values {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α vVal) :
    (β ≠ 0 →
      Dynamics.quadLyapunovSwitchKappa m φ β vVal α =
        -Real.sign β * (2 * m ^ 2 * Dynamics.quadLyapunovTheta φ vVal α) /
          (|β| + √(β ^ 2 + 4 * m ^ 2 * Dynamics.quadLyapunovTheta φ vVal α))) ∧
      (Dynamics.quadLyapunovOptKappa m φ 0 vVal α =
          m * √(Dynamics.quadLyapunovTheta φ vVal α) ∧
        Dynamics.quadLyapunovDualKappa m φ 0 vVal α =
          -m * √(Dynamics.quadLyapunovTheta φ vVal α)) :=
  ⟨fun hβ ↦ Dynamics.quadLyapunovSwitchKappa_eq_rational hm hα hβ,
    Dynamics.quadLyapunovKappa_at_beta_zero hα⟩

/-- **Regularity off `β = 0` and discontinuity along `β = 0` (Section 3, line 600)**:
the switching controller `κ_s*` is continuous at every point `u₀` where `β(u₀) ≠ 0` (when `φ, β,
α ∘ V` are continuous at `u₀`), whereas along `β = 0` with `θ > 0` it exhibits a jump
discontinuity of magnitude `2 * m * √θ`. -/
theorem switching_regularity_and_discontinuity
    {E : Type*} [TopologicalSpace E] (m : ℝ) (hm : 0 < m)
    {V φ β : E → ℝ} {α : ℝ → ℝ} (u₀ : E) :
    (ContinuousAt φ u₀ → ContinuousAt β u₀ → ContinuousAt (α ∘ V) u₀ → β u₀ ≠ 0 →
      ContinuousAt (fun u ↦ Dynamics.quadLyapunovSwitchKappa m (φ u) (β u) (V u) α) u₀) ∧
      (0 ≤ α (V u₀) → 0 < Dynamics.quadLyapunovTheta (φ u₀) (V u₀) α →
        ¬ ContinuousAt (fun b ↦ Dynamics.quadLyapunovSwitchKappa m (φ u₀) b (V u₀) α) 0) :=
  ⟨fun hφ hβ hα hne ↦ Dynamics.continuousAt_quadLyapunovSwitchKappa_of_ne m hm hφ hβ hα hne,
    fun hα hθ ↦ Dynamics.not_continuousAt_quadLyapunovSwitchKappa_of_zero hm hα hθ⟩

/-- **Lyapunov dissipation, effort reduction, and inverse optimality of `κ_s*` (Section 3)**:
for `m ≥ 2`, at every state `x : E`, `κ_s*(x)` produces the exact same control penalty
`(β x - κ_s*(x)) ^ 2 * κ_s*(x) ^ 2 = m ^ 4 * θ(x) ^ 2` and the exact same CLF dissipation
`φ x + β x * κ_s*(x) - κ_s*(x) ^ 2 = φ x - m ^ 2 * (|φ x| + α (V x)) ≤ -α (V x)` as `κ_q*` and
`β - κ_q*`, while satisfying `|κ_s*(x)| ≤ |κ_q*(x)|` and `|κ_s*(x)| ≤ |β x - κ_q*(x)|`.
Moreover, any measurable CLF trajectory `(u, κ_s* ∘ u)` satisfies `V (u t) → 0` and attains the
exact minimum cost `ENNReal.ofReal (2 * m * V (u 0))`. -/
theorem switching_dissipation_and_inverse_optimality
    {E : Type*} (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV_nn : ∀ x, 0 ≤ V x) (hα : ODE.IsClassKInf α) :
    (∀ x : E,
      (β x - Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α) ^ 2 *
          Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α ^ 2 =
        m ^ 4 * Dynamics.quadLyapunovTheta (φ x) (V x) α ^ 2 ∧
      φ x + β x * Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α -
          Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α ^ 2 =
        φ x - m ^ 2 * (|φ x| + α (V x)) ∧
      φ x + β x * Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α -
          Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α ^ 2 ≤ -α (V x) ∧
      |Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α| ≤
          |Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α| ∧
      |Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α| ≤
          |Dynamics.quadLyapunovDualKappa m (φ x) (β x) (V x) α|) ∧
    (∀ {u : ℝ → E},
      Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u
        (fun t ↦ Dynamics.quadLyapunovSwitchKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
      Measurable (fun t ↦ φ (u t)) →
      Measurable (fun t ↦ β (u t)) →
      Measurable
        (fun t ↦ Dynamics.quadLyapunovSwitchKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
      Measurable (fun t ↦ α (V (u t))) →
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) ∧
        Dynamics.quadCost m V φ β α u
          (fun t ↦ Dynamics.quadLyapunovSwitchKappa m (φ (u t)) (β (u t)) (V (u t)) α) =
          ENNReal.ofReal (2 * m * V (u 0))) := by
  have hm_pos : 0 < m := by linarith
  have hα_nn : ∀ r ≥ 0, 0 ≤ α r := fun _ hr ↦ hα.isClassK.nonneg hr
  refine ⟨fun x ↦ ?_, fun {u} htraj hmφ hmβ hmvs hmαV ↦ ?_⟩
  · have hq := Dynamics.quadLyapunovSwitchKappa_quad_eq
      (φ := φ x) (β := β x) (vVal := V x) hm_pos.le (hα_nn _ (hV_nn x))
    have hpen := Dynamics.quadControlFactor_eq_of_quad_eq hq
    have hdiss := Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn x)) hq
    have hmin := (Dynamics.abs_quadLyapunovSwitchKappa_eq_min
      (φ := φ x) (β := β x) hm_pos (hα_nn _ (hV_nn x))).1
    have hveq : φ x + β x * Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α -
        Dynamics.quadLyapunovSwitchKappa m (φ x) (β x) (V x) α ^ 2 =
        φ x - m ^ 2 * (|φ x| + α (V x)) := by
      rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, hq, Dynamics.quadLyapunovTheta_def]
      ring
    exact ⟨hpen, hveq, hdiss, hmin ▸ min_le_left _ _, hmin ▸ min_le_right _ _⟩
  · have hlim : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) := by
      refine Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf
        (y' := fun t ↦ φ (u t) +
          (β (u t) * Dynamics.quadLyapunovSwitchKappa m (φ (u t)) (β (u t)) (V (u t)) α -
            Dynamics.quadLyapunovSwitchKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 2))
        hα htraj.1 (fun t _ ↦ hV_nn (u t)) htraj.2.1 fun t _ ↦ ?_
      exact (add_sub_assoc _ _ _).symm.trans_le
        (Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn (u t)))
          (Dynamics.quadLyapunovSwitchKappa_quad_eq (φ := φ (u t)) (β := β (u t))
            hm_pos.le (hα_nn _ (hV_nn (u t)))))
    have hopt := (Dynamics.quadCost_minimal m V φ β α hm hV_nn hα_nn htraj hlim
      hmφ hmβ hmvs hmαV).2 fun t _ ↦ by
        rw [Dynamics.quadLyapunovSwitchKappa_def]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    exact ⟨hlim, hopt⟩

end Papers.arxiv_2404_00370
