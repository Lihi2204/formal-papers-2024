/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliya Alsaleh, David J. Smith, Sara
   Jabbari, "Mathematical modelling of the vitamin C clock reaction: a study of two kinetic
   regimes", arXiv:2408.04108, https://arxiv.org/abs/2408.04108. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04108.ModelFormulation
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vitamin C Clock Reaction (Moderate H₂O₂): Corner Layer and Long-Time Equilibration

Formalizes Sections 3.4 (`Region III: Corner`) and 3.5 (`Region IV: equilibration`) of Alsaleh,
Smith, and Jabbari, *"Mathematical modelling of the vitamin C clock reaction: a study of two
kinetic regimes"* (`arXiv:2408.04108`, `Author_tex.tex`), covering:
- The M-HP rescaled ODE system (`eq:M-HPrscl`) with $Q = \epsilon \tilde{Q}$, its crossover
  rescaling (`eq:M-HP-III`) in shifted time $\bar{t} = \epsilon^{-1}(\epsilon^2 t - T_{sw})$,
  and exact equivalence between the two rescaled systems.
- The Region III leading-order ODE system (`eq:M-HP-III-leading-a`--`d`), conservation law
  $\bar{C}_0 - \sigma \bar{I}_0 = -\bar{\rho}^2 \bar{t}$ (`eq:M-HP-III-cons`), Riccati ODE for
  $\bar{C}_0(\bar{t})$, closed-form $\mathrm{erf}$-based corner solutions, positivity, and
  decay $\bar{C}_0(\bar{t}) \to 0$ as $\bar{t} \to +\infty$.
- The Region IV slow-timescale rescaled system (`eq:M-HP-IV-a`--`d`) with $T = \epsilon^2 t$,
  inductive vanishing $C_n(T) = 0$ to all asymptotic orders $n \ge 0$, linear conservation
  $P_0(T) = -\frac{\sigma}{\rho} I_0(T) + b_1$ (`eq:M-HP-IV-P-I`), logistic ODE for $P_0(T)$,
  closed-form solutions matched at $T_{sw}$, and the long-time equilibration dichotomy
  $2\rho b_1 - \sigma > 0 \iff p_0 > n_0/2 + c_0 - \iota_0$ vs. $2\rho b_1 - \sigma < 0$.

## Main declarations

- `IsMHPRescaledODE`, `IsMHPIIIRescaledSol`, `mhpOfMHPIII`, `mhp_rescaled_iff_mhpIII`:
  M-HP rescaled ODEs, Region III crossover rescaling, and exact equivalence.
- `IsMHPIIIOrder0`, `mhpRhoBar`, `mhpIIIP0`, `mhpIIIQtilde0`, `mhpIIICbar0`, `mhpIIIIbar0`:
  Region III leading-order system and closed-form corner solutions.
- `mhpIII_conservation`, `mhpIII_riccati`, `mhpIII_solves_leading_ode`,
  `mhpIII_Cbar0_tendsto_atTop`: conservation, Riccati equation, ODE satisfaction, and decay.
- `IsMHPIVRescaledSol`, `mhpIV_Cn_eq_zero`, `mhpIV_Cn_eq_zero_all`: Region IV rescaled system
  and inductive vanishing of $C_n(T)$ to all orders.
- `IsMHPIVOrder0`, `mhpB1`, `mhpIV_conservation`, `mhpIV_logistic_ode`, `mhpIVP0`,
  `mhpIVQtilde0`, `mhpIVC0`, `mhpIVI0`, `mhpIV_solves_leading_ode`,
  `mhpIV_isMHPIVOrder0`: Region IV leading-order conservation, logistic ODE, and closed-form
  solutions.
- `mhpIV_excess_peroxide_iff`, `mhpIV_tendsto_excess_peroxide`, `mhpIV_tendsto_limiting_peroxide`:
  dimensional excess-peroxide criterion and $T \to +\infty$ asymptotic limits.

## Source correspondence

- `Author_tex.tex`, Sections 3, 3.4, and 3.5 (`eq:M-HPrscl`, `eq:M-HP-IV-a`--`d`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04108

open Filter Topology

private lemma hasDerivAt_scale_affine {f : ℝ → ℝ} {c a b d t : ℝ}
    (hf : HasDerivAt f d (a * t + b)) :
    HasDerivAt (fun s ↦ c * f (a * s + b)) (c * (d * a)) t := by
  have hlin : HasDerivAt (fun s ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  exact (hf.comp t hlin).const_mul c

private lemma hasDerivAt_rescaled_component {g : ℝ → ℝ} (c a b d : ℝ) {u d' t : ℝ}
    (hu : u = a * t + b) (hg : HasDerivAt g d u) (hd : d' = c * (d * a)) :
    HasDerivAt (fun s ↦ c * g (a * s + b)) d' t := by
  rw [hd]
  exact hasDerivAt_scale_affine (hu ▸ hg)

/-! ### Section 3 & 3.4: M-HP Rescaled System and Region III Corner Layer -/

/-- Rescaled four-variable ODE system (`eq:M-HPrscl`) for the moderate hydrogen peroxide regime
with $Q = \epsilon \tilde{Q}$, tracking $(P(t), \tilde{Q}(t), C(t), I(t))$. -/
def IsMHPRescaledODE (q : DimensionlessParams) (rscl : ReducedTrajectory) : Prop :=
  (∀ t, HasDerivAt rscl.P
      (-q.ε ^ 2 * q.σ * (1 - q.ε * rscl.Q t - 2 * rscl.I t) * rscl.P t -
        q.ε ^ 3 * q.β * q.σ * rscl.Q t * rscl.P t) t) ∧
  (∀ t, HasDerivAt rscl.Q
      (q.ε * q.ρ * (1 - q.ε * rscl.Q t - 2 * rscl.I t) * rscl.P t -
        q.ε * q.γ * q.σ * (1 - q.ε * rscl.Q t - 2 * rscl.I t) * rscl.Q t -
        q.ε ^ 2 * q.β * q.ρ * rscl.Q t * rscl.P t) t) ∧
  (∀ t, HasDerivAt rscl.C (-q.σ * rscl.I t * rscl.C t) t) ∧
  (∀ t, HasDerivAt rscl.I
      (q.ε ^ 2 * q.γ * q.σ * (1 - q.ε * rscl.Q t - 2 * rscl.I t) * rscl.Q t -
        rscl.I t * rscl.C t) t)

/-- Region III crossover-rescaled ODE system (`eq:M-HP-III`) in shifted time
$\bar{t} = \epsilon^{-1}(\epsilon^2 t - T_{sw})$ with $\bar{C} = \epsilon^{-1} C$,
$\bar{I} = \epsilon^{-1} I$, and $\bar{Q} = \tilde{Q}$. -/
def IsMHPIIIRescaledSol (q : DimensionlessParams) (bar : ReducedTrajectory) : Prop :=
  (∀ tbar, HasDerivAt bar.P
      (-q.ε * q.σ * (1 - q.ε * bar.Q tbar - 2 * q.ε * bar.I tbar) * bar.P tbar -
        q.ε ^ 2 * q.β * q.σ * bar.Q tbar * bar.P tbar) tbar) ∧
  (∀ tbar, HasDerivAt bar.Q
      (q.ρ * (1 - q.ε * bar.Q tbar - 2 * q.ε * bar.I tbar) * bar.P tbar -
        q.γ * q.σ * (1 - q.ε * bar.Q tbar - 2 * q.ε * bar.I tbar) * bar.Q tbar -
        q.ε * q.β * q.ρ * bar.Q tbar * bar.P tbar) tbar) ∧
  (∀ tbar, HasDerivAt bar.C (-q.σ * bar.I tbar * bar.C tbar) tbar) ∧
  (∀ tbar, HasDerivAt bar.I
      (q.γ * q.σ * (1 - q.ε * bar.Q tbar - 2 * q.ε * bar.I tbar) * bar.Q tbar -
        bar.I tbar * bar.C tbar) tbar)

/-- Reconstruct an M-HP rescaled trajectory $(P(t), \tilde{Q}(t), C(t), I(t))$ from a Region III
corner trajectory $(\bar{P}(\bar{t}), \bar{Q}(\bar{t}), \bar{C}(\bar{t}), \bar{I}(\bar{t}))$ via
$\bar{t} = \epsilon^{-1}(\epsilon^2 t - T_{sw})$, $C = \epsilon \bar{C}$, $I = \epsilon \bar{I}$,
and $\tilde{Q} = \bar{Q}$. -/
@[expose] noncomputable def mhpOfMHPIII (q : DimensionlessParams) (Tsw : ℝ)
    (bar : ReducedTrajectory) : ReducedTrajectory where
  P := fun t ↦ bar.P ((q.ε ^ 2 * t - Tsw) / q.ε)
  Q := fun t ↦ bar.Q ((q.ε ^ 2 * t - Tsw) / q.ε)
  C := fun t ↦ q.ε * bar.C ((q.ε ^ 2 * t - Tsw) / q.ε)
  I := fun t ↦ q.ε * bar.I ((q.ε ^ 2 * t - Tsw) / q.ε)

/-- Exact equivalence between the M-HP rescaled ODE system (`eq:M-HPrscl`) and the Region III
crossover-rescaled ODE system (`eq:M-HP-III`). -/
theorem mhp_rescaled_iff_mhpIII (q : DimensionlessParams) (Tsw : ℝ) (bar : ReducedTrajectory) :
    IsMHPRescaledODE q (mhpOfMHPIII q Tsw bar) ↔ IsMHPIIIRescaledSol q bar := by
  have hε : q.ε ≠ 0 := q.hε.ne'
  have hfwd_eq : ∀ s, (q.ε ^ 2 * s - Tsw) / q.ε = q.ε * s + (-Tsw / q.ε) := fun s ↦ by
    field_simp; ring
  have hinv_eq : ∀ s, (Tsw + q.ε * s) / q.ε ^ 2 = q.ε⁻¹ * s + Tsw / q.ε ^ 2 := fun s ↦ by
    field_simp; ring
  have hrt : ∀ tbar, (q.ε ^ 2 * ((Tsw + q.ε * tbar) / q.ε ^ 2) - Tsw) / q.ε = tbar := fun tbar ↦ by
    field_simp; ring
  constructor
  · rintro ⟨hP, hQ, hC, hI⟩
    refine ⟨fun tbar ↦ ?_, fun tbar ↦ ?_, fun tbar ↦ ?_, fun tbar ↦ ?_⟩
    · convert hasDerivAt_rescaled_component 1 q.ε⁻¹ (Tsw / q.ε ^ 2) _ (hinv_eq tbar)
        (hP ((Tsw + q.ε * tbar) / q.ε ^ 2)) rfl using 1
      · ext s; simp only [mhpOfMHPIII, one_mul]; rw [← hinv_eq, hrt]
      · simp only [mhpOfMHPIII, hrt]; field_simp [hε]
    · convert hasDerivAt_rescaled_component 1 q.ε⁻¹ (Tsw / q.ε ^ 2) _ (hinv_eq tbar)
        (hQ ((Tsw + q.ε * tbar) / q.ε ^ 2)) rfl using 1
      · ext s; simp only [mhpOfMHPIII, one_mul]; rw [← hinv_eq, hrt]
      · simp only [mhpOfMHPIII, hrt]; field_simp [hε]
    · convert hasDerivAt_rescaled_component q.ε⁻¹ q.ε⁻¹ (Tsw / q.ε ^ 2) _ (hinv_eq tbar)
        (hC ((Tsw + q.ε * tbar) / q.ε ^ 2)) rfl using 1
      · ext s; simp only [mhpOfMHPIII, inv_mul_cancel_left₀ hε]; rw [← hinv_eq, hrt]
      · simp only [mhpOfMHPIII, hrt]; field_simp [hε]
    · convert hasDerivAt_rescaled_component q.ε⁻¹ q.ε⁻¹ (Tsw / q.ε ^ 2) _ (hinv_eq tbar)
        (hI ((Tsw + q.ε * tbar) / q.ε ^ 2)) rfl using 1
      · ext s; simp only [mhpOfMHPIII, inv_mul_cancel_left₀ hε]; rw [← hinv_eq, hrt]
      · simp only [mhpOfMHPIII, hrt]; field_simp [hε]
  · rintro ⟨hP, hQ, hC, hI⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · convert hasDerivAt_rescaled_component 1 q.ε (-Tsw / q.ε) _ (hfwd_eq t)
        (hP ((q.ε ^ 2 * t - Tsw) / q.ε)) rfl using 1
      · ext s; simp only [mhpOfMHPIII, one_mul]; rw [hfwd_eq]
      · simp only [mhpOfMHPIII]; field_simp [hε]
    · convert hasDerivAt_rescaled_component 1 q.ε (-Tsw / q.ε) _ (hfwd_eq t)
        (hQ ((q.ε ^ 2 * t - Tsw) / q.ε)) rfl using 1
      · ext s; simp only [mhpOfMHPIII, one_mul]; rw [hfwd_eq]
      · simp only [mhpOfMHPIII]; field_simp [hε]
    · convert hasDerivAt_rescaled_component q.ε q.ε (-Tsw / q.ε) _ (hfwd_eq t)
        (hC ((q.ε ^ 2 * t - Tsw) / q.ε)) rfl using 1
      · ext s; simp only [mhpOfMHPIII]; rw [hfwd_eq]
      · simp only [mhpOfMHPIII]; field_simp [hε]
    · convert hasDerivAt_rescaled_component q.ε q.ε (-Tsw / q.ε) _ (hfwd_eq t)
        (hI ((q.ε ^ 2 * t - Tsw) / q.ε)) rfl using 1
      · ext s; simp only [mhpOfMHPIII]; rw [hfwd_eq]
      · simp only [mhpOfMHPIII]; field_simp [hε]

/-- Region III corner parameter $\bar{\rho} = \sqrt{\sigma(\rho + \sigma\phi - 1)}$. -/
@[expose] noncomputable def mhpRhoBar (q : DimensionlessParams) : ℝ :=
  Real.sqrt (q.σ * (q.ρ + q.σ * q.φ - 1))

lemma mhpRhoBar_def (q : DimensionlessParams) :
    mhpRhoBar q = Real.sqrt (q.σ * (q.ρ + q.σ * q.φ - 1)) := rfl

lemma mhpRhoBar_sq {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) :
    (mhpRhoBar q) ^ 2 = q.σ * (q.ρ + q.σ * q.φ - 1) := by
  rw [mhpRhoBar_def, Real.sq_sqrt (mul_nonneg q.hσ.le (by linarith))]

lemma mhpRhoBar_pos {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) :
    0 < mhpRhoBar q := by
  rw [mhpRhoBar_def]
  exact Real.sqrt_pos.mpr (mul_pos q.hσ (by linarith))

/-- Leading-order Region III corner ODE system (`eq:M-HP-III-leading-a`--`d`). -/
def IsMHPIIIOrder0 (q : DimensionlessParams) (lead : ReducedTrajectory) : Prop :=
  (∀ tbar, HasDerivAt lead.P 0 tbar) ∧
  (∀ tbar, HasDerivAt lead.Q (q.ρ * lead.P tbar - q.γ * q.σ * lead.Q tbar) tbar) ∧
  (∀ tbar, HasDerivAt lead.C (-q.σ * lead.I tbar * lead.C tbar) tbar) ∧
  (∀ tbar, HasDerivAt lead.I (q.γ * q.σ * lead.Q tbar - lead.I tbar * lead.C tbar) tbar)

/-- Leading-order Region III hydrogen peroxide profile
$\bar{P}_0(\bar{t}) = \bar{\rho}^2 / (\rho\sigma)$. -/
@[expose] noncomputable def mhpIIIP0 (q : DimensionlessParams) (_tbar : ℝ) : ℝ :=
  (mhpRhoBar q) ^ 2 / (q.ρ * q.σ)

lemma mhpIII_P0_def (q : DimensionlessParams) (tbar : ℝ) :
    mhpIIIP0 q tbar = (mhpRhoBar q) ^ 2 / (q.ρ * q.σ) := rfl

/-- Leading-order Region III rescaled hypoiodous acid profile
$\bar{Q}_0(\bar{t}) = \bar{\rho}^2 / (\gamma\sigma^2)$. -/
@[expose] noncomputable def mhpIIIQtilde0 (q : DimensionlessParams) (_tbar : ℝ) : ℝ :=
  (mhpRhoBar q) ^ 2 / (q.γ * q.σ ^ 2)

lemma mhpIII_Qtilde0_def (q : DimensionlessParams) (tbar : ℝ) :
    mhpIIIQtilde0 q tbar = (mhpRhoBar q) ^ 2 / (q.γ * q.σ ^ 2) := rfl

/-- Leading-order Region III rescaled vitamin C profile
$\bar{C}_0(\bar{t}) =
\frac{\bar{\rho}\sqrt{2}\exp(-\bar{\rho}^2\bar{t}^2/2)}
{\sqrt{\pi}(\mathrm{erf}(\bar{\rho}\bar{t}/\sqrt{2})+1)}$. -/
@[expose] noncomputable def mhpIIICbar0 (q : DimensionlessParams) (tbar : ℝ) : ℝ :=
  mhpRhoBar q * Real.sqrt 2 * Real.exp (-(mhpRhoBar q) ^ 2 * tbar ^ 2 / 2) /
    (Real.sqrt Real.pi * (TauCeti.Real.erf (mhpRhoBar q * tbar / Real.sqrt 2) + 1))

lemma mhpIII_Cbar0_def (q : DimensionlessParams) (tbar : ℝ) :
    mhpIIICbar0 q tbar =
      mhpRhoBar q * Real.sqrt 2 * Real.exp (-(mhpRhoBar q) ^ 2 * tbar ^ 2 / 2) /
        (Real.sqrt Real.pi * (TauCeti.Real.erf (mhpRhoBar q * tbar / Real.sqrt 2) + 1)) := rfl

/-- Leading-order Region III rescaled molecular iodine profile
$\bar{I}_0(\bar{t}) = \bar{C}_0(\bar{t}) / \sigma + (\bar{\rho}^2 / \sigma)\bar{t}$. -/
@[expose] noncomputable def mhpIIIIbar0 (q : DimensionlessParams) (tbar : ℝ) : ℝ :=
  mhpIIICbar0 q tbar / q.σ + (mhpRhoBar q) ^ 2 / q.σ * tbar

lemma mhpIII_Ibar0_def (q : DimensionlessParams) (tbar : ℝ) :
    mhpIIIIbar0 q tbar = mhpIIICbar0 q tbar / q.σ + (mhpRhoBar q) ^ 2 / q.σ * tbar := rfl

/-- Linear conservation identity
$\bar{C}_0(\bar{t}) - \sigma \bar{I}_0(\bar{t}) = -\bar{\rho}^2 \bar{t}$ (`eq:M-HP-III-cons`
with $c_2 = 0$) for the closed-form Region III corner profiles. -/
theorem mhpIII_conservation (q : DimensionlessParams) (tbar : ℝ) :
    mhpIIICbar0 q tbar - q.σ * mhpIIIIbar0 q tbar = -(mhpRhoBar q) ^ 2 * tbar := by
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  rw [mhpIII_Ibar0_def]
  field_simp
  ring

/-- General linear conservation identity (`eq:M-HP-III-cons`) along any Region III leading-order
solution with constant $\tilde{Q}_0(\bar{t}) = \bar{\rho}^2 / (\gamma \sigma^2)$. -/
theorem mhpIII_order0_conservation {q : DimensionlessParams} {lead : ReducedTrajectory}
    (hsol : IsMHPIIIOrder0 q lead)
    (hQ : ∀ tbar, lead.Q tbar = (mhpRhoBar q) ^ 2 / (q.γ * q.σ ^ 2)) (tbar : ℝ) :
    lead.C tbar - q.σ * lead.I tbar =
      -(mhpRhoBar q) ^ 2 * tbar + (lead.C 0 - q.σ * lead.I 0) := by
  obtain ⟨_, _, hC, hI⟩ := hsol
  have hγ : q.γ ≠ 0 := q.hγ.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  let f : ℝ → ℝ := fun s ↦ lead.C s - q.σ * lead.I s + (mhpRhoBar q) ^ 2 * s
  have hf : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have hd := ((hC s).sub ((hI s).const_mul q.σ)).add
      ((hasDerivAt_id s).const_mul ((mhpRhoBar q) ^ 2))
    convert hd using 1
    · rfl
    · rw [hQ s]; field_simp; ring
  have hconst : f tbar = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) tbar 0
  dsimp [f] at hconst
  linarith

private lemma mhpIII_denom_pos (tbar r : ℝ) :
    0 < Real.sqrt Real.pi * (TauCeti.Real.erf (r * tbar / Real.sqrt 2) + 1) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herf : -1 < TauCeti.Real.erf (r * tbar / Real.sqrt 2) := TauCeti.Real.neg_one_lt_erf _
  exact mul_pos hpi (by linarith)

/-- Positivity of the leading-order corner vitamin C profile $\bar{C}_0(\bar{t}) > 0$ when
$\rho + \sigma\phi > 1$. -/
theorem mhpIII_Cbar0_pos {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) (tbar : ℝ) :
    0 < mhpIIICbar0 q tbar := by
  rw [mhpIII_Cbar0_def]
  exact div_pos
    (mul_pos (mul_pos (mhpRhoBar_pos h) (Real.sqrt_pos.mpr (by norm_num))) (Real.exp_pos _))
    (mhpIII_denom_pos tbar (mhpRhoBar q))

/-- Riccati differential equation satisfied by $\bar{C}_0(\bar{t})$ in Region III:
$\frac{d\bar{C}_0}{d\bar{t}} = -(\bar{\rho}^2 \bar{t} + \bar{C}_0)\bar{C}_0$. -/
theorem mhpIII_riccati {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) (tbar : ℝ) :
    HasDerivAt (mhpIIICbar0 q)
      (-((mhpRhoBar q) ^ 2 * tbar + mhpIIICbar0 q tbar) * mhpIIICbar0 q tbar) tbar := by
  set r := mhpRhoBar q
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let num : ℝ → ℝ := fun s ↦ r * Real.sqrt 2 * Real.exp (-r ^ 2 * s ^ 2 / 2)
  let den : ℝ → ℝ := fun s ↦
    Real.sqrt Real.pi * (TauCeti.Real.erf (r * s / Real.sqrt 2) + 1)
  have hnum : HasDerivAt num (-r ^ 2 * tbar * num tbar) tbar := by
    have harg : HasDerivAt (fun s ↦ -r ^ 2 * s ^ 2 / 2) (-r ^ 2 * tbar) tbar := by
      have h1 : HasDerivAt (fun s ↦ -r ^ 2 * s ^ 2 / 2)
          ((-r ^ 2 * (2 * tbar ^ (2 - 1))) / 2) tbar :=
        (((hasDerivAt_pow 2 tbar).const_mul (-r ^ 2)).div_const 2)
      convert h1 using 1; ring
    have hexp : HasDerivAt (fun s ↦ Real.exp (-r ^ 2 * s ^ 2 / 2))
        (Real.exp (-r ^ 2 * tbar ^ 2 / 2) * (-r ^ 2 * tbar)) tbar :=
      (Real.hasDerivAt_exp _).comp tbar harg
    convert hexp.const_mul (r * Real.sqrt 2) using 1
    dsimp [num]; ring
  have hden : HasDerivAt den (num tbar) tbar := by
    have hu : HasDerivAt (fun s ↦ r * s / Real.sqrt 2) (r / Real.sqrt 2) tbar := by
      have h1 : HasDerivAt (fun s ↦ r * s / Real.sqrt 2) ((r * 1) / Real.sqrt 2) tbar :=
        ((hasDerivAt_id tbar).const_mul r).div_const (Real.sqrt 2)
      convert h1 using 1; ring
    have herf : HasDerivAt (fun s ↦ TauCeti.Real.erf (r * s / Real.sqrt 2))
        (2 / Real.sqrt Real.pi * Real.exp (-(r * tbar / Real.sqrt 2) ^ 2) *
          (r / Real.sqrt 2)) tbar :=
      (TauCeti.Real.hasDerivAt_erf (r * tbar / Real.sqrt 2)).comp tbar hu
    convert (herf.add_const 1).const_mul (Real.sqrt Real.pi) using 1
    have hexp_eq : -(r * tbar / Real.sqrt 2) ^ 2 = -r ^ 2 * tbar ^ 2 / 2 := by
      rw [div_pow, mul_pow, hsq2]; ring
    dsimp [num]; rw [hexp_eq]; field_simp; rw [hsq2]
  have hr : r ≠ 0 := (mhpRhoBar_pos h).ne'
  have hden_ne : den tbar ≠ 0 := (mhpIII_denom_pos tbar r).ne'
  have hdiv := hnum.div hden hden_ne
  have heq : mhpIIICbar0 q = fun s ↦ num s / den s := rfl
  rw [heq]
  convert hdiv using 1
  simp only [r]; field_simp [hden_ne, hr]; ring

/-- The closed-form profiles `(mhpIIIP0 q, mhpIIIQtilde0 q, mhpIIICbar0 q, mhpIIIIbar0 q)`
satisfy the Region III leading-order ODE system (`eq:M-HP-III-leading-a`--`d`). -/
theorem mhpIII_solves_leading_ode {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) :
    IsMHPIIIOrder0 q
      { P := mhpIIIP0 q
        Q := mhpIIIQtilde0 q
        C := mhpIIICbar0 q
        I := mhpIIIIbar0 q } := by
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have hγ : q.γ ≠ 0 := q.hγ.ne'
  refine ⟨fun tbar ↦ hasDerivAt_const tbar _, fun tbar ↦ ?_, fun tbar ↦ ?_, fun tbar ↦ ?_⟩
  · have h0 : HasDerivAt (mhpIIIQtilde0 q) 0 tbar := hasDerivAt_const tbar _
    convert h0 using 1
    simp only [mhpIIIP0, mhpIIIQtilde0]; field_simp; ring
  · convert mhpIII_riccati h tbar using 1
    simp only [mhpIIIIbar0]; field_simp; ring
  · have hlin : HasDerivAt (fun s ↦ (mhpRhoBar q) ^ 2 / q.σ * s)
        ((mhpRhoBar q) ^ 2 / q.σ) tbar := by
      simpa using (hasDerivAt_id tbar).const_mul ((mhpRhoBar q) ^ 2 / q.σ)
    have heqI : mhpIIIIbar0 q = fun s ↦
        mhpIIICbar0 q s / q.σ + (mhpRhoBar q) ^ 2 / q.σ * s := rfl
    rw [heqI]
    convert ((mhpIII_riccati h tbar).div_const q.σ).add hlin using 1
    simp only [mhpIIIQtilde0]; field_simp; ring

/-- Decay of the leading-order corner vitamin C profile $\bar{C}_0(\bar{t}) \to 0$ as
$\bar{t} \to +\infty$ when $\rho + \sigma\phi > 1$. -/
theorem mhpIII_Cbar0_tendsto_atTop {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) :
    Tendsto (mhpIIICbar0 q) atTop (nhds 0) := by
  set r := mhpRhoBar q
  have hr : 0 < r := mhpRhoBar_pos h
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let c : ℝ := r * Real.sqrt 2 / Real.sqrt Real.pi
  let upper : ℝ → ℝ := fun tbar ↦ c * Real.exp (-r ^ 2 * tbar ^ 2 / 2)
  have h_upper_lim : Tendsto upper atTop (nhds 0) := by
    have hmul : Tendsto (fun tbar : ℝ ↦ (r ^ 2 / 2) * tbar ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop
        (div_pos (sq_pos_of_pos hr) (by norm_num))
    have hneg : Tendsto (fun tbar : ℝ ↦ -r ^ 2 * tbar ^ 2 / 2) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp hmul using 1
      ext tbar; dsimp; ring
    simpa [upper] using (Real.tendsto_exp_atBot.comp hneg).const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim ?_ ?_
  · exact Eventually.of_forall (fun tbar ↦ (mhpIII_Cbar0_pos h tbar).le)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with tbar htbar
    rw [mhpIII_Cbar0_def]
    have herf_nonneg : 0 ≤ TauCeti.Real.erf (r * tbar / Real.sqrt 2) :=
      TauCeti.Real.erf_nonneg (div_nonneg (mul_nonneg hr.le htbar) hsqrt2.le)
    have hden_ge : Real.sqrt Real.pi ≤
        Real.sqrt Real.pi * (TauCeti.Real.erf (r * tbar / Real.sqrt 2) + 1) := by nlinarith
    have hnum_nonneg : 0 ≤ r * Real.sqrt 2 * Real.exp (-r ^ 2 * tbar ^ 2 / 2) :=
      mul_nonneg (mul_nonneg hr.le hsqrt2.le) (Real.exp_pos _).le
    calc r * Real.sqrt 2 * Real.exp (-r ^ 2 * tbar ^ 2 / 2) /
          (Real.sqrt Real.pi * (TauCeti.Real.erf (r * tbar / Real.sqrt 2) + 1))
        ≤ r * Real.sqrt 2 * Real.exp (-r ^ 2 * tbar ^ 2 / 2) / Real.sqrt Real.pi :=
          div_le_div_of_nonneg_left hnum_nonneg hpi hden_ge
      _ = upper tbar := by dsimp [upper, c]; ring

/-! ### Section 3.5: Region IV Equilibration -/

/-- Any equilibrium $(P, Q, C, I)$ of the dimensionless ODE system (`eq:5fullmodelnond`) with
$P > 0$ and $C = 0$ satisfies $Q = 0$ and $I = 1/2$ (`Author_tex.tex`, line 381). -/
theorem dimensionless_equilibrium_excess_peroxide (q : DimensionlessParams) {P Q I : ℝ}
    (hP_pos : 0 < P)
    (hP_eq : -q.ε ^ 2 * q.σ * (1 - Q - 2 * I) * P - q.ε ^ 2 * q.β * q.σ * Q * P = 0)
    (hQ_eq : q.ε ^ 2 * q.ρ * (1 - Q - 2 * I) * P -
      q.ε * q.γ * q.σ * (1 - Q - 2 * I) * Q - q.ε ^ 2 * q.β * q.ρ * Q * P = 0)
    (hI_eq : q.ε * q.γ * q.σ * (1 - Q - 2 * I) * Q = 0) :
    Q = 0 ∧ I = 1 / 2 := by
  have hε : q.ε ≠ 0 := q.hε.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have hβ : q.β ≠ 0 := q.hβ.ne'
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hP : P ≠ 0 := hP_pos.ne'
  have h1 : (1 - Q - 2 * I) + q.β * Q = 0 := by
    have hmul : q.ε ^ 2 * q.σ * P * ((1 - Q - 2 * I) + q.β * Q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hσ) hP)
  have h2 : (1 - Q - 2 * I) - q.β * Q = 0 := by
    have hmul : q.ε ^ 2 * q.ρ * P * ((1 - Q - 2 * I) - q.β * Q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hρ) hP)
  have hβQ : q.β * Q = 0 := by linarith
  have hQ0 : Q = 0 := (mul_eq_zero.mp hβQ).resolve_left hβ
  refine ⟨hQ0, by linarith⟩

/-- Region IV slow-timescale rescaled ODE system (`eq:M-HP-IV-a`--`d`) in $T = \epsilon^2 t$ with
$I = O(1)$ and $Q = \epsilon \tilde{Q}$. -/
def IsMHPIVRescaledSol (q : DimensionlessParams) (iv : ReducedTrajectory) : Prop :=
  (∀ T, HasDerivAt iv.P
      (-q.σ * (1 - q.ε * iv.Q T - 2 * iv.I T) * iv.P T -
        q.ε * q.β * q.σ * iv.Q T * iv.P T) T) ∧
  (∀ T, HasDerivAt iv.Q
      ((q.ρ * (1 - q.ε * iv.Q T - 2 * iv.I T) * iv.P T -
        q.γ * q.σ * (1 - q.ε * iv.Q T - 2 * iv.I T) * iv.Q T -
        q.ε * q.β * q.ρ * iv.Q T * iv.P T) / q.ε) T) ∧
  (∀ T, HasDerivAt iv.C (-q.σ * iv.I T * iv.C T / q.ε ^ 2) T) ∧
  (∀ T, HasDerivAt iv.I
      (q.γ * q.σ * (1 - q.ε * iv.Q T - 2 * iv.I T) * iv.Q T -
        iv.I T * iv.C T / q.ε ^ 2) T)

/-- Reconstruct an M-HP rescaled trajectory $(P(t), \tilde{Q}(t), C(t), I(t))$ from a Region IV
slow-time trajectory via $T = \epsilon^2 t$. -/
@[expose] def mhpOfMHPIV (q : DimensionlessParams) (iv : ReducedTrajectory) :
    ReducedTrajectory where
  P := fun t ↦ iv.P (q.ε ^ 2 * t)
  Q := fun t ↦ iv.Q (q.ε ^ 2 * t)
  C := fun t ↦ iv.C (q.ε ^ 2 * t)
  I := fun t ↦ iv.I (q.ε ^ 2 * t)

/-- Exact equivalence between the M-HP rescaled ODE system (`eq:M-HPrscl`) and the Region IV
slow-timescale ODE system (`eq:M-HP-IV-a`--`d`). -/
theorem mhp_rescaled_iff_mhpIV (q : DimensionlessParams) (iv : ReducedTrajectory) :
    IsMHPRescaledODE q (mhpOfMHPIV q iv) ↔ IsMHPIVRescaledSol q iv := by
  have hε : q.ε ≠ 0 := q.hε.ne'
  have hε2 : q.ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hinv_eq : ∀ s, s / q.ε ^ 2 = (q.ε ^ 2)⁻¹ * s + 0 := fun s ↦ by ring
  have hfwd_eq : ∀ s, q.ε ^ 2 * s = q.ε ^ 2 * s + 0 := fun s ↦ (add_zero (q.ε ^ 2 * s)).symm
  constructor
  · rintro ⟨hP, hQ, hC, hI⟩
    refine ⟨fun T ↦ ?_, fun T ↦ ?_, fun T ↦ ?_, fun T ↦ ?_⟩
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2)⁻¹ 0 _ (hinv_eq T) (hP (T / q.ε ^ 2))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul]; rw [← hinv_eq, mul_div_cancel₀ s hε2]
      · simp only [mhpOfMHPIV, mul_div_cancel₀ T hε2]; field_simp [hε, hε2]
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2)⁻¹ 0 _ (hinv_eq T) (hQ (T / q.ε ^ 2))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul]; rw [← hinv_eq, mul_div_cancel₀ s hε2]
      · simp only [mhpOfMHPIV, mul_div_cancel₀ T hε2]; field_simp [hε, hε2]
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2)⁻¹ 0 _ (hinv_eq T) (hC (T / q.ε ^ 2))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul]; rw [← hinv_eq, mul_div_cancel₀ s hε2]
      · simp only [mhpOfMHPIV, mul_div_cancel₀ T hε2]; field_simp [hε, hε2]
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2)⁻¹ 0 _ (hinv_eq T) (hI (T / q.ε ^ 2))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul]; rw [← hinv_eq, mul_div_cancel₀ s hε2]
      · simp only [mhpOfMHPIV, mul_div_cancel₀ T hε2]; field_simp [hε, hε2]
  · rintro ⟨hP, hQ, hC, hI⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2) 0 _ (hfwd_eq t) (hP (q.ε ^ 2 * t))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul, add_zero]
      · simp only [mhpOfMHPIV]; field_simp [hε, hε2]
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2) 0 _ (hfwd_eq t) (hQ (q.ε ^ 2 * t))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul, add_zero]
      · simp only [mhpOfMHPIV]; field_simp [hε, hε2]
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2) 0 _ (hfwd_eq t) (hC (q.ε ^ 2 * t))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul, add_zero]
      · simp only [mhpOfMHPIV]; field_simp [hε, hε2]
    · convert hasDerivAt_rescaled_component 1 (q.ε ^ 2) 0 _ (hfwd_eq t) (hI (q.ε ^ 2 * t))
        rfl using 1
      · ext s; simp only [mhpOfMHPIV, one_mul, add_zero]
      · simp only [mhpOfMHPIV]; field_simp [hε, hε2]

/-- Single-step inductive vanishing of the Region IV vitamin C asymptotic coefficient $C_n(T)$
from the $O(\epsilon^n)$ balance of `eq:M-HP-IV-c`: if $C_k(T) = 0$ for all $k < n$,
$C'_{n-2}(T) = 0$ for $n \ge 2$, and $I_0(T) > 0$, then $C_n(T) = 0$. -/
theorem mhpIV_Cn_eq_zero (q : DimensionlessParams) (C I : ℕ → ℝ) (dC_prev : ℝ) (n : ℕ)
    (h_bal : (if 2 ≤ n then dC_prev else 0) =
      -q.σ * ∑ j ∈ Finset.range (n + 1), I j * C (n - j))
    (h_prev : ∀ k < n, C k = 0) (h_dC : 2 ≤ n → dC_prev = 0) (hI0 : 0 < I 0) :
    C n = 0 := by
  have hlhs : (if 2 ≤ n then dC_prev else 0) = 0 := by
    split_ifs with hn
    · exact h_dC hn
    · rfl
  have hsum : ∑ j ∈ Finset.range (n + 1), I j * C (n - j) = I 0 * C n := by
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range n, I (j + 1) * C (n - (j + 1)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj ↦ ?_)
      have hlt : n - (j + 1) < n := Nat.sub_lt_of_pos_le (Nat.succ_pos j)
        (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [h_prev _ hlt, mul_zero]
    rw [htail, zero_add, Nat.sub_zero]
  rw [hlhs, hsum] at h_bal
  have hprod : q.σ * I 0 * C n = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (mul_pos q.hσ hI0).ne'

/-- Inductive vanishing of $C_n(T) = 0$ for all orders $n \in \mathbb{N}$ and all times $T$ in
Region IV when $I_0(T) > 0$. -/
theorem mhpIV_Cn_eq_zero_all (q : DimensionlessParams) (C I : ℕ → ℝ → ℝ)
    (h_bal : ∀ n T, (if 2 ≤ n then deriv (C (n - 2)) T else 0) =
      -q.σ * ∑ j ∈ Finset.range (n + 1), I j T * C (n - j) T)
    (hI0 : ∀ T, 0 < I 0 T) (n : ℕ) (T : ℝ) :
    C n T = 0 := by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    refine mhpIV_Cn_eq_zero q (fun k ↦ C k T) (fun k ↦ I k T) (deriv (C (n - 2)) T) n
      (h_bal n T) (fun k hk ↦ ih k hk T) ?_ (hI0 T)
    intro hn
    have hlt : n - 2 < n := Nat.sub_lt (by omega) (by norm_num)
    have hfun : C (n - 2) = fun _ ↦ 0 := funext (fun s ↦ ih (n - 2) hlt s)
    rw [hfun]
    simp

/-- Region IV post-switchover constant
$b_1 := (\rho + \sigma\phi - 1)/\rho = e^{-\sigma T_{sw}}$. -/
@[expose] noncomputable def mhpB1 (q : DimensionlessParams) : ℝ :=
  (q.ρ + q.σ * q.φ - 1) / q.ρ

lemma mhpB1_def (q : DimensionlessParams) :
    mhpB1 q = (q.ρ + q.σ * q.φ - 1) / q.ρ := rfl

lemma mhpB1_pos {q : DimensionlessParams} (h : 1 < q.ρ + q.σ * q.φ) :
    0 < mhpB1 q := by
  rw [mhpB1_def]
  exact div_pos (by linarith) q.hρ

/-- Leading-order Region IV ODE-algebraic system on $[T_0, \infty)$ (`eq:M-HP-IV-P0` and
accompanying leading-order equations with $C_0(T) = 0$). -/
def IsMHPIVOrder0 (q : DimensionlessParams) (T₀ : ℝ) (lead : ReducedTrajectory) : Prop :=
  (∀ T, T₀ ≤ T → HasDerivAt lead.P (-q.σ * (1 - 2 * lead.I T) * lead.P T) T) ∧
  (∀ T, T₀ ≤ T →
    0 = q.ρ * (1 - 2 * lead.I T) * lead.P T - q.γ * q.σ * (1 - 2 * lead.I T) * lead.Q T) ∧
  (∀ T, T₀ ≤ T → lead.C T = 0) ∧
  (∀ T, T₀ ≤ T → HasDerivAt lead.I (q.γ * q.σ * (1 - 2 * lead.I T) * lead.Q T) T)

/-- Linear conservation law $P_0(T) = -\frac{\sigma}{\rho} I_0(T) + b_1$ (`eq:M-HP-IV-P-I`)
for $T \ge T_{sw}$ along any Region IV leading-order solution on $[T_{sw}, \infty)$ matching
$P_0(T_{sw}) + \frac{\sigma}{\rho} I_0(T_{sw}) = b_1$. -/
theorem mhpIV_conservation {q : DimensionlessParams} {Tsw : ℝ} {lead : ReducedTrajectory}
    (hsol : IsMHPIVOrder0 q Tsw lead)
    (hmatch : lead.P Tsw + (q.σ / q.ρ) * lead.I Tsw = mhpB1 q) {T : ℝ} (hT : Tsw ≤ T) :
    lead.P T = -(q.σ / q.ρ) * lead.I T + mhpB1 q := by
  obtain ⟨hP, hQ, _, hI⟩ := hsol
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  let inv : ℝ → ℝ := fun s ↦ lead.P s + (q.σ / q.ρ) * lead.I s
  have hinv : ∀ s, Tsw ≤ s → HasDerivAt inv 0 s := fun s hs ↦ by
    have hd := (hP s hs).add ((hI s hs).const_mul (q.σ / q.ρ))
    convert hd using 1
    have hq_alg : q.γ * q.σ * (1 - 2 * lead.I s) * lead.Q s =
        q.ρ * (1 - 2 * lead.I s) * lead.P s := by linarith [hQ s hs]
    rw [hq_alg]; field_simp; ring
  have hnorm : ‖inv T - inv Tsw‖ ≤ (0 : ℝ) * ‖T - Tsw‖ :=
    (convex_Ici Tsw).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hinv s hs).hasDerivWithinAt) (fun _ _ ↦ by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT)
  rw [zero_mul] at hnorm
  have hconst : inv T = inv Tsw := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  dsimp [inv] at hconst
  linarith

/-- Logistic differential equation $\frac{dP_0}{dT} = P_0(-2\rho P_0 + 2\rho b_1 - \sigma)$
satisfied by $P_0(T)$ on $[T_0, \infty)$ along any Region IV leading-order solution obeying
`eq:M-HP-IV-P-I`. -/
theorem mhpIV_logistic_ode {q : DimensionlessParams} {T₀ : ℝ} {lead : ReducedTrajectory}
    (hsol : IsMHPIVOrder0 q T₀ lead)
    (hcons : ∀ T, T₀ ≤ T → lead.P T = -(q.σ / q.ρ) * lead.I T + mhpB1 q)
    {T : ℝ} (hT : T₀ ≤ T) :
    HasDerivAt lead.P
      (lead.P T * (-2 * q.ρ * lead.P T + 2 * q.ρ * mhpB1 q - q.σ)) T := by
  obtain ⟨hP, _, _, _⟩ := hsol
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hI_rel : q.σ * lead.I T = q.ρ * (mhpB1 q - lead.P T) := by
    have hc := hcons T hT
    field_simp at hc
    linarith
  convert hP T hT using 1
  calc lead.P T * (-2 * q.ρ * lead.P T + 2 * q.ρ * mhpB1 q - q.σ)
      = lead.P T * (2 * (q.ρ * (mhpB1 q - lead.P T)) - q.σ) := by ring
    _ = lead.P T * (2 * (q.σ * lead.I T) - q.σ) := by rw [hI_rel]
    _ = -q.σ * (1 - 2 * lead.I T) * lead.P T := by ring

/-- Closed-form Region IV leading-order hydrogen peroxide solution (`eq:M-HP-IV-Psol`). -/
@[expose] noncomputable def mhpIVP0 (q : DimensionlessParams) (Tsw T : ℝ) : ℝ :=
  (2 * q.ρ * mhpB1 q - q.σ) /
    (2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw)))

lemma mhpIV_P0_def (q : DimensionlessParams) (Tsw T : ℝ) :
    mhpIVP0 q Tsw T =
      (2 * q.ρ * mhpB1 q - q.σ) /
        (2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw))) := rfl

/-- Closed-form Region IV leading-order rescaled hypoiodous acid solution. -/
@[expose] noncomputable def mhpIVQtilde0 (q : DimensionlessParams) (Tsw T : ℝ) : ℝ :=
  (q.ρ / (q.γ * q.σ)) * mhpIVP0 q Tsw T

lemma mhpIV_Qtilde0_def (q : DimensionlessParams) (Tsw T : ℝ) :
    mhpIVQtilde0 q Tsw T = (q.ρ / (q.γ * q.σ)) * mhpIVP0 q Tsw T := rfl

/-- Closed-form Region IV leading-order vitamin C solution $C_0(T) = 0$. -/
@[expose] def mhpIVC0 (_q : DimensionlessParams) (_Tsw _T : ℝ) : ℝ := 0

@[simp]
lemma mhpIV_C0_apply (q : DimensionlessParams) (Tsw T : ℝ) :
    mhpIVC0 q Tsw T = 0 := rfl

/-- Closed-form Region IV leading-order molecular iodine solution. -/
@[expose] noncomputable def mhpIVI0 (q : DimensionlessParams) (Tsw T : ℝ) : ℝ :=
  q.ρ * mhpB1 q *
    ((1 - Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw))) /
      (2 * q.ρ * mhpB1 q - q.σ * Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw))))

lemma mhpIV_I0_def (q : DimensionlessParams) (Tsw T : ℝ) :
    mhpIVI0 q Tsw T =
      q.ρ * mhpB1 q *
        ((1 - Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw))) /
          (2 * q.ρ * mhpB1 q - q.σ * Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw)))) := rfl

private lemma mhpIV_denom_ne_zero {q : DimensionlessParams}
    (h2 : 2 * q.ρ * mhpB1 q - q.σ ≠ 0) {Tsw T : ℝ} (hT : Tsw ≤ T) :
    2 * q.ρ * mhpB1 q - q.σ * Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw)) ≠ 0 := by
  set Δ := 2 * q.ρ * mhpB1 q - q.σ
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · have harg : 0 ≤ -Δ * (T - Tsw) := mul_nonneg (by linarith) (sub_nonneg.mpr hT)
    have hexp : 1 ≤ Real.exp (-Δ * (T - Tsw)) := Real.one_le_exp harg
    have hσ : 0 < q.σ := q.hσ
    linarith [mul_le_mul_of_nonneg_left hexp hσ.le]
  · have harg : -Δ * (T - Tsw) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hT)
    have hexp : Real.exp (-Δ * (T - Tsw)) ≤ 1 := Real.exp_le_one_iff.mpr harg
    have hσ : 0 < q.σ := q.hσ
    linarith [mul_le_mul_of_nonneg_left hexp hσ.le]

private lemma mhpIV_P_denom_ne_zero {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 2 * q.ρ * mhpB1 q - q.σ ≠ 0) {Tsw T : ℝ} (hT : Tsw ≤ T) :
    2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw)) ≠ 0 := by
  have hb1 : mhpB1 q ≠ 0 := (mhpB1_pos h1).ne'
  have hd := mhpIV_denom_ne_zero h2 hT
  intro hzero
  apply hd
  have hmul := congrArg (· * mhpB1 q) hzero
  rw [zero_mul] at hmul
  convert hmul using 1
  field_simp

/-- Linear conservation relation $P_0(T) = -\frac{\sigma}{\rho} I_0(T) + b_1$ between the
closed-form Region IV solutions. -/
theorem mhpIV_P0_I0_relation {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 2 * q.ρ * mhpB1 q - q.σ ≠ 0) {Tsw T : ℝ} (hT : Tsw ≤ T) :
    mhpIVP0 q Tsw T = -(q.σ / q.ρ) * mhpIVI0 q Tsw T + mhpB1 q := by
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hb1 : mhpB1 q ≠ 0 := (mhpB1_pos h1).ne'
  have hd1 := mhpIV_P_denom_ne_zero h1 h2 hT
  have hd2 := mhpIV_denom_ne_zero h2 hT
  rw [mhpIV_P0_def, mhpIV_I0_def]
  set E := Real.exp (-(2 * q.ρ * mhpB1 q - q.σ) * (T - Tsw))
  have hd1' : 2 * q.ρ - q.σ / mhpB1 q * E ≠ 0 := hd1
  have hd2' : 2 * q.ρ * mhpB1 q - q.σ * E ≠ 0 := hd2
  field_simp [hd1', hd2']
  ring

/-- Initial matching of the closed-form Region IV solutions at the switchover time $T = T_{sw}$:
$P_0(T_{sw}) = b_1$ and $I_0(T_{sw}) = 0$. -/
theorem mhpIV_at_Tsw {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 2 * q.ρ * mhpB1 q - q.σ ≠ 0) (Tsw : ℝ) :
    mhpIVP0 q Tsw Tsw = mhpB1 q ∧ mhpIVI0 q Tsw Tsw = 0 := by
  have hb1 : mhpB1 q ≠ 0 := (mhpB1_pos h1).ne'
  have hdP := mhpIV_P_denom_ne_zero h1 h2 (le_refl Tsw)
  rw [mhpIV_P0_def, mhpIV_I0_def]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_div]
  refine ⟨?_, trivial⟩
  field_simp

/-- On $T \ge T_{sw}$, the closed-form Region IV profiles `(mhpIVP0 q Tsw, mhpIVQtilde0 q Tsw,
mhpIVC0 q Tsw, mhpIVI0 q Tsw)` satisfy the leading-order ODE-algebraic system (lines 395--397)
and match $P_0(T_{sw}) = b_1$, $I_0(T_{sw}) = 0$. -/
theorem mhpIV_solves_leading_ode {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 2 * q.ρ * mhpB1 q - q.σ ≠ 0) (Tsw : ℝ) :
    (∀ T, Tsw ≤ T → HasDerivAt (mhpIVP0 q Tsw)
      (-q.σ * (1 - 2 * mhpIVI0 q Tsw T) * mhpIVP0 q Tsw T) T) ∧
    (∀ T, 0 = q.ρ * (1 - 2 * mhpIVI0 q Tsw T) * mhpIVP0 q Tsw T -
      q.γ * q.σ * (1 - 2 * mhpIVI0 q Tsw T) * mhpIVQtilde0 q Tsw T) ∧
    (∀ T, mhpIVC0 q Tsw T = 0) ∧
    (∀ T, Tsw ≤ T → HasDerivAt (mhpIVI0 q Tsw)
      (q.γ * q.σ * (1 - 2 * mhpIVI0 q Tsw T) * mhpIVQtilde0 q Tsw T) T) ∧
    mhpIVP0 q Tsw Tsw = mhpB1 q ∧ mhpIVI0 q Tsw Tsw = 0 := by
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have hγ : q.γ ≠ 0 := q.hγ.ne'
  have hb1 : mhpB1 q ≠ 0 := (mhpB1_pos h1).ne'
  set Δ := 2 * q.ρ * mhpB1 q - q.σ
  have hexp_d : ∀ T, HasDerivAt (fun s ↦ Real.exp (-Δ * (s - Tsw)))
      (Real.exp (-Δ * (T - Tsw)) * (-Δ)) T := fun T ↦ by
    have harg : HasDerivAt (fun s ↦ -Δ * (s - Tsw)) (-Δ) T := by
      simpa using ((hasDerivAt_id T).sub_const Tsw).const_mul (-Δ)
    exact (Real.hasDerivAt_exp _).comp T harg
  refine ⟨fun T hT ↦ ?_, fun T ↦ ?_, fun _ ↦ rfl, fun T hT ↦ ?_, mhpIV_at_Tsw h1 h2 Tsw⟩
  · have hdP := mhpIV_P_denom_ne_zero h1 h2 hT
    have hden : HasDerivAt (fun s ↦ 2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-Δ * (s - Tsw)))
        (0 - (q.σ / mhpB1 q) * (Real.exp (-Δ * (T - Tsw)) * (-Δ))) T :=
      (hasDerivAt_const T (2 * q.ρ)).sub ((hexp_d T).const_mul (q.σ / mhpB1 q))
    have hcons := mhpIV_P0_I0_relation h1 h2 hT
    have hI_rel : q.σ * mhpIVI0 q Tsw T = q.ρ * (mhpB1 q - mhpIVP0 q Tsw T) := by
      field_simp at hcons; linarith
    have heqP : mhpIVP0 q Tsw = fun s ↦
        Δ / (2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-Δ * (s - Tsw))) := rfl
    rw [heqP]
    convert (hasDerivAt_const T Δ).div hden hdP using 1
    set E := Real.exp (-Δ * (T - Tsw))
    set D := 2 * q.ρ - q.σ / mhpB1 q * E
    have hdP' : D ≠ 0 := hdP
    have hP0_eq : mhpIVP0 q Tsw T = Δ / D := rfl
    calc -q.σ * (1 - 2 * mhpIVI0 q Tsw T) * mhpIVP0 q Tsw T
        = mhpIVP0 q Tsw T * (2 * (q.σ * mhpIVI0 q Tsw T) - q.σ) := by ring
      _ = mhpIVP0 q Tsw T * (2 * (q.ρ * (mhpB1 q - mhpIVP0 q Tsw T)) - q.σ) := by rw [hI_rel]
      _ = (Δ / D) * (2 * (q.ρ * (mhpB1 q - Δ / D)) - q.σ) := by rw [hP0_eq]
      _ = (0 * D - Δ * (0 - q.σ / mhpB1 q * (E * -Δ))) / D ^ 2 := by
        field_simp [hdP']
        dsimp [Δ, D]
        field_simp [hb1]
        ring
  · simp only [mhpIVQtilde0]; field_simp; ring
  · have hdI := mhpIV_denom_ne_zero h2 hT
    have hdP := mhpIV_P_denom_ne_zero h1 h2 hT
    have hnum : HasDerivAt (fun s ↦ 1 - Real.exp (-Δ * (s - Tsw)))
        (0 - Real.exp (-Δ * (T - Tsw)) * (-Δ)) T :=
      (hasDerivAt_const T 1).sub (hexp_d T)
    have hden : HasDerivAt (fun s ↦ 2 * q.ρ * mhpB1 q - q.σ * Real.exp (-Δ * (s - Tsw)))
        (0 - q.σ * (Real.exp (-Δ * (T - Tsw)) * (-Δ))) T :=
      (hasDerivAt_const T (2 * q.ρ * mhpB1 q)).sub ((hexp_d T).const_mul q.σ)
    have heqI : mhpIVI0 q Tsw = fun s ↦
        q.ρ * mhpB1 q *
          ((1 - Real.exp (-Δ * (s - Tsw))) /
            (2 * q.ρ * mhpB1 q - q.σ * Real.exp (-Δ * (s - Tsw)))) := rfl
    rw [heqI]
    convert (hnum.div hden hdI).const_mul (q.ρ * mhpB1 q) using 1
    simp only [mhpIVQtilde0, mhpIVP0]
    set E := Real.exp (-Δ * (T - Tsw))
    have hdI' : 2 * q.ρ * mhpB1 q - q.σ * E ≠ 0 := hdI
    have hdP' : 2 * q.ρ - q.σ / mhpB1 q * E ≠ 0 := hdP
    field_simp [hdI', hdP']
    ring

/-- The closed-form Region IV profiles satisfy `IsMHPIVOrder0 q Tsw`. -/
theorem mhpIV_isMHPIVOrder0 {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 2 * q.ρ * mhpB1 q - q.σ ≠ 0) (Tsw : ℝ) :
    IsMHPIVOrder0 q Tsw
      { P := mhpIVP0 q Tsw
        Q := mhpIVQtilde0 q Tsw
        C := mhpIVC0 q Tsw
        I := mhpIVI0 q Tsw } := by
  obtain ⟨hP, hQ, hC, hI, _, _⟩ := mhpIV_solves_leading_ode h1 h2 Tsw
  exact ⟨hP, fun T _ ↦ hQ T, fun T _ ↦ hC T, hI⟩

/-- Dimensional equivalence for the Region IV excess-peroxide condition:
$2\rho b_1 - \sigma > 0 \iff p_0 > n_0 / 2 + c_0 - \iota_0$. -/
theorem mhpIV_excess_peroxide_iff (p : DimensionalParams) :
    0 < 2 * (nondimOfDimensional p).ρ * mhpB1 (nondimOfDimensional p) -
        (nondimOfDimensional p).σ ↔
      p.p₀ > totalIodine p / 2 + p.c₀ - p.ι₀ := by
  rw [mhpB1_def, nondimOfDimensional_ρ, nondimOfDimensional_σ, nondimOfDimensional_φ]
  have hp₀ : p.p₀ ≠ 0 := p.hp₀.ne'
  have hc₀ : 0 < p.c₀ := p.hc₀
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have halg : 2 * (p.p₀ / p.c₀) * ((p.p₀ / p.c₀ + totalIodine p / p.c₀ *
        (p.ι₀ / totalIodine p) - 1) / (p.p₀ / p.c₀)) - totalIodine p / p.c₀ =
      (2 * p.p₀ + 2 * p.ι₀ - 2 * p.c₀ - totalIodine p) / p.c₀ := by
    field_simp
  rw [halg, div_pos_iff_of_pos_right hc₀]
  constructor <;> intro h <;> linarith

/-- Long-time equilibration limit in the excess hydrogen peroxide regime
($2\rho b_1 - \sigma > 0$): as $T \to +\infty$, $P_0(T) \to \frac{2(\rho-1)+\sigma(2\phi-1)}{2\rho}$
and $I_0(T) \to \frac{1}{2}$. -/
theorem mhpIV_tendsto_excess_peroxide {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 0 < 2 * q.ρ * mhpB1 q - q.σ) (Tsw : ℝ) :
    Tendsto (mhpIVP0 q Tsw) atTop
        (nhds ((2 * (q.ρ - 1) + q.σ * (2 * q.φ - 1)) / (2 * q.ρ))) ∧
      Tendsto (mhpIVI0 q Tsw) atTop (nhds (1 / 2)) := by
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hb1 : mhpB1 q ≠ 0 := (mhpB1_pos h1).ne'
  set Δ := 2 * q.ρ * mhpB1 q - q.σ
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-Δ * (T - Tsw))) atTop (nhds 0) := by
    have hmul : Tendsto (fun T : ℝ ↦ Δ * (T - Tsw)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-Tsw) tendsto_id).const_mul_atTop h2
    have hneg : Tendsto (fun T : ℝ ↦ -Δ * (T - Tsw)) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp hmul using 1
      ext T; dsimp; ring
    exact Real.tendsto_exp_atBot.comp hneg
  refine ⟨?_, ?_⟩
  · have hden : Tendsto (fun T : ℝ ↦ 2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-Δ * (T - Tsw)))
        atTop (nhds (2 * q.ρ - (q.σ / mhpB1 q) * 0)) :=
      tendsto_const_nhds.sub (hexp.const_mul (q.σ / mhpB1 q))
    have heqP : mhpIVP0 q Tsw = fun T ↦
        Δ / (2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-Δ * (T - Tsw))) := rfl
    rw [heqP]
    convert (tendsto_const_nhds (x := Δ)).div hden (by simp [hρ]) using 1
    rw [mul_zero, sub_zero]
    have h2ρ : 2 * q.ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
    congr 1; dsimp only [Δ, mhpB1]; field_simp [hρ, h2ρ]; ring
  · have hnum : Tendsto (fun T : ℝ ↦ 1 - Real.exp (-Δ * (T - Tsw))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have hden : Tendsto (fun T : ℝ ↦ 2 * q.ρ * mhpB1 q - q.σ * Real.exp (-Δ * (T - Tsw)))
        atTop (nhds (2 * q.ρ * mhpB1 q - q.σ * 0)) :=
      tendsto_const_nhds.sub (hexp.const_mul q.σ)
    have heqI : mhpIVI0 q Tsw = fun T ↦
        q.ρ * mhpB1 q *
          ((1 - Real.exp (-Δ * (T - Tsw))) /
            (2 * q.ρ * mhpB1 q - q.σ * Real.exp (-Δ * (T - Tsw)))) := rfl
    rw [heqI]
    convert (hnum.div hden (by simp [hρ, hb1])).const_mul (q.ρ * mhpB1 q) using 1
    simp only [mul_zero, sub_zero]; field_simp [hρ, hb1]

/-- Long-time equilibration limit in the limiting hydrogen peroxide regime
($2\rho b_1 - \sigma < 0$): as $T \to +\infty$, $P_0(T) \to 0$ and
$I_0(T) \to \frac{\rho + \sigma\phi - 1}{\sigma}$. -/
theorem mhpIV_tendsto_limiting_peroxide {q : DimensionlessParams} (h1 : 1 < q.ρ + q.σ * q.φ)
    (h2 : 2 * q.ρ * mhpB1 q - q.σ < 0) (Tsw : ℝ) :
    Tendsto (mhpIVP0 q Tsw) atTop (nhds 0) ∧
      Tendsto (mhpIVI0 q Tsw) atTop (nhds ((q.ρ + q.σ * q.φ - 1) / q.σ)) := by
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have hb1 : 0 < mhpB1 q := mhpB1_pos h1
  set Δ := 2 * q.ρ * mhpB1 q - q.σ
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-Δ * (T - Tsw))) atTop atTop := by
    have hmul : Tendsto (fun T : ℝ ↦ (-Δ) * (T - Tsw)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-Tsw) tendsto_id).const_mul_atTop (by linarith)
    exact Real.tendsto_exp_atTop.comp hmul
  have hP_lim : Tendsto (mhpIVP0 q Tsw) atTop (nhds 0) := by
    have hneg : Tendsto (fun T : ℝ ↦ -((q.σ / mhpB1 q) * Real.exp (-Δ * (T - Tsw))))
        atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hexp.const_mul_atTop (div_pos q.hσ hb1))
    have hden : Tendsto (fun T : ℝ ↦ 2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-Δ * (T - Tsw)))
        atTop atBot :=
      tendsto_atBot_add_const_left atTop (2 * q.ρ) hneg
    have heqP : mhpIVP0 q Tsw = fun T ↦
        Δ / (2 * q.ρ - (q.σ / mhpB1 q) * Real.exp (-Δ * (T - Tsw))) := rfl
    rw [heqP]
    simpa [div_eq_mul_inv] using (tendsto_inv_atBot_zero.comp hden).const_mul Δ
  refine ⟨hP_lim, ?_⟩
  have hI_lim : Tendsto (fun T : ℝ ↦ (q.ρ / q.σ) * (mhpB1 q - mhpIVP0 q Tsw T))
      atTop (nhds ((q.ρ / q.σ) * (mhpB1 q - 0))) :=
    (tendsto_const_nhds.sub hP_lim).const_mul (q.ρ / q.σ)
  have hev : ∀ᶠ T in atTop,
      (q.ρ / q.σ) * (mhpB1 q - mhpIVP0 q Tsw T) = mhpIVI0 q Tsw T := by
    filter_upwards [eventually_ge_atTop Tsw] with T hT
    rw [mhpIV_P0_I0_relation h1 h2.ne hT]
    field_simp; ring
  convert hI_lim.congr' hev using 1
  simp only [sub_zero, mhpB1]; field_simp [hρ, hσ]

end Papers.arxiv_2408_04108
