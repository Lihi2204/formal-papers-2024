module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyue Elita Li, Feng Zhu, Jizhong Yang,
   "Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic
   arrivals", arXiv:2403.07167 (v1), https://arxiv.org/abs/2403.07167v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cross-Correlations of Time- or Angle-Correlated Random Sources

Stationary phase analysis of two-receiver ambient noise cross-correlations for sources
correlated in either excitation time or propagation angle, together with single-scattering and
multiple-scattering interpretations between planar interfaces:

1. **Stationary conditions**: derivatives of `correlatedPhase` under correlated trigger times
   ($t' = T(t)$, $t = T_{\mathrm{inv}}(t')$) and angles ($\theta' = \Theta(\theta)$,
   $\theta = \Theta_{\mathrm{inv}}(\theta')$), Mean Value Theorem characterization
   $T(t) = t + t_c$, and collinear angle stationarity $\theta = \pm \pi / 2$,
   $\theta' = \pm \theta$.
2. **Four stationary phase branches & lag asymmetry**: `CorrelatedAngleBranch` and
   `correlatedStationaryPhase` ($t_c \pm (x_2 - x_1) / v$, $t_c \pm (x_2 + x_1) / v$), breaking
   causal/acausal and receiver-exchange symmetry whenever $t_c \neq 0$.
3. **Single scattering**: `singleScatterLag` ($t_c = d / v$), `singleScatterCrossCorr`,
   precursory ($0 < d < 2 (x_2 - x_1)$) vs. post-ballistic arrival regimes, and $(c d, c v)$
   scale non-uniqueness.
4. **Multiple scatterings**: `multiScatterLag` ($t_c = (2 n + 1) d / v$), constant phase shift
   `multiScatterPhaseShift`, exact series `multiScatterExactSeries` and geometric approximation
   `multiScatterSimpSeries` with closed form $r z / (1 - r z)$, quantitative $O(\|r\|^3)$
   remainder bound, and dominant resonance frequency `resonanceFreq` ($f_c = v / (2 d)$).

## Source correspondence

- `agujournaltemplate.tex` (`arXiv:2403.07167v1`), Section 2.2:
  `\label{cccond1}`–`\label{cccond4}`,
  `\label{cc-sphi-coda}` (`\label{cc-sn1}`–`\label{cc-sn4}`),
  `\label{res-freq}`.

## Formalization Notes

None. All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_07167

/-! ### 1. Cross-correlation phase and stationary conditions for correlated sources -/

/-- Phase of the two-receiver plane-wave cross-correlation for primary source $(t, \theta)$ at
$x_1$ and secondary source $(t', \theta')$ at $x_2$ in a medium of wave speed $v$. -/
noncomputable def correlatedPhase (v x₁ x₂ t θ t' θ' : ℝ) : ℝ :=
  t' - t + (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v)

theorem correlatedPhase_def :
    correlatedPhase =
      fun v x₁ x₂ t θ t' θ' ↦ t' - t + (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v) := by
  rfl

@[simp]
theorem correlatedPhase_apply (v x₁ x₂ t θ t' θ' : ℝ) :
    correlatedPhase v x₁ x₂ t θ t' θ' =
      t' - t + (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v) := by
  rfl

/-- Derivative of `correlatedPhase` with respect to $t$ under differentiable time correlation
$t' = T(t)$ at fixed $(\theta, \theta')$. -/
theorem hasDerivAt_correlatedPhase_time {T : ℝ → ℝ} {t T' : ℝ}
    (hT : HasDerivAt T T' t) (v x₁ x₂ θ θ' : ℝ) :
    HasDerivAt (fun s ↦ correlatedPhase v x₁ x₂ s θ (T s) θ') (T' - 1) t := by
  simpa [correlatedPhase_apply] using
    (hT.sub (hasDerivAt_id t)).add_const (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v)

/-- Stationary condition for `correlatedPhase` with respect to $t$ under $t' = T(t)$:
$\partial \phi_{cc} / \partial t = 0 \iff T'(t) = 1$. -/
theorem stationary_correlatedPhase_time_iff {T : ℝ → ℝ} {t T' : ℝ}
    (hT : HasDerivAt T T' t) (v x₁ x₂ θ θ' : ℝ) :
    deriv (fun s ↦ correlatedPhase v x₁ x₂ s θ (T s) θ') t = 0 ↔ T' = 1 := by
  rw [(hasDerivAt_correlatedPhase_time hT v x₁ x₂ θ θ').deriv, sub_eq_zero]

/-- Derivative of `correlatedPhase` with respect to $t'$ under differentiable inverse time
correlation $t = T_{\mathrm{inv}}(t')$ at fixed angles $(\theta, \theta')$. -/
theorem hasDerivAt_correlatedPhase_time_inv {Tinv : ℝ → ℝ} {t' Tinv' : ℝ}
    (hTinv : HasDerivAt Tinv Tinv' t') (v x₁ x₂ θ θ' : ℝ) :
    HasDerivAt (fun s' ↦ correlatedPhase v x₁ x₂ (Tinv s') θ s' θ') (1 - Tinv') t' := by
  simpa [correlatedPhase_apply] using
    ((hasDerivAt_id t').sub hTinv).add_const (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v)

/-- Stationary condition for `correlatedPhase` with respect to $t'$ under
$t = T_{\mathrm{inv}}(t')$: $1 - T_{\mathrm{inv}}'(t') = 0 \iff T_{\mathrm{inv}}'(t') = 1$. -/
theorem stationary_correlatedPhase_time_inv_iff {Tinv : ℝ → ℝ} {t' Tinv' : ℝ}
    (hTinv : HasDerivAt Tinv Tinv' t') (v x₁ x₂ θ θ' : ℝ) :
    deriv (fun s' ↦ correlatedPhase v x₁ x₂ (Tinv s') θ s' θ') t' = 0 ↔ Tinv' = 1 := by
  rw [(hasDerivAt_correlatedPhase_time_inv hTinv v x₁ x₂ θ θ').deriv, sub_eq_zero, eq_comm]

/-- Mean Value Theorem characterization of global time-stationarity: $T'(t) = 1$ for all
$t \in \mathbb{R}$ if and only if $T(t) = t + t_c$ for a constant lag $t_c$. -/
theorem time_correlation_linear_iff (T : ℝ → ℝ) :
    (∀ t, HasDerivAt T 1 t) ↔ ∃ tc : ℝ, ∀ t, T t = t + tc := by
  constructor
  · intro hT
    refine ⟨T 0, fun t ↦ ?_⟩
    have hsub : ∀ s, HasDerivAt (T - id : ℝ → ℝ) (1 - 1) s :=
      fun s ↦ (hT s).sub (hasDerivAt_id s)
    have hdiff : Differentiable ℝ (T - id : ℝ → ℝ) := fun s ↦ (hsub s).differentiableAt
    have hderiv : ∀ s, deriv (T - id : ℝ → ℝ) s = 0 := fun s ↦ by
      rw [(hsub s).deriv, sub_self]
    have hconst := is_const_of_deriv_eq_zero hdiff hderiv t 0
    simp only [Pi.sub_apply, id_eq] at hconst
    linarith [hconst]
  · rintro ⟨tc, htc⟩ t
    rw [funext htc]
    simpa using (hasDerivAt_id t).add_const tc

/-- Inverse time-stationarity characterization: $T_{\mathrm{inv}}'(t') = 1$ everywhere if and
only if $T_{\mathrm{inv}}(t') = t' - t_c$ for a constant lag $t_c$. -/
theorem time_correlation_inv_linear_iff (Tinv : ℝ → ℝ) :
    (∀ t', HasDerivAt Tinv 1 t') ↔ ∃ tc : ℝ, ∀ t', Tinv t' = t' - tc := by
  rw [time_correlation_linear_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, fun t' ↦ by linarith [hc t']⟩,
    fun ⟨tc, htc⟩ ↦ ⟨-tc, fun t' ↦ by linarith [htc t']⟩⟩

/-- Derivative of `correlatedPhase` with respect to primary angle $\theta$ under differentiable
angular correlation $\theta' = \Theta(\theta)$ at fixed $(t, t')$:
$(x_2 \cos(\Theta(\theta)) \Theta' - x_1 \cos\theta) / v$. -/
theorem hasDerivAt_correlatedPhase_angle {Θ : ℝ → ℝ} {θ Θ' : ℝ}
    (hΘ : HasDerivAt Θ Θ' θ) (v x₁ x₂ t t' : ℝ) :
    HasDerivAt (fun α ↦ correlatedPhase v x₁ x₂ t α t' (Θ α))
      ((x₂ * Real.cos (Θ θ) * Θ' - x₁ * Real.cos θ) / v) θ := by
  have h2 : HasDerivAt (fun α ↦ x₂ * Real.sin (Θ α) / v)
      (x₂ * (Real.cos (Θ θ) * Θ') / v) θ := by
    simpa [mul_div_assoc] using
      (((Real.hasDerivAt_sin (Θ θ)).comp θ hΘ).const_mul x₂).div_const v
  have h1 : HasDerivAt (fun α ↦ x₁ * Real.sin α / v) (x₁ * Real.cos θ / v) θ := by
    simpa [mul_div_assoc] using ((Real.hasDerivAt_sin θ).const_mul x₁).div_const v
  have hdiff : HasDerivAt (fun α ↦ correlatedPhase v x₁ x₂ t α t' (Θ α))
      (x₂ * (Real.cos (Θ θ) * Θ') / v - x₁ * Real.cos θ / v) θ := by
    simpa [correlatedPhase_apply] using (h2.sub h1).const_add (t' - t)
  convert hdiff using 1
  ring

/-- Derivative of `correlatedPhase` with respect to secondary angle $\theta'$ under
differentiable inverse angular correlation $\theta = \Theta_{\mathrm{inv}}(\theta')$:
$(x_2 \cos\theta' - x_1 \cos(\Theta_{\mathrm{inv}}(\theta')) \Theta_{\mathrm{inv}}') / v$. -/
theorem hasDerivAt_correlatedPhase_angle_inv {Θinv : ℝ → ℝ} {θ' Θinv' : ℝ}
    (hΘinv : HasDerivAt Θinv Θinv' θ') (v x₁ x₂ t t' : ℝ) :
    HasDerivAt (fun α' ↦ correlatedPhase v x₁ x₂ t (Θinv α') t' α')
      ((x₂ * Real.cos θ' - x₁ * Real.cos (Θinv θ') * Θinv') / v) θ' := by
  have h2 : HasDerivAt (fun α' ↦ x₂ * Real.sin α' / v) (x₂ * Real.cos θ' / v) θ' := by
    simpa [mul_div_assoc] using ((Real.hasDerivAt_sin θ').const_mul x₂).div_const v
  have h1 : HasDerivAt (fun α' ↦ x₁ * Real.sin (Θinv α') / v)
      (x₁ * (Real.cos (Θinv θ') * Θinv') / v) θ' := by
    simpa [mul_div_assoc] using
      (((Real.hasDerivAt_sin (Θinv θ')).comp θ' hΘinv).const_mul x₁).div_const v
  have hdiff : HasDerivAt (fun α' ↦ correlatedPhase v x₁ x₂ t (Θinv α') t' α')
      (x₂ * Real.cos θ' / v - x₁ * (Real.cos (Θinv θ') * Θinv') / v) θ' := by
    simpa [correlatedPhase_apply] using (h2.sub h1).const_add (t' - t)
  convert hdiff using 1
  ring

/-- Collinear angle-stationarity: whenever $\theta = \pm \pi / 2$ and $\theta' = \pm \theta$,
both $\cos\theta = 0$ and $\cos\theta' = 0$, so both forward and inverse angle-stationarity
equations hold identically for all $x_1, x_2, v, \Theta', \Theta_{\mathrm{inv}}'$. -/
theorem cos_eq_zero_and_angle_stationary_of_collinear {θ θ' : ℝ}
    (hθ : θ = Real.pi / 2 ∨ θ = -(Real.pi / 2))
    (hθ' : θ' = θ ∨ θ' = -θ) (v x₁ x₂ Θ' Θinv' : ℝ) :
    Real.cos θ = 0 ∧ Real.cos θ' = 0 ∧
      (x₂ * Real.cos θ' * Θ' - x₁ * Real.cos θ) / v = 0 ∧
      (x₂ * Real.cos θ' - x₁ * Real.cos θ * Θinv') / v = 0 := by
  have hcosθ : Real.cos θ = 0 := by
    rcases hθ with rfl | rfl
    · exact Real.cos_pi_div_two
    · rw [Real.cos_neg, Real.cos_pi_div_two]
  have hcosθ' : Real.cos θ' = 0 := by
    rcases hθ' with rfl | rfl
    · exact hcosθ
    · rw [Real.cos_neg, hcosθ]
  refine ⟨hcosθ, hcosθ', ?_, ?_⟩ <;> simp [hcosθ, hcosθ']

/-- Necessity and sufficiency of $\theta = \pm \pi / 2$ on $[-\pi / 2, \pi / 2]$ under
$\Theta(\theta) = \pm \theta$ ($\Theta' = s \in \{1, -1\}$) whenever $v \neq 0$ and
$|x_1| \neq |x_2|$. -/
theorem stationary_angle_iff_pm_pi_div_two {θ x₁ x₂ v : ℝ} (hv : v ≠ 0)
    (hx : |x₁| ≠ |x₂|) (hθ_range : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (x₂ * Real.cos (s * θ) * s - x₁ * Real.cos θ) / v = 0 ↔
      θ = Real.pi / 2 ∨ θ = -(Real.pi / 2) := by
  have hcos_s : Real.cos (s * θ) = Real.cos θ := by
    rcases hs with rfl | rfl <;> simp [Real.cos_neg]
  rw [hcos_s]
  have hfactor :
      (x₂ * Real.cos θ * s - x₁ * Real.cos θ) / v = ((s * x₂ - x₁) / v) * Real.cos θ := by
    ring
  rw [hfactor, mul_eq_zero, div_eq_zero_iff]
  have hcoef : s * x₂ - x₁ ≠ 0 := fun hsub ↦ hx <| by
    have heq : x₁ = s * x₂ := by linarith
    rw [heq, abs_mul]
    rcases hs with rfl | rfl <;> simp
  simp only [hcoef, hv, or_self, false_or]
  refine ⟨fun hcos0 ↦ ?_, fun hpm ↦ ?_⟩
  · by_contra hne
    push Not at hne
    exact (ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨lt_of_le_of_ne hθ_range.1 hne.2.symm, lt_of_le_of_ne hθ_range.2 hne.1⟩)) hcos0
  · rcases hpm with rfl | rfl
    · exact Real.cos_pi_div_two
    · rw [Real.cos_neg, Real.cos_pi_div_two]

/-! ### 2. Four stationary phase branches for correlated sources and lag asymmetry -/

/-- The four collinear stationary angle configurations:
`posSame` ($\theta = \pi / 2, \theta' = \theta$),
`posOpp` ($\theta = \pi / 2, \theta' = -\theta$),
`negSame` ($\theta = -\pi / 2, \theta' = \theta$), and
`negOpp` ($\theta = -\pi / 2, \theta' = -\theta$). -/
inductive CorrelatedAngleBranch : Type
  | posSame
  | posOpp
  | negSame
  | negOpp
  deriving DecidableEq, Repr

/-- Stationary cross-correlation phase $\phi_{cc}^{cs}$ on each of the four correlated-source
angle branches for wave speed $v$, receiver positions $x_1, x_2$, and time lag $t_c$. -/
noncomputable def correlatedStationaryPhase (b : CorrelatedAngleBranch)
    (v x₁ x₂ tc : ℝ) : ℝ :=
  match b with
  | .posSame => tc + (x₂ - x₁) / v
  | .posOpp  => tc - (x₂ + x₁) / v
  | .negSame => tc - (x₂ - x₁) / v
  | .negOpp  => tc + (x₂ + x₁) / v

theorem correlatedStationaryPhase_def :
    correlatedStationaryPhase = fun b v x₁ x₂ tc ↦
      match b with
      | .posSame => tc + (x₂ - x₁) / v
      | .posOpp  => tc - (x₂ + x₁) / v
      | .negSame => tc - (x₂ - x₁) / v
      | .negOpp  => tc + (x₂ + x₁) / v := by
  rfl

@[simp]
theorem correlatedStationaryPhase_posSame (v x₁ x₂ tc : ℝ) :
    correlatedStationaryPhase .posSame v x₁ x₂ tc = tc + (x₂ - x₁) / v := by
  rfl

@[simp]
theorem correlatedStationaryPhase_posOpp (v x₁ x₂ tc : ℝ) :
    correlatedStationaryPhase .posOpp v x₁ x₂ tc = tc - (x₂ + x₁) / v := by
  rfl

@[simp]
theorem correlatedStationaryPhase_negSame (v x₁ x₂ tc : ℝ) :
    correlatedStationaryPhase .negSame v x₁ x₂ tc = tc - (x₂ - x₁) / v := by
  rfl

@[simp]
theorem correlatedStationaryPhase_negOpp (v x₁ x₂ tc : ℝ) :
    correlatedStationaryPhase .negOpp v x₁ x₂ tc = tc + (x₂ + x₁) / v := by
  rfl

/-- Evaluation of `correlatedPhase` across all four collinear stationary angle pairs at
$t' = t + t_c$:
1. $\theta = \pi / 2, \theta' = \theta \implies t_c + (x_2 - x_1) / v$,
2. $\theta = \pi / 2, \theta' = -\theta \implies t_c - (x_2 + x_1) / v$,
3. $\theta = -\pi / 2, \theta' = \theta \implies t_c - (x_2 - x_1) / v$,
4. $\theta = -\pi / 2, \theta' = -\theta \implies t_c + (x_2 + x_1) / v$. -/
theorem correlatedPhase_stationary_branches (v x₁ x₂ t tc : ℝ) :
    correlatedPhase v x₁ x₂ t (Real.pi / 2) (t + tc) (Real.pi / 2) =
        correlatedStationaryPhase .posSame v x₁ x₂ tc ∧
      correlatedPhase v x₁ x₂ t (Real.pi / 2) (t + tc) (-(Real.pi / 2)) =
        correlatedStationaryPhase .posOpp v x₁ x₂ tc ∧
      correlatedPhase v x₁ x₂ t (-(Real.pi / 2)) (t + tc) (-(Real.pi / 2)) =
        correlatedStationaryPhase .negSame v x₁ x₂ tc ∧
      correlatedPhase v x₁ x₂ t (-(Real.pi / 2)) (t + tc) (Real.pi / 2) =
        correlatedStationaryPhase .negOpp v x₁ x₂ tc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [correlatedPhase_apply, correlatedStationaryPhase_posSame,
        correlatedStationaryPhase_posOpp, correlatedStationaryPhase_negSame,
        correlatedStationaryPhase_negOpp, Real.sin_pi_div_two, Real.sin_neg]
      ring

/-- Causal/acausal and receiver-exchange asymmetry of `correlatedStationaryPhase`: mirror branch
pairs sum to $2 t_c$ (hence are not negatives of one another when $t_c \neq 0$), and swapping
$x_1 \leftrightarrow x_2$ neither negates the phase (when $t_c \neq 0$) nor preserves it (when
$v \neq 0$ and $x_1 \neq x_2$). -/
theorem correlatedStationaryPhase_asymmetry {v x₁ x₂ tc : ℝ} :
    correlatedStationaryPhase .posSame v x₁ x₂ tc +
        correlatedStationaryPhase .negSame v x₁ x₂ tc = 2 * tc ∧
      correlatedStationaryPhase .posOpp v x₁ x₂ tc +
        correlatedStationaryPhase .negOpp v x₁ x₂ tc = 2 * tc ∧
      (tc ≠ 0 →
        correlatedStationaryPhase .negSame v x₁ x₂ tc ≠
          -correlatedStationaryPhase .posSame v x₁ x₂ tc) ∧
      (tc ≠ 0 →
        correlatedStationaryPhase .posSame v x₂ x₁ tc ≠
          -correlatedStationaryPhase .posSame v x₁ x₂ tc) ∧
      (v ≠ 0 → x₁ ≠ x₂ →
        correlatedStationaryPhase .posSame v x₁ x₂ tc ≠
          correlatedStationaryPhase .posSame v x₂ x₁ tc) := by
  have h1 : correlatedStationaryPhase .posSame v x₁ x₂ tc +
      correlatedStationaryPhase .negSame v x₁ x₂ tc = 2 * tc := by
    simp only [correlatedStationaryPhase_posSame, correlatedStationaryPhase_negSame]; ring
  have h2 : correlatedStationaryPhase .posOpp v x₁ x₂ tc +
      correlatedStationaryPhase .negOpp v x₁ x₂ tc = 2 * tc := by
    simp only [correlatedStationaryPhase_posOpp, correlatedStationaryPhase_negOpp]; ring
  refine ⟨h1, h2, fun htc heq ↦ htc (by linarith), fun htc heq ↦ ?_, fun hv hx heq ↦ ?_⟩
  · simp only [correlatedStationaryPhase_posSame] at heq
    have hdiv : (x₁ - x₂) / v + (x₂ - x₁) / v = 0 := by ring
    exact htc (by linarith)
  · simp only [correlatedStationaryPhase_posSame] at heq
    have hlin : x₂ - x₁ = x₁ - x₂ := (div_left_inj₀ hv).mp (add_left_cancel heq)
    exact hx (by linarith)

/-! ### 3. Single scattering interpretation and $(d, v)$ non-uniqueness -/

/-- Correlation time lag $t_c = d / v$ generated by single scattering at distance $d$ and
inter-source wave speed $v$. -/
noncomputable def singleScatterLag (d v : ℝ) : ℝ :=
  d / v

theorem singleScatterLag_def : singleScatterLag = fun d v ↦ d / v := by
  rfl

@[simp]
theorem singleScatterLag_apply (d v : ℝ) : singleScatterLag d v = d / v := by
  rfl

/-- Stacked cross-correlation $u_1^* u_2^{cs}(\omega) =
\alpha \sum_{t \in S} \|A(t)\|^2 e^{-i \omega \phi_{cc}^{cs}}$ for single scattering over
trigger-time sample set `S`. -/
noncomputable def singleScatterCrossCorr {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (α : ℂ) (ω φcs : ℝ) : ℂ :=
  α * (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (φcs : ℂ)))

theorem singleScatterCrossCorr_def {ι : Type*} :
    singleScatterCrossCorr (ι := ι) =
      fun (S : Finset ι) (A : ι → ℂ) (α : ℂ) (ω φcs : ℝ) ↦
        α * (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (φcs : ℂ))) := by
  rfl

@[simp]
theorem singleScatterCrossCorr_apply {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (α : ℂ) (ω φcs : ℝ) :
    singleScatterCrossCorr S A α ω φcs =
      α * (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (φcs : ℂ))) := by
  rfl

/-- Factorization of `singleScatterCrossCorr` into total energy $\sum_{t \in S} \|A(t)\|^2$,
scattering coefficient $\alpha$, and stationary phase factor $e^{-i \omega \phi_{cc}^{cs}}$. -/
theorem singleScatterCrossCorr_factor {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (α : ℂ) (ω φcs : ℝ) :
    singleScatterCrossCorr S A α ω φcs =
      α * ((∑ t ∈ S, ‖A t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (φcs : ℂ)) := by
  rw [singleScatterCrossCorr_apply, ← Finset.sum_mul, ← mul_assoc]
  congr 2; push_cast; rfl

/-- Precursory vs. post-ballistic arrival regimes for single scattering ($t_c = d / v$, $v > 0$,
$d > 0$):
- Precursory: on `negSame`, if $d < 2 (x_2 - x_1)$, then
  $|d / v - (x_2 - x_1) / v| < (x_2 - x_1) / v$ (arrives strictly prior to the ballistic wave).
- Post-ballistic: on `posSame`, $d / v + (x_2 - x_1) / v > (x_2 - x_1) / v$, and on `negSame`
  when $d > 2 (x_2 - x_1)$, $|d / v - (x_2 - x_1) / v| > (x_2 - x_1) / v$. -/
theorem singleScatter_precursory_and_post_ballistic {d v x₁ x₂ : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (d < 2 * (x₂ - x₁) →
      |correlatedStationaryPhase .negSame v x₁ x₂ (singleScatterLag d v)| < (x₂ - x₁) / v) ∧
    (x₂ - x₁) / v < correlatedStationaryPhase .posSame v x₁ x₂ (singleScatterLag d v) ∧
    (2 * (x₂ - x₁) < d →
      (x₂ - x₁) / v < |correlatedStationaryPhase .negSame v x₁ x₂ (singleScatterLag d v)|) := by
  refine ⟨fun hd_lt ↦ ?_, ?_, fun hd_gt ↦ ?_⟩
  · rw [correlatedStationaryPhase_negSame, singleScatterLag_apply, ← sub_div,
      abs_div, abs_of_pos hv, div_lt_div_iff_of_pos_right hv, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [correlatedStationaryPhase_posSame, singleScatterLag_apply]
    linarith [div_pos hd hv]
  · rw [correlatedStationaryPhase_negSame, singleScatterLag_apply, ← sub_div,
      abs_div, abs_of_pos hv, div_lt_div_iff_of_pos_right hv]
    exact lt_of_lt_of_le (by linarith) (le_abs_self (d - (x₂ - x₁)))

/-- Geological non-uniqueness of single scattering: scaling $(d, v) \mapsto (c d, c v)$ by any
$c \neq 0$ leaves `singleScatterLag`, all four stationary phases, and `singleScatterCrossCorr`
identically unchanged while yielding distinct $(c d, c v) \neq (d, v)$ parameters whenever
$c \neq 1$ and $d \neq 0$. -/
theorem singleScatter_scale_nonuniqueness {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (α : ℂ) (ω v_rec x₁ x₂ d v c : ℝ) (hc : c ≠ 0) :
    singleScatterLag (c * d) (c * v) = singleScatterLag d v ∧
      (∀ b : CorrelatedAngleBranch,
        correlatedStationaryPhase b v_rec x₁ x₂ (singleScatterLag (c * d) (c * v)) =
          correlatedStationaryPhase b v_rec x₁ x₂ (singleScatterLag d v)) ∧
      (∀ b : CorrelatedAngleBranch,
        singleScatterCrossCorr S A α ω
            (correlatedStationaryPhase b v_rec x₁ x₂ (singleScatterLag (c * d) (c * v))) =
          singleScatterCrossCorr S A α ω
            (correlatedStationaryPhase b v_rec x₁ x₂ (singleScatterLag d v))) ∧
      (c ≠ 1 → d ≠ 0 → c * d ≠ d) := by
  have hlag : singleScatterLag (c * d) (c * v) = singleScatterLag d v := by
    simp [singleScatterLag_apply, mul_div_mul_left d v hc]
  refine ⟨hlag, fun b ↦ by rw [hlag], fun b ↦ by rw [hlag], fun hc1 hd hcd ↦ ?_⟩
  exact hc1 (mul_right_cancel₀ hd (by linarith))

/-! ### 4. Multiple scatterings between two strong interfaces -/

/-- Correlated trigger lag $t_c(n) = (2 n + 1) d / v$ for $n$-th order multiple scattering
($n \in \mathbb{N}$) between two interfaces separated by distance $d$ at wave speed $v$. -/
noncomputable def multiScatterLag (d v : ℝ) (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 1) * (d / v)

theorem multiScatterLag_def :
    multiScatterLag = fun (d v : ℝ) (n : ℕ) ↦ (2 * (n : ℝ) + 1) * (d / v) := by
  rfl

@[simp]
theorem multiScatterLag_apply (d v : ℝ) (n : ℕ) :
    multiScatterLag d v n = (2 * (n : ℝ) + 1) * (d / v) := by
  rfl

/-- At $n = 0$, `multiScatterLag` reduces to `singleScatterLag`. -/
theorem multiScatterLag_zero (d v : ℝ) :
    multiScatterLag d v 0 = singleScatterLag d v := by
  simp [multiScatterLag_apply, singleScatterLag_apply]

/-- Decomposition of the $n$-th multiple-scattering stationary phase into an $n$-independent
initial offset plus $n$ round-trip increments $2 d / v$ on `negSame` and `posSame`. -/
theorem multiScatter_phase_decomposition (d v x₁ x₂ : ℝ) (n : ℕ) :
    correlatedStationaryPhase .negSame v x₁ x₂ (multiScatterLag d v n) =
        (d / v - (x₂ - x₁) / v) + (n : ℝ) * (2 * d / v) ∧
      correlatedStationaryPhase .posSame v x₁ x₂ (multiScatterLag d v n) =
        (d / v + (x₂ - x₁) / v) + (n : ℝ) * (2 * d / v) := by
  constructor <;>
    · simp only [correlatedStationaryPhase_negSame, correlatedStationaryPhase_posSame,
        multiScatterLag_apply]
      ring

/-- Order-independent phase-shift factor $C = \exp(-i \omega (d / v - (x_2 - x_1) / v))$. -/
noncomputable def multiScatterPhaseShift (ω d v x₁ x₂ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ω : ℂ) * ((d / v - (x₂ - x₁) / v : ℝ) : ℂ))

theorem multiScatterPhaseShift_def :
    multiScatterPhaseShift = fun (ω d v x₁ x₂ : ℝ) ↦
      Complex.exp (-Complex.I * (ω : ℂ) * ((d / v - (x₂ - x₁) / v : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem multiScatterPhaseShift_apply (ω d v x₁ x₂ : ℝ) :
    multiScatterPhaseShift ω d v x₁ x₂ =
      Complex.exp (-Complex.I * (ω : ℂ) * ((d / v - (x₂ - x₁) / v : ℝ) : ℂ)) := by
  rfl

/-- Exponential factorization of the $n$-th order phase factor into `multiScatterPhaseShift`
times the $n$-th round-trip harmonic $\exp(-i \omega n (2 d / v))$. -/
theorem multiScatter_exp_factorization (ω d v x₁ x₂ : ℝ) (n : ℕ) :
    Complex.exp (-Complex.I * (ω : ℂ) *
        (correlatedStationaryPhase .negSame v x₁ x₂ (multiScatterLag d v n) : ℂ)) =
      multiScatterPhaseShift ω d v x₁ x₂ *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * ((2 * d / v : ℝ) : ℂ)) := by
  rw [(multiScatter_phase_decomposition d v x₁ x₂ n).1, multiScatterPhaseShift_apply,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Unit-modulus round-trip propagator $z = \exp(i s \omega (2 d / v))$ for sign
$s \in \mathbb{R}$ ($s = \pm 1$). -/
noncomputable def multiScatterRoundTripFactor (s ω d v : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ) * ((2 * d / v : ℝ) : ℂ))

theorem multiScatterRoundTripFactor_def :
    multiScatterRoundTripFactor = fun (s ω d v : ℝ) ↦
      Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ) * ((2 * d / v : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem multiScatterRoundTripFactor_apply (s ω d v : ℝ) :
    multiScatterRoundTripFactor s ω d v =
      Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ) * ((2 * d / v : ℝ) : ℂ)) := by
  rfl

/-- `multiScatterRoundTripFactor` has unit modulus, and its $n$-th power equals
$\exp(i s \omega n (2 d / v))$. -/
theorem norm_and_pow_multiScatterRoundTripFactor (s ω d v : ℝ) (n : ℕ) :
    ‖multiScatterRoundTripFactor s ω d v‖ = 1 ∧
      multiScatterRoundTripFactor s ω d v ^ n =
        Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ) * (n : ℂ) * ((2 * d / v : ℝ) : ℂ)) := by
  constructor
  · rw [multiScatterRoundTripFactor_apply]
    have heq : Complex.I * (s : ℂ) * (ω : ℂ) * ((2 * d / v : ℝ) : ℂ) =
        ((s * ω * (2 * d / v) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [multiScatterRoundTripFactor_apply, ← Complex.exp_nat_mul]
    congr 1; ring

/-- $k$-th term (scattering order $m = k + 1 \ge 1$) of the exact reverberation series
$\sum_{m=1}^{\infty} \frac{r^m}{1 - r^{2 m}} z^m$. -/
noncomputable def multiScatterExactTerm (r z : ℂ) (k : ℕ) : ℂ :=
  (r ^ (k + 1) / (1 - r ^ (2 * (k + 1)))) * z ^ (k + 1)

theorem multiScatterExactTerm_def :
    multiScatterExactTerm = fun (r z : ℂ) (k : ℕ) ↦
      (r ^ (k + 1) / (1 - r ^ (2 * (k + 1)))) * z ^ (k + 1) := by
  rfl

@[simp]
theorem multiScatterExactTerm_apply (r z : ℂ) (k : ℕ) :
    multiScatterExactTerm r z k =
      (r ^ (k + 1) / (1 - r ^ (2 * (k + 1)))) * z ^ (k + 1) := by
  rfl

/-- Exact infinite multiple-scattering series
$\sum_{m=1}^{\infty} \frac{r^m}{1 - r^{2 m}} z^m$. -/
noncomputable def multiScatterExactSeries (r z : ℂ) : ℂ :=
  ∑' k : ℕ, multiScatterExactTerm r z k

theorem multiScatterExactSeries_def :
    multiScatterExactSeries = fun (r z : ℂ) ↦ ∑' k : ℕ, multiScatterExactTerm r z k := by
  rfl

@[simp]
theorem multiScatterExactSeries_apply (r z : ℂ) :
    multiScatterExactSeries r z = ∑' k : ℕ, multiScatterExactTerm r z k := by
  rfl

/-- $k$-th term ($m = k + 1 \ge 1$) of the simplified geometric multiple-scattering series
$\sum_{m=1}^{\infty} r^m z^m$. -/
noncomputable def multiScatterSimpTerm (r z : ℂ) (k : ℕ) : ℂ :=
  r ^ (k + 1) * z ^ (k + 1)

theorem multiScatterSimpTerm_def :
    multiScatterSimpTerm = fun (r z : ℂ) (k : ℕ) ↦ r ^ (k + 1) * z ^ (k + 1) := by
  rfl

@[simp]
theorem multiScatterSimpTerm_apply (r z : ℂ) (k : ℕ) :
    multiScatterSimpTerm r z k = r ^ (k + 1) * z ^ (k + 1) := by
  rfl

/-- Simplified geometric multiple-scattering series $\sum_{m=1}^{\infty} r^m z^m$ for weak
interface scattering $|\alpha_1 \alpha_2| \ll 1$. -/
noncomputable def multiScatterSimpSeries (r z : ℂ) : ℂ :=
  ∑' k : ℕ, multiScatterSimpTerm r z k

theorem multiScatterSimpSeries_def :
    multiScatterSimpSeries = fun (r z : ℂ) ↦ ∑' k : ℕ, multiScatterSimpTerm r z k := by
  rfl

@[simp]
theorem multiScatterSimpSeries_apply (r z : ℂ) :
    multiScatterSimpSeries r z = ∑' k : ℕ, multiScatterSimpTerm r z k := by
  rfl

/-- Exact stacked cross-correlation $u_1^* u_2^{cs}(\omega)$ for multiple scatterings over a
finite trigger-time sample set `S`. -/
noncomputable def multiScatterCrossCorr {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (C α₁ α₂ : ℂ) (s ω d v : ℝ) : ℂ :=
  (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) * C *
    multiScatterExactSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v)

theorem multiScatterCrossCorr_def {ι : Type*} :
    multiScatterCrossCorr (ι := ι) =
      fun (S : Finset ι) (A : ι → ℂ) (C α₁ α₂ : ℂ) (s ω d v : ℝ) ↦
        (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) * C *
          multiScatterExactSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v) := by
  rfl

@[simp]
theorem multiScatterCrossCorr_apply {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (C α₁ α₂ : ℂ) (s ω d v : ℝ) :
    multiScatterCrossCorr S A C α₁ α₂ s ω d v =
      (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) * C *
        multiScatterExactSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v) := by
  rfl

/-- Simplified stacked cross-correlation $u_1^* u_2^{cs}(\omega)$ for multiple scatterings over
trigger-time sample set `S`. -/
noncomputable def multiScatterSimpCrossCorr {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (C α₁ α₂ : ℂ) (s ω d v : ℝ) : ℂ :=
  (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) * C *
    multiScatterSimpSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v)

theorem multiScatterSimpCrossCorr_def {ι : Type*} :
    multiScatterSimpCrossCorr (ι := ι) =
      fun (S : Finset ι) (A : ι → ℂ) (C α₁ α₂ : ℂ) (s ω d v : ℝ) ↦
        (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) * C *
          multiScatterSimpSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v) := by
  rfl

@[simp]
theorem multiScatterSimpCrossCorr_apply {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (C α₁ α₂ : ℂ) (s ω d v : ℝ) :
    multiScatterSimpCrossCorr S A C α₁ α₂ s ω d v =
      (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) * C *
        multiScatterSimpSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v) := by
  rfl

private lemma one_sub_norm_pow_two_mul_pos {r : ℂ} (hr : ‖r‖ < 1) (k : ℕ) :
    0 < 1 - ‖r‖ ^ 2 ∧ 1 - ‖r‖ ^ 2 ≤ ‖1 - r ^ (2 * (k + 1))‖ ∧ 1 - r ^ (2 * (k + 1)) ≠ 0 := by
  have hr_nonneg : 0 ≤ ‖r‖ := norm_nonneg r
  have hr2_lt : ‖r‖ ^ 2 < 1 := by nlinarith
  have hpow_le : ‖r‖ ^ (2 * (k + 1)) ≤ ‖r‖ ^ 2 :=
    pow_le_pow_of_le_one hr_nonneg hr.le (by omega)
  have hrev : 1 - ‖r ^ (2 * (k + 1))‖ ≤ ‖(1 : ℂ) - r ^ (2 * (k + 1))‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (r ^ (2 * (k + 1)))
  rw [norm_pow] at hrev
  refine ⟨by linarith, by linarith, fun hzero ↦ ?_⟩
  rw [hzero, norm_zero] at hrev
  linarith

/-- Summability and closed-form evaluation $\sum_{m=1}^{\infty} r^m z^m = r z / (1 - r z)$
of the simplified geometric multiple-scattering series whenever $\|r z\| < 1$. -/
theorem summable_and_closed_form_multiScatterSimpSeries {r z : ℂ} (hrz : ‖r * z‖ < 1) :
    Summable (multiScatterSimpTerm r z) ∧
      multiScatterSimpSeries r z = r * z / (1 - r * z) := by
  have hcongr : multiScatterSimpTerm r z = fun k : ℕ ↦ (r * z) * (r * z) ^ k := by
    ext k; rw [multiScatterSimpTerm_apply, ← mul_pow, pow_succ']
  refine ⟨?_, ?_⟩
  · rw [hcongr]
    exact (summable_geometric_of_norm_lt_one hrz).mul_left (r * z)
  · rw [multiScatterSimpSeries_apply, hcongr, tsum_mul_left,
      tsum_geometric_of_norm_lt_one hrz, div_eq_mul_inv]

/-- Closed-form evaluation of `multiScatterSimpSeries` for the physical round-trip propagator
$z = \exp(i s \omega (2 d / v))$ whenever $\|\alpha_1 \alpha_2\| < 1$. -/
theorem multiScatterSimpSeries_roundTrip_eq {α₁ α₂ : ℂ} (hα : ‖α₁ * α₂‖ < 1)
    (s ω d v : ℝ) :
    multiScatterSimpSeries (α₁ * α₂) (multiScatterRoundTripFactor s ω d v) =
      (α₁ * α₂) * multiScatterRoundTripFactor s ω d v /
        (1 - (α₁ * α₂) * multiScatterRoundTripFactor s ω d v) := by
  refine (summable_and_closed_form_multiScatterSimpSeries ?_).2
  rw [norm_mul, (norm_and_pow_multiScatterRoundTripFactor s ω d v 0).1, mul_one]
  exact hα

/-- Summability of the exact multiple-scattering reverberation series whenever $\|r\| < 1$ and
$\|z\| \le 1$. -/
theorem summable_multiScatterExactTerm {r z : ℂ} (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    Summable (multiScatterExactTerm r z) := by
  obtain ⟨hpos, _, _⟩ := one_sub_norm_pow_two_mul_pos hr 0
  have hmaj : Summable (fun k : ℕ ↦ (‖r‖ / (1 - ‖r‖ ^ 2)) * ‖r‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left (‖r‖ / (1 - ‖r‖ ^ 2))
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  obtain ⟨_, hden, _⟩ := one_sub_norm_pow_two_mul_pos hr k
  rw [multiScatterExactTerm_apply, norm_mul, norm_div, norm_pow, norm_pow]
  have hz_pow : ‖z‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have hdiv_le : ‖r‖ ^ (k + 1) / ‖1 - r ^ (2 * (k + 1))‖ ≤ ‖r‖ ^ (k + 1) / (1 - ‖r‖ ^ 2) :=
    div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg r) _) hpos hden
  have hnonneg : 0 ≤ ‖r‖ ^ (k + 1) / ‖1 - r ^ (2 * (k + 1))‖ :=
    div_nonneg (pow_nonneg (norm_nonneg r) _) (norm_nonneg _)
  calc
    ‖r‖ ^ (k + 1) / ‖1 - r ^ (2 * (k + 1))‖ * ‖z‖ ^ (k + 1)
      ≤ ‖r‖ ^ (k + 1) / ‖1 - r ^ (2 * (k + 1))‖ * 1 :=
        mul_le_mul_of_nonneg_left hz_pow hnonneg
    _ = ‖r‖ ^ (k + 1) / ‖1 - r ^ (2 * (k + 1))‖ := mul_one _
    _ ≤ ‖r‖ ^ (k + 1) / (1 - ‖r‖ ^ 2) := hdiv_le
    _ = ‖r‖ / (1 - ‖r‖ ^ 2) * ‖r‖ ^ k := by rw [pow_succ']; ring

/-- Quantitative $O(\|r\|^3)$ remainder bound justifying the weak-scattering simplification: for
$\|r\| < 1$ and $\|z\| \le 1$,
$\|\mathrm{multiScatterExactSeries}(r, z) - \mathrm{multiScatterSimpSeries}(r, z)\|
  \le \frac{\|r\|^3}{(1 - \|r\|^2)(1 - \|r\|^3)}$. -/
theorem norm_multiScatterExactSeries_sub_simpSeries_le {r z : ℂ}
    (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖multiScatterExactSeries r z - multiScatterSimpSeries r z‖ ≤
      ‖r‖ ^ 3 / ((1 - ‖r‖ ^ 2) * (1 - ‖r‖ ^ 3)) := by
  have hr_nonneg : 0 ≤ ‖r‖ := norm_nonneg r
  have hr3_nonneg : 0 ≤ ‖r‖ ^ 3 := pow_nonneg hr_nonneg 3
  have hr3_lt : ‖r‖ ^ 3 < 1 := by
    have hle : ‖r‖ ^ 3 ≤ ‖r‖ ^ 1 := pow_le_pow_of_le_one hr_nonneg hr.le (by decide)
    linarith [pow_one ‖r‖]
  obtain ⟨hpos2, _, _⟩ := one_sub_norm_pow_two_mul_pos hr 0
  have hsum_exact := summable_multiScatterExactTerm hr hz
  have hrz : ‖r * z‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr_nonneg hz) hr
  have hsum_simp := (summable_and_closed_form_multiScatterSimpSeries hrz).1
  rw [multiScatterExactSeries_apply, multiScatterSimpSeries_apply,
    ← Summable.tsum_sub hsum_exact hsum_simp]
  have hmaj : Summable (fun k : ℕ ↦ (‖r‖ ^ 3 / (1 - ‖r‖ ^ 2)) * (‖r‖ ^ 3) ^ k) :=
    (summable_geometric_of_lt_one hr3_nonneg hr3_lt).mul_left (‖r‖ ^ 3 / (1 - ‖r‖ ^ 2))
  have hterm_bound : ∀ k : ℕ,
      ‖multiScatterExactTerm r z k - multiScatterSimpTerm r z k‖ ≤
        (‖r‖ ^ 3 / (1 - ‖r‖ ^ 2)) * (‖r‖ ^ 3) ^ k := fun k ↦ by
    obtain ⟨_, hden, hne⟩ := one_sub_norm_pow_two_mul_pos hr k
    have hsub : multiScatterExactTerm r z k - multiScatterSimpTerm r z k =
        (r ^ (3 * (k + 1)) / (1 - r ^ (2 * (k + 1)))) * z ^ (k + 1) := by
      rw [multiScatterExactTerm_apply, multiScatterSimpTerm_apply]
      have hpow : r ^ (3 * (k + 1)) = r ^ (k + 1) * r ^ (2 * (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [hne]; ring
    rw [hsub, norm_mul, norm_div, norm_pow, norm_pow]
    have hz_pow : ‖z‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    have hpow3 : ‖r‖ ^ (3 * (k + 1)) = ‖r‖ ^ 3 * (‖r‖ ^ 3) ^ k := by rw [pow_mul, pow_succ']
    calc
      ‖r‖ ^ (3 * (k + 1)) / ‖1 - r ^ (2 * (k + 1))‖ * ‖z‖ ^ (k + 1)
        ≤ ‖r‖ ^ (3 * (k + 1)) / ‖1 - r ^ (2 * (k + 1))‖ * 1 :=
          mul_le_mul_of_nonneg_left hz_pow
            (div_nonneg (pow_nonneg hr_nonneg _) (norm_nonneg _))
      _ = ‖r‖ ^ (3 * (k + 1)) / ‖1 - r ^ (2 * (k + 1))‖ := mul_one _
      _ ≤ ‖r‖ ^ (3 * (k + 1)) / (1 - ‖r‖ ^ 2) :=
          div_le_div_of_nonneg_left (pow_nonneg hr_nonneg _) hpos2 hden
      _ = (‖r‖ ^ 3 / (1 - ‖r‖ ^ 2)) * (‖r‖ ^ 3) ^ k := by rw [hpow3, div_mul_eq_mul_div]
  have hnorm_sum :
      Summable (fun k : ℕ ↦ ‖multiScatterExactTerm r z k - multiScatterSimpTerm r z k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hmaj
  calc
    ‖∑' k : ℕ, (multiScatterExactTerm r z k - multiScatterSimpTerm r z k)‖
      ≤ ∑' k : ℕ, (‖r‖ ^ 3 / (1 - ‖r‖ ^ 2)) * (‖r‖ ^ 3) ^ k :=
        (norm_tsum_le_tsum_norm hnorm_sum).trans
          (Summable.tsum_le_tsum hterm_bound hnorm_sum hmaj)
    _ = (‖r‖ ^ 3 / (1 - ‖r‖ ^ 2)) * (1 - ‖r‖ ^ 3)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr3_nonneg hr3_lt]
    _ = ‖r‖ ^ 3 / ((1 - ‖r‖ ^ 2) * (1 - ‖r‖ ^ 3)) := by
        rw [← div_eq_mul_inv, div_div]

/-- Stacked cross-correlation approximation error bound between `multiScatterCrossCorr` and
`multiScatterSimpCrossCorr` for $\|\alpha_1 \alpha_2\| < 1$. -/
theorem norm_multiScatterCrossCorr_sub_simp_le {ι : Type*} (S : Finset ι) (A : ι → ℂ)
    (C α₁ α₂ : ℂ) (hα : ‖α₁ * α₂‖ < 1) (s ω d v : ℝ) :
    ‖multiScatterCrossCorr S A C α₁ α₂ s ω d v -
        multiScatterSimpCrossCorr S A C α₁ α₂ s ω d v‖ ≤
      (∑ t ∈ S, ‖A t‖ ^ 2) * ‖C‖ *
        (‖α₁ * α₂‖ ^ 3 / ((1 - ‖α₁ * α₂‖ ^ 2) * (1 - ‖α₁ * α₂‖ ^ 3))) := by
  rw [multiScatterCrossCorr_apply, multiScatterSimpCrossCorr_apply, ← mul_sub,
    norm_mul, norm_mul]
  have hsum_eq : ‖(∑ t ∈ S, (‖A t‖ ^ 2 : ℂ))‖ = ∑ t ∈ S, ‖A t‖ ^ 2 := by
    have hcast : (∑ t ∈ S, (‖A t‖ ^ 2 : ℂ)) = ((∑ t ∈ S, ‖A t‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hsum_eq]
  have hz : ‖multiScatterRoundTripFactor s ω d v‖ ≤ 1 := by
    rw [(norm_and_pow_multiScatterRoundTripFactor s ω d v 0).1]
  exact mul_le_mul_of_nonneg_left (norm_multiScatterExactSeries_sub_simpSeries_le hα hz)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg C))

/-- Dominant resonance frequency $f_c = v / (2 d)$ of the multiple-scattering reverberation
series between two strong interfaces at separation $d$ and wave speed $v$. -/
noncomputable def resonanceFreq (v d : ℝ) : ℝ :=
  v / (2 * d)

theorem resonanceFreq_def : resonanceFreq = fun (v d : ℝ) ↦ v / (2 * d) := by
  rfl

@[simp]
theorem resonanceFreq_apply (v d : ℝ) : resonanceFreq v d = v / (2 * d) := by
  rfl

/-- Period and constructive-interference properties of `resonanceFreq`: for $v \neq 0$ and
$d \neq 0$, $1 / f_c = 2 d / v = t_c(n + 1) - t_c(n)$, and at harmonic angular frequencies
$\omega = 2 \pi m f_c$ ($m \in \mathbb{Z}$) the round-trip phase factor equals $1$. -/
theorem resonanceFreq_period_and_constructive_phase {v d : ℝ} (hv : v ≠ 0) (hd : d ≠ 0) :
    1 / resonanceFreq v d = 2 * d / v ∧
      (∀ n : ℕ, multiScatterLag d v (n + 1) - multiScatterLag d v n = 1 / resonanceFreq v d) ∧
      (∀ m : ℤ,
        multiScatterRoundTripFactor 1 (2 * Real.pi * (m : ℝ) * resonanceFreq v d) d v = 1) := by
  have hperiod : 1 / resonanceFreq v d = 2 * d / v := by
    rw [resonanceFreq_apply, one_div_div]
  refine ⟨hperiod, fun n ↦ ?_, fun m ↦ ?_⟩
  · rw [hperiod, multiScatterLag_apply, multiScatterLag_apply]
    push_cast; ring
  · rw [multiScatterRoundTripFactor_apply, resonanceFreq_apply]
    have hreal : (2 * Real.pi * (m : ℝ) * (v / (2 * d))) * (2 * d / v) =
        (m : ℝ) * (2 * Real.pi) := by field_simp [hv, hd]
    have hexp :
        Complex.I * ((1 : ℝ) : ℂ) * ((2 * Real.pi * (m : ℝ) * (v / (2 * d)) : ℝ) : ℂ) *
            ((2 * d / v : ℝ) : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc
        Complex.I * ((1 : ℝ) : ℂ) * ((2 * Real.pi * (m : ℝ) * (v / (2 * d)) : ℝ) : ℂ) *
            ((2 * d / v : ℝ) : ℂ)
          = Complex.I *
              (((2 * Real.pi * (m : ℝ) * (v / (2 * d))) * (2 * d / v) : ℝ) : ℂ) := by
              push_cast; ring
        _ = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hreal]
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I m

end Papers.arxiv_2403_07167
