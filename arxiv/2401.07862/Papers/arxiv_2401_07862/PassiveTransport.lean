module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.PassiveObserver
public import Papers.arxiv_2401_07862.PassiveIdentifier
public import Papers.arxiv_2401_07862.NeuralOperatorApprox

import Papers.arxiv_2401_07862.LyapunovTargetSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Passive-Identifier Transport, Sliding-Window $L^1$, and Stability Constants

Formalizes Section 6 Part B–C constants, exact-kernel transport, direct characteristic ISS error
bound, and the sliding-window $L^1$ lemma of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`):

1. Spatial supremum norm `sup01` and explicit global stability constants (`passiveL2Bar`,
   `passiveL1BarMax`, `passiveL1Bar`, `passiveGlobalRPaper`, `passiveGlobalR`,
   `passiveGlobalRho`).
2. Exact-kernel transport (`passive_exact_backstepping_transport`) and direct characteristic
   integrating-factor error ISS bound (`passive_error_hat_transport_bound`).
3. Fubini–Tonelli sliding-window $L^1$ lemma (`integrableOn_Ici_slidingIntegral`).

## Main declarations

- `Papers.arxiv_2401_07862.sup01`, `Papers.arxiv_2401_07862.passiveL2Bar`,
  `Papers.arxiv_2401_07862.passiveL1BarMax`, `Papers.arxiv_2401_07862.passiveL1Bar`,
  `Papers.arxiv_2401_07862.passiveGlobalRPaper`, `Papers.arxiv_2401_07862.passiveGlobalR`,
  `Papers.arxiv_2401_07862.passiveGlobalRho`
- `Papers.arxiv_2401_07862.continuousOn_ut_of_pde`
- `Papers.arxiv_2401_07862.passive_exact_backstepping_transport`,
  `Papers.arxiv_2401_07862.passive_error_hat_transport_bound`,
  `Papers.arxiv_2401_07862.integrableOn_Ici_slidingIntegral`

## Source correspondence

- Section 6, lines 1035–1184 (`\label{eq:alpha_def}`–`\label{eq:alpha_1_def}`,
  `\label{eq:e_infty_bound}`–`\label{eq:u0_alpha_bound}`, `arXiv:2401.07862v1`).

## Formalization notes

- `\label{eq-Rbound}` (line 1180) defines `passiveGlobalRPaper` without the initial
  Lyapunov-to-norm factor $M_0(B, \gamma) := \max(2/\gamma, 4 + e^3(1 + B e^B)^2)$ from
  `\label{eq:V3_upper_bound}` (line 1173); `passiveGlobalR` restores $M_0$.
- `\label{eq-l1bar}` (lines 1129, 1135) uses `max` instead of `+`; `passiveL1Bar` sums both
  terms (`≤ 2 * passiveL1BarMax`).
- `\label{eq:l_2_bound}` (line 1130) writes $\|l_2\|_2$ for $\|l_2\|_1$.
- `\label{eq:e_infty_bound}` (line 1088) writes $u(0, t)$ inside the maximum over $s \in
  [t - 1, t]$ instead of $u(0, s)$ and includes an unnecessary factor $e^{1 + \mu}$.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 1. Spatial Supremum Norm and Global Stability Constants -/

section Definitions

/-- Spatial supremum norm $\|f\|_\infty = \sup_{x \in [0, 1]} |f(x)|$ on $[0, 1]$. -/
noncomputable def sup01 (f : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1)
/-- Definitional equation for `sup01`. -/
theorem sup01_def (f : ℝ → ℝ) : sup01 f = sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) := by rfl
/-- Pointwise evaluation equation for `sup01`. -/
@[simp] theorem sup01_apply (f : ℝ → ℝ) :
    sup01 f = sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) := by rfl

/-- Nonnegativity of `sup01`. -/
theorem sup01_nonneg (f : ℝ → ℝ) : 0 ≤ sup01 f := by
  rw [sup01_apply]; by_cases h : BddAbove ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1)
  · exact (abs_nonneg (f 0)).trans (le_csSup h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove h]

/-- Pointwise bound $|f(x)| \le \mathrm{sup01}\,f$ for continuous $f$ on $[0, 1]$. -/
theorem abs_le_sup01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |f x| ≤ sup01 f := by
  rw [sup01_apply]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Upper bound on `sup01 f` from a uniform pointwise bound on $[0, 1]$. -/
theorem sup01_le_of_bdd {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    sup01 f ≤ M := by
  rw [sup01_apply]
  exact csSup_le ⟨|f 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hf x hx

/-- Congruence of `sup01` on $[0, 1]$. -/
theorem sup01_congr_Icc {f₁ f₂ : ℝ → ℝ} (hf : EqOn f₁ f₂ (Icc (0 : ℝ) 1)) :
    sup01 f₁ = sup01 f₂ := by
  rw [sup01_apply, sup01_apply]; congr 1; ext y; simp only [mem_image]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp [hf hx]⟩

/-- Triangle inequality for `sup01` on continuous functions. -/
theorem sup01_add_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) : sup01 (f + g) ≤ sup01 f + sup01 g :=
  sup01_le_of_bdd fun x hx ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_sup01 hf hx) (abs_le_sup01 hg hx))

/-- Subtraction triangle inequality for `sup01` on continuous functions. -/
theorem sup01_sub_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) : sup01 (fun x ↦ f x - g x) ≤ sup01 f + sup01 g :=
  sup01_le_of_bdd fun x hx ↦
    (abs_sub (f x) (g x)).trans (add_le_add (abs_le_sup01 hf hx) (abs_le_sup01 hg hx))

/-- $L^2([0, 1])$ norm is dominated by `sup01` for continuous functions on $[0, 1]$. -/
theorem l2Norm01_le_sup01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    l2Norm01 f ≤ sup01 f :=
  l2Norm01_le_of_bdd (sup01_nonneg f) (hf.aestronglyMeasurable measurableSet_Icc)
    fun _ hx ↦ abs_le_sup01 hf hx

/-- Continuity on $[0, \infty)$ of $t \mapsto \mathrm{sup01}(f(\cdot, t))$. -/
theorem continuousOn_sup01_Ici {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContinuousOn (fun t ↦ sup01 (fun x ↦ f x t)) (Ici (0 : ℝ)) := by
  intro t₀ ht₀; set T : ℝ := t₀ + 1
  have hunif := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc.prod
    isCompact_Icc).uniformContinuousOn_of_continuous (hf.mono (Set.prod_mono Subset.rfl
      (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0))))
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht hdist ↦ ?_⟩
  have hts : t ∈ Icc (0 : ℝ) T :=
    ⟨ht, by rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2, min_le_right δ 1]⟩
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |f x t - f x t₀| < ε / 2 := fun x hx ↦ by
    simpa [Real.dist_eq, Function.uncurry] using hδ_unif (x, t) ⟨hx, hts⟩
      (x, t₀) ⟨hx, ht₀, by dsimp [T]; linarith⟩
      (by simpa [Prod.dist_eq] using hdist.trans_le (min_le_left δ 1))
  have h1 : sup01 (fun x ↦ f x t) ≤ sup01 (fun x ↦ f x t₀) + ε / 2 := sup01_le_of_bdd fun x hx ↦
    by linarith [abs_sub_abs_le_abs_sub (f x t) (f x t₀), hpt x hx,
      abs_le_sup01 (intervalIntegral.continuousOn_slice_left hf ht₀) hx]
  have h2 : sup01 (fun x ↦ f x t₀) ≤ sup01 (fun x ↦ f x t) + ε / 2 := sup01_le_of_bdd fun x hx ↦
    by have ht' := abs_sub_abs_le_abs_sub (f x t₀) (f x t); rw [abs_sub_comm] at ht'
       linarith [hpt x hx, abs_le_sup01 (intervalIntegral.continuousOn_slice_left hf ht) hx]
  rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

/-- Explicit coefficient $\bar{l}_2(B) := 1 + e^3 (1 + B e^B)^2$. -/
noncomputable def passiveL2Bar (B : ℝ) : ℝ := 1 + Real.exp 3 * (1 + B * Real.exp B) ^ 2
/-- Definitional equation for `passiveL2Bar`. -/
theorem passiveL2Bar_def (B : ℝ) :
    passiveL2Bar B = 1 + Real.exp 3 * (1 + B * Real.exp B) ^ 2 := by rfl
/-- Pointwise evaluation equation for `passiveL2Bar`. -/
@[simp] theorem passiveL2Bar_apply (B : ℝ) :
    passiveL2Bar B = 1 + Real.exp 3 * (1 + B * Real.exp B) ^ 2 := by rfl
/-- Lower bound $1 \le \mathrm{passiveL2Bar}\,B$. -/
theorem one_le_passiveL2Bar (B : ℝ) : 1 ≤ passiveL2Bar B := by
  rw [passiveL2Bar_apply]; exact le_add_of_nonneg_right (by positivity)
/-- Strict positivity of `passiveL2Bar B`. -/
theorem passiveL2Bar_pos (B : ℝ) : 0 < passiveL2Bar B :=
  zero_lt_one.trans_le (one_le_passiveL2Bar B)

/-- Paper `max`-form coefficient $\bar{l}_{1,\max}(B, \gamma, \gamma_0)$. -/
noncomputable def passiveL1BarMax (B γ γ₀ : ℝ) : ℝ :=
  max ((1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6)
    (γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
      (2 * γ₀))
/-- Definitional equation for `passiveL1BarMax`. -/
theorem passiveL1BarMax_def (B γ γ₀ : ℝ) :
    passiveL1BarMax B γ γ₀ = max ((1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6)
      (γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
        (2 * γ₀)) := by rfl
/-- Pointwise evaluation equation for `passiveL1BarMax`. -/
@[simp] theorem passiveL1BarMax_apply (B γ γ₀ : ℝ) :
    passiveL1BarMax B γ γ₀ = max ((1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6)
      (γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
        (2 * γ₀)) := by rfl
/-- Strict positivity of `passiveL1BarMax B γ γ₀` for $B, \gamma, \gamma_0 > 0$. -/
theorem passiveL1BarMax_pos {B γ γ₀ : ℝ} (_hB : 0 < B) (_hγ : 0 < γ) (hγ₀ : 0 < γ₀) :
    0 < passiveL1BarMax B γ γ₀ := by
  rw [passiveL1BarMax_apply]; exact lt_max_of_lt_left (by positivity)

/-- Repaired sum coefficient $\bar{l}_1(B, \gamma, \gamma_0)$. -/
noncomputable def passiveL1Bar (B γ γ₀ : ℝ) : ℝ :=
  (1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6 +
    γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
      (2 * γ₀)
/-- Definitional equation for `passiveL1Bar`. -/
theorem passiveL1Bar_def (B γ γ₀ : ℝ) :
    passiveL1Bar B γ γ₀ = (1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6 +
      γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
        (2 * γ₀) := by rfl
/-- Pointwise evaluation equation for `passiveL1Bar`. -/
@[simp] theorem passiveL1Bar_apply (B γ γ₀ : ℝ) :
    passiveL1Bar B γ γ₀ = (1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6 +
      γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
        (2 * γ₀) := by rfl
/-- Strict positivity of `passiveL1Bar B γ γ₀` for $B, \gamma, \gamma_0 > 0$. -/
theorem passiveL1Bar_pos {B γ γ₀ : ℝ} (_hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) :
    0 < passiveL1Bar B γ γ₀ := by rw [passiveL1Bar_apply]; positivity
/-- Comparison $\mathrm{passiveL1Bar} \le 2\,\mathrm{passiveL1BarMax}$. -/
theorem passiveL1Bar_le_two_mul (B γ γ₀ : ℝ) :
    passiveL1Bar B γ γ₀ ≤ 2 * passiveL1BarMax B γ γ₀ := by
  rw [passiveL1Bar_apply, passiveL1BarMax_apply]
  rw [two_mul (max _ _)]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- Paper-stated prefactor $R_{\mathrm{paper}}(B, \gamma)$ (`\label{eq-Rbound}`, line 1180). -/
noncomputable def passiveGlobalRPaper (B γ : ℝ) : ℝ :=
  2 * passiveL2Bar B * max γ (4 * (1 + B) ^ 2)
/-- Definitional equation for `passiveGlobalRPaper`. -/
theorem passiveGlobalRPaper_def (B γ : ℝ) :
    passiveGlobalRPaper B γ = 2 * passiveL2Bar B * max γ (4 * (1 + B) ^ 2) := by rfl
/-- Pointwise evaluation equation for `passiveGlobalRPaper`. -/
@[simp] theorem passiveGlobalRPaper_apply (B γ : ℝ) :
    passiveGlobalRPaper B γ =
      2 * (1 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) * max γ (4 * (1 + B) ^ 2) := by
  rw [passiveGlobalRPaper_def, passiveL2Bar_def]
/-- Strict positivity of `passiveGlobalRPaper B γ` for $\gamma > 0$. -/
theorem passiveGlobalRPaper_pos {B γ : ℝ} (hγ : 0 < γ) : 0 < passiveGlobalRPaper B γ := by
  rw [passiveGlobalRPaper_def]
  exact mul_pos (mul_pos two_pos (passiveL2Bar_pos B)) (lt_max_of_lt_left hγ)

/-- Repaired global stability prefactor $R(B, \gamma)$ restoring $M_0(B, \gamma)$ from
`\label{eq:V3_upper_bound}` (lines 1173, 1180). -/
noncomputable def passiveGlobalR (B γ : ℝ) : ℝ :=
  2 * passiveL2Bar B * max γ (4 * (1 + B) ^ 2) *
    max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2)
/-- Definitional equation for `passiveGlobalR`. -/
theorem passiveGlobalR_def (B γ : ℝ) :
    passiveGlobalR B γ = 2 * passiveL2Bar B * max γ (4 * (1 + B) ^ 2) *
      max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) := by rfl
/-- Pointwise evaluation equation for `passiveGlobalR`. -/
@[simp] theorem passiveGlobalR_apply (B γ : ℝ) :
    passiveGlobalR B γ =
      2 * (1 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) * max γ (4 * (1 + B) ^ 2) *
        max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) := by
  rw [passiveGlobalR_def, passiveL2Bar_def]
/-- Factorization relating repaired `passiveGlobalR` to `passiveGlobalRPaper`. -/
theorem passiveGlobalR_eq_mul (B γ : ℝ) :
    passiveGlobalR B γ = passiveGlobalRPaper B γ *
      max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) := by rfl
/-- Strict positivity of `passiveGlobalR B γ` for $\gamma > 0$. -/
theorem passiveGlobalR_pos {B γ : ℝ} (hγ : 0 < γ) : 0 < passiveGlobalR B γ := by
  rw [passiveGlobalR_eq_mul]
  exact mul_pos (passiveGlobalRPaper_pos hγ) (lt_max_of_lt_left (div_pos two_pos hγ))

/-- Repaired global stability exponent $\rho(B, \gamma, \gamma_0)$. -/
noncomputable def passiveGlobalRho (B γ γ₀ : ℝ) : ℝ :=
  passiveL1Bar B γ γ₀ * max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2)
/-- Definitional equation for `passiveGlobalRho`. -/
theorem passiveGlobalRho_def (B γ γ₀ : ℝ) :
    passiveGlobalRho B γ γ₀ =
      passiveL1Bar B γ γ₀ * max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) := by rfl
/-- Pointwise evaluation equation for `passiveGlobalRho`. -/
@[simp] theorem passiveGlobalRho_apply (B γ γ₀ : ℝ) :
    passiveGlobalRho B γ γ₀ = ((1 + B * Real.exp B) ^ 2 * γ₀ * Real.exp 6 +
        γ ^ 2 * Real.exp 3 * (1 + B) ^ 2 * (1 + B * Real.exp B * (2 + B * Real.exp B)) ^ 2 /
          (2 * γ₀)) *
        max (2 / γ) (4 + Real.exp 3 * (1 + B * Real.exp B) ^ 2) := by
  rw [passiveGlobalRho_def, passiveL1Bar_def]
/-- Strict positivity of `passiveGlobalRho B γ γ₀` for $B, \gamma, \gamma_0 > 0$. -/
theorem passiveGlobalRho_pos {B γ γ₀ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) :
    0 < passiveGlobalRho B γ γ₀ := by
  rw [passiveGlobalRho_def]
  exact mul_pos (passiveL1Bar_pos hB hγ hγ₀) (lt_max_of_lt_left (div_pos two_pos hγ))

end Definitions

/-! ### 2. Exact-Kernel Transport System and Integrating-Factor Error ISS Bound -/

section TransportAndErrorBounds

/-- Joint space-time continuity of $u_t$ on $[0, 1] \times [0, \infty)$ deduced from the plant
PDE $u_t(x, t) = u_x(x, t) + \beta(x) u(0, t)$. -/
theorem continuousOn_ut_of_pde {β : ℝ → ℝ} {u ut ux : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) :
    ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
  (hux.add ((hβ.comp continuousOn_fst
      fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦ hp.1).mul
    (hu.comp (continuousOn_const.prodMk continuousOn_snd)
      fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩))).congr
    fun p hp ↦ by simpa [Function.uncurry] using hpde p.1 hp.1 p.2 hp.2

/-- **Section 6 Part B Exact-Kernel Transport System** (`\label{eq:alpha_def}`–
`\label{eq:alpha_1_def}`, lines 1036–1044): $\alpha(x, t) = \mathcal{B}(u(\cdot, t),
\mathcal{K}(\beta))(x)$ satisfies $\alpha_t = \alpha_x$ with boundary trace $\alpha(1, t) =
\int_0^1 (\hat{k}(1 - y, t)\hat{u}(y, t) - \mathcal{K}(\beta)(1 - y) u(y, t))\,dy$. -/
theorem passive_exact_backstepping_transport
    {u ux ut uhat khat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hu_bc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t) :
    let k0 : ℝ → ℝ := exactKernelOp β
    let α : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) k0 x
    let αx : ℝ → ℝ → ℝ := fun x t ↦ ux x t - k0 x * α 0 t - halfLineConv k0 (fun y ↦ ux y t) x
    ContinuousOn (Function.uncurry α) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    ContinuousOn (Function.uncurry αx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    (∀ t ≥ 0, α 1 t = ∫ y in (0 : ℝ)..1, (khat (1 - y) t * uhat y t - k0 (1 - y) * u y t)) ∧
    (∀ t : ℝ, α 0 t = u 0 t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ α y t) (αx x t) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ α x s) (αx x t) (Ici (0 : ℝ)) t) := by
  intro k0 α αx
  have hk0_c : ContinuousOn k0 (Icc (0 : ℝ) 1) := continuousOn_exactKernelOp hβ
  obtain ⟨hα_c, hαx_c, hα1, hα0, hα_dx, hα_dt, hpde_α⟩ :=
    backstepping_transformed_pde (khat := fun x _ ↦ k0 x) (khat_t := fun _ _ ↦ 0)
      (βhat := fun x _ ↦ β x) hu hux hut
      (hk0_c.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦ hp.1) hβ
      (hβ.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ↦ hp.1)
      hu_dx hu_dt (fun _ _ t _ ↦ hasDerivWithinAt_const t (Ici 0) _)
      (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩) hpde
  simp only [lyapunovTransformedWx_def, lyapunovTransformedWt_def] at hαx_c hα_dx hα_dt hpde_α
  refine ⟨hα_c, hαx_c, fun t ht ↦ ?_, hα0, hα_dx, fun x hx t ht ↦ ?_⟩
  · have hmaps : MapsTo (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
    have hi1 : IntervalIntegrable (fun y ↦ khat (1 - y) t * uhat y t) volume 0 1 :=
      (((hkhat_cont t ht).comp (continuousOn_const.sub continuousOn_id) hmaps).mul
        (intervalIntegral.continuousOn_slice_left huhat ht)).intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun y ↦ k0 (1 - y) * u y t) volume 0 1 :=
      ((hk0_c.comp (continuousOn_const.sub continuousOn_id) hmaps).mul
        (intervalIntegral.continuousOn_slice_left hu ht)).intervalIntegrable_of_Icc zero_le_one
    rw [show α 1 t = u 1 t - ∫ y in (0 : ℝ)..1, k0 (1 - y) * u y t from hα1 t, hu_bc t ht,
      ← intervalIntegral.integral_sub hi1 hi2]
  · refine (hα_dt x hx t ht).congr_deriv ?_; have hp := hpde_α x hx t ht
    have hβ_eta : (fun y ↦ β y) = β := rfl
    have hk_eta : (fun y ↦ exactKernelOp β y) = exactKernelOp β := rfl
    dsimp [αx, α, k0] at hp ⊢
    simp only [hβ_eta, hk_eta, sub_self, backsteppingOp_apply,
      halfLineConv_eq_intervalIntegral _ _ hx.1, mul_zero, zero_mul,
      intervalIntegral.integral_zero, sub_zero, add_zero, neg_zero] at hp ⊢
    exact hp

private lemma exists_uIcc_deriv_eq_slope' {f f' : ℝ → ℝ} {a b : ℝ} (hne : a ≠ b)
    (hf : ContinuousOn f (uIcc a b))
    (hdf : ∀ z ∈ Ioo (min a b) (max a b), HasDerivAt f (f' z) z) :
    ∃ ξ ∈ uIcc a b, (f b - f a) / (b - a) = f' ξ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [uIcc_of_le hlt.le] at hf ⊢
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt hf fun z hz ↦
      hdf z ⟨(min_eq_left hlt.le).symm ▸ hz.1, (max_eq_right hlt.le).symm ▸ hz.2⟩
    exact ⟨ξ, Ioo_subset_Icc_self hξ, heq.symm⟩
  · rw [uIcc_of_ge hgt.le] at hf ⊢
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' hgt hf fun z hz ↦
      hdf z ⟨(min_eq_right hgt.le).symm ▸ hz.1, (max_eq_left hgt.le).symm ▸ hz.2⟩
    exact ⟨ξ, Ioo_subset_Icc_self hξ,
      by rw [← neg_sub a b, ← neg_sub (f a) (f b), neg_div_neg_eq, heq]⟩

private lemma hasDerivAt_characteristic_sub_add {e ex et : ℝ → ℝ → ℝ}
    (he_c : ContinuousOn (Function.uncurry e) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hex_c : ContinuousOn (Function.uncurry ex) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (het_c : ContinuousOn (Function.uncurry et) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (he_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ e y t) (ex x t) (Icc (0 : ℝ) 1) x)
    (he_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ e x s) (et x t) (Ici (0 : ℝ)) t)
    {x t₀ r : ℝ} (hx1 : x ≤ 1) (ht₀ : 0 ≤ t₀) (hr : r ∈ Ioo (0 : ℝ) x) :
    HasDerivAt (fun s ↦ e (1 - s) (t₀ + s)) (et (1 - r) (t₀ + r) - ex (1 - r) (t₀ + r)) r := by
  let g : ℝ → ℝ := fun s ↦ e (1 - s) (t₀ + s)
  have h1r : 1 - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2, hx1], by linarith [hr.1]⟩
  have htr : 0 < t₀ + r := by linarith [ht₀, hr.1]
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun y ↦ slope g r y) (𝓝[Ioo (0 : ℝ) x \ {r}] r)
      (𝓝 (et (1 - r) (t₀ + r) - ex (1 - r) (t₀ + r))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
      (hex_c (1 - r, t₀ + r) ⟨Ioo_subset_Icc_self h1r, htr.le⟩) (δ / 2) (half_pos hδ)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp
      (het_c (1 - r, t₀ + r) ⟨Ioo_subset_Icc_self h1r, htr.le⟩) (δ / 2) (half_pos hδ)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩
    have hy01 : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1.2, hx1], by linarith [hy.1.1]⟩
    have hty : 0 < t₀ + y := by linarith [ht₀, hy.1.1]
    have hyr : y ≠ r := by simpa [mem_compl_iff, mem_singleton_iff] using hy.2
    obtain ⟨ξ, hξ_m, hξ_eq⟩ := exists_uIcc_deriv_eq_slope' (f := fun z ↦ e z (t₀ + y))
      (f' := fun z ↦ ex z (t₀ + y)) (fun h ↦ hyr (by linarith))
      ((intervalIntegral.continuousOn_slice_left he_c hty.le).mono
        (uIcc_subset_Icc (Ioo_subset_Icc_self h1r) (Ioo_subset_Icc_self hy01)))
      fun z hz ↦ have hzs : z ∈ Ioo (0 : ℝ) 1 :=
          ⟨(lt_min h1r.1 hy01.1).trans hz.1, hz.2.trans (max_lt h1r.2 hy01.2)⟩
        (he_dx z (Ioo_subset_Icc_self hzs) (t₀ + y) hty.le).hasDerivAt (Icc_mem_nhds hzs.1 hzs.2)
    obtain ⟨τ, hτ_m, hτ_eq⟩ := exists_uIcc_deriv_eq_slope' (f := fun s ↦ e (1 - r) s)
      (f' := fun s ↦ et (1 - r) s) (fun h ↦ hyr (by linarith))
      ((he_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨Ioo_subset_Icc_self h1r, hτ⟩).mono ((uIcc_subset_Icc
          (mem_Icc.mpr ⟨htr.le, le_max_left _ _⟩) (mem_Icc.mpr ⟨hty.le, le_max_right _ _⟩)).trans
          Icc_subset_Ici_self))
      fun z hz ↦ (he_dt (1 - r) (Ioo_subset_Icc_self h1r) z
        ((lt_min htr hty).trans hz.1).le).hasDerivAt (Ici_mem_nhds ((lt_min htr hty).trans hz.1))
    have hsl : slope g r y = et (1 - r) τ - ex ξ (t₀ + y) := by
      simp only [slope, vsub_eq_sub, smul_eq_mul, g, inv_mul_eq_div]
      have hne : y - r ≠ 0 := sub_ne_zero.mpr hyr
      rw [show (e (1 - y) (t₀ + y) - e (1 - r) (t₀ + r)) / (y - r) =
        (e (1 - r) (t₀ + y) - e (1 - r) (t₀ + r)) / ((t₀ + y) - (t₀ + r)) -
          (e (1 - y) (t₀ + y) - e (1 - r) (t₀ + y)) / ((1 - y) - (1 - r)) by
            rw [show (t₀ + y) - (t₀ + r) = y - r by ring,
              show (1 - y) - (1 - r) = -(y - r) by ring]; field_simp [hne]; ring, hξ_eq, hτ_eq]
    have hd_yr : |y - r| < min δ₁ δ₂ := by rwa [Real.dist_eq] at hyd
    have hsub1 : |(1 - y) - (1 - r)| = |y - r| := by
      rw [show (1 - y) - (1 - r) = -(y - r) by ring, abs_neg]
    have hsub2 : |(t₀ + y) - (t₀ + r)| = |y - r| := by ring_nf
    have h1 := @hb₁ (ξ, t₀ + y) ⟨uIcc_subset_Icc (Ioo_subset_Icc_self h1r)
        (Ioo_subset_Icc_self hy01) hξ_m, mem_Ici.mpr hty.le⟩
      (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hsub2]
          exact ⟨(abs_sub_left_of_mem_uIcc hξ_m).trans_lt
            (hsub1 ▸ hd_yr.trans_le (min_le_left _ _)), hd_yr.trans_le (min_le_left _ _)⟩)
    have h2 := @hb₂ (1 - r, τ)
      ⟨Ioo_subset_Icc_self h1r, mem_Ici.mpr ((le_min htr.le hty.le).trans hτ_m.1)⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hτ_m).trans_lt
            (hsub2 ▸ hd_yr.trans_le (min_le_right _ _)))
    dsimp only [Function.uncurry] at h1 h2; rw [Real.dist_eq] at h1 h2 ⊢
    rw [hsl, show (et (1 - r) τ - ex ξ (t₀ + y)) - (et (1 - r) (t₀ + r) - ex (1 - r) (t₀ + r)) =
      (et (1 - r) τ - et (1 - r) (t₀ + r)) - (ex ξ (t₀ + y) - ex (1 - r) (t₀ + r)) by ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hnh : 𝓝[{r}ᶜ] r = 𝓝[Ioo (0 : ℝ) x \ {r}] r := nhdsWithin_eq_nhdsWithin'
    (Ioo_mem_nhds hr.1 hr.2) (by
      ext z
      simp only [mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1⟩, h2⟩, fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩⟩)
  rwa [hnh]

/-- **Section 6 Part B Direct Integrating-Factor ISS Bound** (`\label{eq:e_infty_bound}`–
`\label{eq:u0_alpha_bound}`, lines 1071–1100): for all $t \ge 1$ and $x \in [0, 1]$,
$|e(1 - x, t)| \le 2 B \sup_{s \in [t - 1, t]} |u(0, s)| \le 2 B \|\alpha(\cdot, t - 1)\|_\infty$.
-/
theorem passive_error_hat_transport_bound {B γ₀ : ℝ} {β : ℝ → ℝ}
    {u ut ux uhat uhatt uhatx βhat khat : ℝ → ℝ → ℝ}
    (hB : 0 ≤ B) (hγ₀ : 0 ≤ γ₀)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1)) (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici 0) t)
    (hu_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc 0 1) x)
    (hu_pde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hu_bc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    (huhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici 0) t)
    (huhat_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc 0 1) x)
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2)
    (huhat_bc : ∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t) :
    let e : ℝ → ℝ → ℝ := fun x t ↦ u x t - uhat x t
    let α : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (exactKernelOp β) x
    ∀ ⦃t : ℝ⦄, 1 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1,
      |e (1 - x) t| ≤ 2 * B * sSup ((fun s ↦ |u 0 s|) '' Icc (t - 1) t) ∧
      |e (1 - x) t| ≤ 2 * B * sup01 (fun y ↦ α y (t - 1)) := by
  intro e α t ht x hx
  have hu_pde_all := ut_eq_ux_add_beta_mul_u0_on_Icc_of_Ico hβ_cont hu_cont hux_cont hu_t hu_pde
  have hut_cont := continuousOn_ut_of_pde hβ_cont hu_cont hux_cont hu_pde_all
  have huhatt_cont :=
    continuousOn_uhatt_of_pde hu_cont huhat_cont huhatx_cont hβhat_cont huhat_pde
  obtain ⟨hα_c, hαx_c, _, hα0, hα_dx, hα_dt⟩ := passive_exact_backstepping_transport
    hu_cont hux_cont hut_cont huhat_cont hkhat_cont hβ_cont hu_x hu_t hu_pde hu_bc
  obtain ⟨hchar1, hchar0⟩ := transport_characteristics_unit hα_c hαx_c hαx_c hα_dx hα_dt
    fun _ _ _ _ ↦ rfl
  have h1 : |e (1 - x) t| ≤ 2 * B * sSup ((fun s ↦ |u 0 s|) '' Icc (t - 1) t) := by
    have hsu_bdd : BddAbove ((fun s ↦ |u 0 s|) '' Icc (t - 1) t) :=
      (isCompact_Icc.image_of_continuousOn ((hu_cont.comp (continuousOn_const.prodMk
        continuousOn_id) fun s (hs : s ∈ Icc (t - 1) t) ↦
        ⟨⟨le_rfl, zero_le_one⟩, show 0 ≤ s by linarith [ht, hs.1]⟩).abs)).bddAbove
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have he1 : e (1 - 0) t = 0 := by
        dsimp [e]; rw [sub_zero, hu_bc t (by linarith), huhat_bc t (by linarith), sub_self]
      rw [he1, abs_zero]
      exact mul_nonneg (by positivity)
        ((abs_nonneg (u 0 t)).trans (le_csSup hsu_bdd ⟨t, ⟨by linarith, le_rfl⟩, rfl⟩))
    · set t₀ : ℝ := t - x
      have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; linarith [hx.2]
      let g : ℝ → ℝ := fun r ↦ e (1 - r) (t₀ + r)
      let qc : ℝ → ℝ := fun η ↦ γ₀ * (u 0 (t₀ + max η 0)) ^ 2
      have hqc_c : Continuous qc := continuous_const.mul ((hu_cont.comp_continuous
        (continuous_const.prodMk (continuous_const.add (continuous_id.max continuous_const)))
        fun η ↦ ⟨⟨le_rfl, zero_le_one⟩, add_nonneg ht₀ (le_max_right η 0)⟩).pow 2)
      let A : ℝ → ℝ := fun r ↦ ∫ η in (0 : ℝ)..r, qc η
      have hA_d (r : ℝ) : HasDerivAt A (qc r) r :=
        intervalIntegral.integral_hasDerivAt_right (hqc_c.intervalIntegrable 0 r)
          (hqc_c.stronglyMeasurableAtFilter volume (𝓝 r)) hqc_c.continuousAt
      let ψ : ℝ → ℝ := fun r ↦ Real.exp (A r) * g r
      have he_c : ContinuousOn (Function.uncurry e) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
        hu_cont.sub huhat_cont
      have hmem : ∀ r ∈ Icc (0 : ℝ) x, (1 - r, t₀ + r) ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
        fun r hr ↦ ⟨⟨by linarith [hr.2, hx.2], by linarith [hr.1]⟩, add_nonneg ht₀ hr.1⟩
      have hψ_c : ContinuousOn ψ (Icc (0 : ℝ) x) :=
        ((Real.continuous_exp.comp (continuous_iff_continuousAt.mpr
          fun r ↦ (hA_d r).continuousAt)).continuousOn).mul
          (he_c.comp ((continuousOn_const.sub continuousOn_id).prodMk
            (continuousOn_const.add continuousOn_id)) hmem)
      let ψ' : ℝ → ℝ := fun r ↦
        Real.exp (A r) * (β (1 - r) - βhat (1 - r) (t₀ + r)) * u 0 (t₀ + r)
      have hψ_d : ∀ r ∈ Ioo (0 : ℝ) x, HasDerivAt ψ (ψ' r) r := fun r hr ↦ by
        have hgd := hasDerivAt_characteristic_sub_add he_c
          (show ContinuousOn (Function.uncurry fun y s ↦ ux y s - uhatx y s) _ from
            hux_cont.sub huhatx_cont)
          (show ContinuousOn (Function.uncurry fun y s ↦ ut y s - uhatt y s) _ from
            hut_cont.sub huhatt_cont)
          (fun y hy s hs ↦ (hu_x y hy s hs).sub (huhat_x y hy s hs))
          (fun y hy s hs ↦ (hu_t y hy s hs).sub (huhat_t y hy s hs)) hx.2 ht₀ hr
        have h1r : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2, hx.2], by linarith [hr.1]⟩
        have hpde_r : ut (1 - r) (t₀ + r) - uhatt (1 - r) (t₀ + r) =
            (ux (1 - r) (t₀ + r) - uhatx (1 - r) (t₀ + r)) +
              (β (1 - r) - βhat (1 - r) (t₀ + r)) * u 0 (t₀ + r) -
              γ₀ * e (1 - r) (t₀ + r) * (u 0 (t₀ + r)) ^ 2 := by
          rw [hu_pde_all _ h1r _ (by linarith [ht₀, hr.1]),
            huhat_pde _ h1r _ (by linarith [ht₀, hr.1])]; dsimp [e]; ring
        have hAd := (Real.hasDerivAt_exp (A r)).comp r (hA_d r)
        rw [show qc r = γ₀ * (u 0 (t₀ + r)) ^ 2 by simp [qc, max_eq_left hr.1.le]] at hAd
        refine (hAd.mul hgd).congr_deriv ?_; dsimp [g, ψ', Function.comp_def]; rw [hpde_r]; ring
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hx_pos hψ_c hψ_d
      have hψ0 : ψ 0 = 0 := by
        dsimp [ψ, g, e]
        rw [sub_zero, add_zero, hu_bc t₀ ht₀, huhat_bc t₀ ht₀, sub_self, mul_zero]
      have hψx : ψ x = x * ψ' ξ := by
        rw [hψ0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hslope
        exact hslope.symm.trans (mul_comm _ _)
      have he_eq : e (1 - x) t =
          x * Real.exp (A ξ - A x) * (β (1 - ξ) - βhat (1 - ξ) (t₀ + ξ)) * u 0 (t₀ + ξ) := by
        have hmul : Real.exp (A x) * e (1 - x) t = ψ x := by
          dsimp [ψ, g]; rw [show t₀ + x = t by dsimp [t₀]; ring]
        rw [hψx] at hmul; dsimp [ψ'] at hmul; rw [Real.exp_sub, div_eq_mul_inv]
        apply mul_left_cancel₀ (Real.exp_pos (A x)).ne'
        rw [hmul]; field_simp [(Real.exp_pos (A x)).ne']
      have hA_le : A ξ ≤ A x := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hqc_c.intervalIntegrable (μ := volume) 0 ξ)
          (hqc_c.intervalIntegrable (μ := volume) ξ x)
        have hnn : 0 ≤ ∫ η in ξ..x, qc η := intervalIntegral.integral_nonneg (μ := volume)
          hξ.2.le fun η _ ↦ mul_nonneg hγ₀ (sq_nonneg _)
        dsimp [A]; linarith
      have h1ξ : 1 - ξ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hξ.2, hx.2], by linarith [hξ.1]⟩
      have hβd : |β (1 - ξ) - βhat (1 - ξ) (t₀ + ξ)| ≤ 2 * B := by
        linarith [abs_sub (β (1 - ξ)) (βhat (1 - ξ) (t₀ + ξ)), hβ_bdd (1 - ξ) h1ξ,
          hβhat_bdd (1 - ξ) h1ξ (t₀ + ξ) (by linarith [ht₀, hξ.1])]
      have hsu : |u 0 (t₀ + ξ)| ≤ sSup ((fun s ↦ |u 0 s|) '' Icc (t - 1) t) :=
        le_csSup hsu_bdd ⟨t₀ + ξ, ⟨by dsimp [t₀]; linarith [hx.2, hξ.1],
          by dsimp [t₀]; linarith [hξ.2]⟩, rfl⟩
      rw [he_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (mul_le_mul ((mul_le_of_le_one_right hx.1
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hA_le))).trans hx.2) hβd
        (abs_nonneg _) zero_le_one) hsu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine csSup_le ⟨|u 0 t|, t, ⟨by linarith, le_rfl⟩, rfl⟩ ?_; rintro _ ⟨s, hs, rfl⟩
  have hy : s - (t - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht1 : 0 ≤ t - 1 := by linarith
  have hu0_eq : u 0 s = α (s - (t - 1)) (t - 1) := by
    dsimp only [α]; rw [← hα0 s]; dsimp only
    rcases le_total 1 s with hs1 | hs1
    · rw [hchar1 0 ⟨le_rfl, zero_le_one⟩ s (by linarith [ht, hs.1]) (by linarith),
        hchar1 (s - (t - 1)) hy (t - 1) ht1 (by linarith),
        show s + 0 - 1 = (t - 1) + (s - (t - 1)) - 1 by ring]
    · rw [hchar0 0 ⟨le_rfl, zero_le_one⟩ s (by linarith [ht, hs.1]) (by linarith),
        hchar0 (s - (t - 1)) hy (t - 1) ht1 (by linarith),
        show 0 + s = (s - (t - 1)) + (t - 1) by ring]
  change |u 0 s| ≤ sup01 (fun y ↦ α y (t - 1))
  rw [hu0_eq]; exact abs_le_sup01 (intervalIntegral.continuousOn_slice_left hα_c ht1) hy

end TransportAndErrorBounds

/-! ### 3. Sliding-Window $L^1$ Lemma via Fubini–Tonelli -/

section SlidingIntegral

/-- **Sliding-Window $L^1$ Lemma**: if $h : \mathbb{R} \to \mathbb{R}$ is nonnegative, continuous
on $[0, \infty)$, and integrable on $[0, \infty)$, then $t \mapsto \int_{t - 1}^t h(s)\,ds$ is
integrable on $[1, \infty)$ with total integral at most $\int_0^\infty h(s)\,ds$. -/
theorem integrableOn_Ici_slidingIntegral {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici (0 : ℝ))) (hh_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hh_int : IntegrableOn h (Ici (0 : ℝ)) volume) :
    IntegrableOn (fun t ↦ ∫ s in (t - 1)..t, h s) (Ici (1 : ℝ)) volume ∧
      ∫ t in Ici (1 : ℝ), (∫ s in (t - 1)..t, h s) ≤ ∫ s in Ici (0 : ℝ), h s := by
  let q : ℝ → ℝ := fun t ↦ ∫ s in (t - 1)..t, h s
  have hq_cont : ContinuousOn q (Ici (1 : ℝ)) := fun t₀ ht₀ ↦ by
    set T : ℝ := t₀ + 1
    have hF : ContinuousOn (Function.uncurry fun s (_ : ℝ) ↦ h s)
        (Icc (0 : ℝ) T ×ˢ Icc (1 : ℝ) T) :=
      (hh_cont.mono Icc_subset_Ici_self).comp continuousOn_fst fun _ (hp : _ ∈ _ ×ˢ _) ↦ hp.1
    have hm1 : MapsTo (fun t : ℝ ↦ t - 1) (Icc 1 T) (Icc 0 T) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm2 : MapsTo (fun t : ℝ ↦ t) (Icc 1 T) (Icc 0 T) :=
      fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    exact (intervalIntegral.continuousOn_integral_of_continuousOn hF
      (continuousOn_id.sub continuousOn_const) continuousOn_id hm1 hm2 t₀
      ⟨ht₀, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio T, isOpen_Iio, by change t₀ < T; dsimp [T]; linarith, fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩)
  have hq_nn : ∀ t ≥ 1, 0 ≤ q t := fun t ht ↦ intervalIntegral.integral_nonneg (μ := volume)
    (by linarith) fun s hs ↦ hh_nn s (by linarith [hs.1])
  refine integrableOn_Ici_and_integral_le_of_intervalIntegral_le hq_cont hq_nn
    (C := ∫ s in Ici (0 : ℝ), h s) fun T hT ↦ ?_
  have h0T : 0 ≤ T := by linarith
  let hc : ℝ → ℝ := fun s ↦ h (Set.projIcc (0 : ℝ) T h0T s)
  have hc_cont : Continuous hc := (hh_cont.mono Icc_subset_Ici_self).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc (0 : ℝ) T h0T s).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh_cont.mono Icc_subset_Ici_self)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_fst.sub continuous_const) continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  let Fc : ℝ → ℝ → ℝ := fun t s ↦ S.indicator (fun p ↦ hc p.2) (t, s)
  let μ : Measure ℝ := volume.restrict (Icc (1 : ℝ) T)
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have hFc_int : Integrable (Function.uncurry Fc) (μ.prod ν) := Integrable.of_bound
    (((hc_cont.comp continuous_snd).measurable.indicator
      hS_meas).stronglyMeasurable.aestronglyMeasurable)
    (max M 0) (Eventually.of_forall fun p ↦ by
      by_cases hp : p ∈ S
      · simpa [Function.uncurry, Fc, hp, hc] using
          (hM _ (Set.projIcc (0 : ℝ) T h0T p.2).2).trans (le_max_left M 0)
      · simp [Function.uncurry, Fc, hp, le_max_right M 0])
  have hlhs : ∫ t, (∫ s, Fc t s ∂ν) ∂μ = ∫ t in (1 : ℝ)..T, q t := by
    have hcongr : ∀ t ∈ Icc (1 : ℝ) T, (∫ s, Fc t s ∂ν) = q t := fun t ht ↦ by
      have heq : EqOn (Fc t) ((Icc (t - 1) t).indicator h) (Icc (0 : ℝ) T) := fun s hs ↦ by
        by_cases hts : s ∈ Icc (t - 1) t
        · simp [Fc, show (t, s) ∈ S from hts, Set.indicator_of_mem hts, hc,
            Set.projIcc_of_mem h0T hs]
        · simp [Fc, show (t, s) ∉ S from hts, Set.indicator_of_notMem hts]
      have hsub_t : Icc (t - 1) t ⊆ Icc (0 : ℝ) T :=
        fun s hs ↦ ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.mpr hsub_t, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t)]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT]
  have hrhs_le : ∀ s ∈ Icc (0 : ℝ) T, (∫ t, Fc t s ∂μ) ≤ h s := fun s hs ↦ by
    have heq : EqOn (fun t ↦ Fc t s) ((Icc s (s + 1)).indicator fun _ ↦ h s) (Icc (1 : ℝ) T) :=
      fun t _ ↦ by
        have hmem : (t, s) ∈ S ↔ t ∈ Icc s (s + 1) := by
          simp only [S, mem_ofPred_eq, mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
        by_cases hts : t ∈ Icc s (s + 1)
        · simp [Fc, hmem.mpr hts, Set.indicator_of_mem hts, hc, Set.projIcc_of_mem h0T hs]
        · simp [Fc, show (t, s) ∉ S from fun h ↦ hts (hmem.mp h), Set.indicator_of_notMem hts]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator measurableSet_Icc]
    refine (setIntegral_mono_set (integrableOn_const (C := h s)
        (hs := isCompact_Icc.measure_lt_top.ne)) (ae_restrict_of_forall_mem measurableSet_Icc
        fun _ _ ↦ hh_nn s hs.1) inter_subset_right.eventuallySubset).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.toReal_ofReal zero_le_one, one_mul]
  have h1 : (∫ s, (∫ t, Fc t s ∂μ) ∂ν) ≤ ∫ s in Icc (0 : ℝ) T, h s := setIntegral_mono_on
    hFc_int.integral_prod_right ((hh_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    measurableSet_Icc hrhs_le
  have h2 : ∫ s in Icc (0 : ℝ) T, h s ≤ ∫ s in Ici (0 : ℝ), h s := setIntegral_mono_set hh_int
    (ae_restrict_of_forall_mem measurableSet_Ici hh_nn)
    (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici (0 : ℝ)).eventuallySubset
  linarith [hlhs, MeasureTheory.integral_integral_swap hFc_int]

end SlidingIntegral

end Papers.arxiv_2401_07862
