module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, Janardhan Chevala,
   Prashant M. Gade, "Dynamical Analysis Of Fractional Order Generalized Logistic Map",
   arXiv:2409.07174, https://arxiv.org/abs/2409.07174v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.LinearStability
public import PaperLib.Dynamics.IntervalMap.TentLogistic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Generalized Logistic Map, Equilibria, and Fractional Asymptotic Stability

Formalizes the generalized logistic map (GLM), its analytical and dynamical properties, its
equilibrium classification, and the local asymptotic stability criteria for each equilibrium
point under standard Lean axioms, corresponding to Sections 1–3 of S. Bhalekar, J. Chevala, and
P. M. Gade, *Dynamical Analysis Of Fractional Order Generalized Logistic Map*
(`arXiv:2409.07174v1`, `GLM-Arxiv.tex`, lines 53–185).

## Main declarations

- `Papers.arxiv_2409_07174.glmDenom`, `Papers.arxiv_2409_07174.glmMap`: rational generalized
  logistic map $f_{\mu, r}(x) = \mu x (1 - x) / (1 + r \mu x (1 - x))$ and its denominator.
- `Papers.arxiv_2409_07174.glmDiscriminant`, `Papers.arxiv_2409_07174.glmEq1`,
  `Papers.arxiv_2409_07174.glmEq2`, `Papers.arxiv_2409_07174.glmEq3`: equilibrium discriminant
  and closed-form equilibrium points $x_1^*, x_2^*, x_3^*$.
- `Papers.arxiv_2409_07174.glmDerivEq2`, `Papers.arxiv_2409_07174.glmDerivEq3`,
  `Papers.arxiv_2409_07174.isAsymptoticallyStable_glmEq1`,
  `Papers.arxiv_2409_07174.isAsymptoticallyStable_glmEq2`,
  `Papers.arxiv_2409_07174.isAsymptoticallyStable_glmEq3`: equilibrium derivatives and
  fractional-order local asymptotic stability theorems.

## Source correspondence

- `GLM-Arxiv.tex:58, 91–124, 127–133`: `glmDenom`, `glmMap`, classical reduction
  `glm_volterraOrbit_one_zero_eq_iterate`, Caputo–Volterra equivalences
  `glm_caputoDiff_iff_volterraMapSol` and `glm_caputoDiffOn_iff_volterraMapSol`, zero locus
  `glmMap_eq_zero_iff`, derivatives `hasDerivAt_glmMap` and `hasDerivAt_glmMap_quotient`,
  critical-point equivalence `deriv_glmMap_eq_zero_iff`, horizontal asymptotics
  `tendsto_glmMap_atTop` and `tendsto_glmMap_atBot`, pole-free regime
  `forall_glmDenom_ne_zero_iff`, and global orbit boundedness `glm_orbit_bounded_of_poleFree`.
- `GLM-Arxiv.tex:126–143`: `glmDiscriminant`, equilibria `glmEq1`, `glmEq2`, `glmEq3`,
  split-radical identities `glmEq2_eq_split_sqrt_of_pos` and `glmEq3_eq_split_sqrt_of_pos`, and
  complete fixed-point classifications `isEquilibrium_glmMap_iff_quad`,
  `isEquilibrium_glmMap_iff`, `isEquilibrium_glmMap_iff_of_disc_neg`, and
  `isEquilibrium_glmMap_zero_right`.
- `GLM-Arxiv.tex:144–184`: equilibrium derivatives `hasDerivAt_glmMap_glmEq1`, `deriv_glmMap_zero`,
  `glmDerivEq2`, `glmDerivEq3`, `hasDerivAt_glmMap_glmEq2`, `hasDerivAt_glmMap_glmEq3`,
  split-radical derivative identities `glmDerivEq2_eq_split_sqrt_of_pos` and
  `glmDerivEq3_eq_split_sqrt_of_pos`, asymptotic stability theorems `isAsymptoticallyStable_glmEq1`,
  `isAsymptoticallyStable_glmEq2`, `isAsymptoticallyStable_glmEq3`, and concrete fractional-order
  non-vacuity witnesses.

## Formalization Notes

In `GLM-Arxiv.tex:134–135, 148–149, 172–173, 486–488` (`arXiv:2409.07174v1`), the discriminant
square root $\sqrt{4 r \mu + \mu^2 - 2 r \mu^2 + r^2 \mu^2}$ is factored as
$\sqrt{\mu}\sqrt{4 r + \mu - 2 r \mu + r^2 \mu}$. On the $\mu < 0$ half of the real-equilibrium
region $4 r \mu + \mu^2 - 2 r \mu^2 + r^2 \mu^2 \ge 0$, both split radicands are negative in
$\mathbb{R}$. Here `glmEq2`, `glmEq3`, `glmDerivEq2`, and `glmDerivEq3` use the unfactored
discriminant (valid for all $\mu \neq 0$), and `glmEq2_eq_split_sqrt_of_pos`,
`glmEq3_eq_split_sqrt_of_pos`, `glmDerivEq2_eq_split_sqrt_of_pos`, and
`glmDerivEq3_eq_split_sqrt_of_pos` recover the split-radical formulas for $\mu > 0$; see
`README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2409_07174

open DiscreteFractional Dynamics Filter
open scoped Topology

/-! ### Generalized Logistic Map and Analytical Properties -/

section MapProperties

/-- Denominator $1 + r g(x) = 1 + r \mu x (1 - x)$ of the generalized logistic map. -/
@[expose] def glmDenom (μ r x : ℝ) : ℝ := 1 + r * Dynamics.logisticMap μ x

/-- Unapplied functional form of `glmDenom`. -/
theorem glmDenom_def (μ r : ℝ) : glmDenom μ r = fun x ↦ 1 + r * Dynamics.logisticMap μ x := rfl

/-- Pointwise evaluation of `glmDenom`. -/
@[simp, grind =]
theorem glmDenom_apply (μ r x : ℝ) : glmDenom μ r x = 1 + r * Dynamics.logisticMap μ x := rfl

/-- Expanded polynomial form $1 + r \mu x (1 - x)$ of `glmDenom`. -/
theorem glmDenom_eq_expanded (μ r x : ℝ) : glmDenom μ r x = 1 + r * μ * x * (1 - x) := by
  rw [glmDenom_apply, Dynamics.logisticMap_apply]; ring

/-- At $r = 0$, the denominator `glmDenom` is identically $1$. -/
theorem glmDenom_zero_right (μ x : ℝ) : glmDenom μ 0 x = 1 := by simp

/-- At $x = 0$, the denominator `glmDenom` evaluates to $1$. -/
theorem glmDenom_at_zero (μ r : ℝ) : glmDenom μ r 0 = 1 := by simp

/-- At $x = 1$, the denominator `glmDenom` evaluates to $1$. -/
theorem glmDenom_at_one (μ r : ℝ) : glmDenom μ r 1 = 1 := by simp

/-- Reflection symmetry of `glmDenom` across $x = 1 / 2$. -/
theorem glmDenom_one_sub (μ r x : ℝ) : glmDenom μ r (1 - x) = glmDenom μ r x := by
  rw [glmDenom_apply, glmDenom_apply, Dynamics.logisticMap_one_sub]

/-- The generalized logistic map $f(x) = \frac{g(x)}{1 + r g(x)} =
\frac{\mu x (1 - x)}{1 + r \mu x (1 - x)}$ parameterized by $\mu, r \in \mathbb{R}$. -/
@[expose] noncomputable def glmMap (μ r x : ℝ) : ℝ := Dynamics.logisticMap μ x / glmDenom μ r x

/-- Unapplied functional form of `glmMap`. -/
theorem glmMap_def (μ r : ℝ) : glmMap μ r = fun x ↦ Dynamics.logisticMap μ x / glmDenom μ r x := rfl

/-- Pointwise evaluation of `glmMap`. -/
@[simp, grind =]
theorem glmMap_apply (μ r x : ℝ) : glmMap μ r x = Dynamics.logisticMap μ x / glmDenom μ r x := rfl

/-- Explicit rational formula $\frac{\mu x (1 - x)}{1 + r \mu x (1 - x)}$ for `glmMap`. -/
theorem glmMap_eq_formula (μ r x : ℝ) :
    glmMap μ r x = (μ * x * (1 - x)) / (1 + r * μ * x * (1 - x)) := by
  rw [glmMap_apply, Dynamics.logisticMap_apply, glmDenom_eq_expanded]

/-- Specialization of `glmMap` at $r = 0$ to the classical logistic map `Dynamics.logisticMap μ`. -/
@[simp]
theorem glmMap_zero_right (μ : ℝ) : glmMap μ 0 = Dynamics.logisticMap μ := by ext x; simp

/-- Value of `glmMap` at $x = 0$. -/
theorem glmMap_at_zero (μ r : ℝ) : glmMap μ r 0 = 0 := by simp

/-- Value of `glmMap` at $x = 1$. -/
theorem glmMap_at_one (μ r : ℝ) : glmMap μ r 1 = 0 := by simp

/-- Reflection symmetry $f(1 - x) = f(x)$ of `glmMap` across $x = 1 / 2$. -/
theorem glmMap_one_sub (μ r x : ℝ) : glmMap μ r (1 - x) = glmMap μ r x := by
  rw [glmMap_apply, glmMap_apply, Dynamics.logisticMap_one_sub, glmDenom_one_sub]

/-- Reduction of the fractional Volterra orbit of `glmMap` at $\alpha = 1$ and $r = 0$ to
iterates of the classical logistic map `Dynamics.logisticMap μ`. -/
theorem glm_volterraOrbit_one_zero_eq_iterate (μ x₀ : ℝ) (t : ℕ) :
    volterraMapOrbit 1 (glmMap μ 0) x₀ t = (Dynamics.logisticMap μ)^[t] x₀ := by
  rw [glmMap_zero_right, volterraMapOrbit_one_eq_iterate]

/-- Equivalence between the discrete Caputo fractional difference equation of order
$0 < \alpha \le 1$ for `glmMap` and the Volterra summation equation `volterraMapSol`. -/
theorem glm_caputoDiff_iff_volterraMapSol {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (μ r : ℝ) (x : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = glmMap μ r (x n) - x n) ↔ volterraMapSol α (glmMap μ r) x :=
  caputoDiff_eq_iff_volterraMapSol h0 h1 (glmMap μ r) x

/-- Shifted-lattice formulation of the Caputo–Volterra equivalence for `glmMap` on
$\mathbb{N}_{1 - \alpha}$. -/
theorem glm_caputoDiffOn_iff_volterraMapSol {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (μ r : ℝ) (x : ℕ → ℝ) :
    (∀ t ∈ shiftedNat (1 - α),
        caputoDiffOn α x t =
          glmMap μ r (x (Nat.floor (t + α - 1))) - x (Nat.floor (t + α - 1))) ↔
      volterraMapSol α (glmMap μ r) x :=
  caputoDiffOn_eq_iff_volterraMapSol h0 h1 (glmMap μ r) x

/-- Away from poles ($\mathrm{glmDenom}(\mu, r, x) \neq 0$), the zeros of `glmMap μ r` coincide
with the zeros of `Dynamics.logisticMap μ`. -/
theorem glmMap_eq_zero_iff {μ r x : ℝ} (hd : glmDenom μ r x ≠ 0) :
    glmMap μ r x = 0 ↔ Dynamics.logisticMap μ x = 0 := by
  rw [glmMap_apply, div_eq_zero_iff]; exact or_iff_left hd

/-- For $\mu \neq 0$ and $\mathrm{glmDenom}(\mu, r, x) \neq 0$, `glmMap μ r x = 0` holds if and
only if $x = 0$ or $x = 1$. -/
theorem glmMap_eq_zero_iff_eq_zero_or_one {μ r x : ℝ} (hμ : μ ≠ 0) (hd : glmDenom μ r x ≠ 0) :
    glmMap μ r x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [glmMap_eq_zero_iff hd, Dynamics.logisticMap_apply, mul_assoc, mul_eq_zero,
    or_iff_right hμ, mul_eq_zero, sub_eq_zero]
  exact or_congr_right eq_comm

private lemma hasDerivAt_logisticMap_local (μ x : ℝ) :
    HasDerivAt (Dynamics.logisticMap μ) (μ * (1 - 2 * x)) x := by
  rw [Dynamics.logisticMap_def]
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun y : ℝ ↦ μ * y) (μ * 1) x := hid.const_mul μ
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x := (hasDerivAt_const x 1).sub hid
  convert h1.mul h2 using 1; ring

private lemma hasDerivAt_glmDenom (μ r x : ℝ) :
    HasDerivAt (glmDenom μ r) (r * (μ * (1 - 2 * x))) x := by
  rw [glmDenom_def]
  convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_logisticMap_local μ x).const_mul r) using 1
  ring

/-- Quotient-form derivative of `glmMap` away from poles:
$f'(x) = \frac{g'(x)}{(1 + r g(x))^2}$ whenever $\mathrm{glmDenom}(\mu, r, x) \neq 0$. -/
theorem hasDerivAt_glmMap_quotient {μ r x : ℝ} (hd : glmDenom μ r x ≠ 0) :
    HasDerivAt (glmMap μ r) (deriv (Dynamics.logisticMap μ) x / (glmDenom μ r x) ^ 2) x := by
  rw [glmMap_def, (hasDerivAt_logisticMap_local μ x).deriv]
  convert (hasDerivAt_logisticMap_local μ x).div (hasDerivAt_glmDenom μ r x) hd using 1
  rw [glmDenom_apply]; congr 1; ring

/-- Explicit rational derivative of `glmMap` away from poles:
$f'(x) = \frac{\mu - 2 x \mu}{(-1 + r (-1 + x) x \mu)^2}$. -/
theorem hasDerivAt_glmMap {μ r x : ℝ} (hd : glmDenom μ r x ≠ 0) :
    HasDerivAt (glmMap μ r) ((μ - 2 * x * μ) / (-1 + r * (-1 + x) * x * μ) ^ 2) x := by
  refine (hasDerivAt_glmMap_quotient hd).congr_deriv ?_
  rw [(hasDerivAt_logisticMap_local μ x).deriv, glmDenom_eq_expanded,
    show (1 + r * μ * x * (1 - x)) ^ 2 = (-1 + r * (-1 + x) * x * μ) ^ 2 by ring]
  congr 1; ring

/-- Evaluation of `deriv (glmMap μ r) x` as $g'(x) / (1 + r g(x))^2$ away from poles. -/
theorem deriv_glmMap_quotient {μ r x : ℝ} (hd : glmDenom μ r x ≠ 0) :
    deriv (glmMap μ r) x = deriv (Dynamics.logisticMap μ) x / (glmDenom μ r x) ^ 2 :=
  (hasDerivAt_glmMap_quotient hd).deriv

/-- Evaluation of `deriv (glmMap μ r) x` in expanded rational form away from poles. -/
theorem deriv_glmMap {μ r x : ℝ} (hd : glmDenom μ r x ≠ 0) :
    deriv (glmMap μ r) x = (μ - 2 * x * μ) / (-1 + r * (-1 + x) * x * μ) ^ 2 :=
  (hasDerivAt_glmMap hd).deriv

/-- Critical-point equivalence away from poles: `deriv (glmMap μ r) x = 0` holds if and only if
`deriv (Dynamics.logisticMap μ) x = 0`. -/
theorem deriv_glmMap_eq_zero_iff {μ r x : ℝ} (hd : glmDenom μ r x ≠ 0) :
    deriv (glmMap μ r) x = 0 ↔ deriv (Dynamics.logisticMap μ) x = 0 := by
  rw [deriv_glmMap_quotient hd, div_eq_zero_iff]; exact or_iff_left (pow_ne_zero 2 hd)

/-- For $\mu \neq 0$ and $\mathrm{glmDenom}(\mu, r, x) \neq 0$, the unique critical point of
`glmMap μ r` is $x = 1 / 2$. -/
theorem deriv_glmMap_eq_zero_iff_eq_half {μ r x : ℝ} (hμ : μ ≠ 0) (hd : glmDenom μ r x ≠ 0) :
    deriv (glmMap μ r) x = 0 ↔ x = 1 / 2 := by
  rw [deriv_glmMap_eq_zero_iff hd, (hasDerivAt_logisticMap_local μ x).deriv, mul_eq_zero,
    or_iff_right hμ]
  constructor <;> intro h <;> linarith

private lemma glmMap_eq_one_sub_inv_div {μ r x : ℝ} (hr : r ≠ 0) (hd : glmDenom μ r x ≠ 0) :
    glmMap μ r x = (1 - (glmDenom μ r x)⁻¹) / r := by
  have hnum : Dynamics.logisticMap μ x * r = glmDenom μ r x - 1 := by rw [glmDenom_apply]; ring
  rw [glmMap_apply, eq_div_iff hr, div_mul_eq_mul_div, hnum, sub_div, div_self hd, one_div]

/-- Horizontal asymptote of `glmMap` as $x \to +\infty$: for $\mu \neq 0$ and $r \neq 0$,
$\lim_{x \to +\infty} f(x) = 1 / r$. -/
theorem tendsto_glmMap_atTop {μ r : ℝ} (hμ : μ ≠ 0) (hr : r ≠ 0) :
    Tendsto (glmMap μ r) atTop (𝓝 (1 / r)) := by
  have hc : 0 < |r * μ| := abs_pos.mpr (mul_ne_zero hr hμ)
  have hnorm : Tendsto (fun x : ℝ ↦ |glmDenom μ r x|) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ |r * μ| * x - 1) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      have habs_prod : |r * μ| * x ≤ |r * μ * x * (1 - x)| :=
        calc
          |r * μ| * x ≤ |r * μ| * (x * (x - 1)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
          _ = |r * μ| * |x| * |1 - x| := by
            rw [abs_of_nonneg hx0, abs_of_nonpos (by linarith : 1 - x ≤ 0)]; ring
          _ = |r * μ * x * (1 - x)| := by rw [← abs_mul, ← abs_mul]
      have htri : |r * μ * x * (1 - x)| - 1 ≤ |1 + r * μ * x * (1 - x)| := by
        simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (r * μ * x * (1 - x)) (-1)
      rw [glmDenom_eq_expanded]; linarith
    · exact (tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds
  have hinv_abs : Tendsto (fun x : ℝ ↦ |glmDenom μ r x|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm
  have hinv : Tendsto (fun x : ℝ ↦ (glmDenom μ r x)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [abs_inv] using hinv_abs)
  have hlim : Tendsto (fun x : ℝ ↦ (1 - (glmDenom μ r x)⁻¹) / r) atTop (𝓝 ((1 - 0) / r)) :=
    (tendsto_const_nhds.sub hinv).div_const r
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnorm.eventually_gt_atTop 0] with x hx
  exact (glmMap_eq_one_sub_inv_div hr (abs_pos.mp hx)).symm

/-- Horizontal asymptote of `glmMap` as $x \to -\infty$: for $\mu \neq 0$ and $r \neq 0$,
$\lim_{x \to -\infty} f(x) = 1 / r$. -/
theorem tendsto_glmMap_atBot {μ r : ℝ} (hμ : μ ≠ 0) (hr : r ≠ 0) :
    Tendsto (glmMap μ r) atBot (𝓝 (1 / r)) := by
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) atBot atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_neg_atBot_atTop
  exact ((tendsto_glmMap_atTop hμ hr).comp hsub).congr fun x ↦ glmMap_one_sub μ r x

/-- Vertex lower bound on `glmDenom`: when $r \mu \le 0$,
$1 + r \mu / 4 \le \mathrm{glmDenom}(\mu, r, x)$ for all $x \in \mathbb{R}$. -/
theorem glmDenom_ge_of_mul_nonpos {μ r : ℝ} (h : r * μ ≤ 0) (x : ℝ) :
    1 + r * μ / 4 ≤ glmDenom μ r x := by
  rw [glmDenom_apply, Dynamics.logisticMap_eq_vertex_form]
  linarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x - 1 / 2))]

/-- Necessary and sufficient condition for `glmMap μ r` to have no real poles:
$(\forall x \in \mathbb{R},\ \mathrm{glmDenom}(\mu, r, x) \neq 0)$ holds if and only if
$-4 < r \mu \le 0$. -/
theorem forall_glmDenom_ne_zero_iff (μ r : ℝ) :
    (∀ x : ℝ, glmDenom μ r x ≠ 0) ↔ -4 < r * μ ∧ r * μ ≤ 0 := by
  constructor
  · intro h
    by_contra hnot
    have hcases : r * μ ≤ -4 ∨ 0 < r * μ := by
      rcases lt_or_ge (-4) (r * μ) with hlo | hle
      · exact Or.inr (lt_of_not_ge fun hhi ↦ hnot ⟨hlo, hhi⟩)
      · exact Or.inl hle
    have hrm_ne : r * μ ≠ 0 := by rcases hcases with hle | hpos <;> linarith
    have hrad_nn : 0 ≤ (1 + r * μ / 4) / (r * μ) := by
      rcases hcases with hle | hpos
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) hpos.le
    let x₀ : ℝ := 1 / 2 + Real.sqrt ((1 + r * μ / 4) / (r * μ))
    refine h x₀ ?_
    rw [glmDenom_apply, Dynamics.logisticMap_eq_vertex_form]
    have hsq : (x₀ - 1 / 2) ^ 2 = (1 + r * μ / 4) / (r * μ) := by
      dsimp [x₀]; rw [add_sub_cancel_left, Real.sq_sqrt hrad_nn]
    rw [show r * (μ / 4 - μ * (x₀ - 1 / 2) ^ 2) = r * μ / 4 - (r * μ) * (x₀ - 1 / 2) ^ 2 by ring,
      hsq, mul_div_cancel₀ _ hrm_ne]
    ring
  · rintro ⟨hlo, hhi⟩ x
    linarith [glmDenom_ge_of_mul_nonpos hhi x]

/-- Uniform global bound on `glmMap μ r` across $\mathbb{R}$ in the pole-free regime
$r \neq 0$ and $-4 < r \mu \le 0$. -/
theorem exists_abs_glmMap_le {μ r : ℝ} (hr : r ≠ 0) (hlo : -4 < r * μ) (hhi : r * μ ≤ 0) :
    ∃ M ≥ 0, ∀ x : ℝ, |glmMap μ r x| ≤ M := by
  let c : ℝ := 1 + r * μ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨(1 + c⁻¹) / |r|, by positivity, fun x ↦ ?_⟩
  have hge : c ≤ glmDenom μ r x := glmDenom_ge_of_mul_nonpos hhi x
  have hd_pos : 0 < glmDenom μ r x := lt_of_lt_of_le hc hge
  rw [glmMap_eq_one_sub_inv_div hr hd_pos.ne', abs_div]
  gcongr
  have hinv_pos : 0 < (glmDenom μ r x)⁻¹ := inv_pos.mpr hd_pos
  have hinv_le : (glmDenom μ r x)⁻¹ ≤ c⁻¹ := inv_anti₀ hc hge
  have htri := abs_sub (1 : ℝ) (glmDenom μ r x)⁻¹
  rw [abs_one, abs_of_pos hinv_pos] at htri
  linarith

/-- Global boundedness of every fractional Volterra trajectory of `glmMap μ r` for
$0 < \alpha \le 1$ in the pole-free regime $r \neq 0$ and $-4 < r \mu \le 0$. -/
theorem glm_orbit_bounded_of_poleFree {α μ r : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hr : r ≠ 0) (hlo : -4 < r * μ) (hhi : r * μ ≤ 0) (x₀ : ℝ) :
    ∃ B : ℝ, ∀ t : ℕ, |volterraMapOrbit α (glmMap μ r) x₀ t| ≤ B := by
  obtain ⟨M, _, hM⟩ := exists_abs_glmMap_le hr hlo hhi
  exact volterraMapSol_bounded_of_map_bounded h0 h1
    (volterraMapSol_volterraMapOrbit α (glmMap μ r) x₀) fun j ↦ hM _

end MapProperties

/-! ### Equilibria Classification and Local Asymptotic Stability -/

section EquilibriaAndStability

/-- Discriminant $4 r \mu + \mu^2 - 2 r \mu^2 + r^2 \mu^2$ governing real existence of the
nontrivial equilibria $x_2^*$ and $x_3^*$ of `glmMap`. -/
@[expose] def glmDiscriminant (μ r : ℝ) : ℝ := 4 * r * μ + μ ^ 2 - 2 * r * μ ^ 2 + r ^ 2 * μ ^ 2

/-- Unapplied functional form of `glmDiscriminant`. -/
theorem glmDiscriminant_def (μ : ℝ) :
    glmDiscriminant μ = fun r ↦ 4 * r * μ + μ ^ 2 - 2 * r * μ ^ 2 + r ^ 2 * μ ^ 2 := rfl

/-- Pointwise evaluation of `glmDiscriminant`. -/
@[simp, grind =]
theorem glmDiscriminant_apply (μ r : ℝ) :
    glmDiscriminant μ r = 4 * r * μ + μ ^ 2 - 2 * r * μ ^ 2 + r ^ 2 * μ ^ 2 := rfl

/-- Factored form $\mu (4 r + \mu (1 - r)^2)$ of `glmDiscriminant`. -/
theorem glmDiscriminant_eq_factored (μ r : ℝ) :
    glmDiscriminant μ r = μ * (4 * r + μ * (1 - r) ^ 2) := by
  rw [glmDiscriminant_apply]; ring

/-- Parameter-independent trivial equilibrium $x_1^* = 0$ of `glmMap`. -/
@[expose] def glmEq1 : ℝ := 0

/-- Definitional characterization of `glmEq1`. -/
theorem glmEq1_def : glmEq1 = 0 := rfl

/-- Evaluation of `glmEq1`. -/
@[simp, grind =]
theorem glmEq1_eq_zero : glmEq1 = 0 := rfl

/-- Second equilibrium $x_2^* = \frac{\mu + r \mu - \sqrt{\Delta}}{2 r \mu}$ of `glmMap`. -/
@[expose] noncomputable def glmEq2 (μ r : ℝ) : ℝ :=
  (μ + r * μ - Real.sqrt (glmDiscriminant μ r)) / (2 * r * μ)

/-- Unapplied functional form of `glmEq2`. -/
theorem glmEq2_def (μ : ℝ) :
    glmEq2 μ = fun r ↦ (μ + r * μ - Real.sqrt (glmDiscriminant μ r)) / (2 * r * μ) := rfl

/-- Pointwise evaluation of `glmEq2`. -/
@[simp, grind =]
theorem glmEq2_apply (μ r : ℝ) :
    glmEq2 μ r = (μ + r * μ - Real.sqrt (glmDiscriminant μ r)) / (2 * r * μ) := rfl

/-- Third equilibrium $x_3^* = \frac{\mu + r \mu + \sqrt{\Delta}}{2 r \mu}$ of `glmMap`. -/
@[expose] noncomputable def glmEq3 (μ r : ℝ) : ℝ :=
  (μ + r * μ + Real.sqrt (glmDiscriminant μ r)) / (2 * r * μ)

/-- Unapplied functional form of `glmEq3`. -/
theorem glmEq3_def (μ : ℝ) :
    glmEq3 μ = fun r ↦ (μ + r * μ + Real.sqrt (glmDiscriminant μ r)) / (2 * r * μ) := rfl

/-- Pointwise evaluation of `glmEq3`. -/
@[simp, grind =]
theorem glmEq3_apply (μ r : ℝ) :
    glmEq3 μ r = (μ + r * μ + Real.sqrt (glmDiscriminant μ r)) / (2 * r * μ) := rfl

/-- For $\mu > 0$, nonnegativity of `glmDiscriminant μ r` is equivalent to nonnegativity of the
reduced radicand $4 r + \mu - 2 r \mu + r^2 \mu$. -/
theorem glmDiscriminant_nonneg_iff_of_pos {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    0 ≤ glmDiscriminant μ r ↔ 0 ≤ 4 * r + μ - 2 * r * μ + r ^ 2 * μ := by
  rw [show glmDiscriminant μ r = μ * (4 * r + μ - 2 * r * μ + r ^ 2 * μ) by
    rw [glmDiscriminant_apply]; ring, mul_nonneg_iff_of_pos_left hμ]

/-- Split-radical factorization of $\sqrt{\mathrm{glmDiscriminant}(\mu, r)}$ for $\mu \ge 0$. -/
theorem sqrt_glmDiscriminant_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (r : ℝ) :
    Real.sqrt (glmDiscriminant μ r) =
      Real.sqrt μ * Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ) := by
  rw [show glmDiscriminant μ r = μ * (4 * r + μ - 2 * r * μ + r ^ 2 * μ) by
    rw [glmDiscriminant_apply]; ring, Real.sqrt_mul hμ]

/-- Split-radical representation of $x_2^*$ for $\mu > 0$:
$x_2^* = \frac{\mu + r \mu - \sqrt{\mu}\sqrt{4 r + \mu - 2 r \mu + r^2 \mu}}{2 r \mu}$. -/
theorem glmEq2_eq_split_sqrt_of_pos {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    glmEq2 μ r =
      (μ + r * μ - Real.sqrt μ * Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)) / (2 * r * μ) := by
  rw [glmEq2_apply, sqrt_glmDiscriminant_of_nonneg hμ.le]

/-- Split-radical representation of $x_3^*$ for $\mu > 0$:
$x_3^* = \frac{\mu + r \mu + \sqrt{\mu}\sqrt{4 r + \mu - 2 r \mu + r^2 \mu}}{2 r \mu}$. -/
theorem glmEq3_eq_split_sqrt_of_pos {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    glmEq3 μ r =
      (μ + r * μ + Real.sqrt μ * Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)) / (2 * r * μ) := by
  rw [glmEq3_apply, sqrt_glmDiscriminant_of_nonneg hμ.le]

/-- Every equilibrium of `glmMap μ r` has nonzero denominator `glmDenom μ r x ≠ 0`. -/
theorem glmDenom_ne_zero_of_isEquilibrium {μ r x : ℝ} (h : IsEquilibrium (glmMap μ r) x) :
    glmDenom μ r x ≠ 0 := by
  intro hd
  have hx : Dynamics.logisticMap μ x / glmDenom μ r x = x := by simpa [isEquilibrium_iff] using h
  rw [hd, div_zero] at hx; rw [← hx] at hd
  exact one_ne_zero ((glmDenom_at_zero μ r).symm.trans hd)

/-- At any root of $r \mu x^2 - \mu (1 + r) x + (\mu - 1) = 0$, the denominator simplifies to
$\mathrm{glmDenom}(\mu, r, x) = \mu (1 - x)$. -/
theorem glmDenom_eq_of_quad_eq {μ r x : ℝ}
    (hq : r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1) = 0) :
    glmDenom μ r x = μ * (1 - x) := by
  rw [glmDenom_eq_expanded]; linear_combination -hq

/-- At any root of $r \mu x^2 - \mu (1 + r) x + (\mu - 1) = 0$, the denominator `glmDenom μ r x`
is nonzero. -/
theorem glmDenom_ne_zero_of_quad_eq {μ r x : ℝ}
    (hq : r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1) = 0) :
    glmDenom μ r x ≠ 0 := by
  intro hd
  have h2 : μ * (1 - x) = 0 := (glmDenom_eq_of_quad_eq hq).symm.trans hd
  have h3 : glmDenom μ r x = 1 + r * x * (μ * (1 - x)) := by rw [glmDenom_eq_expanded]; ring
  rw [hd, h2, mul_zero, add_zero] at h3
  exact zero_ne_one h3

/-- Exact polynomial characterization of equilibria of `glmMap`: $x$ is an equilibrium if and
only if $x = 0$ or $r \mu x^2 - \mu (1 + r) x + (\mu - 1) = 0$. -/
theorem isEquilibrium_glmMap_iff_quad (μ r x : ℝ) :
    IsEquilibrium (glmMap μ r) x ↔
      x = 0 ∨ r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1) = 0 := by
  constructor
  · intro h
    have hd := glmDenom_ne_zero_of_isEquilibrium h
    have heq : Dynamics.logisticMap μ x = x * glmDenom μ r x :=
      (div_eq_iff hd).mp (by simpa [isEquilibrium_iff] using h)
    rw [Dynamics.logisticMap_apply, glmDenom_eq_expanded] at heq
    exact mul_eq_zero.mp (by linear_combination heq :
      x * (r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1)) = 0)
  · rintro (rfl | hq)
    · simp [isEquilibrium_iff]
    · rw [isEquilibrium_iff, glmMap_apply, div_eq_iff (glmDenom_ne_zero_of_quad_eq hq),
        Dynamics.logisticMap_apply, glmDenom_eq_expanded]
      linear_combination x * hq

private lemma completed_sq_quad (μ r x : ℝ) :
    (2 * r * μ * x - (μ + r * μ)) ^ 2 - glmDiscriminant μ r =
      4 * r * μ * (r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1)) := by
  rw [glmDiscriminant_apply]; ring

private lemma quad_eq_zero_iff_eq_glmEq2_or_glmEq3 {μ r x : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1) = 0 ↔ x = glmEq2 μ r ∨ x = glmEq3 μ r := by
  have h2rm : 2 * r * μ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr) hμ
  have h4rm : 4 * r * μ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr) hμ
  have hmul :
      r * μ * x ^ 2 - μ * (1 + r) * x + (μ - 1) = 0 ↔
        (2 * r * μ * x - (μ + r * μ)) ^ 2 = (Real.sqrt (glmDiscriminant μ r)) ^ 2 := by
    rw [Real.sq_sqrt hΔ, ← sub_eq_zero (a := (2 * r * μ * x - (μ + r * μ)) ^ 2),
      completed_sq_quad, mul_eq_zero, or_iff_right h4rm]
  rw [hmul, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  constructor
  · rintro (hneg | hpos)
    · left; rw [glmEq2_apply, eq_div_iff h2rm, mul_comm]; linarith
    · right; rw [glmEq3_apply, eq_div_iff h2rm, mul_comm]; linarith
  · rintro (rfl | rfl)
    · left; rw [glmEq2_apply, mul_div_cancel₀ _ h2rm]; ring
    · right; rw [glmEq3_apply, mul_div_cancel₀ _ h2rm]; ring

/-- The origin `glmEq1 = 0` is an equilibrium of `glmMap μ r` for all $\mu, r \in \mathbb{R}$. -/
theorem isEquilibrium_glmEq1 (μ r : ℝ) : IsEquilibrium (glmMap μ r) glmEq1 := by
  simp [isEquilibrium_iff]

/-- For $r \neq 0$, $\mu \neq 0$, and $\mathrm{glmDiscriminant}(\mu, r) \ge 0$, the denominator
of `glmMap` is nonzero at `glmEq2 μ r`. -/
theorem glmDenom_glmEq2_ne_zero {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    glmDenom μ r (glmEq2 μ r) ≠ 0 :=
  glmDenom_ne_zero_of_quad_eq ((quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ).mpr (Or.inl rfl))

/-- For $r \neq 0$, $\mu \neq 0$, and $\mathrm{glmDiscriminant}(\mu, r) \ge 0$, the denominator
of `glmMap` is nonzero at `glmEq3 μ r`. -/
theorem glmDenom_glmEq3_ne_zero {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    glmDenom μ r (glmEq3 μ r) ≠ 0 :=
  glmDenom_ne_zero_of_quad_eq ((quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ).mpr (Or.inr rfl))

/-- For $r \neq 0$, $\mu \neq 0$, and $\mathrm{glmDiscriminant}(\mu, r) \ge 0$, `glmEq2 μ r` is an
equilibrium of `glmMap μ r`. -/
theorem isEquilibrium_glmEq2 {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    IsEquilibrium (glmMap μ r) (glmEq2 μ r) :=
  (isEquilibrium_glmMap_iff_quad μ r _).mpr
    (Or.inr ((quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ).mpr (Or.inl rfl)))

/-- For $r \neq 0$, $\mu \neq 0$, and $\mathrm{glmDiscriminant}(\mu, r) \ge 0$, `glmEq3 μ r` is an
equilibrium of `glmMap μ r`. -/
theorem isEquilibrium_glmEq3 {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    IsEquilibrium (glmMap μ r) (glmEq3 μ r) :=
  (isEquilibrium_glmMap_iff_quad μ r _).mpr
    (Or.inr ((quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ).mpr (Or.inr rfl)))

/-- Complete classification of real equilibria of `glmMap μ r` when $r \neq 0$, $\mu \neq 0$, and
$\mathrm{glmDiscriminant}(\mu, r) \ge 0$: the equilibria are precisely $x_1^*$, $x_2^*$, and
$x_3^*$. -/
theorem isEquilibrium_glmMap_iff {μ r x : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    IsEquilibrium (glmMap μ r) x ↔ x = glmEq1 ∨ x = glmEq2 μ r ∨ x = glmEq3 μ r := by
  rw [isEquilibrium_glmMap_iff_quad, quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ, glmEq1_eq_zero]

/-- When $\mathrm{glmDiscriminant}(\mu, r) < 0$, the origin $x = 0$ is the unique real equilibrium
of `glmMap μ r`. -/
theorem isEquilibrium_glmMap_iff_of_disc_neg {μ r x : ℝ} (hΔ : glmDiscriminant μ r < 0) :
    IsEquilibrium (glmMap μ r) x ↔ x = 0 := by
  rw [isEquilibrium_glmMap_iff_quad]
  refine or_iff_left fun hq ↦ ?_
  have hcs := completed_sq_quad μ r x
  rw [hq, mul_zero, sub_eq_zero] at hcs
  linarith [sq_nonneg (2 * r * μ * x - (μ + r * μ))]

/-- At $r = 0$ and $\mu \neq 0$, the equilibria of `glmMap μ 0` are $0$ and $1 - 1 / \mu$. -/
theorem isEquilibrium_glmMap_zero_right {μ x : ℝ} (hμ : μ ≠ 0) :
    IsEquilibrium (glmMap μ 0) x ↔ x = 0 ∨ x = 1 - 1 / μ := by
  rw [isEquilibrium_glmMap_iff_quad]
  refine or_congr_right ⟨fun h ↦ ?_, ?_⟩
  · rw [zero_mul, zero_mul, zero_sub, add_zero] at h
    have hx : μ * x = μ - 1 := by linarith
    rw [← mul_div_cancel_left₀ x hμ, hx, sub_div, div_self hμ]
  · rintro rfl; field_simp; ring

/-- Derivative of `glmMap μ r` at the trivial equilibrium $x_1^* = 0$: $f'(x_1^*) = \mu$. -/
theorem hasDerivAt_glmMap_glmEq1 (μ r : ℝ) : HasDerivAt (glmMap μ r) μ glmEq1 := by
  refine (hasDerivAt_glmMap (by simp : glmDenom μ r glmEq1 ≠ 0)).congr_deriv ?_; simp

/-- Pointwise evaluation `deriv (glmMap μ r) 0 = μ`, independent of $r$. -/
@[simp]
theorem deriv_glmMap_zero (μ r : ℝ) : deriv (glmMap μ r) 0 = μ :=
  (hasDerivAt_glmMap_glmEq1 μ r).deriv

/-- Asymptotic stability of $x_1^* = 0$ for `glmMap μ r` of fractional order $0 < \alpha \le 1$:
whenever $1 - 2^\alpha < \mu < 1$, $x_1^*$ is asymptotically stable for every $r \in \mathbb{R}$. -/
theorem isAsymptoticallyStable_glmEq1 {α μ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < μ) (hhi : μ < 1) (r : ℝ) :
    IsAsymptoticallyStable α (glmMap μ r) glmEq1 :=
  isAsymptoticallyStable_of_deriv_mem_Ioo h0 h1 (isEquilibrium_glmEq1 μ r)
    (hasDerivAt_glmMap_glmEq1 μ r) hlo hhi

/-- Multiplier $f'(x_2^*) = \frac{4 r (-\mu + \sqrt{\Delta})}{(\mu (r - 1) + \sqrt{\Delta})^2}$ at
the equilibrium $x_2^*$. -/
@[expose] noncomputable def glmDerivEq2 (μ r : ℝ) : ℝ :=
  4 * r * (-μ + Real.sqrt (glmDiscriminant μ r)) /
    (μ * (r - 1) + Real.sqrt (glmDiscriminant μ r)) ^ 2

/-- Unapplied functional form of `glmDerivEq2`. -/
theorem glmDerivEq2_def (μ : ℝ) :
    glmDerivEq2 μ = fun r ↦
      4 * r * (-μ + Real.sqrt (glmDiscriminant μ r)) /
        (μ * (r - 1) + Real.sqrt (glmDiscriminant μ r)) ^ 2 := rfl

/-- Pointwise evaluation of `glmDerivEq2`. -/
@[simp, grind =]
theorem glmDerivEq2_apply (μ r : ℝ) :
    glmDerivEq2 μ r =
      4 * r * (-μ + Real.sqrt (glmDiscriminant μ r)) /
        (μ * (r - 1) + Real.sqrt (glmDiscriminant μ r)) ^ 2 := rfl

/-- Multiplier $f'(x_3^*) = \frac{-4 r (\mu + \sqrt{\Delta})}{(-(\mu (r - 1)) + \sqrt{\Delta})^2}$
at the equilibrium $x_3^*$. -/
@[expose] noncomputable def glmDerivEq3 (μ r : ℝ) : ℝ :=
  -(4 * r * (μ + Real.sqrt (glmDiscriminant μ r))) /
    (-(μ * (r - 1)) + Real.sqrt (glmDiscriminant μ r)) ^ 2

/-- Unapplied functional form of `glmDerivEq3`. -/
theorem glmDerivEq3_def (μ : ℝ) :
    glmDerivEq3 μ = fun r ↦
      -(4 * r * (μ + Real.sqrt (glmDiscriminant μ r))) /
        (-(μ * (r - 1)) + Real.sqrt (glmDiscriminant μ r)) ^ 2 := rfl

/-- Pointwise evaluation of `glmDerivEq3`. -/
@[simp, grind =]
theorem glmDerivEq3_apply (μ r : ℝ) :
    glmDerivEq3 μ r =
      -(4 * r * (μ + Real.sqrt (glmDiscriminant μ r))) /
        (-(μ * (r - 1)) + Real.sqrt (glmDiscriminant μ r)) ^ 2 := rfl

/-- Nonvanishing of $\mu (r - 1) + \sqrt{\Delta}$ when $r \neq 0$, $\mu \neq 0$, and
$\Delta \ge 0$. -/
theorem glmDerivEq2_denom_ne_zero {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    μ * (r - 1) + Real.sqrt (glmDiscriminant μ r) ≠ 0 := by
  intro hz
  have hsq : (Real.sqrt (glmDiscriminant μ r)) ^ 2 = (-(μ * (r - 1))) ^ 2 := by
    rw [show Real.sqrt (glmDiscriminant μ r) = -(μ * (r - 1)) by linarith]
  rw [Real.sq_sqrt hΔ, glmDiscriminant_apply] at hsq
  exact mul_ne_zero (mul_ne_zero (by norm_num) hr) hμ (by linear_combination hsq : 4 * r * μ = 0)

/-- Nonvanishing of $-(\mu (r - 1)) + \sqrt{\Delta}$ when $r \neq 0$, $\mu \neq 0$, and
$\Delta \ge 0$. -/
theorem glmDerivEq3_denom_ne_zero {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    -(μ * (r - 1)) + Real.sqrt (glmDiscriminant μ r) ≠ 0 := by
  intro hz
  have hsq : (Real.sqrt (glmDiscriminant μ r)) ^ 2 = (μ * (r - 1)) ^ 2 := by
    rw [show Real.sqrt (glmDiscriminant μ r) = μ * (r - 1) by linarith]
  rw [Real.sq_sqrt hΔ, glmDiscriminant_apply] at hsq
  exact mul_ne_zero (mul_ne_zero (by norm_num) hr) hμ (by linear_combination hsq : 4 * r * μ = 0)

/-- Derivative of `glmMap μ r` at the equilibrium $x_2^*$ when $r \neq 0$, $\mu \neq 0$, and
$\mathrm{glmDiscriminant}(\mu, r) \ge 0$. -/
theorem hasDerivAt_glmMap_glmEq2 {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    HasDerivAt (glmMap μ r) (glmDerivEq2 μ r) (glmEq2 μ r) := by
  have hq := (quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ).mpr (Or.inl rfl)
  refine (hasDerivAt_glmMap_quotient (glmDenom_ne_zero_of_quad_eq hq)).congr_deriv ?_
  rw [(hasDerivAt_logisticMap_local μ (glmEq2 μ r)).deriv, glmDenom_eq_of_quad_eq hq]
  have hnum : μ * (1 - 2 * glmEq2 μ r) = (-μ + Real.sqrt (glmDiscriminant μ r)) / r := by
    rw [glmEq2_apply]; field_simp; ring
  have hden :
      μ * (1 - glmEq2 μ r) = (μ * (r - 1) + Real.sqrt (glmDiscriminant μ r)) / (2 * r) := by
    rw [glmEq2_apply]; field_simp; ring
  have hne := glmDerivEq2_denom_ne_zero hr hμ hΔ
  rw [hnum, hden, glmDerivEq2_apply]; field_simp; ring

/-- Evaluation of `deriv (glmMap μ r) (glmEq2 μ r)`. -/
theorem deriv_glmMap_glmEq2 {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    deriv (glmMap μ r) (glmEq2 μ r) = glmDerivEq2 μ r :=
  (hasDerivAt_glmMap_glmEq2 hr hμ hΔ).deriv

/-- Derivative of `glmMap μ r` at the equilibrium $x_3^*$ when $r \neq 0$, $\mu \neq 0$, and
$\mathrm{glmDiscriminant}(\mu, r) \ge 0$. -/
theorem hasDerivAt_glmMap_glmEq3 {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    HasDerivAt (glmMap μ r) (glmDerivEq3 μ r) (glmEq3 μ r) := by
  have hq := (quad_eq_zero_iff_eq_glmEq2_or_glmEq3 hr hμ hΔ).mpr (Or.inr rfl)
  refine (hasDerivAt_glmMap_quotient (glmDenom_ne_zero_of_quad_eq hq)).congr_deriv ?_
  rw [(hasDerivAt_logisticMap_local μ (glmEq3 μ r)).deriv, glmDenom_eq_of_quad_eq hq]
  have hnum : μ * (1 - 2 * glmEq3 μ r) = -(μ + Real.sqrt (glmDiscriminant μ r)) / r := by
    rw [glmEq3_apply]; field_simp; ring
  have hden :
      μ * (1 - glmEq3 μ r) = -(-(μ * (r - 1)) + Real.sqrt (glmDiscriminant μ r)) / (2 * r) := by
    rw [glmEq3_apply]; field_simp; ring
  have hne := glmDerivEq3_denom_ne_zero hr hμ hΔ
  rw [hnum, hden, glmDerivEq3_apply]; field_simp; ring

/-- Evaluation of `deriv (glmMap μ r) (glmEq3 μ r)`. -/
theorem deriv_glmMap_glmEq3 {μ r : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0)
    (hΔ : 0 ≤ glmDiscriminant μ r) :
    deriv (glmMap μ r) (glmEq3 μ r) = glmDerivEq3 μ r :=
  (hasDerivAt_glmMap_glmEq3 hr hμ hΔ).deriv

/-- Split-radical representation of $f'(x_2^*)$ for $\mu > 0$:
$$f'(x_2^*) = \frac{4 r (-\sqrt{\mu} + \sqrt{4 r + \mu - 2 r \mu + r^2 \mu})}
{\sqrt{\mu} ((-1 + r)\sqrt{\mu} + \sqrt{4 r + \mu - 2 r \mu + r^2 \mu})^2}.$$ -/
theorem glmDerivEq2_eq_split_sqrt_of_pos {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    glmDerivEq2 μ r =
      4 * r * (-Real.sqrt μ + Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)) /
        (Real.sqrt μ *
          ((-1 + r) * Real.sqrt μ + Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)) ^ 2) := by
  let s : ℝ := Real.sqrt μ
  let R : ℝ := Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  rw [glmDerivEq2_apply, sqrt_glmDiscriminant_of_nonneg hμ.le]
  change 4 * r * (-μ + s * R) / (μ * (r - 1) + s * R) ^ 2 =
    4 * r * (-s + R) / (s * ((-1 + r) * s + R) ^ 2)
  rw [← Real.sq_sqrt hμ.le,
    show 4 * r * (-s ^ 2 + s * R) = s * (4 * r * (-s + R)) by ring,
    show (s ^ 2 * (r - 1) + s * R) ^ 2 = s * (s * ((-1 + r) * s + R) ^ 2) by ring,
    mul_div_mul_left _ _ hs_ne]

/-- Split-radical representation of $f'(x_3^*)$ for $\mu > 0$:
$$f'(x_3^*) = -\frac{4 r (\sqrt{\mu} + \sqrt{4 r + \mu - 2 r \mu + r^2 \mu})}
{\sqrt{\mu} ((-(-1 + r)\sqrt{\mu}) + \sqrt{4 r + \mu - 2 r \mu + r^2 \mu})^2}.$$ -/
theorem glmDerivEq3_eq_split_sqrt_of_pos {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    glmDerivEq3 μ r =
      -(4 * r * (Real.sqrt μ + Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)) /
        (Real.sqrt μ *
          (-((-1 + r) * Real.sqrt μ) + Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)) ^ 2)) := by
  let s : ℝ := Real.sqrt μ
  let R : ℝ := Real.sqrt (4 * r + μ - 2 * r * μ + r ^ 2 * μ)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  rw [glmDerivEq3_apply, sqrt_glmDiscriminant_of_nonneg hμ.le, neg_div]
  change -(4 * r * (μ + s * R) / (-(μ * (r - 1)) + s * R) ^ 2) =
    -(4 * r * (s + R) / (s * (-((-1 + r) * s) + R) ^ 2))
  congr 1
  rw [← Real.sq_sqrt hμ.le,
    show 4 * r * (s ^ 2 + s * R) = s * (4 * r * (s + R)) by ring,
    show (-(s ^ 2 * (r - 1)) + s * R) ^ 2 = s * (s * (-((-1 + r) * s) + R) ^ 2) by ring,
    mul_div_mul_left _ _ hs_ne]

/-- Asymptotic stability of the equilibrium $x_2^*$ for `glmMap μ r` of fractional order
$0 < \alpha \le 1$ when $r \neq 0$, $\mu \neq 0$, $\mathrm{glmDiscriminant}(\mu, r) \ge 0$, and
$1 - 2^\alpha < \mathrm{glmDerivEq2}(\mu, r) < 1$. -/
theorem isAsymptoticallyStable_glmEq2 {α μ r : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hr : r ≠ 0) (hμ : μ ≠ 0) (hΔ : 0 ≤ glmDiscriminant μ r)
    (hlo : 1 - (2 : ℝ) ^ α < glmDerivEq2 μ r) (hhi : glmDerivEq2 μ r < 1) :
    IsAsymptoticallyStable α (glmMap μ r) (glmEq2 μ r) :=
  isAsymptoticallyStable_of_deriv_mem_Ioo h0 h1 (isEquilibrium_glmEq2 hr hμ hΔ)
    (hasDerivAt_glmMap_glmEq2 hr hμ hΔ) hlo hhi

/-- Asymptotic stability of the equilibrium $x_3^*$ for `glmMap μ r` of fractional order
$0 < \alpha \le 1$ when $r \neq 0$, $\mu \neq 0$, $\mathrm{glmDiscriminant}(\mu, r) \ge 0$, and
$1 - 2^\alpha < \mathrm{glmDerivEq3}(\mu, r) < 1$. -/
theorem isAsymptoticallyStable_glmEq3 {α μ r : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hr : r ≠ 0) (hμ : μ ≠ 0) (hΔ : 0 ≤ glmDiscriminant μ r)
    (hlo : 1 - (2 : ℝ) ^ α < glmDerivEq3 μ r) (hhi : glmDerivEq3 μ r < 1) :
    IsAsymptoticallyStable α (glmMap μ r) (glmEq3 μ r) :=
  isAsymptoticallyStable_of_deriv_mem_Ioo h0 h1 (isEquilibrium_glmEq3 hr hμ hΔ)
    (hasDerivAt_glmMap_glmEq3 hr hμ hΔ) hlo hhi

/-! ### Non-Vacuity Witnesses on Fractional-Order Parameters -/

private lemma one_sub_two_rpow_half_neg : 1 - (2 : ℝ) ^ (1 / 2 : ℝ) < 0 := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  linarith

/-- Concrete fractional-order ($\alpha = 1 / 2$) non-vacuity witness for asymptotic stability of
$x_1^* = 0$ at $\mu = 1 / 2$, $r = -1$. -/
theorem isAsymptoticallyStable_glmEq1_example :
    IsAsymptoticallyStable (1 / 2) (glmMap (1 / 2) (-1)) glmEq1 :=
  isAsymptoticallyStable_glmEq1 (by norm_num) (by norm_num)
    (by linarith [one_sub_two_rpow_half_neg]) (by norm_num) (-1)

/-- Concrete fractional-order ($\alpha = 1 / 2$) non-vacuity witness for asymptotic stability of
$x_2^*$ at $\mu = 9 / 4$, $r = 1$ (where $x_2^* = 1 / 3$ and $f'(x_2^*) = 1 / 3$). -/
theorem isAsymptoticallyStable_glmEq2_example :
    IsAsymptoticallyStable (1 / 2) (glmMap (9 / 4) 1) (glmEq2 (9 / 4) 1) := by
  have hΔ : glmDiscriminant (9 / 4) 1 = 9 := by rw [glmDiscriminant_apply]; norm_num
  have hsqrt : Real.sqrt (glmDiscriminant (9 / 4) 1) = 3 := by
    rw [hΔ, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hderiv : glmDerivEq2 (9 / 4) 1 = 1 / 3 := by rw [glmDerivEq2_apply, hsqrt]; norm_num
  exact isAsymptoticallyStable_glmEq2 (by norm_num) (by norm_num) one_ne_zero (by norm_num)
    (by linarith) (by rw [hderiv]; linarith [one_sub_two_rpow_half_neg])
    (by rw [hderiv]; norm_num)

/-- Concrete fractional-order ($\alpha = 1 / 2$) joint non-vacuity witness at $\mu = 9 / 8$,
$r = -1$: all Volterra orbits are globally bounded (`-4 < r * μ ≤ 0`), $x_3^* = -1 / 3$,
$f'(x_3^*) = 5 / 6$, and $x_3^*$ is asymptotically stable. -/
theorem isAsymptoticallyStable_glmEq3_and_bounded_example :
    IsAsymptoticallyStable (1 / 2) (glmMap (9 / 8) (-1)) (glmEq3 (9 / 8) (-1)) ∧
      ∀ x₀ : ℝ, ∃ B : ℝ, ∀ t : ℕ, |volterraMapOrbit (1 / 2) (glmMap (9 / 8) (-1)) x₀ t| ≤ B := by
  have hΔ : glmDiscriminant (9 / 8) (-1) = 9 / 16 := by rw [glmDiscriminant_apply]; norm_num
  have hsqrt : Real.sqrt (glmDiscriminant (9 / 8) (-1)) = 3 / 4 := by
    rw [hΔ, show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hderiv : glmDerivEq3 (9 / 8) (-1) = 5 / 6 := by rw [glmDerivEq3_apply, hsqrt]; norm_num
  refine ⟨isAsymptoticallyStable_glmEq3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by rw [hderiv]; linarith [one_sub_two_rpow_half_neg])
    (by rw [hderiv]; norm_num), ?_⟩
  exact glm_orbit_bounded_of_poleFree (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end EquilibriaAndStability

end Papers.arxiv_2409_07174
