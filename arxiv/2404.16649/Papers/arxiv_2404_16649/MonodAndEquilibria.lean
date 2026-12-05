module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rand Asswad, Eugenio Cinquemani, Jean-Luc
   Gouzé, "Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent
   reporter measurements", arXiv:2404.16649, https://arxiv.org/abs/2404.16649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16649.BioreactorModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monod Growth Law, Steady States, and Orthant Invariance

This module formalizes the Monod specific growth rate (`\eqref{eq:monod}`) and the equilibrium
classification and orthant forward-invariance results of Subsection 2.2 of
Asswad, Cinquemani, and Gouzé (`arXiv:2404.16649`):

1. **Monod growth kinetics (`\eqref{eq:monod}`)**: `monodRate`, strict monotonicity on
   `[0, \infty)`, explicit inverse `monodInv` on `[0, \mu_{\max})`, bijection `monodEquiv`,
   derivative `monodDeriv`, and global Lipschitz bound on `[0, \infty)`.
2. **Steady-state classification**:
   - Washout equilibrium `washoutEquilibrium = (s_{\mathrm{in}}, 0, 0)ᵀ` and coexistence
     equilibrium `coexistenceEquilibrium` with `s^* = \mu^{-1}(d / (1 - \alpha))`, positive in
     `\Omega \setminus \{e = 0\}` iff `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`.
   - Complete equilibrium classification on `\Omega = \mathbb{R}_+^3`
     (`isFluoEquilibrium_monod_iff`).
3. **Conservation elimination and orthant invariance**:
   - Algebraic elimination of `f(t)` and `s(t)` in terms of `e(t)` (`fluoSolution_state_elim`)
     and convergence of `x(t)` from convergence of `e(t)` (`tendsto_state_of_tendsto_biomass`).
   - Forward invariance of `\Omega = \mathbb{R}_+^3` and `\{e > 0\}` (`fluoSolution_monod_nonneg`).

## Main declarations

- `Papers.arxiv_2404_16649.monodRate`, `Papers.arxiv_2404_16649.monodInv`,
  `Papers.arxiv_2404_16649.monodEquiv`, `Papers.arxiv_2404_16649.strictMonoOn_monodRate`,
  `Papers.arxiv_2404_16649.monodDeriv`, `Papers.arxiv_2404_16649.hasDerivAt_monodRate`,
  `Papers.arxiv_2404_16649.monodRate_sub_le_lipschitz`.
- `Papers.arxiv_2404_16649.IsFluoEquilibrium`,
  `Papers.arxiv_2404_16649.washoutEquilibrium`,
  `Papers.arxiv_2404_16649.coexistenceSubstrate`,
  `Papers.arxiv_2404_16649.coexistenceEquilibrium`,
  `Papers.arxiv_2404_16649.isFluoEquilibrium_monod_iff`,
  `Papers.arxiv_2404_16649.fluoSolution_state_elim`,
  `Papers.arxiv_2404_16649.tendsto_state_of_tendsto_biomass`,
  `Papers.arxiv_2404_16649.fluoSolution_monod_nonneg`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2404.16649`):
- : `monodRate`, `monodInv`, `monodEquiv`, `strictMonoOn_monodRate`.
- : `washoutEquilibrium`, `coexistenceSubstrate`, `coexistenceEquilibrium`,
  `isFluoEquilibrium_monod_iff`, `fluoSolution_monod_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix

namespace Papers.arxiv_2404_16649

noncomputable section

private lemma eq_of_hasDerivAt_eq_zero_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun t ht ↦ (hf t (hint ▸ ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t (hint ▸ ht)).deriv])
  have hanti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
      (fun t ht ↦ (hf t (hint ▸ ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t (hint ▸ ht)).deriv])
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

/-! ### 1. Monod Growth Rate Law (`\eqref{eq:monod}`) -/

section MonodLaw

/-- Monod specific growth rate law `\mu(s) = \mu_{\max} \frac{s}{k_s + s}` (`\eqref{eq:monod}`). -/
def monodRate (mumax ks s : ℝ) : ℝ :=
  mumax * (s / (ks + s))

/-- Definitional formula for `monodRate`. -/
theorem monodRate_def (mumax ks s : ℝ) :
    monodRate mumax ks s = mumax * (s / (ks + s)) := rfl

/-- Evaluation of `monodRate` at `s = 0`. -/
@[simp, grind =]
lemma monodRate_zero (mumax ks : ℝ) : monodRate mumax ks 0 = 0 := by
  simp [monodRate]

/-- Nonnegativity of `monodRate` on `s ≥ 0` when `mumax ≥ 0` and `ks > 0`. -/
theorem monodRate_nonneg {mumax ks s : ℝ} (hmumax : 0 ≤ mumax) (hks : 0 < ks) (hs : 0 ≤ s) :
    0 ≤ monodRate mumax ks s := by
  rw [monodRate_def]
  exact mul_nonneg hmumax (div_nonneg hs (by linarith))

/-- Strict positivity of `monodRate` on `s > 0` when `mumax > 0` and `ks > 0`. -/
theorem monodRate_pos {mumax ks s : ℝ} (hmumax : 0 < mumax) (hks : 0 < ks) (hs : 0 < s) :
    0 < monodRate mumax ks s := by
  rw [monodRate_def]
  exact mul_pos hmumax (div_pos hs (by linarith))

/-- Strict upper bound `\mu(s) < \mu_{\max}` on `s ≥ 0` when `\mu_{\max} > 0` and `k_s > 0`. -/
theorem monodRate_lt_mumax {mumax ks s : ℝ} (hmumax : 0 < mumax) (hks : 0 < ks) (hs : 0 ≤ s) :
    monodRate mumax ks s < mumax := by
  rw [monodRate_def]
  have hden : 0 < ks + s := by linarith
  have hdiv : s / (ks + s) < 1 := (div_lt_one hden).mpr (by linarith)
  nlinarith

/-- Strict monotonicity of `monodRate mumax ks` on `[0, \infty)`. -/
theorem strictMonoOn_monodRate {mumax ks : ℝ} (hmumax : 0 < mumax) (hks : 0 < ks) :
    StrictMonoOn (monodRate mumax ks) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  simp only [Set.mem_Ici] at hs₁ hs₂
  rw [monodRate_def, monodRate_def]
  have h1 : 0 < ks + s₁ := by linarith
  have h2 : 0 < ks + s₂ := by linarith
  have hdiv : s₁ / (ks + s₁) < s₂ / (ks + s₂) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  exact mul_lt_mul_of_pos_left hdiv hmumax

/-- Explicit inverse `\mu^{-1}(y) = \frac{k_s y}{\mu_{\max} - y}` of the Monod growth rate on
`[0, \mu_{\max})`. -/
def monodInv (mumax ks y : ℝ) : ℝ :=
  ks * y / (mumax - y)

/-- Definitional formula for `monodInv`. -/
theorem monodInv_def (mumax ks y : ℝ) :
    monodInv mumax ks y = ks * y / (mumax - y) := rfl

/-- Left inverse property `monodInv mumax ks (monodRate mumax ks s) = s` for `s ≥ 0`. -/
theorem monodInv_monodRate {mumax ks s : ℝ} (hmumax : 0 < mumax) (hks : 0 < ks) (hs : 0 ≤ s) :
    monodInv mumax ks (monodRate mumax ks s) = s := by
  have hden1 : ks + s ≠ 0 := by linarith
  have hden2 : mumax - monodRate mumax ks s ≠ 0 :=
    ne_of_gt (sub_pos.mpr (monodRate_lt_mumax hmumax hks hs))
  rw [monodRate_def] at hden2
  rw [monodInv_def, monodRate_def]
  field_simp [hden1, hden2, hks.ne']
  ring

/-- Right inverse property `monodRate mumax ks (monodInv mumax ks y) = y` for `0 ≤ y < mumax`. -/
theorem monodRate_monodInv {mumax ks y : ℝ} (hks : 0 < ks) (hy0 : 0 ≤ y) (hym : y < mumax) :
    monodRate mumax ks (monodInv mumax ks y) = y := by
  have hsub : 0 < mumax - y := sub_pos.mpr hym
  have hinv_nn : 0 ≤ monodInv mumax ks y := div_nonneg (mul_nonneg hks.le hy0) hsub.le
  have hden1 : ks + monodInv mumax ks y ≠ 0 := by linarith
  have hden2 : mumax - y ≠ 0 := hsub.ne'
  rw [monodInv_def] at hden1
  rw [monodRate_def, monodInv_def]
  field_simp [hden1, hden2]
  ring

/-- Bijection between `[0, \infty)` and `[0, \mu_{\max})` induced by the Monod growth law. -/
def monodEquiv {mumax ks : ℝ} (hmumax : 0 < mumax) (hks : 0 < ks) :
    Set.Ici (0 : ℝ) ≃ Set.Ico (0 : ℝ) mumax where
  toFun s := ⟨monodRate mumax ks s.1,
    monodRate_nonneg hmumax.le hks s.2, monodRate_lt_mumax hmumax hks s.2⟩
  invFun y := ⟨monodInv mumax ks y.1,
    div_nonneg (mul_nonneg hks.le y.2.1) (sub_pos.mpr y.2.2).le⟩
  left_inv s := Subtype.ext (monodInv_monodRate hmumax hks s.2)
  right_inv y := Subtype.ext (monodRate_monodInv hks y.2.1 y.2.2)

/-- Derivative formula `\mu'(s) = \frac{\mu_{\max} k_s}{(k_s + s)^2}`. -/
def monodDeriv (mumax ks s : ℝ) : ℝ :=
  mumax * ks / (ks + s) ^ 2

/-- Definitional formula for `monodDeriv`. -/
theorem monodDeriv_def (mumax ks s : ℝ) :
    monodDeriv mumax ks s = mumax * ks / (ks + s) ^ 2 := rfl

/-- `monodRate mumax ks` is differentiable at every `s` with `ks + s ≠ 0` with derivative
`monodDeriv mumax ks s`. -/
theorem hasDerivAt_monodRate (mumax ks : ℝ) {s : ℝ} (hden : ks + s ≠ 0) :
    HasDerivAt (monodRate mumax ks) (monodDeriv mumax ks s) s := by
  have hd := ((hasDerivAt_id s).div ((hasDerivAt_id s).const_add ks) hden).const_mul mumax
  change HasDerivAt (monodRate mumax ks) _ s at hd
  convert hd using 1
  rw [monodDeriv]
  simp only [id_eq]
  field_simp [hden]
  ring

/-- Global Lipschitz bound `|\mu(s_1) - \mu(s_2)| \le \frac{\mu_{\max}}{k_s} |s_1 - s_2|` on
`s_1, s_2 \ge 0`. -/
theorem monodRate_sub_le_lipschitz {mumax ks s₁ s₂ : ℝ} (hmumax : 0 ≤ mumax) (hks : 0 < ks)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |monodRate mumax ks s₁ - monodRate mumax ks s₂| ≤ (mumax / ks) * |s₁ - s₂| := by
  have h1 : 0 < ks + s₁ := by linarith
  have h2 : 0 < ks + s₂ := by linarith
  have hdiff : monodRate mumax ks s₁ - monodRate mumax ks s₂ =
      (mumax * ks / ((ks + s₁) * (ks + s₂))) * (s₁ - s₂) := by
    rw [monodRate_def, monodRate_def]
    field_simp [h1.ne', h2.ne']
    ring
  rw [hdiff, abs_mul]
  have hcoeff_nn : 0 ≤ mumax * ks / ((ks + s₁) * (ks + s₂)) :=
    div_nonneg (mul_nonneg hmumax hks.le) (mul_pos h1 h2).le
  rw [abs_of_nonneg hcoeff_nn]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hprod : ks ^ 2 ≤ (ks + s₁) * (ks + s₂) := by nlinarith
  rw [div_le_div_iff₀ (mul_pos h1 h2) hks]
  nlinarith

end MonodLaw

/-! ### 2. Steady States and Conservation Elimination -/

section SteadyStates

/-- Equilibrium condition for autonomous growth kinetics `\mu : \mathbb{R} \to \mathbb{R}`
depending on substrate concentration `s = x_0`. -/
def IsFluoEquilibrium (mu : ℝ → ℝ) (alpha sin gamma d : ℝ) (x : Fin 3 → ℝ) : Prop :=
  fluoRhs (fun y _ ↦ mu (y 0)) alpha sin gamma d x 0 = 0

/-- The washout equilibrium `x_{\mathrm{washout}} = (s_{\mathrm{in}}, 0, 0)ᵀ`. -/
def washoutEquilibrium (sin : ℝ) : Fin 3 → ℝ :=
  ![sin, 0, 0]

/-- Definitional formula for `washoutEquilibrium`. -/
theorem washoutEquilibrium_def (sin : ℝ) :
    washoutEquilibrium sin = ![sin, 0, 0] := rfl

/-- `washoutEquilibrium sin` is always an equilibrium of (`\eqref{eq:fluo}`) regardless of `\mu`. -/
theorem isFluoEquilibrium_washoutEquilibrium (mu : ℝ → ℝ) (alpha sin gamma d : ℝ) :
    IsFluoEquilibrium mu alpha sin gamma d (washoutEquilibrium sin) := by
  rw [IsFluoEquilibrium]
  ext i
  fin_cases i <;> simp [washoutEquilibrium]

/-- Coexistence equilibrium substrate concentration `s^* = \mu^{-1}(d / (1 - \alpha))`. -/
def coexistenceSubstrate (mumax ks alpha d : ℝ) : ℝ :=
  monodInv mumax ks (d / (1 - alpha))

/-- Coexistence steady state
`x^* = (s^*, \gamma(1-\alpha)(s_{\mathrm{in}} - s^*), \gamma\alpha(s_{\mathrm{in}} - s^*))ᵀ`. -/
def coexistenceEquilibrium (mumax ks alpha sin gamma d : ℝ) : Fin 3 → ℝ :=
  let sStar := coexistenceSubstrate mumax ks alpha d
  ![sStar, gamma * (1 - alpha) * (sin - sStar), gamma * alpha * (sin - sStar)]

/-- Definitional formula for `coexistenceEquilibrium`. -/
theorem coexistenceEquilibrium_def (mumax ks alpha sin gamma d : ℝ) :
    coexistenceEquilibrium mumax ks alpha sin gamma d =
      let sStar := coexistenceSubstrate mumax ks alpha d
      ![sStar, gamma * (1 - alpha) * (sin - sStar), gamma * alpha * (sin - sStar)] := rfl

/-- Positivity characterization of `coexistenceEquilibrium`: all three concentrations
`(s^*, e^*, f^*)` are strictly positive if and only if `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`. -/
theorem coexistenceEquilibrium_pos_iff {mumax ks alpha sin gamma d : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hsin : 0 < sin) (hgamma : 0 < gamma) (hd : 0 < d) :
    (0 < coexistenceEquilibrium mumax ks alpha sin gamma d 0 ∧
     0 < coexistenceEquilibrium mumax ks alpha sin gamma d 1 ∧
     0 < coexistenceEquilibrium mumax ks alpha sin gamma d 2) ↔
    d / (1 - alpha) < monodRate mumax ks sin := by
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hy_pos : 0 < d / (1 - alpha) := div_pos hd h1a
  have hsin_lt : monodRate mumax ks sin < mumax := monodRate_lt_mumax hmumax hks hsin.le
  constructor
  · rintro ⟨hs_pos, he_pos, -⟩
    have hdiff_pos : 0 < sin - coexistenceSubstrate mumax ks alpha d := by
      have : 0 < gamma * (1 - alpha) * (sin - coexistenceSubstrate mumax ks alpha d) := he_pos
      nlinarith [mul_pos hgamma h1a]
    have hs_lt_sin : coexistenceSubstrate mumax ks alpha d < sin := sub_pos.mp hdiff_pos
    have hmono := strictMonoOn_monodRate hmumax hks hs_pos.le hsin.le hs_lt_sin
    have hym : d / (1 - alpha) < mumax := by
      by_contra hge
      push Not at hge
      have hden_le : mumax - d / (1 - alpha) ≤ 0 := sub_nonpos.mpr hge
      have hnum_pos : 0 < ks * (d / (1 - alpha)) := mul_pos hks hy_pos
      have hs_le : coexistenceSubstrate mumax ks alpha d ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hnum_pos.le hden_le
      dsimp [coexistenceEquilibrium] at hs_pos
      linarith
    dsimp [coexistenceEquilibrium, coexistenceSubstrate] at hmono
    rwa [monodRate_monodInv hks hy_pos.le hym] at hmono
  · intro hlt
    have hym : d / (1 - alpha) < mumax := hlt.trans hsin_lt
    have hs_pos : 0 < coexistenceSubstrate mumax ks alpha d :=
      div_pos (mul_pos hks hy_pos) (sub_pos.mpr hym)
    have hmu_eq : monodRate mumax ks (coexistenceSubstrate mumax ks alpha d) = d / (1 - alpha) :=
      monodRate_monodInv hks hy_pos.le hym
    have hs_lt_sin : coexistenceSubstrate mumax ks alpha d < sin := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [heq] at hlt; linarith
      · have := strictMonoOn_monodRate hmumax hks hsin.le hs_pos.le hgt
        linarith
    refine ⟨hs_pos, ?_, ?_⟩
    · exact mul_pos (mul_pos hgamma h1a) (sub_pos.mpr hs_lt_sin)
    · exact mul_pos (mul_pos hgamma halpha0) (sub_pos.mpr hs_lt_sin)

/-- When `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`, `coexistenceEquilibrium` is an equilibrium of
(`\eqref{eq:fluo}`). -/
theorem isFluoEquilibrium_coexistenceEquilibrium {mumax ks alpha sin gamma d : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha1 : alpha < 1)
    (hsin : 0 < sin) (hgamma : 0 < gamma) (hd : 0 < d)
    (hlt : d / (1 - alpha) < monodRate mumax ks sin) :
    IsFluoEquilibrium (monodRate mumax ks) alpha sin gamma d
      (coexistenceEquilibrium mumax ks alpha sin gamma d) := by
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hym : d / (1 - alpha) < mumax := hlt.trans (monodRate_lt_mumax hmumax hks hsin.le)
  have hmu_eq : monodRate mumax ks (coexistenceSubstrate mumax ks alpha d) = d / (1 - alpha) :=
    monodRate_monodInv hks (div_pos hd h1a).le hym
  rw [IsFluoEquilibrium]
  ext i
  fin_cases i <;>
    simp [coexistenceEquilibrium, fluoRhs_zero, fluoRhs_one, fluoRhs_two, hmu_eq] <;>
    field_simp [h1a.ne', hgamma.ne', hd.ne'] <;>
    ring

/-- **Complete classification of steady states in `\Omega = \mathbb{R}_+^3`**:
- If `\mu(s_{\mathrm{in}}) \le d / (1 - \alpha)`, the equilibrium set in `\Omega` is the singleton
  `\{x_{\mathrm{washout}}\}`.
- If `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`, the equilibrium set in `\Omega` consists of
  `x_{\mathrm{washout}}` and `x^* = coexistenceEquilibrium`
  (with `x^* \neq x_{\mathrm{washout}}`). -/
theorem isFluoEquilibrium_monod_iff {mumax ks alpha sin gamma d : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hsin : 0 < sin) (hgamma : 0 < gamma) (hd : 0 < d) {x : Fin 3 → ℝ}
    (hx_nn : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) :
    IsFluoEquilibrium (monodRate mumax ks) alpha sin gamma d x ↔
      x = washoutEquilibrium sin ∨
        (d / (1 - alpha) < monodRate mumax ks sin ∧
          x = coexistenceEquilibrium mumax ks alpha sin gamma d) := by
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  constructor
  · intro heq
    rw [IsFluoEquilibrium] at heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [fluoRhs_zero, fluoRhs_one, fluoRhs_two, Pi.zero_apply] at h0 h1 h2
    by_cases he_zero : x 1 = 0
    · left
      rw [he_zero] at h0 h2
      simp only [mul_zero, zero_add, zero_sub, neg_eq_zero] at h0 h2
      have hs_eq : x 0 = sin := by nlinarith
      have hf_eq : x 2 = 0 := by nlinarith
      ext i
      fin_cases i <;> simp [washoutEquilibrium, hs_eq, he_zero, hf_eq]
    · right
      have he_pos : 0 < x 1 := lt_of_le_of_ne hx_nn.2.1 (Ne.symm he_zero)
      have hfac : ((1 - alpha) * monodRate mumax ks (x 0) - d) * x 1 = 0 := by linarith
      have hmu_branch : (1 - alpha) * monodRate mumax ks (x 0) - d = 0 :=
        (mul_eq_zero.mp hfac).resolve_right he_zero
      have hmu_eq : monodRate mumax ks (x 0) = d / (1 - alpha) := by
        rw [eq_div_iff h1a.ne']; linarith
      have hs_eq : x 0 = coexistenceSubstrate mumax ks alpha d := by
        rw [coexistenceSubstrate, ← hmu_eq, monodInv_monodRate hmumax hks hx_nn.1]
      have hf_eq : x 2 = (alpha / d) * monodRate mumax ks (x 0) * x 1 := by
        rw [eq_comm, ← sub_eq_zero]
        have : alpha * monodRate mumax ks (x 0) * x 1 - d * x 2 = 0 := h2
        field_simp [hd.ne']; linarith
      have he_eq : x 1 = gamma * (1 - alpha) * (sin - coexistenceSubstrate mumax ks alpha d) := by
        rw [hmu_eq, hs_eq] at h0
        field_simp [hgamma.ne', h1a.ne', hd.ne'] at h0 ⊢
        simp only [mul_zero] at h0
        nlinarith
      have hf_eq' : x 2 = gamma * alpha * (sin - coexistenceSubstrate mumax ks alpha d) := by
        rw [hf_eq, hmu_eq, he_eq]
        field_simp [h1a.ne', hd.ne']
      have hcoex_eq : x = coexistenceEquilibrium mumax ks alpha sin gamma d := by
        ext i
        fin_cases i <;> simp [coexistenceEquilibrium, hs_eq, he_eq, hf_eq']
      have hpos_coex : 0 < coexistenceEquilibrium mumax ks alpha sin gamma d 0 ∧
          0 < coexistenceEquilibrium mumax ks alpha sin gamma d 1 ∧
          0 < coexistenceEquilibrium mumax ks alpha sin gamma d 2 := by
        rw [← hcoex_eq]
        refine ⟨?_, he_pos, ?_⟩
        · rw [hs_eq]
          have hym : d / (1 - alpha) < mumax := by
            rw [← hmu_eq]; exact monodRate_lt_mumax hmumax hks hx_nn.1
          exact div_pos (mul_pos hks (div_pos hd h1a)) (sub_pos.mpr hym)
        · rw [hf_eq, hmu_eq]
          positivity
      exact ⟨(coexistenceEquilibrium_pos_iff hmumax hks halpha0 halpha1 hsin hgamma hd).mp
        hpos_coex, hcoex_eq⟩
  · rintro (rfl | ⟨hlt, rfl⟩)
    · exact isFluoEquilibrium_washoutEquilibrium _ _ _ _ _
    · exact isFluoEquilibrium_coexistenceEquilibrium hmumax hks halpha1 hsin hgamma hd hlt

/-- Algebraic elimination of `f(t)` and `s(t)` in terms of `e(t)` and the decaying conservation
residuals along any trajectory of (`\eqref{eq:fluo}`) on `Set.Ici t₀`. -/
theorem fluoSolution_state_elim {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ : ℝ} (halpha0 : alpha ≠ 0) (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    {t : ℝ} (ht : t₀ ≤ t) :
    let sigma1_res := x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin
    let sigma2_0 := x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2
    x t 2 = (alpha / (1 - alpha)) * (x t 1 - sigma2_0 * Real.exp (-d * (t - t₀))) ∧
    x t 0 = sin - (1 / (gamma * (1 - alpha))) * x t 1 +
      (sigma1_res + (1 / (gamma * (1 - alpha))) * sigma2_0) * Real.exp (-d * (t - t₀)) := by
  intro sigma1_res sigma2_0
  obtain ⟨hcons1, hcons2⟩ := fluoSolution_conservation_components halpha0 hgamma hx ht
  have hf : x t 2 = (alpha / (1 - alpha)) * (x t 1 - sigma2_0 * Real.exp (-d * (t - t₀))) := by
    dsimp [sigma2_0] at hcons2 ⊢
    field_simp [halpha0, halpha1] at hcons2 ⊢
    simp only [← neg_mul] at hcons2 ⊢
    linarith
  refine ⟨hf, ?_⟩
  rw [hf] at hcons1
  dsimp [sigma1_res, sigma2_0] at hcons1 ⊢
  field_simp [halpha0, halpha1, hgamma] at hcons1 ⊢
  simp only [← neg_mul] at hcons1 ⊢
  linarith

/-- If `x(t) 1 → eStar` as `t → ∞` along a solution of (`\eqref{eq:fluo}`), then `x(t)` converges
to `(s_{\mathrm{in}} - \frac{e^*}{\gamma(1-\alpha)}, e^*, \frac{\alpha}{1-\alpha} e^*)ᵀ`. -/
theorem tendsto_state_of_tendsto_biomass {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ eStar : ℝ} (halpha0 : alpha ≠ 0) (halpha1 : 1 - alpha ≠ 0)
    (hgamma : gamma ≠ 0) (hd : 0 < d)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    (he_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 eStar)) :
    Tendsto x atTop
      (𝓝 ![sin - (1 / (gamma * (1 - alpha))) * eStar, eStar, (alpha / (1 - alpha)) * eStar]) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-d * (t - t₀))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have hlim : Tendsto (fun t ↦ sin - (1 / (gamma * (1 - alpha))) * x t 1 +
        ((x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin) +
          (1 / (gamma * (1 - alpha))) * (x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2)) *
          Real.exp (-d * (t - t₀))) atTop
        (𝓝 (sin - (1 / (gamma * (1 - alpha))) * eStar +
          ((x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin) +
            (1 / (gamma * (1 - alpha))) * (x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2)) * 0)) :=
      (tendsto_const_nhds.sub (he_lim.const_mul _)).add (hexp.const_mul _)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (fluoSolution_state_elim halpha0 halpha1 hgamma hx ht).2.symm
  · exact he_lim
  · have hlim : Tendsto (fun t ↦ (alpha / (1 - alpha)) *
        (x t 1 - (x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2) * Real.exp (-d * (t - t₀)))) atTop
        (𝓝 ((alpha / (1 - alpha)) * (eStar - (x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2) * 0))) :=
      (he_lim.sub (hexp.const_mul _)).const_mul _
    simp only [mul_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (fluoSolution_state_elim halpha0 halpha1 hgamma hx ht).1.symm

private lemma const_of_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ u ∈ Set.Icc a b, HasDerivAt g 0 u) : g b = g a := by
  have hanti : AntitoneOn g (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · exact fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [(hg u (interior_subset hu)).deriv]
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [(hg u (interior_subset hu)).deriv]
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

/-- **Forward invariance of `\Omega = \mathbb{R}_+^3` and `\{e > 0\}` for Monod kinetics**:
any classical solution of (`\eqref{eq:fluo}`) on `[t_0, \infty)` starting in `\Omega` remains in
`\Omega` for all `t \ge t_0`, and preserves `e(t) > 0` whenever `e(t_0) > 0`. -/
theorem fluoSolution_monod_nonneg {mumax ks alpha sin gamma d t₀ : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha0 : 0 ≤ alpha) (hsin : 0 < sin) (hd : 0 < d)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution (fun y _ ↦ monodRate mumax ks (y 0)) alpha sin gamma d (Set.Ici t₀) x)
    (hs₀ : 0 ≤ x t₀ 0) (he₀ : 0 ≤ x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) :
    (∀ t ≥ t₀, 0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧ 0 ≤ x t 2) ∧
    (0 < x t₀ 1 → ∀ t ≥ t₀, 0 < x t 1) := by
  have hx0_cont : ContinuousOn (fun u ↦ x u 0) (Set.Ici t₀) := fun u hu ↦
    ((hasDerivAt_pi.mp (hx u hu)) 0).continuousAt.continuousWithinAt
  have hse_nonneg : ∀ T ≥ t₀, ∀ t ∈ Set.Icc t₀ T, 0 ≤ x t 0 ∧ 0 ≤ x t 1 := by
    intro T hT
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {u | u ∈ Set.Icc t₀ T ∧ (x u 0 < 0 ∨ x u 1 < 0)}
    have hS_bdd : BddBelow S := ⟨t₀, fun u hu ↦ hu.1.1⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hbad⟩ := hnot
      refine ⟨t, ht, ?_⟩
      by_cases h0 : x t 0 < 0
      · exact Or.inl h0
      · exact Or.inr (hbad (not_lt.mp h0))
    let v₀ : ℝ := sInf S
    have hv₀_mem_Icc : v₀ ∈ Set.Icc t₀ T :=
      ⟨le_csInf hS_ne fun u hu ↦ hu.1.1, by
        obtain ⟨u, hu⟩ := hS_ne
        exact (csInf_le hS_bdd hu).trans hu.1.2⟩
    have hnonneg_before : ∀ s ∈ Set.Ico t₀ v₀, 0 ≤ x s 0 ∧ 0 ≤ x s 1 := by
      intro s hs
      by_contra hneg
      rw [not_and_or, not_le, not_le] at hneg
      have hmem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hv₀_mem_Icc.2⟩, hneg⟩
      exact not_lt_of_ge (csInf_le hS_bdd hmem) hs.2
    have hv₀_nn : 0 ≤ x v₀ 0 ∧ 0 ≤ x v₀ 1 := by
      rcases eq_or_lt_of_le hv₀_mem_Icc.1 with heq | hgt
      · rw [← heq]; exact ⟨hs₀, he₀⟩
      · constructor
        · by_contra hneg0
          push Not at hneg0
          have hopen := ((hasDerivAt_pi.mp (hx v₀ hv₀_mem_Icc.1)) 0).continuousAt.eventually
            (Iio_mem_nhds hneg0)
          obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hopen
          let u₁ := max t₀ (v₀ - η / 2)
          have hu₁_lt : u₁ < v₀ := max_lt hgt (by linarith)
          have hu₁_mem : u₁ ∈ Set.Ico t₀ v₀ := ⟨le_max_left _ _, hu₁_lt⟩
          have hu₁_neg : x u₁ 0 < 0 := hη (by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by have := le_max_right t₀ (v₀ - η / 2); linarith, by linarith⟩)
          linarith [(hnonneg_before u₁ hu₁_mem).1]
        · by_contra hneg1
          push Not at hneg1
          have hopen := ((hasDerivAt_pi.mp (hx v₀ hv₀_mem_Icc.1)) 1).continuousAt.eventually
            (Iio_mem_nhds hneg1)
          obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hopen
          let u₁ := max t₀ (v₀ - η / 2)
          have hu₁_lt : u₁ < v₀ := max_lt hgt (by linarith)
          have hu₁_mem : u₁ ∈ Set.Ico t₀ v₀ := ⟨le_max_left _ _, hu₁_lt⟩
          have hu₁_neg : x u₁ 1 < 0 := hη (by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by have := le_max_right t₀ (v₀ - η / 2); linarith, by linarith⟩)
          linarith [(hnonneg_before u₁ hu₁_mem).2]
    have hv₀_lt_T : v₀ < T := by
      rcases eq_or_lt_of_le hv₀_mem_Icc.2 with heq | hlt'
      · exfalso
        have hT_mem : T ∈ S := by
          obtain ⟨u, hu⟩ := hS_ne
          have huT : u = T := le_antisymm hu.1.2 (heq ▸ csInf_le hS_bdd hu)
          rwa [huT] at hu
        rw [← heq] at hT_mem
        rcases hT_mem.2 with h0 | h1 <;> linarith [hv₀_nn.1, hv₀_nn.2]
      · exact hlt'
    have hnear : ∀ᶠ u in 𝓝 v₀, -(ks / 2) < x u 0 :=
      ((hasDerivAt_pi.mp (hx v₀ hv₀_mem_Icc.1)) 0).continuousAt.eventually
        (Ioi_mem_nhds (by linarith [hv₀_nn.1]))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnear
    let v₁ := min T (v₀ + δ / 2)
    have hv₀_lt_v₁ : v₀ < v₁ := lt_min hv₀_lt_T (by linarith)
    have hden_pos : ∀ s ∈ Set.Icc v₀ v₁, 0 < ks + x s 0 := by
      intro s hs
      have hdist : dist s v₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : v₁ ≤ v₀ + δ / 2 := min_le_right _ _
        linarith [hs.2]
      linarith [hδ hdist]
    let rate : ℝ → ℝ := fun s ↦ (1 - alpha) * monodRate mumax ks (x s 0) - d
    have hrate_cont : ContinuousOn rate (Set.Icc v₀ v₁) := by
      refine (continuousOn_const.mul ?_).sub continuousOn_const
      intro s hs
      have h0_c : ContinuousWithinAt (fun u ↦ x u 0) (Set.Icc v₀ v₁) s :=
        (hx0_cont s (hv₀_mem_Icc.1.trans hs.1)).mono fun u hu ↦ hv₀_mem_Icc.1.trans hu.1
      exact ContinuousWithinAt.comp (g := monodRate mumax ks) (f := fun u ↦ x u 0)
        (hasDerivAt_monodRate mumax ks (hden_pos s hs).ne').continuousAt.continuousWithinAt h0_c
        (Set.mapsTo_univ _ _)
    have he_on_v : ∀ s ∈ Set.Icc v₀ v₁, 0 ≤ x s 1 := by
      intro s hs
      let g : ℝ → ℝ := fun u ↦ x u 1 * Real.exp (-∫ τ in v₀..u, rate τ)
      have hint_uicc : IntegrableOn rate (Set.uIcc v₀ s) volume := by
        rw [Set.uIcc_of_le hs.1]
        exact (hrate_cont.mono (Set.Icc_subset_Icc_right hs.2)).integrableOn_Icc
      have hint_ab : IntervalIntegrable rate volume v₀ s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          ((hrate_cont.mono (Set.Icc_subset_Icc_right hs.2)).integrableOn_Icc)
      have hg_cont : ContinuousOn g (Set.Icc v₀ s) := by
        have hx1_on : ContinuousOn (fun u ↦ x u 1) (Set.Icc v₀ s) := fun u hu ↦
          ((hasDerivAt_pi.mp (hx u (hv₀_mem_Icc.1.trans hu.1))) 1).continuousAt.continuousWithinAt
        have hint_on : ContinuousOn (fun u ↦ ∫ τ in v₀..u, rate τ) (Set.Icc v₀ s) := by
          have hprim := intervalIntegral.continuousOn_primitive_interval hint_uicc
          rwa [Set.uIcc_of_le hs.1] at hprim
        exact hx1_on.mul (hint_on.neg.rexp)
      have hg_deriv : ∀ u ∈ Set.Ioo v₀ s, HasDerivAt g 0 u := fun u hu ↦ by
        have hu_icc : u ∈ Set.Icc v₀ s := ⟨hu.1.le, hu.2.le⟩
        have hu_v : u ∈ Set.Icc v₀ v₁ := ⟨hu_icc.1, hu_icc.2.trans hs.2⟩
        have he_d : HasDerivAt (fun z ↦ x z 1) (rate u * x u 1) u := by
          convert (hasDerivAt_pi.mp (hx u (hv₀_mem_Icc.1.trans hu_icc.1))) 1 using 1
          simp only [fluoRhs_one, rate]; ring
        have hcont_u : ContinuousAt rate u := by
          have hd0 : DifferentiableAt ℝ (fun z ↦ x z 0) u :=
            ((hasDerivAt_pi.mp (hx u (hv₀_mem_Icc.1.trans hu_icc.1))) 0).differentiableAt
          have hmu_c : ContinuousAt (fun z ↦ monodRate mumax ks (x z 0)) u :=
            ContinuousAt.comp (g := monodRate mumax ks) (f := fun z ↦ x z 0)
              (hasDerivAt_monodRate mumax ks (hden_pos u hu_v).ne').continuousAt hd0.continuousAt
          exact (continuousAt_const.mul hmu_c).sub continuousAt_const
        have hrate_ioo : ContinuousOn rate (Set.Ioo v₀ s) :=
          (hrate_cont.mono (Set.Icc_subset_Icc_right hs.2)).mono Set.Ioo_subset_Icc_self
        have hint_sub : Set.uIcc v₀ u ⊆ Set.uIcc v₀ s := by
          rw [Set.uIcc_of_le hu_icc.1, Set.uIcc_of_le hs.1]
          exact Set.Icc_subset_Icc_right hu_icc.2
        have hint_d : HasDerivAt (fun z ↦ ∫ τ in v₀..z, rate τ) (rate u) u :=
          intervalIntegral.integral_hasDerivAt_right (hint_ab.mono_set hint_sub)
            (hrate_ioo.stronglyMeasurableAtFilter isOpen_Ioo u hu) hcont_u
        have hexp_d : HasDerivAt (fun z ↦ Real.exp (-∫ τ in v₀..z, rate τ))
            (Real.exp (-∫ τ in v₀..u, rate τ) * (-rate u)) u := hint_d.neg.exp
        convert he_d.mul hexp_d using 1
        ring
      have hg_eq : g s = g v₀ := eq_of_hasDerivAt_eq_zero_on_Ioo hs.1 hg_cont hg_deriv
      have hgv0 : g v₀ = x v₀ 1 := by simp [g]
      rw [hgv0] at hg_eq
      have hmul := congrArg (fun z ↦ z * Real.exp (∫ τ in v₀..s, rate τ)) hg_eq
      dsimp only [g] at hmul
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      rw [hmul]
      exact mul_nonneg hv₀_nn.2 (Real.exp_pos _).le
    have hs_on_v : ∀ s ∈ Set.Icc v₀ v₁, 0 ≤ x s 0 := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt_s
      · exact hv₀_nn.1
      · by_contra hneg_s
        push Not at hneg_s
        let U : Set ℝ := {u | u ∈ Set.Icc v₀ s ∧ x u 0 ≤ 0}
        have hU_bdd : BddBelow U := ⟨v₀, fun u hu ↦ hu.1.1⟩
        have hU_ne : U.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, hneg_s.le⟩
        let u₀ : ℝ := sInf U
        have hsub_u : Set.Icc v₀ s ⊆ Set.Ici t₀ := fun u hu ↦ hv₀_mem_Icc.1.trans hu.1
        have hcl_U : IsClosed U :=
          (hx0_cont.mono hsub_u).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hu₀_mem : u₀ ∈ U := hcl_U.csInf_mem hU_ne hU_bdd
        have hu₀_eq : x u₀ 0 = 0 := by
          rcases eq_or_lt_of_le hu₀_mem.1.1 with heq | hgt_u₀
          · rw [← heq]; exact le_antisymm (heq ▸ hu₀_mem.2) hv₀_nn.1
          · refine le_antisymm hu₀_mem.2 ?_
            by_contra hlt0
            push Not at hlt0
            have hopen : ∀ᶠ u in 𝓝 u₀, x u 0 < 0 :=
              ((hasDerivAt_pi.mp (hx u₀ (hsub_u hu₀_mem.1))) 0).continuousAt.eventually
                (Iio_mem_nhds hlt0)
            obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hopen
            let u₁ := max v₀ (u₀ - η / 2)
            have hu₁_lt : u₁ < u₀ := max_lt hgt_u₀ (by linarith)
            have hu₁_mem : u₁ ∈ U := by
              refine ⟨⟨le_max_left _ _, hu₁_lt.le.trans hu₀_mem.1.2⟩, (hη ?_).le⟩
              rw [Real.dist_eq, abs_lt]
              exact ⟨by have := le_max_right v₀ (u₀ - η / 2); linarith, by linarith⟩
            exact not_lt_of_ge (csInf_le hU_bdd hu₁_mem) hu₁_lt
        have hderiv_pos : 0 < -(1 / gamma) * monodRate mumax ks (x u₀ 0) * x u₀ 1 +
            d * (sin - x u₀ 0) := by
          rw [hu₀_eq, monodRate_zero]
          simp only [mul_zero, zero_mul, sub_zero, zero_add]
          exact mul_pos hd hsin
        have hderiv := (hasDerivAt_pi.mp (hx u₀ (hsub_u hu₀_mem.1))) 0
        have hpos_right : ∀ᶠ u in 𝓝[>] u₀, 0 < x u 0 := by
          have hsl := (hasDerivWithinAt_iff_tendsto_slope (s := Set.Ici u₀)).mp
            hderiv.hasDerivWithinAt
          have hset : Set.Ici u₀ \ {u₀} = Set.Ioi u₀ := by
            ext z; simp [lt_iff_le_and_ne, eq_comm]
          rw [hset] at hsl
          simp only [fluoRhs_zero] at hsl
          filter_upwards [hsl.eventually (Ioi_mem_nhds hderiv_pos),
            self_mem_nhdsWithin] with u hu hgt
          have hsub : 0 < u - u₀ := sub_pos.mpr hgt
          have hnum : 0 < x u 0 - x u₀ 0 := pos_of_mul_pos_right hu (inv_pos.mpr hsub).le
          linarith
        obtain ⟨b, hu₀_lt_b, hb⟩ := (nhdsGT_basis u₀).eventually_iff.mp hpos_right
        have hu₀_lt_s : u₀ < s := by
          rcases eq_or_lt_of_le hu₀_mem.1.2 with heq | hlt'
          · rw [heq] at hu₀_eq; linarith
          · exact hlt'
        let u₂ := min s ((u₀ + b) / 2)
        have hu₀_lt_u₂ : u₀ < u₂ := lt_min hu₀_lt_s (by linarith)
        have hpos_u₂ : 0 < x u₂ 0 := hb ⟨hu₀_lt_u₂, by
          have : u₂ ≤ (u₀ + b) / 2 := min_le_right _ _; linarith⟩
        let U' : Set ℝ := {u | u ∈ Set.Icc u₂ s ∧ x u 0 ≤ 0}
        have hU'_bdd : BddBelow U' := ⟨u₂, fun u hu ↦ hu.1.1⟩
        have hU'_ne : U'.Nonempty := ⟨s, ⟨min_le_left _ _, le_rfl⟩, hneg_s.le⟩
        let u₀' : ℝ := sInf U'
        have hsub_u' : Set.Icc u₂ s ⊆ Set.Ici t₀ := fun u hu ↦
          hsub_u ⟨hu₀_mem.1.1.trans (hu₀_lt_u₂.le.trans hu.1), hu.2⟩
        have hcl_U' : IsClosed U' :=
          (hx0_cont.mono hsub_u').preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hu₀'_mem : u₀' ∈ U' := hcl_U'.csInf_mem hU'_ne hU'_bdd
        have hu₂_lt_u₀' : u₂ < u₀' := by
          rcases eq_or_lt_of_le hu₀'_mem.1.1 with heq | hgt'
          · rw [← heq] at hu₀'_mem; linarith [hu₀'_mem.2]
          · exact hgt'
        have hu₀'_eq : x u₀' 0 = 0 := by
          refine le_antisymm hu₀'_mem.2 ?_
          by_contra hlt0'
          push Not at hlt0'
          have hopen' : ∀ᶠ u in 𝓝 u₀', x u 0 < 0 :=
            ((hasDerivAt_pi.mp (hx u₀' (hsub_u' hu₀'_mem.1))) 0).continuousAt.eventually
              (Iio_mem_nhds hlt0')
          obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp hopen'
          let u₁' := max u₂ (u₀' - δ' / 2)
          have hu₁'_lt : u₁' < u₀' := max_lt hu₂_lt_u₀' (by linarith)
          have hu₁'_mem : u₁' ∈ U' := by
            refine ⟨⟨le_max_left _ _, hu₁'_lt.le.trans hu₀'_mem.1.2⟩, (hδ' ?_).le⟩
            rw [Real.dist_eq, abs_lt]
            exact ⟨by have := le_max_right u₂ (u₀' - δ' / 2); linarith, by linarith⟩
          exact not_lt_of_ge (csInf_le hU'_bdd hu₁'_mem) hu₁'_lt
        have hpos_left : ∀ u ∈ Set.Ico u₂ u₀', 0 < x u 0 := by
          intro u hu
          by_contra hle0
          have hmem' : u ∈ U' := ⟨⟨hu.1, hu.2.le.trans hu₀'_mem.1.2⟩, not_lt.mp hle0⟩
          exact not_lt_of_ge (csInf_le hU'_bdd hmem') hu.2
        have hderiv_pos' : 0 < -(1 / gamma) * monodRate mumax ks (x u₀' 0) * x u₀' 1 +
            d * (sin - x u₀' 0) := by
          rw [hu₀'_eq, monodRate_zero]
          simp only [mul_zero, zero_mul, sub_zero, zero_add]
          exact mul_pos hd hsin
        have hderiv' := (hasDerivAt_pi.mp (hx u₀' (hsub_u' hu₀'_mem.1))) 0
        have hlim_left : Tendsto (fun u ↦ (u - u₀')⁻¹ * (x u 0 - x u₀' 0)) (𝓝[<] u₀')
            (𝓝 (-(1 / gamma) * monodRate mumax ks (x u₀' 0) * x u₀' 1 +
              d * (sin - x u₀' 0))) := by
          have hsl := (hasDerivWithinAt_iff_tendsto_slope (s := Set.Iic u₀')).mp
            hderiv'.hasDerivWithinAt
          have hset : Set.Iic u₀' \ {u₀'} = Set.Iio u₀' := by
            ext z; simp [lt_iff_le_and_ne]
          rw [hset] at hsl
          simp only [fluoRhs_zero] at hsl
          exact hsl
        obtain ⟨u, hu_pos, hu_ico⟩ :=
          ((hlim_left.eventually (Ioi_mem_nhds hderiv_pos')).and (Ico_mem_nhdsLT hu₂_lt_u₀')).exists
        have hinv_neg : (u - u₀')⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hu_ico.2)
        have hnum_pos : 0 < x u 0 - x u₀' 0 := by
          rw [hu₀'_eq, sub_zero]; exact hpos_left u hu_ico
        have hprod_neg : (u - u₀')⁻¹ * (x u 0 - x u₀' 0) < 0 :=
          mul_neg_of_neg_of_pos hinv_neg hnum_pos
        linarith
    have hv₁_lb : v₁ ≤ v₀ := by
      refine le_csInf hS_ne fun u hu ↦ ?_
      by_contra hlt_v₁
      push Not at hlt_v₁
      have hv₀_le_u : v₀ ≤ u := csInf_le hS_bdd hu
      have hu_mem_v : u ∈ Set.Icc v₀ v₁ := ⟨hv₀_le_u, hlt_v₁.le⟩
      rcases hu.2 with h0 | h1
      · linarith [hs_on_v u hu_mem_v]
      · linarith [he_on_v u hu_mem_v]
    linarith
  have hs_all : ∀ t ≥ t₀, 0 ≤ x t 0 := fun t ht ↦ (hse_nonneg t ht t ⟨ht, le_rfl⟩).1
  have he_all : ∀ t ≥ t₀, 0 ≤ x t 1 := fun t ht ↦ (hse_nonneg t ht t ⟨ht, le_rfl⟩).2
  have hden_all : ∀ t ≥ t₀, 0 < ks + x t 0 := fun t ht ↦ by linarith [hs_all t ht]
  have he_pos_all : 0 < x t₀ 1 → ∀ t ≥ t₀, 0 < x t 1 := by
    intro he_pos t ht
    let rate : ℝ → ℝ := fun u ↦ (1 - alpha) * monodRate mumax ks (x u 0) - d
    let g : ℝ → ℝ := fun u ↦ x u 1 * Real.exp (-∫ τ in t₀..u, rate τ)
    have hrate_on : ContinuousOn rate (Set.Icc t₀ t) := by
      refine (continuousOn_const.mul ?_).sub continuousOn_const
      intro s hs
      exact ContinuousWithinAt.comp (g := monodRate mumax ks) (f := fun z ↦ x z 0)
        (hasDerivAt_monodRate mumax ks (hden_all s hs.1).ne').continuousAt.continuousWithinAt
        ((hx0_cont s hs.1).mono fun z hz ↦ hz.1) (Set.mapsTo_univ _ _)
    have hint_uicc : IntegrableOn rate (Set.uIcc t₀ t) volume := by
      rw [Set.uIcc_of_le ht]
      exact hrate_on.integrableOn_Icc
    have hint_t₀t : IntervalIntegrable rate volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hrate_on.integrableOn_Icc
    have hg_cont : ContinuousOn g (Set.Icc t₀ t) := by
      have hx1_on : ContinuousOn (fun u ↦ x u 1) (Set.Icc t₀ t) :=
        fun u hu ↦ ((hasDerivAt_pi.mp (hx u hu.1)) 1).continuousAt.continuousWithinAt
      have hint_on : ContinuousOn (fun u ↦ ∫ τ in t₀..u, rate τ) (Set.Icc t₀ t) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval hint_uicc
        rwa [Set.uIcc_of_le ht] at hprim
      exact hx1_on.mul (hint_on.neg.rexp)
    have hg_deriv : ∀ u ∈ Set.Ioo t₀ t, HasDerivAt g 0 u := fun u hu ↦ by
      have hu_icc : u ∈ Set.Icc t₀ t := ⟨hu.1.le, hu.2.le⟩
      have he_d : HasDerivAt (fun z ↦ x z 1) (rate u * x u 1) u := by
        convert (hasDerivAt_pi.mp (hx u hu_icc.1)) 1 using 1
        simp only [fluoRhs_one, rate]; ring
      have hcont_u : ContinuousAt rate u := by
        have hd0 : DifferentiableAt ℝ (fun z ↦ x z 0) u :=
          ((hasDerivAt_pi.mp (hx u hu_icc.1)) 0).differentiableAt
        have hmu_c : ContinuousAt (fun z ↦ monodRate mumax ks (x z 0)) u :=
          ContinuousAt.comp (g := monodRate mumax ks) (f := fun z ↦ x z 0)
            (hasDerivAt_monodRate mumax ks (hden_all u hu_icc.1).ne').continuousAt hd0.continuousAt
        exact (continuousAt_const.mul hmu_c).sub continuousAt_const
      have hrate_ioo : ContinuousOn rate (Set.Ioo t₀ t) :=
        hrate_on.mono Set.Ioo_subset_Icc_self
      have hint_sub : Set.uIcc t₀ u ⊆ Set.uIcc t₀ t := by
        rw [Set.uIcc_of_le hu_icc.1, Set.uIcc_of_le ht]
        exact Set.Icc_subset_Icc_right hu_icc.2
      have hint_d : HasDerivAt (fun z ↦ ∫ τ in t₀..z, rate τ) (rate u) u :=
        intervalIntegral.integral_hasDerivAt_right (hint_t₀t.mono_set hint_sub)
          (hrate_ioo.stronglyMeasurableAtFilter isOpen_Ioo u hu) hcont_u
      have hexp_d : HasDerivAt (fun z ↦ Real.exp (-∫ τ in t₀..z, rate τ))
          (Real.exp (-∫ τ in t₀..u, rate τ) * (-rate u)) u := hint_d.neg.exp
      convert he_d.mul hexp_d using 1
      ring
    have hg_eq : g t = g t₀ := eq_of_hasDerivAt_eq_zero_on_Ioo ht hg_cont hg_deriv
    have hgt0 : g t₀ = x t₀ 1 := by simp [g]
    rw [hgt0] at hg_eq
    have hmul := congrArg (fun z ↦ z * Real.exp (∫ τ in t₀..t, rate τ)) hg_eq
    dsimp only [g] at hmul
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    rw [hmul]
    exact mul_pos he_pos (Real.exp_pos _)
  have hf_all : ∀ t ≥ t₀, 0 ≤ x t 2 := by
    intro t ht
    let g : ℝ → ℝ := fun u ↦ Real.exp (d * (u - t₀)) * x u 2
    have hg_deriv : ∀ u ∈ Set.Icc t₀ t, HasDerivAt g
        (Real.exp (d * (u - t₀)) * (alpha * monodRate mumax ks (x u 0) * x u 1)) u := fun u hu ↦ by
      have hf_d : HasDerivAt (fun z ↦ x z 2)
          (alpha * monodRate mumax ks (x u 0) * x u 1 - d * x u 2) u := by
        simpa using (hasDerivAt_pi.mp (hx u hu.1)) 2
      have hexp_d : HasDerivAt (fun z ↦ Real.exp (d * (z - t₀)))
          (Real.exp (d * (u - t₀)) * d) u := by
        simpa using ((hasDerivAt_id u).sub_const t₀ |>.const_mul d).exp
      convert hexp_d.mul hf_d using 1
      ring
    have hg_mono : MonotoneOn g (Set.Icc t₀ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) ?_ ?_ ?_
      · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc t₀ t := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
          (mul_nonneg halpha0 (monodRate_nonneg hmumax.le hks (hs_all u hu'.1)))
          (he_all u hu'.1))
    have hle : g t₀ ≤ g t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hgt0 : g t₀ = x t₀ 2 := by simp [g]
    rw [hgt0] at hle
    have hpos : 0 < Real.exp (d * (t - t₀)) := Real.exp_pos _
    nlinarith [show g t = Real.exp (d * (t - t₀)) * x t 2 from rfl]
  exact ⟨fun t ht ↦ ⟨hs_all t ht, he_all t ht, hf_all t ht⟩, he_pos_all⟩

end SteadyStates

end

end Papers.arxiv_2404_16649
