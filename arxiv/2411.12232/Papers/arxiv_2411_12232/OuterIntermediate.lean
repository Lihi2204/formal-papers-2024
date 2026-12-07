module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v2), https://arxiv.org/abs/2411.12232v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Outer Critical Fisher--KPP Front Tail and Prefactor Formula (`arXiv:2411.12232v2`)

This module formalizes under standard Lean axioms the large-death-rate (`γ → ∞`, subcritical
speed `c = 2 - δ` with `δ → 0⁺`) outer region of the acid-mediated cancer invasion traveling-wave
problem studied by Chen and Dallaston (`arXiv:2411.12232v2`).

In the outer region (`z = O(1)`), the resident cell density `V` is exponentially small and the
leading-order invading density and slope `(U₀, W₀)` solve the critical-speed (`c = 2`) planar
Fisher--KPP heteroclinic system connecting `(1, 0)` at `-∞` to `(0, 0)` at `+∞`. Reusing the
minimal-speed Fisher--KPP traveling-front theory from
`PaperLib.Analysis.PDE.FisherKPP.TravelingWave`, we construct the canonical normalized profile
`(outerU0, outerW0)` with `outerU0 0 = 1 / 2`, establish equivalence with `IsTravelingFront`, and
prove uniqueness up to spatial translation.

At `z → +∞`, the linearization at `(0, 0)` has repeated eigenvalue `-1`. Combining the exact
integrating-factor identities `(e^z (U₀ + W₀))' = e^z U₀²` and `(e^z U₀)' = e^z (U₀ + W₀)` with an
explicit exponential barrier `U₀(z) ≤ C e^{-(3/4) z}`, we prove unconditionally under standard Lean
axioms that `U₀(z) + W₀(z) > 0` for all `z ∈ ℝ` and that every outer Fisher--KPP wave
admits a globally unique pair `(A₀, z₀)` satisfying
`U₀(z) = A₀ (z - z₀) e^{-(z - z₀)} + o(e^{-z})` as `z → +∞`, with sharp remainder rate
`O(z² e^{-2z})`. Moreover, `A₀ = outerPrefactorA0` satisfies `0 < A₀ < e`, is invariant under
spatial translation across all critical Fisher--KPP fronts, and is recovered independently of `z₀`
by the strictly decreasing functional
`outerEll U₀ W₀ z = U₀ z / (U₀ z + W₀ z) + log |U₀ z + W₀ z| → log A₀`.

## Main declarations

* `Papers.arxiv_2411_12232.IsOuterFisherKPPWave`: planar critical-speed (`c = 2`) Fisher--KPP
  heteroclinic wave predicate on `(U₀, W₀)`.
* `Papers.arxiv_2411_12232.outerU0`, `Papers.arxiv_2411_12232.outerW0`: canonical normalized
  outer Fisher--KPP profile (`outerU0 0 = 1 / 2`) and slope (`isOuterFisherKPPWave_outerU0`).
* `Papers.arxiv_2411_12232.IsOuterFisherKPPWave.existsUnique_shift_outerU0`: uniqueness of outer
  Fisher--KPP waves up to spatial translation.
* `Papers.arxiv_2411_12232.IsOuterFisherKPPWave.add_pos`: strict positivity `0 < U₀ z + W₀ z`
  for all `z ∈ ℝ`.
* `Papers.arxiv_2411_12232.IsOuterFisherKPPWave.existsUnique_asymptotic_constants`: existence and
  uniqueness of `(A₀, z₀)` with `0 < A₀` such that
  `U₀(z) - A₀ (z - z₀) e^{-(z - z₀)} = o(e^{-z})` (and `O(z² e^{-2z})`) as `z → +∞`.
* `Papers.arxiv_2411_12232.outerEll`: logarithmic prefactor diagnostic
  `U₀(z) / (U₀(z) + W₀(z)) + log |U₀(z) + W₀(z)|`, proved strictly decreasing on `ℝ` with limit
  `1` at `-∞` and limit `log A₀` at `+∞`.
* `Papers.arxiv_2411_12232.outerPrefactorA0`, `Papers.arxiv_2411_12232.outerShiftZ0`: the
  universal positive prefactor `A₀ ∈ (0, e)` and canonical shift `z₀`, invariant across all outer
  waves (`IsOuterFisherKPPWave.asymptotic_constants_eq_outerPrefactorA0`).

## Source correspondence

* Outer critical Fisher--KPP problem (`article.tex`, lines 345--365):
  `IsOuterFisherKPPWave`, `outerU0`, `outerW0`, `isOuterFisherKPPWave_outerU0`,
  `isOuterFisherKPPWave_iff_isTravelingFront`, `IsOuterFisherKPPWave.existsUnique_shift_outerU0`.
* Repeated-eigenvalue far-field asymptotics (`article.tex`, lines 366--376):
  `IsOuterFisherKPPWave.existsUnique_asymptotic_constants`, `outerPrefactorA0`, `outerShiftZ0`,
  `outerPrefactorA0_pos`, `outerPrefactorA0_lt_exp_one`, `outerU0_asymptotic_isLittleO`,
  `outerU0_asymptotic_isBigO`, `IsOuterFisherKPPWave.asymptotic_constants_eq_outerPrefactorA0`.
* Logarithmic prefactor limit formula (`article.tex`, lines 377--389):
  `outerEll`, `IsOuterFisherKPPWave.add_pos`, `IsOuterFisherKPPWave.strictAnti_outerEll`,
  `IsOuterFisherKPPWave.tendsto_div_sub_shift`, `IsOuterFisherKPPWave.tendsto_outerEll_atTop`,
  `IsOuterFisherKPPWave.tendsto_exp_outerEll_atTop`, `tendsto_outerEll_outerU0`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Set Filter Asymptotics
open scoped Topology

/-! ### 1. Leading-Order Outer Fisher--KPP System -/

/-- A pair `(U₀, W₀)` is a leading-order outer critical-speed (`c = 2`) Fisher--KPP traveling wave
if `U₀` and `W₀` are differentiable on `ℝ`, `0 < U₀(z) < 1` everywhere,
`U₀' = W₀` and `W₀' = -2 W₀ - U₀ (1 - U₀)`, `(U₀, W₀) → (1, 0)` as `z → -∞`, and
`(U₀, W₀) → (0, 0)` as `z → +∞`. -/
def IsOuterFisherKPPWave (U₀ W₀ : ℝ → ℝ) : Prop :=
  Differentiable ℝ U₀ ∧ Differentiable ℝ W₀ ∧ (∀ z, 0 < U₀ z ∧ U₀ z < 1) ∧
    (∀ z, deriv U₀ z = W₀ z ∧ deriv W₀ z = -2 * W₀ z - U₀ z * (1 - U₀ z)) ∧
    Tendsto (fun z ↦ (U₀ z, W₀ z)) atBot (𝓝 (1, 0)) ∧
    Tendsto (fun z ↦ (U₀ z, W₀ z)) atTop (𝓝 (0, 0))

theorem isOuterFisherKPPWave_def (U₀ W₀ : ℝ → ℝ) :
    IsOuterFisherKPPWave U₀ W₀ =
      (Differentiable ℝ U₀ ∧ Differentiable ℝ W₀ ∧ (∀ z, 0 < U₀ z ∧ U₀ z < 1) ∧
        (∀ z, deriv U₀ z = W₀ z ∧ deriv W₀ z = -2 * W₀ z - U₀ z * (1 - U₀ z)) ∧
        Tendsto (fun z ↦ (U₀ z, W₀ z)) atBot (𝓝 (1, 0)) ∧
        Tendsto (fun z ↦ (U₀ z, W₀ z)) atTop (𝓝 (0, 0))) := by rfl

@[simp, grind =]
theorem isOuterFisherKPPWave_iff (U₀ W₀ : ℝ → ℝ) :
    IsOuterFisherKPPWave U₀ W₀ ↔
      Differentiable ℝ U₀ ∧ Differentiable ℝ W₀ ∧ (∀ z, 0 < U₀ z ∧ U₀ z < 1) ∧
        (∀ z, deriv U₀ z = W₀ z ∧ deriv W₀ z = -2 * W₀ z - U₀ z * (1 - U₀ z)) ∧
        Tendsto (fun z ↦ (U₀ z, W₀ z)) atBot (𝓝 (1, 0)) ∧
        Tendsto (fun z ↦ (U₀ z, W₀ z)) atTop (𝓝 (0, 0)) := by rfl

section OuterWaveBasic

variable {U₀ W₀ : ℝ → ℝ}

theorem IsOuterFisherKPPWave.differentiable_U0 (h : IsOuterFisherKPPWave U₀ W₀) :
    Differentiable ℝ U₀ := h.1
theorem IsOuterFisherKPPWave.differentiable_W0 (h : IsOuterFisherKPPWave U₀ W₀) :
    Differentiable ℝ W₀ := h.2.1
theorem IsOuterFisherKPPWave.U0_pos (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) : 0 < U₀ z :=
  (h.2.2.1 z).1
theorem IsOuterFisherKPPWave.U0_lt_one (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) : U₀ z < 1 :=
  (h.2.2.1 z).2
theorem IsOuterFisherKPPWave.U0_mem_Ioo (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    U₀ z ∈ Ioo 0 1 := h.2.2.1 z
theorem IsOuterFisherKPPWave.deriv_U0 (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    deriv U₀ z = W₀ z := (h.2.2.2.1 z).1
theorem IsOuterFisherKPPWave.deriv_W0 (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    deriv W₀ z = -2 * W₀ z - U₀ z * (1 - U₀ z) := (h.2.2.2.1 z).2
theorem IsOuterFisherKPPWave.deriv_U0_eq (h : IsOuterFisherKPPWave U₀ W₀) : deriv U₀ = W₀ :=
  funext h.deriv_U0
theorem IsOuterFisherKPPWave.hasDerivAt_U0 (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    HasDerivAt U₀ (W₀ z) z := h.deriv_U0 z ▸ (h.differentiable_U0 z).hasDerivAt
theorem IsOuterFisherKPPWave.hasDerivAt_W0 (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    HasDerivAt W₀ (-2 * W₀ z - U₀ z * (1 - U₀ z)) z :=
  h.deriv_W0 z ▸ (h.differentiable_W0 z).hasDerivAt
theorem IsOuterFisherKPPWave.tendsto_atBot (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto (fun z ↦ (U₀ z, W₀ z)) atBot (𝓝 (1, 0)) := h.2.2.2.2.1
theorem IsOuterFisherKPPWave.tendsto_atTop (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto (fun z ↦ (U₀ z, W₀ z)) atTop (𝓝 (0, 0)) := h.2.2.2.2.2
theorem IsOuterFisherKPPWave.tendsto_U0_atBot (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto U₀ atBot (𝓝 1) := (continuous_fst.tendsto (1, 0)).comp h.tendsto_atBot
theorem IsOuterFisherKPPWave.tendsto_W0_atBot (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto W₀ atBot (𝓝 0) := (continuous_snd.tendsto (1, 0)).comp h.tendsto_atBot
theorem IsOuterFisherKPPWave.tendsto_U0_atTop (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto U₀ atTop (𝓝 0) := (continuous_fst.tendsto (0, 0)).comp h.tendsto_atTop
theorem IsOuterFisherKPPWave.tendsto_W0_atTop (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto W₀ atTop (𝓝 0) := (continuous_snd.tendsto (0, 0)).comp h.tendsto_atTop

/-- Every outer Fisher--KPP profile `U₀` is of class `C²` on `ℝ`. -/
theorem IsOuterFisherKPPWave.contDiff_U0 (h : IsOuterFisherKPPWave U₀ W₀) : ContDiff ℝ 2 U₀ := by
  have hW1 : ContDiff ℝ 1 W₀ := contDiff_one_iff_deriv.mpr ⟨h.differentiable_W0, by
    rw [funext h.deriv_W0]
    exact (continuous_const.mul h.differentiable_W0.continuous).sub
      (h.differentiable_U0.continuous.mul (continuous_const.sub h.differentiable_U0.continuous))⟩
  have hU2 : ContDiff ℝ ((1 : ℕ) + 1) U₀ :=
    contDiff_succ_iff_deriv.mpr ⟨h.differentiable_U0, by simp, h.deriv_U0_eq ▸ hW1⟩
  exact_mod_cast hU2

/-- Second-order scalar ODE satisfied by `U₀` in an outer Fisher--KPP wave. -/
theorem IsOuterFisherKPPWave.secondOrder_ode (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    deriv (deriv U₀) z + 2 * deriv U₀ z + U₀ z * (1 - U₀ z) = 0 := by
  rw [h.deriv_U0_eq, h.deriv_W0 z]; ring

private lemma hasDerivAt_exp_mul_const (r s : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (r * t)) (Real.exp (r * s) * r) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul r).exp

/-- Along any outer Fisher--KPP wave, `W₀(z) < 0` for all `z ∈ ℝ`. -/
theorem IsOuterFisherKPPWave.W0_neg (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) : W₀ z < 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * W₀ s
  have hg_deriv : ∀ s, HasDerivAt g (-Real.exp (2 * s) * (U₀ s * (1 - U₀ s))) s := fun s ↦
    ((hasDerivAt_exp_mul_const 2 s).fun_mul (h.hasDerivAt_W0 s)).congr_deriv (by ring)
  have hg_anti : StrictAnti g := strictAnti_of_deriv_neg fun s ↦ by
    rw [(hg_deriv s).deriv]
    linarith [mul_pos (Real.exp_pos (2 * s)) (mul_pos (h.U0_pos s) (sub_pos.mpr (h.U0_lt_one s)))]
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have hexp_bot : Tendsto (fun s ↦ Real.exp (2 * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
    simpa only [g, mul_zero] using hexp_bot.mul h.tendsto_W0_atBot
  have hle : g (z - 1) ≤ 0 :=
    ge_of_tendsto hg_bot <| (eventually_le_atBot (z - 1)).mono fun s hs ↦ hg_anti.antitone hs
  have hlt : Real.exp (2 * z) * W₀ z < 0 := (hg_anti (by linarith : z - 1 < z)).trans_le hle
  nlinarith [Real.exp_pos (2 * z)]

/-- Along any outer Fisher--KPP wave, `U₀` is strictly decreasing on `ℝ`. -/
theorem IsOuterFisherKPPWave.strictAnti_U0 (h : IsOuterFisherKPPWave U₀ W₀) : StrictAnti U₀ :=
  strictAnti_of_deriv_neg fun z ↦ by rw [h.deriv_U0 z]; exact h.W0_neg z

/-- Translation invariance of `IsOuterFisherKPPWave`. -/
theorem IsOuterFisherKPPWave.shift (h : IsOuterFisherKPPWave U₀ W₀) (τ : ℝ) :
    IsOuterFisherKPPWave (fun z ↦ U₀ (z + τ)) (fun z ↦ W₀ (z + τ)) := by
  have hdU : ∀ z, HasDerivAt (fun s ↦ U₀ (s + τ)) (W₀ (z + τ)) z := fun z ↦ by
    simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt_U0 (z + τ)).comp z ((hasDerivAt_id' z).add_const τ)
  have hdW : ∀ z, HasDerivAt (fun s ↦ W₀ (s + τ))
      (-2 * W₀ (z + τ) - U₀ (z + τ) * (1 - U₀ (z + τ))) z := fun z ↦ by
    simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt_W0 (z + τ)).comp z ((hasDerivAt_id' z).add_const τ)
  exact ⟨fun z ↦ (hdU z).differentiableAt, fun z ↦ (hdW z).differentiableAt,
    fun z ↦ h.U0_mem_Ioo (z + τ), fun z ↦ ⟨(hdU z).deriv, (hdW z).deriv⟩,
    h.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    h.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

private lemma deriv_bounds_of_isTravelingFront {φ : ℝ → ℝ}
    (hφ : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2 φ) (z : ℝ) :
    3 * (φ (z + 1) - φ z) ≤ deriv φ z ∧ deriv φ z ≤ 0 := by
  have hf := TauCeti.PDE.isFisherKPP_logistic
  let ψ : ℝ → ℝ := fun s ↦ deriv φ s + 2 * φ s
  have hψ_anti : Antitone ψ := antitone_of_deriv_nonpos
    (hφ.differentiable_deriv.add (hφ.differentiable.const_mul 2)) fun s ↦ by
      have hd : HasDerivAt ψ (deriv (deriv φ) s + 2 * deriv φ s) s :=
        (hφ.differentiable_deriv s).hasDerivAt.fun_add
          ((hφ.differentiable s).hasDerivAt.const_mul 2)
      rw [hd.deriv, show deriv (deriv φ) s + 2 * deriv φ s =
        -TauCeti.PDE.kppExt (fun x ↦ x * (1 - x)) (φ s) by linarith [hφ.ode s]]
      exact neg_nonpos.mpr (TauCeti.PDE.kppExt_nonneg hf (φ s))
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope φ (by linarith : z < z + 1)
    hφ.continuous.continuousOn hφ.differentiable.differentiableOn
  have hslope : deriv φ ξ = φ (z + 1) - φ z := by rw [hξeq, add_sub_cancel_left, div_one]
  have h1 : ψ ξ ≤ ψ z := hψ_anti hξ.1.le
  have h2 : φ (z + 1) ≤ φ ξ := hφ.strictAnti.antitone hξ.2.le
  dsimp only [ψ] at h1; exact ⟨by linarith, (hφ.deriv_neg hf z).le⟩

/-- Equivalence between `IsOuterFisherKPPWave U₀ W₀` and the critical-speed logistic
`TauCeti.PDE.IsTravelingFront` predicate together with `W₀ = deriv U₀`. -/
theorem isOuterFisherKPPWave_iff_isTravelingFront (U₀ W₀ : ℝ → ℝ) :
    IsOuterFisherKPPWave U₀ W₀ ↔
      W₀ = deriv U₀ ∧ TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2 U₀ := by
  constructor
  · intro h
    refine ⟨h.deriv_U0_eq.symm, (TauCeti.PDE.isTravelingFront_iff ..).mpr
      ⟨h.contDiff_U0, h.U0_mem_Ioo, h.strictAnti_U0, h.tendsto_U0_atBot, h.tendsto_U0_atTop,
        fun z ↦ ?_⟩⟩
    rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (h.U0_mem_Ioo z))]
    exact h.secondOrder_ode z
  · rintro ⟨rfl, hφ⟩
    have hlo_bot : Tendsto (fun z ↦ 3 * (U₀ (z + 1) - U₀ z)) atBot (𝓝 0) := by
      simpa using ((hφ.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)).sub
        hφ.tendsto_atBot).const_mul 3
    have hlo_top : Tendsto (fun z ↦ 3 * (U₀ (z + 1) - U₀ z)) atTop (𝓝 0) := by
      simpa using ((hφ.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub
        hφ.tendsto_atTop).const_mul 3
    have hd_bot : Tendsto (deriv U₀) atBot (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_bot tendsto_const_nhds
        (fun z ↦ (deriv_bounds_of_isTravelingFront hφ z).1)
        (fun z ↦ (deriv_bounds_of_isTravelingFront hφ z).2)
    have hd_top : Tendsto (deriv U₀) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_top tendsto_const_nhds
        (fun z ↦ (deriv_bounds_of_isTravelingFront hφ z).1)
        (fun z ↦ (deriv_bounds_of_isTravelingFront hφ z).2)
    refine ⟨hφ.differentiable, hφ.differentiable_deriv, hφ.mem_Ioo, fun z ↦ ⟨rfl, ?_⟩,
      hφ.tendsto_atBot.prodMk_nhds hd_bot, hφ.tendsto_atTop.prodMk_nhds hd_top⟩
    have hode := hφ.ode z
    rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo z))] at hode
    linarith

/-- Bridge from `IsOuterFisherKPPWave` to `TauCeti.PDE.IsTravelingFront`. -/
theorem IsOuterFisherKPPWave.isTravelingFront (h : IsOuterFisherKPPWave U₀ W₀) :
    TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2 U₀ :=
  ((isOuterFisherKPPWave_iff_isTravelingFront U₀ W₀).mp h).2

/-- The canonical normalized outer Fisher--KPP density profile `U₀`, defined as the minimal-speed
traveling front `TauCeti.PDE.kppFront (fun s ↦ s * (1 - s))` with `outerU0 0 = 1 / 2`. -/
def outerU0 : ℝ → ℝ := TauCeti.PDE.kppFront (fun s : ℝ ↦ s * (1 - s))

/-- The canonical outer Fisher--KPP slope profile `W₀ = deriv outerU0`. -/
def outerW0 : ℝ → ℝ := deriv outerU0

theorem outerU0_def : outerU0 = TauCeti.PDE.kppFront (fun s : ℝ ↦ s * (1 - s)) := by rfl
theorem outerW0_def : outerW0 = deriv outerU0 := by rfl

@[simp, grind =]
theorem outerU0_zero : outerU0 0 = 1 / 2 :=
  TauCeti.PDE.kppFront_zero TauCeti.PDE.isFisherKPP_logistic

/-- The canonical normalized profile `(outerU0, outerW0)` satisfies `IsOuterFisherKPPWave`. -/
theorem isOuterFisherKPPWave_outerU0 : IsOuterFisherKPPWave outerU0 outerW0 := by
  rw [isOuterFisherKPPWave_iff_isTravelingFront]
  exact ⟨rfl, by simpa only [outerU0_def, TauCeti.PDE.kppMinimalSpeed_logistic] using
    TauCeti.PDE.isTravelingFront_kppFront TauCeti.PDE.isFisherKPP_logistic⟩

/-- Uniqueness of outer Fisher--KPP waves up to translation: every `(U₀, W₀)` satisfying
`IsOuterFisherKPPWave U₀ W₀` is a unique spatial translate of `(outerU0, outerW0)`. -/
theorem IsOuterFisherKPPWave.existsUnique_shift_outerU0 (h : IsOuterFisherKPPWave U₀ W₀) :
    ∃! τ : ℝ, (∀ z, U₀ z = outerU0 (z + τ)) ∧ ∀ z, W₀ z = outerW0 (z + τ) := by
  have hfront := h.isTravelingFront
  obtain ⟨s₀, hs₀⟩ : (1 / 2 : ℝ) ∈ range U₀ := by rw [hfront.range_eq_Ioo]; norm_num
  have hfront' : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s))
      (TauCeti.PDE.kppMinimalSpeed (fun s : ℝ ↦ s * (1 - s))) U₀ := by
    rwa [TauCeti.PDE.kppMinimalSpeed_logistic]
  have heq := TauCeti.PDE.eq_shift_kppFront_of_isTravelingFront
    TauCeti.PDE.isFisherKPP_logistic hfront' hs₀
  have hU : ∀ z, U₀ z = outerU0 (z + (-s₀)) := fun z ↦ by
    have hz := heq (z - s₀)
    rw [sub_add_cancel] at hz
    rw [hz, outerU0_def, sub_eq_add_neg]
  have hW : ∀ z, W₀ z = outerW0 (z + (-s₀)) := fun z ↦ by
    rw [← h.deriv_U0 z, funext hU]
    have hd := (isOuterFisherKPPWave_outerU0.hasDerivAt_U0 (z + (-s₀))).comp z
      ((hasDerivAt_id' z).add_const (-s₀))
    change deriv (outerU0 ∘ fun x ↦ x + -s₀) z = outerW0 (z + -s₀)
    rw [hd.deriv, mul_one]
  refine ⟨-s₀, ⟨hU, hW⟩, fun τ ⟨hUτ, _⟩ ↦ ?_⟩
  have h0 : outerU0 τ = outerU0 (-s₀) := by
    have h1 := hUτ 0; have h2 := hU 0; rw [zero_add] at h1 h2; exact h1.symm.trans h2
  exact isOuterFisherKPPWave_outerU0.strictAnti_U0.injective h0

end OuterWaveBasic

/-! ### 2. Exact Repeated-Eigenvalue Far-Field Asymptotics (`z → +∞`) -/

section OuterAsymptotics

private def outerQ (U₀ W₀ : ℝ → ℝ) (z : ℝ) : ℝ := Real.exp z * (U₀ z + W₀ z)
private def outerP (U₀ : ℝ → ℝ) (z : ℝ) : ℝ := Real.exp z * U₀ z

private lemma hasDerivAt_outerQ {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    HasDerivAt (outerQ U₀ W₀) (Real.exp z * U₀ z ^ 2) z :=
  ((Real.hasDerivAt_exp z).fun_mul
    ((h.hasDerivAt_U0 z).fun_add (h.hasDerivAt_W0 z))).congr_deriv (by ring)

private lemma strictMono_outerQ {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    StrictMono (outerQ U₀ W₀) :=
  strictMono_of_deriv_pos fun z ↦ by
    rw [(hasDerivAt_outerQ h z).deriv]
    exact mul_pos (Real.exp_pos z) (sq_pos_of_pos (h.U0_pos z))

private lemma tendsto_outerQ_atBot {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto (outerQ U₀ W₀) atBot (𝓝 0) := by
  change Tendsto (fun z ↦ Real.exp z * (U₀ z + W₀ z)) atBot (𝓝 0)
  simpa only [zero_mul] using
    Real.tendsto_exp_atBot.mul (h.tendsto_U0_atBot.add h.tendsto_W0_atBot)

private lemma outerQ_pos {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    0 < outerQ U₀ W₀ z := by
  have hmono := strictMono_outerQ h
  have hge : 0 ≤ outerQ U₀ W₀ (z - 1) :=
    le_of_tendsto (tendsto_outerQ_atBot h) <|
      (eventually_le_atBot (z - 1)).mono fun s hs ↦ hmono.monotone hs
  exact hge.trans_lt (hmono (by linarith : z - 1 < z))

/-- Along any outer Fisher--KPP wave, `U₀(z) + W₀(z) > 0` for every `z ∈ ℝ`. -/
theorem IsOuterFisherKPPWave.add_pos {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    0 < U₀ z + W₀ z :=
  (mul_pos_iff_of_pos_left (Real.exp_pos z)).mp (outerQ_pos h z)

/-- Along any outer Fisher--KPP wave, `U₀(z) + W₀(z) ≠ 0` for every `z ∈ ℝ`. -/
theorem IsOuterFisherKPPWave.add_ne_zero {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀)
    (z : ℝ) : U₀ z + W₀ z ≠ 0 := (h.add_pos z).ne'

private lemma hasDerivAt_outerP {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    HasDerivAt (outerP U₀) (outerQ U₀ W₀ z) z :=
  ((Real.hasDerivAt_exp z).fun_mul (h.hasDerivAt_U0 z)).congr_deriv (by simp only [outerQ]; ring)

private lemma tendsto_sq_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ ↦ z ^ 2 * Real.exp (-c * z)) atTop (𝓝 0) := by
  have hcub : ∀ x : ℝ, 0 ≤ x → x ^ 3 / 27 ≤ Real.exp x := fun x hx ↦ by
    have h1 : 1 + x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
    have h2 : (1 + x / 3) ^ 3 ≤ Real.exp (x / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have h3 : Real.exp (x / 3) ^ 3 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact (by nlinarith [sq_nonneg x] : x ^ 3 / 27 ≤ (1 + x / 3) ^ 3).trans (h2.trans_eq h3)
  have hub : Tendsto (fun z : ℝ ↦ 27 * (c ^ 3 * z)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun z : ℝ ↦ (c ^ 3 * z)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (pow_pos hc 3))
    simpa only [mul_zero] using h2.const_mul 27
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg z) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hexp_ge := hcub (c * z) (mul_pos hc hz).le
  rw [show -c * z = -(c * z) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), ← div_eq_mul_inv]
  have hprod : 27 / (c ^ 3 * z) * ((c * z) ^ 3 / 27) = z ^ 2 := by
    field_simp [hc.ne', hz.ne']
  exact hprod ▸ mul_le_mul_of_nonneg_left hexp_ge (by positivity)

private lemma tendsto_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ ↦ z * Real.exp (-c * z)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sq_mul_exp_neg_atTop hc) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact mul_nonneg hz (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    exact mul_le_mul_of_nonneg_right (by nlinarith : z ≤ z ^ 2) (Real.exp_pos _).le

private lemma exists_exp_three_quarters_bound {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    ∃ Z C : ℝ, 0 ≤ Z ∧ 0 < C ∧ ∀ z ≥ Z, U₀ z ≤ C * Real.exp (-(3 / 4) * z) := by
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp <|
    h.tendsto_U0_atTop.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  set Z := max Z₀ 0
  have hU_small : ∀ z ≥ Z, U₀ z ≤ 1 / 16 := fun z hz ↦
    (hZ₀ z ((le_max_left Z₀ 0).trans hz)).le
  let m : ℝ → ℝ := fun s ↦ W₀ s + (3 / 4 : ℝ) * U₀ s
  let g₁ : ℝ → ℝ := fun s ↦ Real.exp ((5 / 4 : ℝ) * s) * m s
  have hg₁_deriv : ∀ s, HasDerivAt g₁
      (Real.exp ((5 / 4 : ℝ) * s) *
        (deriv W₀ s + 2 * W₀ s + (15 / 16 : ℝ) * U₀ s)) s := fun s ↦
    ((hasDerivAt_exp_mul_const (5 / 4 : ℝ) s).fun_mul
      ((h.differentiable_W0 s).hasDerivAt.fun_add
        ((h.hasDerivAt_U0 s).const_mul (3 / 4 : ℝ)))).congr_deriv (by ring)
  have hg₁_anti : AntitoneOn g₁ (Ici Z) :=
    antitoneOn_of_deriv_nonpos (convex_Ici Z)
      (fun s _ ↦ (hg₁_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₁_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hsz : Z ≤ s := interior_subset hs
        rw [(hg₁_deriv s).deriv]
        have hode : deriv W₀ s + 2 * W₀ s + U₀ s * (1 - U₀ s) = 0 := by linarith [h.deriv_W0 s]
        have h16 : (15 / 16 : ℝ) * U₀ s ≤ U₀ s * (1 - U₀ s) := by
          nlinarith [h.U0_pos s, hU_small s hsz]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  set M₁ := max (g₁ Z) 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  let g₂ : ℝ → ℝ :=
    fun s ↦ Real.exp ((3 / 4 : ℝ) * s) * U₀ s + 2 * M₁ * Real.exp (-(1 / 2 : ℝ) * s)
  have hg₂_deriv : ∀ s, HasDerivAt g₂
      (Real.exp ((3 / 4 : ℝ) * s) * m s - M₁ * Real.exp (-(1 / 2 : ℝ) * s)) s := fun s ↦
    (((hasDerivAt_exp_mul_const (3 / 4 : ℝ) s).fun_mul (h.hasDerivAt_U0 s)).fun_add
      ((hasDerivAt_exp_mul_const (-(1 / 2 : ℝ)) s).const_mul (2 * M₁))).congr_deriv
      (by dsimp only [m]; ring)
  have hg₂_anti : AntitoneOn g₂ (Ici Z) :=
    antitoneOn_of_deriv_nonpos (convex_Ici Z)
      (fun s _ ↦ (hg₂_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₂_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hsz : Z ≤ s := interior_subset hs
        rw [(hg₂_deriv s).deriv]
        have hm_le : g₁ s ≤ M₁ := (hg₁_anti self_mem_Ici hsz hsz).trans (le_max_left _ _)
        have hsplit : Real.exp ((3 / 4 : ℝ) * s) * m s = Real.exp (-(1 / 2 : ℝ) * s) * g₁ s := by
          simp only [g₁, ← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hsplit]
        linarith [mul_le_mul_of_nonneg_left hm_le (Real.exp_pos (-(1 / 2 : ℝ) * s)).le]
  have hg₂Z_pos : 0 < g₂ Z := by
    have h1 : 0 < Real.exp ((3 / 4 : ℝ) * Z) * U₀ Z := mul_pos (Real.exp_pos _) (h.U0_pos Z)
    have h2 : 0 ≤ 2 * M₁ * Real.exp (-(1 / 2 : ℝ) * Z) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    dsimp only [g₂]; linarith
  refine ⟨Z, g₂ Z, le_max_right _ _, hg₂Z_pos, fun z hz ↦ ?_⟩
  have h1 : g₂ z ≤ g₂ Z := hg₂_anti self_mem_Ici hz hz
  have h2 : 0 ≤ 2 * M₁ * Real.exp (-(1 / 2 : ℝ) * z) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hle : Real.exp ((3 / 4 : ℝ) * z) * U₀ z ≤ g₂ Z := by dsimp only [g₂] at h1; linarith
  calc U₀ z = Real.exp ((3 / 4 : ℝ) * z) * U₀ z * Real.exp (-(3 / 4 : ℝ) * z) := by
        rw [mul_right_comm, ← Real.exp_add, show (3 / 4 : ℝ) * z + -(3 / 4 : ℝ) * z = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ g₂ Z * Real.exp (-(3 / 4) * z) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(3 / 4 : ℝ) * z)).le

private lemma bddAbove_range_outerQ {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    BddAbove (range (outerQ U₀ W₀)) := by
  obtain ⟨Z, C, -, _, hU_bound⟩ := exists_exp_three_quarters_bound h
  let qhat : ℝ → ℝ := fun s ↦ outerQ U₀ W₀ s + 2 * C ^ 2 * Real.exp (-(1 / 2 : ℝ) * s)
  have hqhat_deriv : ∀ s, HasDerivAt qhat
      (Real.exp s * U₀ s ^ 2 - C ^ 2 * Real.exp (-(1 / 2 : ℝ) * s)) s := fun s ↦
    ((hasDerivAt_outerQ h s).fun_add
      ((hasDerivAt_exp_mul_const (-(1 / 2 : ℝ)) s).const_mul (2 * C ^ 2))).congr_deriv (by ring)
  have hqhat_anti : AntitoneOn qhat (Ici Z) :=
    antitoneOn_of_deriv_nonpos (convex_Ici Z)
      (fun s _ ↦ (hqhat_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hqhat_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hsz : Z ≤ s := interior_subset hs
        rw [(hqhat_deriv s).deriv]
        have hsq : U₀ s ^ 2 ≤ (C * Real.exp (-(3 / 4 : ℝ) * s)) ^ 2 :=
          pow_le_pow_left₀ (h.U0_pos s).le (hU_bound s hsz) 2
        have hexp : Real.exp s * (C * Real.exp (-(3 / 4 : ℝ) * s)) ^ 2 =
            C ^ 2 * Real.exp (-(1 / 2 : ℝ) * s) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          calc Real.exp s * (C ^ 2 * Real.exp ((2 : ℕ) * (-(3 / 4 : ℝ) * s)))
              = C ^ 2 * (Real.exp s * Real.exp ((2 : ℕ) * (-(3 / 4 : ℝ) * s))) := by ring
            _ = C ^ 2 * Real.exp (-(1 / 2 : ℝ) * s) := by
              rw [← Real.exp_add]; congr 2; push_cast; ring
        linarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos s).le]
  refine ⟨qhat Z, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases le_total z Z with hz | hz
  · have h1 := (strictMono_outerQ h).monotone hz
    have h2 : 0 ≤ 2 * C ^ 2 * Real.exp (-(1 / 2 : ℝ) * Z) := by positivity
    dsimp only [qhat]; linarith
  · have h1 := hqhat_anti self_mem_Ici hz hz
    have h2 : 0 ≤ 2 * C ^ 2 * Real.exp (-(1 / 2 : ℝ) * z) := by positivity
    dsimp only [qhat] at h1; linarith

private def outerLimitB0 (U₀ W₀ : ℝ → ℝ) : ℝ := iSup (outerQ U₀ W₀)

private lemma tendsto_outerQ_atTop {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto (outerQ U₀ W₀) atTop (𝓝 (outerLimitB0 U₀ W₀)) :=
  tendsto_atTop_ciSup (strictMono_outerQ h).monotone (bddAbove_range_outerQ h)

private lemma outerQ_lt_outerLimitB0 {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    outerQ U₀ W₀ z < outerLimitB0 U₀ W₀ :=
  (strictMono_outerQ h (lt_add_one z)).trans_le (le_ciSup (bddAbove_range_outerQ h) (z + 1))

private lemma outerLimitB0_pos {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    0 < outerLimitB0 U₀ W₀ := (outerQ_pos h 0).trans (outerQ_lt_outerLimitB0 h 0)

private lemma hasDerivAt_quad_aux (b c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + b * t + c) (2 * s + b) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * t) (1 * s + s * 1) s :=
    (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)
  have h1' : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa only [sq] using h1.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t) b s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul b
  exact (h1'.fun_add h2).add_const c

private lemma outerLimitB0_sub_outerQ_le {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    let K : ℝ := U₀ 0 + outerLimitB0 U₀ W₀
    ∀ z ≥ 1,
      outerLimitB0 U₀ W₀ - outerQ U₀ W₀ z ≤ K ^ 2 * (z ^ 2 + 2 * z + 2) * Real.exp (-z) := by
  intro K
  set B₀ := outerLimitB0 U₀ W₀
  let r : ℝ → ℝ := fun s ↦ outerP U₀ s - B₀ * s
  have hr_anti : StrictAnti r := strictAnti_of_deriv_neg fun s ↦ by
    have hd : HasDerivAt r (outerQ U₀ W₀ s - B₀) s := by
      simpa only [mul_one] using (hasDerivAt_outerP h s).fun_sub ((hasDerivAt_id' s).const_mul B₀)
    rw [hd.deriv]; exact sub_neg.mpr (outerQ_lt_outerLimitB0 h s)
  have hU_le : ∀ s ≥ 1, U₀ s ≤ K * s * Real.exp (-s) := fun s hs ↦ by
    have hr0 : r s ≤ r 0 := hr_anti.antitone (by linarith)
    have hp0 : r 0 = U₀ 0 := by simp [r, outerP]
    have hp_le : outerP U₀ s ≤ K * s := by dsimp only [r, K] at hr0 ⊢; nlinarith [h.U0_pos 0]
    calc U₀ s = outerP U₀ s * Real.exp (-s) := by
          simp only [outerP, mul_right_comm _ _ (Real.exp (-s)), ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ K * s * Real.exp (-s) := mul_le_mul_of_nonneg_right hp_le (Real.exp_pos (-s)).le
  let ψ : ℝ → ℝ := fun s ↦ outerQ U₀ W₀ s + K ^ 2 * ((s ^ 2 + 2 * s + 2) * Real.exp (-s))
  have hψ_deriv : ∀ s, HasDerivAt ψ (Real.exp s * U₀ s ^ 2 - K ^ 2 * s ^ 2 * Real.exp (-s)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using hasDerivAt_exp_mul_const (-1) s
      exact ((hasDerivAt_outerQ h s).fun_add
        (((hasDerivAt_quad_aux 2 2 s).fun_mul hexp).const_mul (K ^ 2))).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs1 : 1 ≤ s := interior_subset hs
        rw [(hψ_deriv s).deriv]
        have hsq : U₀ s ^ 2 ≤ (K * s * Real.exp (-s)) ^ 2 :=
          pow_le_pow_left₀ (h.U0_pos s).le (hU_le s hs1) 2
        have hexp : Real.exp s * (K * s * Real.exp (-s)) ^ 2 = K ^ 2 * s ^ 2 * Real.exp (-s) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          calc Real.exp s * (K ^ 2 * s ^ 2 * Real.exp ((2 : ℕ) * -s))
              = K ^ 2 * s ^ 2 * (Real.exp s * Real.exp ((2 : ℕ) * -s)) := by ring
            _ = K ^ 2 * s ^ 2 * Real.exp (-s) := by rw [← Real.exp_add]; congr 2; push_cast; ring
        linarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos s).le]
  have hψ_tendsto : Tendsto ψ atTop (𝓝 B₀) := by
    have htail : Tendsto (fun s : ℝ ↦ K ^ 2 * ((s ^ 2 + 2 * s + 2) * Real.exp (-s)))
        atTop (𝓝 0) := by
      have heq : (fun s : ℝ ↦ K ^ 2 * ((s ^ 2 + 2 * s + 2) * Real.exp (-s))) =
          fun s : ℝ ↦ K ^ 2 * (s ^ 2 * Real.exp (-1 * s)) +
            2 * K ^ 2 * (s * Real.exp (-1 * s)) + 2 * K ^ 2 * Real.exp (-s) :=
        funext fun s ↦ by rw [show -1 * s = -s by ring]; ring
      rw [heq]
      have h1 := (tendsto_sq_mul_exp_neg_atTop zero_lt_one).const_mul (K ^ 2)
      have h2 := (tendsto_mul_exp_neg_atTop zero_lt_one).const_mul (2 * K ^ 2)
      have h3 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * K ^ 2)
      simpa using (h1.add h2).add h3
    simpa only [ψ, add_zero] using (tendsto_outerQ_atTop h).add htail
  intro z hz
  have hle : B₀ ≤ ψ z := le_of_tendsto hψ_tendsto <|
    (eventually_ge_atTop z).mono fun s hs ↦ hψ_anti hz (hz.trans hs) hs
  dsimp only [ψ] at hle; linarith

private def outerLimitC0 (U₀ W₀ : ℝ → ℝ) : ℝ :=
  iInf (fun z ↦ outerP U₀ z - outerLimitB0 U₀ W₀ * z)

private lemma strictAnti_outerP_sub {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    StrictAnti (fun z ↦ outerP U₀ z - outerLimitB0 U₀ W₀ * z) := by
  set B₀ := outerLimitB0 U₀ W₀
  exact strictAnti_of_deriv_neg fun z ↦ by
    have hd : HasDerivAt (fun s ↦ outerP U₀ s - B₀ * s) (outerQ U₀ W₀ z - B₀) z := by
      simpa only [mul_one] using (hasDerivAt_outerP h z).fun_sub ((hasDerivAt_id' z).const_mul B₀)
    rw [hd.deriv]; exact sub_neg.mpr (outerQ_lt_outerLimitB0 h z)

private lemma bddBelow_range_outerP_sub {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    BddBelow (range (fun z ↦ outerP U₀ z - outerLimitB0 U₀ W₀ * z)) ∧
      (let K : ℝ := U₀ 0 + outerLimitB0 U₀ W₀
        ∀ z ≥ 1, ∀ s ≥ z,
          (outerP U₀ z - outerLimitB0 U₀ W₀ * z) -
            K ^ 2 * (z ^ 2 + 4 * z + 6) * Real.exp (-z) ≤
          outerP U₀ s - outerLimitB0 U₀ W₀ * s) := by
  set B₀ := outerLimitB0 U₀ W₀
  set K : ℝ := U₀ 0 + B₀
  have hq_err := outerLimitB0_sub_outerQ_le h
  let φ : ℝ → ℝ :=
    fun s ↦ (outerP U₀ s - B₀ * s) - K ^ 2 * ((s ^ 2 + 4 * s + 6) * Real.exp (-s))
  have hφ_deriv : ∀ s, HasDerivAt φ
      ((outerQ U₀ W₀ s - B₀) + K ^ 2 * (s ^ 2 + 2 * s + 2) * Real.exp (-s)) s := fun s ↦ by
    have hr : HasDerivAt (fun t ↦ outerP U₀ t - B₀ * t) (outerQ U₀ W₀ s - B₀) s := by
      simpa only [mul_one] using (hasDerivAt_outerP h s).fun_sub ((hasDerivAt_id' s).const_mul B₀)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
      simpa using hasDerivAt_exp_mul_const (-1) s
    exact (hr.fun_sub (((hasDerivAt_quad_aux 4 6 s).fun_mul hexp).const_mul
      (K ^ 2))).congr_deriv (by ring)
  have hφ_mono : MonotoneOn φ (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hφ_deriv s).deriv]; linarith [hq_err s (interior_subset hs)]
  have hstep : ∀ z ≥ 1, ∀ s ≥ z,
      (outerP U₀ z - B₀ * z) - K ^ 2 * (z ^ 2 + 4 * z + 6) * Real.exp (-z) ≤
        outerP U₀ s - B₀ * s := fun z hz s hsz ↦ by
    have h1 : φ z ≤ φ s := hφ_mono hz (hz.trans hsz) hsz
    have h2 : 0 ≤ K ^ 2 * ((s ^ 2 + 4 * s + 6) * Real.exp (-s)) :=
      mul_nonneg (sq_nonneg K) (mul_nonneg (by nlinarith) (Real.exp_pos _).le)
    dsimp only [φ] at h1; linarith
  refine ⟨⟨φ 1, ?_⟩, hstep⟩
  rintro _ ⟨z, rfl⟩
  rcases le_total 1 z with hz | hz
  · have h1 := hstep 1 le_rfl z hz
    dsimp only [φ]; linarith
  · have h1 := (strictAnti_outerP_sub h).antitone hz
    have h2 : 0 ≤ K ^ 2 * ((1 ^ 2 + 4 * 1 + 6) * Real.exp (-1)) := by positivity
    dsimp only [φ]; linarith

private lemma tendsto_outerP_sub_atTop {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto (fun z ↦ outerP U₀ z - outerLimitB0 U₀ W₀ * z) atTop (𝓝 (outerLimitC0 U₀ W₀)) :=
  tendsto_atTop_ciInf (strictAnti_outerP_sub h).antitone (bddBelow_range_outerP_sub h).1

private lemma outerP_sub_gt_outerLimitC0 {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀)
    (z : ℝ) : outerLimitC0 U₀ W₀ < outerP U₀ z - outerLimitB0 U₀ W₀ * z :=
  (ciInf_le (bddBelow_range_outerP_sub h).1 (z + 1)).trans_lt
    (strictAnti_outerP_sub h (lt_add_one z))

private lemma outerP_sub_outerLimitC0_le {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    let K : ℝ := U₀ 0 + outerLimitB0 U₀ W₀
    ∀ z ≥ 1,
      (outerP U₀ z - outerLimitB0 U₀ W₀ * z) - outerLimitC0 U₀ W₀ ≤
        K ^ 2 * (z ^ 2 + 4 * z + 6) * Real.exp (-z) := by
  intro K z hz
  have hge := ge_of_tendsto (tendsto_outerP_sub_atTop h) <|
    (eventually_ge_atTop z).mono fun s hs ↦ (bddBelow_range_outerP_sub h).2 z hz s hs
  linarith

private lemma eq_zero_of_tendsto_linear_atTop {a b : ℝ}
    (h : Tendsto (fun z : ℝ ↦ a * z + b) atTop (𝓝 0)) : a = 0 ∧ b = 0 := by
  have hdiv1 : Tendsto (fun z : ℝ ↦ (a * z + b) * z⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.mul tendsto_inv_atTop_zero
  have hdiv2 : Tendsto (fun z : ℝ ↦ a + b * z⁻¹) atTop (𝓝 a) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := a)).add (tendsto_inv_atTop_zero.const_mul b)
  have hev : (fun z : ℝ ↦ (a * z + b) * z⁻¹) =ᶠ[atTop] fun z : ℝ ↦ a + b * z⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; field_simp [hz.ne']
  have ha : a = 0 := tendsto_nhds_unique (hdiv2.congr' hev.symm) hdiv1
  subst ha
  have hb : Tendsto (fun _ : ℝ ↦ b) atTop (𝓝 0) := h.congr fun z ↦ by ring
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds hb⟩

private lemma div_exp_neg_eq_mul_exp (x z : ℝ) : x / Real.exp (-z) = Real.exp z * x := by
  rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

private lemma canonical_asymptotic_isLittleO {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀) :
    let B₀ := outerLimitB0 U₀ W₀
    let C₀ := outerLimitC0 U₀ W₀
    let z₁ := -C₀ / B₀
    let A₁ := B₀ * Real.exp (-z₁)
    (fun z ↦ U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁))) =o[atTop] (fun z ↦ Real.exp (-z)) := by
  intro B₀ C₀ z₁ A₁
  have hB₀_pos : 0 < B₀ := outerLimitB0_pos h
  have hAz₁ : A₁ * Real.exp z₁ = B₀ := by
    dsimp only [A₁]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hCz₁ : B₀ * z₁ = -C₀ := by dsimp only [z₁]; field_simp [hB₀_pos.ne']
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))]
  have heq : (fun z ↦ (U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁))) / Real.exp (-z)) =
      fun z ↦ (outerP U₀ z - B₀ * z) - C₀ := funext fun z ↦ by
    rw [div_exp_neg_eq_mul_exp]
    have he : Real.exp z * Real.exp (-(z - z₁)) = Real.exp z₁ := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : A₁ * (z - z₁) * Real.exp z₁ = B₀ * z + C₀ := by
      calc A₁ * (z - z₁) * Real.exp z₁ = (A₁ * Real.exp z₁) * z - (A₁ * Real.exp z₁) * z₁ := by ring
        _ = B₀ * z - B₀ * z₁ := by rw [hAz₁]
        _ = B₀ * z + C₀ := by rw [hCz₁]; ring
    calc Real.exp z * (U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁)))
        = outerP U₀ z - A₁ * (z - z₁) * (Real.exp z * Real.exp (-(z - z₁))) := by
          simp only [outerP]; ring
      _ = (outerP U₀ z - B₀ * z) - C₀ := by rw [he, h1]; ring
  rw [heq, ← sub_self C₀]
  exact (tendsto_outerP_sub_atTop h).sub tendsto_const_nhds

private lemma asymptotic_constants_unique {U₀ : ℝ → ℝ} {A₁ z₁ A₂ z₂ : ℝ} (hA₁ : A₁ ≠ 0)
    (h₁ : (fun z ↦ U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁))) =o[atTop]
      (fun z ↦ Real.exp (-z)))
    (h₂ : (fun z ↦ U₀ z - A₂ * (z - z₂) * Real.exp (-(z - z₂))) =o[atTop]
      (fun z ↦ Real.exp (-z))) :
    A₁ = A₂ ∧ z₁ = z₂ := by
  have ht₁ := (isLittleO_iff_tendsto'
    (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp h₁
  have ht₂ := (isLittleO_iff_tendsto'
    (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp h₂
  have hdiff : Tendsto
      (fun z : ℝ ↦ (A₂ * Real.exp z₂ - A₁ * Real.exp z₁) * z +
        (A₁ * z₁ * Real.exp z₁ - A₂ * z₂ * Real.exp z₂)) atTop (𝓝 0) := by
    have hsub0 := ht₁.sub ht₂
    rw [sub_self] at hsub0
    refine hsub0.congr fun z ↦ ?_
    rw [div_exp_neg_eq_mul_exp, div_exp_neg_eq_mul_exp]
    have he1 : Real.exp z * Real.exp (-(z - z₁)) = Real.exp z₁ := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp z * Real.exp (-(z - z₂)) = Real.exp z₂ := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp z * (U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁))) -
          Real.exp z * (U₀ z - A₂ * (z - z₂) * Real.exp (-(z - z₂)))
        = A₂ * (z - z₂) * (Real.exp z * Real.exp (-(z - z₂))) -
            A₁ * (z - z₁) * (Real.exp z * Real.exp (-(z - z₁))) := by ring
      _ = (A₂ * Real.exp z₂ - A₁ * Real.exp z₁) * z +
            (A₁ * z₁ * Real.exp z₁ - A₂ * z₂ * Real.exp z₂) := by rw [he1, he2]; ring
  obtain ⟨hslope, hinter⟩ := eq_zero_of_tendsto_linear_atTop hdiff
  have hAe : A₂ * Real.exp z₂ = A₁ * Real.exp z₁ := sub_eq_zero.mp hslope
  have hB_ne : A₁ * Real.exp z₁ ≠ 0 := mul_ne_zero hA₁ (Real.exp_ne_zero z₁)
  have hz : z₁ = z₂ := by
    refine mul_left_cancel₀ hB_ne ?_
    calc (A₁ * Real.exp z₁) * z₁ = A₂ * z₂ * Real.exp z₂ := by
          linear_combination sub_eq_zero.mp hinter
      _ = (A₂ * Real.exp z₂) * z₂ := by ring
      _ = (A₁ * Real.exp z₁) * z₂ := by rw [hAe]
  subst hz
  exact ⟨(mul_right_cancel₀ (Real.exp_ne_zero z₁) hAe).symm, rfl⟩

/-- **Exact repeated-eigenvalue far-field asymptotics (`\eqref{eq:U0AsymptoticBehaviour}`)**
proved unconditionally under standard Lean axioms: for every outer Fisher--KPP wave `(U₀, W₀)`,
there exists a globally unique pair `(A₀, z₀) : ℝ × ℝ` such that
`U₀(z) - A₀ (z - z₀) e^{-(z - z₀)} = o(e^{-z})` as `z → +∞`. -/
theorem IsOuterFisherKPPWave.existsUnique_asymptotic_constants {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) :
    ∃! p : ℝ × ℝ,
      (fun z ↦ U₀ z - p.1 * (z - p.2) * Real.exp (-(z - p.2))) =o[atTop]
        (fun z ↦ Real.exp (-z)) := by
  set B₀ := outerLimitB0 U₀ W₀
  set C₀ := outerLimitC0 U₀ W₀
  set z₁ : ℝ := -C₀ / B₀
  set A₁ : ℝ := B₀ * Real.exp (-z₁)
  have hA₁_ne : A₁ ≠ 0 := (mul_pos (outerLimitB0_pos h) (Real.exp_pos _)).ne'
  refine ⟨(A₁, z₁), canonical_asymptotic_isLittleO h, fun ⟨A, ζ⟩ hAζ ↦ ?_⟩
  obtain ⟨hA, hζ⟩ := asymptotic_constants_unique hA₁_ne (canonical_asymptotic_isLittleO h) hAζ
  exact Prod.ext hA.symm hζ.symm

private lemma eq_outerLimitB0_of_isLittleO {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀)
    {A₀ z₀ : ℝ}
    (hasymp : (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
      (fun z ↦ Real.exp (-z))) :
    A₀ * Real.exp z₀ = outerLimitB0 U₀ W₀ := by
  set B₀ := outerLimitB0 U₀ W₀
  set z₁ : ℝ := -outerLimitC0 U₀ W₀ / B₀
  set A₁ : ℝ := B₀ * Real.exp (-z₁)
  have hA₁_pos : 0 < A₁ := mul_pos (outerLimitB0_pos h) (Real.exp_pos _)
  obtain ⟨hA, hz⟩ :=
    asymptotic_constants_unique hA₁_pos.ne' (canonical_asymptotic_isLittleO h) hasymp
  rw [← hA, ← hz]
  dsimp only [A₁]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Detailed properties of the unique asymptotic constants `(A₀, z₀)` of any outer Fisher--KPP
wave `(U₀, W₀)`: strict positivity `0 < A₀`, sharp `O(z² e^{-2z})` remainder bounds for both `U₀`
and `U₀ + W₀`, `o(e^{-z})` decay, and global strict inequalities for all `z ∈ ℝ`. -/
theorem IsOuterFisherKPPWave.asymptotic_properties {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) {A₀ z₀ : ℝ}
    (hasymp : (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
      (fun z ↦ Real.exp (-z))) :
    0 < A₀ ∧
      (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =O[atTop]
        (fun z ↦ z ^ 2 * Real.exp (-2 * z)) ∧
      (fun z ↦ (U₀ z + W₀ z) - A₀ * Real.exp (-(z - z₀))) =O[atTop]
        (fun z ↦ z ^ 2 * Real.exp (-2 * z)) ∧
      (fun z ↦ (U₀ z + W₀ z) - A₀ * Real.exp (-(z - z₀))) =o[atTop]
        (fun z ↦ Real.exp (-z)) ∧
      (∀ z, A₀ * (z - z₀) * Real.exp (-(z - z₀)) < U₀ z) ∧
      (∀ z, U₀ z + W₀ z < A₀ * Real.exp (-(z - z₀))) := by
  set B₀ := outerLimitB0 U₀ W₀
  set C₀ := outerLimitC0 U₀ W₀
  have hB₀_pos : 0 < B₀ := outerLimitB0_pos h
  set z₁ : ℝ := -C₀ / B₀
  set A₁ : ℝ := B₀ * Real.exp (-z₁)
  have hA₁_pos : 0 < A₁ := mul_pos hB₀_pos (Real.exp_pos _)
  have hAz₁ : A₁ * Real.exp z₁ = B₀ :=
    eq_outerLimitB0_of_isLittleO h (canonical_asymptotic_isLittleO h)
  have hCz₁ : B₀ * z₁ = -C₀ := by dsimp only [z₁]; field_simp [hB₀_pos.ne']
  obtain ⟨hA_eq, hz_eq⟩ := asymptotic_constants_unique hA₁_pos.ne'
    (canonical_asymptotic_isLittleO h) hasymp
  subst hA_eq hz_eq
  have he_inv : ∀ z, Real.exp (-z) * Real.exp z = 1 := fun z ↦ by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he_sh : ∀ z, Real.exp (-z) * Real.exp z₁ = Real.exp (-(z - z₁)) := fun z ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hid_U : ∀ z, U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁)) =
      Real.exp (-z) * ((outerP U₀ z - B₀ * z) - C₀) := fun z ↦ by
    have hp : Real.exp (-z) * outerP U₀ z = U₀ z := by
      simp only [outerP, ← mul_assoc, he_inv z, one_mul]
    have ha : A₁ * (z - z₁) * Real.exp (-(z - z₁)) = Real.exp (-z) * (B₀ * z + C₀) := by
      calc A₁ * (z - z₁) * Real.exp (-(z - z₁))
          = Real.exp (-z) * ((A₁ * Real.exp z₁) * z - (A₁ * Real.exp z₁) * z₁) := by
            rw [← he_sh z]; ring
        _ = Real.exp (-z) * (B₀ * z + C₀) := by rw [hAz₁, hCz₁]; ring
    linear_combination -hp - ha
  have hid_Q : ∀ z, (U₀ z + W₀ z) - A₁ * Real.exp (-(z - z₁)) =
      Real.exp (-z) * (outerQ U₀ W₀ z - B₀) := fun z ↦ by
    have hq : Real.exp (-z) * outerQ U₀ W₀ z = U₀ z + W₀ z := by
      simp only [outerQ, ← mul_assoc, he_inv z, one_mul]
    have hb : Real.exp (-z) * B₀ = A₁ * Real.exp (-(z - z₁)) := by
      rw [← hAz₁, mul_left_comm, he_sh z]
    linear_combination -hq + hb
  have hgt_U : ∀ z, A₁ * (z - z₁) * Real.exp (-(z - z₁)) < U₀ z := fun z ↦ by
    have hpos : 0 < U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁)) := by
      rw [hid_U z]; exact mul_pos (Real.exp_pos _) (sub_pos.mpr (outerP_sub_gt_outerLimitC0 h z))
    linarith
  have hlt_Q : ∀ z, U₀ z + W₀ z < A₁ * Real.exp (-(z - z₁)) := fun z ↦ by
    have hneg : (U₀ z + W₀ z) - A₁ * Real.exp (-(z - z₁)) < 0 := by
      rw [hid_Q z]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (outerQ_lt_outerLimitB0 h z))
    linarith
  set K : ℝ := U₀ 0 + B₀
  have hexp2 : ∀ z, Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := fun z ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hBigO_U : (fun z ↦ U₀ z - A₁ * (z - z₁) * Real.exp (-(z - z₁))) =O[atTop]
      (fun z ↦ z ^ 2 * Real.exp (-2 * z)) := by
    refine IsBigO.of_bound (11 * K ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hub := outerP_sub_outerLimitC0_le h z hz
    have hpoly : z ^ 2 + 4 * z + 6 ≤ 11 * z ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hgt_U z]),
      abs_of_nonneg (mul_nonneg (sq_nonneg z) (Real.exp_pos _).le), hid_U z]
    calc Real.exp (-z) * ((outerP U₀ z - B₀ * z) - C₀)
        ≤ Real.exp (-z) * (K ^ 2 * (z ^ 2 + 4 * z + 6) * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left hub (Real.exp_pos _).le
      _ ≤ Real.exp (-z) * (K ^ 2 * (11 * z ^ 2) * Real.exp (-z)) := by gcongr
      _ = 11 * K ^ 2 * (z ^ 2 * Real.exp (-2 * z)) := by rw [← hexp2 z]; ring
  have hBigO_Q : (fun z ↦ (U₀ z + W₀ z) - A₁ * Real.exp (-(z - z₁))) =O[atTop]
      (fun z ↦ z ^ 2 * Real.exp (-2 * z)) := by
    refine IsBigO.of_bound (5 * K ^ 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hub := outerLimitB0_sub_outerQ_le h z hz
    have hpoly : z ^ 2 + 2 * z + 2 ≤ 5 * z ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [hlt_Q z]),
      abs_of_nonneg (mul_nonneg (sq_nonneg z) (Real.exp_pos _).le), hid_Q z]
    calc -(Real.exp (-z) * (outerQ U₀ W₀ z - B₀))
        = Real.exp (-z) * (B₀ - outerQ U₀ W₀ z) := by ring
      _ ≤ Real.exp (-z) * (K ^ 2 * (z ^ 2 + 2 * z + 2) * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left hub (Real.exp_pos _).le
      _ ≤ Real.exp (-z) * (K ^ 2 * (5 * z ^ 2) * Real.exp (-z)) := by gcongr
      _ = 5 * K ^ 2 * (z ^ 2 * Real.exp (-2 * z)) := by rw [← hexp2 z]; ring
  have hscale_littleO :
      (fun z : ℝ ↦ z ^ 2 * Real.exp (-2 * z)) =o[atTop] (fun z : ℝ ↦ Real.exp (-z)) := by
    rw [isLittleO_iff_tendsto' (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))]
    refine (tendsto_sq_mul_exp_neg_atTop zero_lt_one).congr fun z ↦ ?_
    rw [div_exp_neg_eq_mul_exp, mul_left_comm, ← Real.exp_add]; congr 2; ring
  exact ⟨hA₁_pos, hBigO_U, hBigO_Q, hBigO_Q.trans_isLittleO hscale_littleO, hgt_U, hlt_Q⟩

/-- The universal positive prefactor `A₀` in the critical Fisher--KPP far-field asymptotic
`U₀(z) = A₀ (z - z₀) e^{-(z - z₀)} + o(e^{-z})`. -/
def outerPrefactorA0 : ℝ :=
  isOuterFisherKPPWave_outerU0.existsUnique_asymptotic_constants.choose.1

/-- The canonical reference location `z₀` for the normalized front `outerU0` (`outerU0 0 = 1 / 2`)
in `outerU0(z) = outerPrefactorA0 * (z - outerShiftZ0) * e^{-(z - outerShiftZ0)} + o(e^{-z})`. -/
def outerShiftZ0 : ℝ :=
  isOuterFisherKPPWave_outerU0.existsUnique_asymptotic_constants.choose.2

/-- Far-field `o(e^{-z})` asymptotic expansion of the canonical outer profile `outerU0`. -/
theorem outerU0_asymptotic_isLittleO :
    (fun z ↦ outerU0 z -
        outerPrefactorA0 * (z - outerShiftZ0) * Real.exp (-(z - outerShiftZ0))) =o[atTop]
      (fun z ↦ Real.exp (-z)) :=
  isOuterFisherKPPWave_outerU0.existsUnique_asymptotic_constants.choose_spec.1

/-- Sharp `O(z² e^{-2z})` remainder bound for the canonical outer profile `outerU0`. -/
theorem outerU0_asymptotic_isBigO :
    (fun z ↦ outerU0 z -
        outerPrefactorA0 * (z - outerShiftZ0) * Real.exp (-(z - outerShiftZ0))) =O[atTop]
      (fun z ↦ z ^ 2 * Real.exp (-2 * z)) :=
  (isOuterFisherKPPWave_outerU0.asymptotic_properties outerU0_asymptotic_isLittleO).2.1

/-- Strict positivity `0 < outerPrefactorA0` of the critical Fisher--KPP far-field prefactor. -/
theorem outerPrefactorA0_pos : 0 < outerPrefactorA0 :=
  (isOuterFisherKPPWave_outerU0.asymptotic_properties outerU0_asymptotic_isLittleO).1

/-- Translation behavior of `(A₀, z₀)`: shifting an outer Fisher--KPP wave `(U₀, W₀)` by `τ`
leaves the prefactor `A₀` strictly invariant while shifting `z₀` to `z₀ - τ`. -/
theorem IsOuterFisherKPPWave.asymptotic_shift {U₀ W₀ : ℝ → ℝ} (_h : IsOuterFisherKPPWave U₀ W₀)
    {A₀ z₀ : ℝ}
    (hasymp : (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
      (fun z ↦ Real.exp (-z)))
    (τ : ℝ) :
    (fun z ↦ U₀ (z + τ) - A₀ * (z - (z₀ - τ)) * Real.exp (-(z - (z₀ - τ)))) =o[atTop]
      (fun z ↦ Real.exp (-z)) := by
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))]
    at hasymp ⊢
  have hmul : Tendsto
      (fun z ↦ Real.exp (-τ) *
        ((U₀ (z + τ) - A₀ * (z + τ - z₀) * Real.exp (-(z + τ - z₀))) /
          Real.exp (-(z + τ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (hasymp.comp (tendsto_id.atTop_add tendsto_const_nhds)).const_mul (Real.exp (-τ))
  refine hmul.congr fun z ↦ ?_
  have hexp : Real.exp (-(z + τ)) = Real.exp (-z) * Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show z - (z₀ - τ) = z + τ - z₀ by ring, hexp]
  field_simp [Real.exp_ne_zero (-z), Real.exp_ne_zero (-τ)]

/-- **Universal translation invariance of `outerPrefactorA0`**: every outer Fisher--KPP wave
`(U₀, W₀)` has the exact same prefactor `A₀ = outerPrefactorA0` and a unique translation constant
`z₀` (related to the shift `U₀(z) = outerU0(z + τ)` by `z₀ = outerShiftZ0 - τ`). -/
theorem IsOuterFisherKPPWave.asymptotic_constants_eq_outerPrefactorA0 {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) :
    (∃! z₀ : ℝ,
      (fun z ↦ U₀ z - outerPrefactorA0 * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
        (fun z ↦ Real.exp (-z))) ∧
    ∀ A₀ z₀ : ℝ,
      ((fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
        (fun z ↦ Real.exp (-z))) → A₀ = outerPrefactorA0 := by
  obtain ⟨τ, ⟨hUτ, _⟩, -⟩ := h.existsUnique_shift_outerU0
  have hU_asymp : (fun z ↦ U₀ z - outerPrefactorA0 * (z - (outerShiftZ0 - τ)) *
      Real.exp (-(z - (outerShiftZ0 - τ)))) =o[atTop] (fun z ↦ Real.exp (-z)) := by
    simpa only [funext hUτ] using
      isOuterFisherKPPWave_outerU0.asymptotic_shift outerU0_asymptotic_isLittleO τ
  refine ⟨⟨outerShiftZ0 - τ, hU_asymp, fun z₀ hz₀ ↦ ?_⟩, fun A₀ z₀ hAz ↦ ?_⟩
  · exact (asymptotic_constants_unique outerPrefactorA0_pos.ne' hU_asymp hz₀).2.symm
  · exact (asymptotic_constants_unique outerPrefactorA0_pos.ne' hU_asymp hAz).1.symm

end OuterAsymptotics

/-! ### 3. Logarithmic Prefactor Limit Formula (`\eqref{eq:ell}`) -/

section OuterEll

/-- The logarithmic prefactor diagnostic `\eqref{eq:ell}`:
`outerEll U₀ W₀ z = U₀(z) / (U₀(z) + W₀(z)) + log |U₀(z) + W₀(z)|`. -/
def outerEll (U₀ W₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  U₀ z / (U₀ z + W₀ z) + Real.log |U₀ z + W₀ z|

theorem outerEll_def (U₀ W₀ : ℝ → ℝ) (z : ℝ) :
    outerEll U₀ W₀ z = U₀ z / (U₀ z + W₀ z) + Real.log |U₀ z + W₀ z| := by rfl

/-- Since `U₀(z) + W₀(z) > 0` along any outer Fisher--KPP wave, the absolute value in `outerEll`
simplifies without totalization issues to `U₀(z) + W₀(z) > 0`. -/
theorem IsOuterFisherKPPWave.outerEll_eq {U₀ W₀ : ℝ → ℝ} (h : IsOuterFisherKPPWave U₀ W₀)
    (z : ℝ) : outerEll U₀ W₀ z = U₀ z / (U₀ z + W₀ z) + Real.log (U₀ z + W₀ z) := by
  rw [outerEll_def, abs_of_pos (h.add_pos z)]

/-- Exact derivative `ℓ'(z) = U₀(z)² W₀(z) / (U₀(z) + W₀(z))²` along any outer Fisher--KPP wave. -/
theorem IsOuterFisherKPPWave.hasDerivAt_outerEll {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) (z : ℝ) :
    HasDerivAt (outerEll U₀ W₀) (U₀ z ^ 2 * W₀ z / (U₀ z + W₀ z) ^ 2) z := by
  have hne : U₀ z + W₀ z ≠ 0 := h.add_ne_zero z
  have hsum : HasDerivAt (fun s ↦ U₀ s + W₀ s) (-(U₀ z + W₀ z) + U₀ z ^ 2) z :=
    ((h.hasDerivAt_U0 z).fun_add (h.hasDerivAt_W0 z)).congr_deriv (by ring)
  rw [funext h.outerEll_eq]
  refine (((h.hasDerivAt_U0 z).div hsum hne).fun_add (hsum.log hne)).congr_deriv ?_
  field_simp [hne]; ring

/-- Along any outer Fisher--KPP wave, `outerEll U₀ W₀` is strictly decreasing on `ℝ`. -/
theorem IsOuterFisherKPPWave.strictAnti_outerEll {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) : StrictAnti (outerEll U₀ W₀) :=
  strictAnti_of_deriv_neg fun z ↦ by
    rw [(h.hasDerivAt_outerEll z).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (h.U0_pos z)) (h.W0_neg z))
      (sq_pos_of_pos (h.add_pos z))

/-- Limit of `outerEll U₀ W₀` as `z → -∞` equals `1`. -/
theorem IsOuterFisherKPPWave.tendsto_outerEll_atBot {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) : Tendsto (outerEll U₀ W₀) atBot (𝓝 1) := by
  have hsum : Tendsto (fun z ↦ U₀ z + W₀ z) atBot (𝓝 1) := by
    simpa only [add_zero] using h.tendsto_U0_atBot.add h.tendsto_W0_atBot
  have hquot : Tendsto (fun z ↦ U₀ z / (U₀ z + W₀ z)) atBot (𝓝 1) := by
    have hd := h.tendsto_U0_atBot.div hsum one_ne_zero; rwa [div_one] at hd
  have hlog : Tendsto (fun z ↦ Real.log (U₀ z + W₀ z)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hsum
  rw [funext h.outerEll_eq]; simpa only [add_zero] using hquot.add hlog

/-- Asymptotic elimination of `A₀`: `U₀(z) / (U₀(z) + W₀(z)) - (z - z₀) → 0` as `z → +∞`. -/
theorem IsOuterFisherKPPWave.tendsto_div_sub_shift {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) {A₀ z₀ : ℝ}
    (hasymp : (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
      (fun z ↦ Real.exp (-z))) :
    Tendsto (fun z ↦ U₀ z / (U₀ z + W₀ z) - (z - z₀)) atTop (𝓝 0) := by
  set B₀ := outerLimitB0 U₀ W₀
  have hB₀_pos : 0 < B₀ := outerLimitB0_pos h
  have hAz_eq : A₀ * Real.exp z₀ = B₀ := eq_outerLimitB0_of_isLittleO h hasymp
  have hU_o : Tendsto (fun z ↦ Real.exp z * (U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))))
      atTop (𝓝 0) :=
    ((isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp hasymp).congr
      fun z ↦ div_exp_neg_eq_mul_exp _ z
  have hmul_Q : Tendsto (fun z ↦ (z - z₀) * (B₀ - outerQ U₀ W₀ z)) atTop (𝓝 0) := by
    set K : ℝ := U₀ 0 + B₀
    have hub_lim : Tendsto
        (fun z : ℝ ↦ (|z| + |z₀|) * (K ^ 2 * (z ^ 2 + 2 * z + 2) * Real.exp (-z)))
        atTop (𝓝 0) := by
      have hev : (fun z : ℝ ↦ (|z| + |z₀|) * (K ^ 2 * (z ^ 2 + 2 * z + 2) * Real.exp (-z)))
          =ᶠ[atTop] fun z : ℝ ↦
            K ^ 2 * ((z * Real.exp (-(1 / 2 : ℝ) * z)) *
              (z ^ 2 * Real.exp (-(1 / 2 : ℝ) * z))) +
            (2 * K ^ 2 + |z₀| * K ^ 2) * (z ^ 2 * Real.exp (-1 * z)) +
            (2 * K ^ 2 + 2 * |z₀| * K ^ 2) * (z * Real.exp (-1 * z)) +
            2 * |z₀| * K ^ 2 * Real.exp (-z) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        rw [abs_of_nonneg hz]
        have hexp : Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-(1 / 2 : ℝ) * z) =
            Real.exp (-z) := by rw [← Real.exp_add]; congr 1; ring
        have h1 : (z * Real.exp (-(1 / 2 : ℝ) * z)) * (z ^ 2 * Real.exp (-(1 / 2 : ℝ) * z)) =
            z ^ 3 * Real.exp (-z) := by rw [← hexp]; ring
        rw [h1, show -1 * z = -z by ring]; ring
      refine Tendsto.congr' hev.symm ?_
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have t1 := ((tendsto_mul_exp_neg_atTop hhalf).mul
        (tendsto_sq_mul_exp_neg_atTop hhalf)).const_mul (K ^ 2)
      have t2 := (tendsto_sq_mul_exp_neg_atTop zero_lt_one).const_mul (2 * K ^ 2 + |z₀| * K ^ 2)
      have t3 := (tendsto_mul_exp_neg_atTop zero_lt_one).const_mul (2 * K ^ 2 + 2 * |z₀| * K ^ 2)
      have t4 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (2 * |z₀| * K ^ 2)
      simpa using ((t1.add t2).add t3).add t4
    refine squeeze_zero_norm' ?_ hub_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hpos : 0 ≤ B₀ - outerQ U₀ W₀ z := (sub_pos.mpr (outerQ_lt_outerLimitB0 h z)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul (abs_sub z z₀) (outerLimitB0_sub_outerQ_le h z hz) hpos (by positivity)
  have hnum : Tendsto
      (fun z ↦ Real.exp z * (U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) +
        (z - z₀) * (B₀ - outerQ U₀ W₀ z)) atTop (𝓝 0) := by
    simpa only [add_zero] using hU_o.add hmul_Q
  have hquot := hnum.div (tendsto_outerQ_atTop h) hB₀_pos.ne'
  rw [zero_div] at hquot
  refine hquot.congr fun z ↦ ?_
  change (Real.exp z * (U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) +
      (z - z₀) * (B₀ - outerQ U₀ W₀ z)) / outerQ U₀ W₀ z = _
  have he : Real.exp z * Real.exp (-(z - z₀)) = Real.exp z₀ := by
    rw [← Real.exp_add]; congr 1; ring
  have hident : Real.exp z * (U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) +
      (z - z₀) * (B₀ - outerQ U₀ W₀ z) =
      Real.exp z * U₀ z - (z - z₀) * outerQ U₀ W₀ z := by
    calc Real.exp z * (U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) +
          (z - z₀) * (B₀ - outerQ U₀ W₀ z)
        = Real.exp z * U₀ z - A₀ * (z - z₀) * (Real.exp z * Real.exp (-(z - z₀))) +
            (z - z₀) * B₀ - (z - z₀) * outerQ U₀ W₀ z := by ring
      _ = Real.exp z * U₀ z - (z - z₀) * outerQ U₀ W₀ z := by rw [he, ← hAz_eq]; ring
  rw [hident]; dsimp only [outerQ]; field_simp [h.add_ne_zero z, Real.exp_ne_zero z]

/-- **Prefactor limit formula (`\eqref{eq:ell}`)**: for every outer Fisher--KPP wave `(U₀, W₀)`
with asymptotic constants `(A₀, z₀)`, `outerEll U₀ W₀ z → log A₀` as `z → +∞`. -/
theorem IsOuterFisherKPPWave.tendsto_outerEll_atTop {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) {A₀ z₀ : ℝ}
    (hasymp : (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
      (fun z ↦ Real.exp (-z))) :
    Tendsto (outerEll U₀ W₀) atTop (𝓝 (Real.log A₀)) := by
  have hA₀_pos : 0 < A₀ := (h.asymptotic_properties hasymp).1
  have hB₀_eq := eq_outerLimitB0_of_isLittleO h hasymp
  have hlog_Q : Tendsto (fun z ↦ Real.log (outerQ U₀ W₀ z)) atTop (𝓝 (Real.log A₀ + z₀)) := by
    have h1 : Tendsto (fun z ↦ Real.log (outerQ U₀ W₀ z)) atTop
        (𝓝 (Real.log (outerLimitB0 U₀ W₀))) :=
      (Real.continuousAt_log (outerLimitB0_pos h).ne').tendsto.comp (tendsto_outerQ_atTop h)
    rwa [← hB₀_eq, Real.log_mul hA₀_pos.ne' (Real.exp_ne_zero z₀), Real.log_exp] at h1
  have hcomb : Tendsto
      (fun z ↦ (U₀ z / (U₀ z + W₀ z) - (z - z₀)) - z₀ + Real.log (outerQ U₀ W₀ z))
      atTop (𝓝 (Real.log A₀)) := by
    have hraw := ((h.tendsto_div_sub_shift hasymp).sub (tendsto_const_nhds (x := z₀))).add hlog_Q
    rwa [show (0 : ℝ) - z₀ + (Real.log A₀ + z₀) = Real.log A₀ by ring] at hraw
  refine hcomb.congr fun z ↦ ?_
  rw [h.outerEll_eq z]
  have hlog_split : Real.log (outerQ U₀ W₀ z) = z + Real.log (U₀ z + W₀ z) := by
    dsimp only [outerQ]; rw [Real.log_mul (Real.exp_ne_zero z) (h.add_ne_zero z), Real.log_exp]
  rw [hlog_split]; ring

/-- Exponential form of `\eqref{eq:ell}`: `exp (outerEll U₀ W₀ z) → A₀` as `z → +∞`. -/
theorem IsOuterFisherKPPWave.tendsto_exp_outerEll_atTop {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) {A₀ z₀ : ℝ}
    (hasymp : (fun z ↦ U₀ z - A₀ * (z - z₀) * Real.exp (-(z - z₀))) =o[atTop]
      (fun z ↦ Real.exp (-z))) :
    Tendsto (fun z ↦ Real.exp (outerEll U₀ W₀ z)) atTop (𝓝 A₀) := by
  have hA₀_pos : 0 < A₀ := (h.asymptotic_properties hasymp).1
  simpa only [Function.comp_def, Real.exp_log hA₀_pos] using
    (Real.continuous_exp.tendsto (Real.log A₀)).comp (h.tendsto_outerEll_atTop hasymp)

/-- Unconditional prefactor limit for any outer Fisher--KPP wave `(U₀, W₀)`:
`outerEll U₀ W₀ z → log outerPrefactorA0` as `z → +∞`, independent of translation. -/
theorem IsOuterFisherKPPWave.tendsto_outerEll_outerPrefactorA0 {U₀ W₀ : ℝ → ℝ}
    (h : IsOuterFisherKPPWave U₀ W₀) :
    Tendsto (outerEll U₀ W₀) atTop (𝓝 (Real.log outerPrefactorA0)) := by
  obtain ⟨z₀, hz₀, -⟩ := h.asymptotic_constants_eq_outerPrefactorA0.1
  exact h.tendsto_outerEll_atTop hz₀

/-- Canonical prefactor limit on `(outerU0, outerW0)`:
`outerEll outerU0 outerW0 z → log outerPrefactorA0` as `z → +∞`. -/
theorem tendsto_outerEll_outerU0 :
    Tendsto (outerEll outerU0 outerW0) atTop (𝓝 (Real.log outerPrefactorA0)) :=
  isOuterFisherKPPWave_outerU0.tendsto_outerEll_outerPrefactorA0

/-- Canonical exponential prefactor limit on `(outerU0, outerW0)`:
`exp (outerEll outerU0 outerW0 z) → outerPrefactorA0` as `z → +∞`. -/
theorem tendsto_exp_outerEll_outerU0 :
    Tendsto (fun z ↦ Real.exp (outerEll outerU0 outerW0 z)) atTop (𝓝 outerPrefactorA0) :=
  isOuterFisherKPPWave_outerU0.tendsto_exp_outerEll_atTop outerU0_asymptotic_isLittleO

/-- Rigorous analytical upper bound `outerPrefactorA0 < e` (`log outerPrefactorA0 < 1`). -/
theorem outerPrefactorA0_lt_exp_one : outerPrefactorA0 < Real.exp 1 := by
  have hanti := isOuterFisherKPPWave_outerU0.strictAnti_outerEll
  have hle1 : outerEll outerU0 outerW0 0 ≤ 1 :=
    ge_of_tendsto isOuterFisherKPPWave_outerU0.tendsto_outerEll_atBot <|
      (eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ hanti.antitone hz
  have hlog_le : Real.log outerPrefactorA0 ≤ outerEll outerU0 outerW0 1 :=
    le_of_tendsto tendsto_outerEll_outerU0 <|
      (eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ hanti.antitone hz
  rw [← Real.exp_log outerPrefactorA0_pos]
  exact Real.exp_lt_exp.mpr (hlog_le.trans_lt ((hanti zero_lt_one).trans_le hle1))

end OuterEll

end Papers.arxiv_2411_12232
