module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_20810.AdditiveExternalities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Externalities: Impossibility and Positive Duopoly Rationalization

Formalization of Theorems 3 and 4 in Appendix C of Juan Pablo Rincón-Zapatero,
*"What does a dynamic oligopoly maximize? The continuous time Markov case"*
(`arXiv:2407.20810v1`), under standard Lean axioms:

- CARA own-consumption preferences $L_{io}(u^i) = -e^{-\alpha_i u^i}$ and linear externality
  specifications (`caraOwnUtility`, `linearNegExternality`, `linearExternality`).
- Theorem 3 (`\label{th:NO}`, lines 929–938): proof that nonpositive marginal externalities for
  both players yield $(E_1 - E_{12})(E_2 - E_{21}) > 0$
  (`additive_product_pos_of_nonpos_externalities`, `theorem3_proof_spec_counterexample`), and a
  global point-independent specification with negative externality on player 1 where
  $(E_1 - E_{12})(E_2 - E_{21}) < 0$ for all $u^1, u^2 \ge 0$, so $A$ has no real eigenvalues and
  no monopolistic rationalization exists (`theorem3_no_monopolistic_rationalization`).
- Theorem 4 (`\label{PDEcontrol}`, lines 971–1002): exhaustive 4-case strict concavity analysis
  with counterexample to the convex bequest in Bullet 4 (`ell_second_deriv_neg_of_four_cases`,
  `theorem4_bullet4_convex_counterexample`), existential construction of $(b, \ell)$ on a
  nonempty convex interval $I$ (`theorem4_additive_duopoly_rationalization`), and concrete
  2-player CARA duopoly witness (`theorem4_intended_domain_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2407_20810

open Finset MeasureTheory Filter Set
open scoped Matrix Topology

/-! ### Section 1: CARA Preferences and Linear Externality Helpers -/

/-- Constant Absolute Risk Aversion (CARA) own utility $L_{io}(u^i) = -e^{-\alpha_i u^i}$. -/
noncomputable def caraOwnUtility (α ui : ℝ) : ℝ := -Real.exp (-α * ui)

theorem caraOwnUtility_def (α ui : ℝ) : caraOwnUtility α ui = -Real.exp (-α * ui) := rfl

@[simp, grind =]
theorem caraOwnUtility_apply (α ui : ℝ) : caraOwnUtility α ui = -Real.exp (-α * ui) := rfl

/-- First derivative $L_{io}'(u^i) = \alpha e^{-\alpha u^i}$ of `caraOwnUtility`. -/
theorem hasDerivAt_caraOwnUtility (α ui : ℝ) :
    HasDerivAt (caraOwnUtility α) (α * Real.exp (-α * ui)) ui := by
  unfold caraOwnUtility
  convert (((hasDerivAt_id ui).const_mul (-α)).exp).neg using 1
  · ext z; rfl
  · dsimp; ring

theorem deriv_caraOwnUtility (α ui : ℝ) :
    deriv (caraOwnUtility α) ui = α * Real.exp (-α * ui) :=
  (hasDerivAt_caraOwnUtility α ui).deriv

/-- Second derivative $L_{io}''(u^i) = -\alpha^2 e^{-\alpha u^i}$ of `caraOwnUtility`. -/
theorem hasDerivAt_deriv_caraOwnUtility (α ui : ℝ) :
    HasDerivAt (deriv (caraOwnUtility α)) (-α ^ 2 * Real.exp (-α * ui)) ui := by
  rw [funext (deriv_caraOwnUtility α)]
  convert (((hasDerivAt_id ui).const_mul (-α)).exp).const_mul α using 1
  · ext z; rfl
  · dsimp; ring

theorem deriv_deriv_caraOwnUtility (α ui : ℝ) :
    deriv (deriv (caraOwnUtility α)) ui = -α ^ 2 * Real.exp (-α * ui) :=
  (hasDerivAt_deriv_caraOwnUtility α ui).deriv

/-- When $\alpha > 0$, `caraOwnUtility α` satisfies `IsIncreasingConcaveInOwn` everywhere. -/
theorem isIncreasingConcaveInOwn_caraOwnUtility {N : ℕ} {α : ℝ} (hα : 0 < α) (L_ir : ℝ → ℝ)
    (i : Fin N) (u : Fin N → ℝ) :
    IsIncreasingConcaveInOwn (additiveExternalityUtility (caraOwnUtility α) L_ir i) i u := by
  rw [isIncreasingConcaveInOwn_additiveExternalityUtility_iff, deriv_caraOwnUtility,
    deriv_deriv_caraOwnUtility]
  exact ⟨mul_pos hα (Real.exp_pos _),
    by linarith [mul_pos (sq_pos_of_pos hα) (Real.exp_pos (-α * u i))]⟩

/-- Arrow-Pratt own risk-seeking index $E_i(u^i) = 1 / \alpha$ of `caraOwnUtility α`. -/
theorem additiveOwnRiskIndex_caraOwnUtility {α : ℝ} (hα : α ≠ 0) (ui : ℝ) :
    additiveOwnRiskIndex (caraOwnUtility α) ui = 1 / α := by
  rw [additiveOwnRiskIndex_apply, deriv_caraOwnUtility, deriv_deriv_caraOwnUtility]
  have hexp : Real.exp (-α * ui) ≠ 0 := Real.exp_ne_zero _
  field_simp [hα, hexp]

/-- Linear negative externality $L_{ir}(u^j) = -d u^j$. -/
def linearNegExternality (d uj : ℝ) : ℝ := -d * uj

theorem linearNegExternality_def (d uj : ℝ) : linearNegExternality d uj = -d * uj := rfl

@[simp, grind =]
theorem linearNegExternality_apply (d uj : ℝ) : linearNegExternality d uj = -d * uj := rfl

theorem hasDerivAt_linearNegExternality (d uj : ℝ) :
    HasDerivAt (linearNegExternality d) (-d) uj := by
  unfold linearNegExternality; simpa using (hasDerivAt_id uj).const_mul (-d)

theorem deriv_linearNegExternality (d uj : ℝ) : deriv (linearNegExternality d) uj = -d :=
  (hasDerivAt_linearNegExternality d uj).deriv

/-- General linear externality $L_{ir}(u^j) = c u^j$. -/
def linearExternality (c uj : ℝ) : ℝ := c * uj

theorem linearExternality_def (c uj : ℝ) : linearExternality c uj = c * uj := rfl

@[simp, grind =]
theorem linearExternality_apply (c uj : ℝ) : linearExternality c uj = c * uj := rfl

theorem hasDerivAt_linearExternality (c uj : ℝ) :
    HasDerivAt (linearExternality c) c uj := by
  unfold linearExternality; simpa using (hasDerivAt_id uj).const_mul c

theorem deriv_linearExternality (c uj : ℝ) : deriv (linearExternality c) uj = c :=
  (hasDerivAt_linearExternality c uj).deriv

/-- When $L_{ir} \equiv 0$, $E_{ij}(u^i, u^j) = 0$. -/
theorem additiveCrossExternalityIndex_zero (L_io : ℝ → ℝ) (ui uj : ℝ) :
    additiveCrossExternalityIndex L_io (fun _ ↦ 0) ui uj = 0 := by
  simp [additiveCrossExternalityIndex_apply]

/-- Cross externality index $E_{ij}(u^i, u^j) = -d / (\alpha^2 e^{-\alpha u^i})$ for
`caraOwnUtility α` and `linearNegExternality d`. -/
theorem additiveCrossExternalityIndex_linearNegExternality (α d ui uj : ℝ) :
    additiveCrossExternalityIndex (caraOwnUtility α) (linearNegExternality d) ui uj =
      -d / (α ^ 2 * Real.exp (-α * ui)) := by
  rw [additiveCrossExternalityIndex_apply, deriv_linearNegExternality, deriv_deriv_caraOwnUtility]
  ring

/-- Cross externality index $E_{ij}(u^i, u^j) = c / (\alpha^2 e^{-\alpha u^i})$ for
`caraOwnUtility α` and `linearExternality c`. -/
theorem additiveCrossExternalityIndex_linearExternality (α c ui uj : ℝ) :
    additiveCrossExternalityIndex (caraOwnUtility α) (linearExternality c) ui uj =
      c / (α ^ 2 * Real.exp (-α * ui)) := by
  rw [additiveCrossExternalityIndex_apply, deriv_linearExternality, deriv_deriv_caraOwnUtility]
  ring

/-! ### Section 2: Theorem 3 — Impossibility of Monopolistic Rationalization -/

/-- Whenever both players have increasing strictly concave own utilities and nonpositive marginal
externalities ($L_{1r}'(u^2) \le 0$ and $L_{2r}'(u^1) \le 0$), we have $E_1 > 0 \ge E_{12}$ and
$E_2 > 0 \ge E_{21}$, so $(E_1 - E_{12})(E_2 - E_{21}) > 0$. -/
theorem additive_product_pos_of_nonpos_externalities {L₁₀ L₁ᵣ L₂₀ L₂ᵣ : ℝ → ℝ} {u1 u2 : ℝ}
    (h1_inc : IsIncreasingConcaveInOwn (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 ![u1, u2])
    (h2_inc : IsIncreasingConcaveInOwn (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 ![u1, u2])
    (h1_ext : deriv L₁ᵣ u2 ≤ 0) (h2_ext : deriv L₂ᵣ u1 ≤ 0) :
    0 < (additiveOwnRiskIndex L₁₀ u1 - additiveCrossExternalityIndex L₁₀ L₁ᵣ u1 u2) *
      (additiveOwnRiskIndex L₂₀ u2 - additiveCrossExternalityIndex L₂₀ L₂ᵣ u2 u1) := by
  rw [isIncreasingConcaveInOwn_additiveExternalityUtility_iff] at h1_inc h2_inc
  have hE1 : 0 < additiveOwnRiskIndex L₁₀ u1 :=
    div_pos_of_neg_of_neg (neg_neg_of_pos h1_inc.1) h1_inc.2
  have hE2 : 0 < additiveOwnRiskIndex L₂₀ u2 :=
    div_pos_of_neg_of_neg (neg_neg_of_pos h2_inc.1) h2_inc.2
  have hE12 : additiveCrossExternalityIndex L₁₀ L₁ᵣ u1 u2 ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h1_ext) h1_inc.2.le
  have hE21 : additiveCrossExternalityIndex L₂₀ L₂ᵣ u2 u1 ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h2_ext) h2_inc.2.le
  exact mul_pos (by linarith) (by linarith)

/-- Counterexample to the proof specification on line 933 of Theorem 3: with
$L_{io}(u^i) = -e^{-\alpha_i u^i}$, $L_{1r} \equiv 0$, and $L_{2r}(u^1) = -d u^1$ ($d > 0$),
player 2 faces a negative externality ($E_{-2} < 0$), $E_{21}(u^2, u^1) = -d/(\alpha_2^2
e^{-\alpha_2 u^2}) < 0$, and $(E_1 - E_{12})(E_2 - E_{21}) > 0$. -/
theorem theorem3_proof_spec_counterexample {α₁ α₂ d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hd : 0 < d) (u1 u2 : ℝ) :
    let L₁₀ := caraOwnUtility α₁
    let L₁ᵣ : ℝ → ℝ := fun _ ↦ 0
    let L₂₀ := caraOwnUtility α₂
    let L₂ᵣ := linearNegExternality d
    let u : Fin 2 → ℝ := ![u1, u2]
    let E₁ := additiveOwnRiskIndex L₁₀ (u 0)
    let E₁₂ := additiveCrossExternalityIndex L₁₀ L₁ᵣ (u 0) (u 1)
    let E₂ := additiveOwnRiskIndex L₂₀ (u 1)
    let E₂₁ := additiveCrossExternalityIndex L₂₀ L₂ᵣ (u 1) (u 0)
    IsIncreasingConcaveInOwn (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u ∧
      IsIncreasingConcaveInOwn (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u ∧
      externalityIndex (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u < 0 ∧
      E₂₁ < 0 ∧
      0 < (E₁ - E₁₂) * (E₂ - E₂₁) := by
  dsimp only
  have hinc1 : IsIncreasingConcaveInOwn
      (additiveExternalityUtility (caraOwnUtility α₁) (fun _ ↦ 0) 0) 0 ![u1, u2] :=
    isIncreasingConcaveInOwn_caraOwnUtility hα₁ _ 0 _
  have hinc2 : IsIncreasingConcaveInOwn
      (additiveExternalityUtility (caraOwnUtility α₂) (linearNegExternality d) 1) 1 ![u1, u2] :=
    isIncreasingConcaveInOwn_caraOwnUtility hα₂ _ 1 _
  have hE21 : additiveCrossExternalityIndex (caraOwnUtility α₂) (linearNegExternality d)
      (![u1, u2] 1) (![u1, u2] 0) < 0 := by
    change additiveCrossExternalityIndex (caraOwnUtility α₂) (linearNegExternality d) u2 u1 < 0
    rw [additiveCrossExternalityIndex_linearNegExternality]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hd) (mul_pos (sq_pos_of_pos hα₂) (Real.exp_pos _))
  have hext2 : externalityIndex
      (additiveExternalityUtility (caraOwnUtility α₂) (linearNegExternality d) 1) 1 ![u1,
        u2] < 0 := by
    rw [externalityIndex_additiveExternalityUtility (by omega : 1 < 2)]
    have h1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h1, sum_singleton]; norm_num; exact hE21
  refine ⟨hinc1, hinc2, hext2, hE21,
    additive_product_pos_of_nonpos_externalities hinc1 hinc2 (by simp)
      (by simp [deriv_linearNegExternality, hd.le])⟩

/-- Algebraic product inequality on line 935: $\frac{1}{\alpha_1}(\frac{1}{\alpha_2} - d) < 0$
when $\alpha_1, \alpha_2 > 0$ and $d \alpha_2 > 1$. -/
theorem cara_asymmetric_product_neg {α₁ α₂ d : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hd : 1 < d * α₂) :
    (1 / α₁ - 0) * (1 / α₂ - d) = (1 / α₁) * (1 / α₂ - d) ∧
      (1 / α₁) * (1 / α₂ - d) < 0 := by
  refine ⟨by ring, mul_neg_of_pos_of_neg (one_div_pos.mpr hα₁) ?_⟩
  rw [sub_lt_zero, div_lt_iff₀ hα₂]; linarith

/-- Theorem 3 (`\label{th:NO}`, lines 929–938): for fixed point-independent CARA own utilities
$L_{1o}(u^1) = -e^{-\alpha_1 u^1}$, $L_{2o}(u^2) = -e^{-\alpha_2 u^2}$ and linear externalities
$L_{1r}(u^2) = -d_1 u^2$ (strictly negative externality affecting player 1) and
$L_{2r}(u^1) = c u^1$ with $\alpha_1, \alpha_2, d_1 > 0$ and $c > \alpha_2$, globally for all
$u^1 \ge 0$ and $u^2 \ge 0$: both players satisfy `IsIncreasingConcaveInOwn`, player 1 has
strictly negative externality ($E_{-1} < 0$), $(E_1 - E_{12})(E_2 - E_{21}) < 0$, the interaction
matrix $A(u^1, u^2)$ has no real eigenvalues, and no curve solution $u = (u^1, \theta(u^1))$ with
$u^1_x \ne 0$ can satisfy $u_t + A(u^1, u^2) u_x = 0$. -/
theorem theorem3_no_monopolistic_rationalization {α₁ α₂ d₁ c : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hd₁ : 0 < d₁) (hc : α₂ < c) :
    let L₁₀ := caraOwnUtility α₁
    let L₁ᵣ := linearNegExternality d₁
    let L₂₀ := caraOwnUtility α₂
    let L₂ᵣ := linearExternality c
    ∀ u1 u2 : ℝ, 0 ≤ u1 → 0 ≤ u2 →
      let u : Fin 2 → ℝ := ![u1, u2]
      let E₁ := additiveOwnRiskIndex L₁₀ (u 0)
      let E₁₂ := additiveCrossExternalityIndex L₁₀ L₁ᵣ (u 0) (u 1)
      let E₂ := additiveOwnRiskIndex L₂₀ (u 1)
      let E₂₁ := additiveCrossExternalityIndex L₂₀ L₂ᵣ (u 1) (u 0)
      let A := duopolyAdditiveMatrix (oligopolyDynamics u) E₁ E₁₂ E₂ E₂₁
      IsIncreasingConcaveInOwn (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u ∧
        IsIncreasingConcaveInOwn (additiveExternalityUtility L₂₀ L₂ᵣ 1) 1 u ∧
        externalityIndex (additiveExternalityUtility L₁₀ L₁ᵣ 0) 0 u < 0 ∧
        (E₁ - E₁₂) * (E₂ - E₂₁) < 0 ∧
        (∀ (ν : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → A *ᵥ v ≠ ν • v) ∧
        (∀ (θ' u1_t u1_x : ℝ), u1_x ≠ 0 →
          u1_t • ![1, θ'] + A *ᵥ (u1_x • ![1, θ']) ≠ 0) := by
  dsimp only
  intro u1 u2 hu1 hu2
  have hc_pos : 0 < c := lt_trans hα₂ hc
  have hE1 : additiveOwnRiskIndex (caraOwnUtility α₁) (![u1, u2] 0) = 1 / α₁ :=
    additiveOwnRiskIndex_caraOwnUtility hα₁.ne' u1
  have hE2 : additiveOwnRiskIndex (caraOwnUtility α₂) (![u1, u2] 1) = 1 / α₂ :=
    additiveOwnRiskIndex_caraOwnUtility hα₂.ne' u2
  have hE12 : additiveCrossExternalityIndex (caraOwnUtility α₁) (linearNegExternality d₁)
      (![u1, u2] 0) (![u1, u2] 1) = -d₁ / (α₁ ^ 2 * Real.exp (-α₁ * u1)) :=
    additiveCrossExternalityIndex_linearNegExternality α₁ d₁ u1 u2
  have hE21 : additiveCrossExternalityIndex (caraOwnUtility α₂) (linearExternality c)
      (![u1, u2] 1) (![u1, u2] 0) = c / (α₂ ^ 2 * Real.exp (-α₂ * u2)) :=
    additiveCrossExternalityIndex_linearExternality α₂ c u2 u1
  have hE12_neg : additiveCrossExternalityIndex (caraOwnUtility α₁) (linearNegExternality d₁)
      (![u1, u2] 0) (![u1, u2] 1) < 0 := by
    rw [hE12]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hd₁) (mul_pos (sq_pos_of_pos hα₁) (Real.exp_pos _))
  have hext1 : externalityIndex
      (additiveExternalityUtility (caraOwnUtility α₁) (linearNegExternality d₁) 0) 0 ![u1,
        u2] < 0 := by
    rw [externalityIndex_additiveExternalityUtility (by omega : 1 < 2)]
    have h0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [h0, sum_singleton]; norm_num; exact hE12_neg
  have hexp2_le : Real.exp (-α₂ * u2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₂.le) hu2)
  have hdenom2_pos : 0 < α₂ ^ 2 * Real.exp (-α₂ * u2) :=
    mul_pos (sq_pos_of_pos hα₂) (Real.exp_pos _)
  have hdenom2_le : α₂ ^ 2 * Real.exp (-α₂ * u2) ≤ α₂ ^ 2 := by
    nlinarith [sq_pos_of_pos hα₂]
  have hE2_lt_E21 : 1 / α₂ < c / (α₂ ^ 2 * Real.exp (-α₂ * u2)) := by
    have h1 : 1 / α₂ = α₂ / α₂ ^ 2 := by field_simp [hα₂.ne']
    have h2 : α₂ / α₂ ^ 2 < c / α₂ ^ 2 := div_lt_div_of_pos_right hc (sq_pos_of_pos hα₂)
    have h3 : c / α₂ ^ 2 ≤ c / (α₂ ^ 2 * Real.exp (-α₂ * u2)) :=
      div_le_div_of_nonneg_left hc_pos.le hdenom2_pos hdenom2_le
    linarith
  have hneg : (additiveOwnRiskIndex (caraOwnUtility α₁) (![u1, u2] 0) -
      additiveCrossExternalityIndex (caraOwnUtility α₁) (linearNegExternality d₁)
        (![u1, u2] 0) (![u1, u2] 1)) *
      (additiveOwnRiskIndex (caraOwnUtility α₂) (![u1, u2] 1) -
      additiveCrossExternalityIndex (caraOwnUtility α₂) (linearExternality c)
        (![u1, u2] 1) (![u1, u2] 0)) < 0 := by
    rw [hE1, hE2, hE21]
    exact mul_neg_of_pos_of_neg (by linarith [one_div_pos.mpr hα₁]) (by linarith)
  refine ⟨isIncreasingConcaveInOwn_caraOwnUtility hα₁ _ 0 _,
    isIncreasingConcaveInOwn_caraOwnUtility hα₂ _ 1 _,
    hext1, hneg, no_real_eigenvalue_of_neg_prod _ hneg, prop_thetaODE_impossible_of_neg hneg⟩

/-! ### Section 3: Theorem 4 — Positive Rationalization Theorem for Additive Externalities -/

/-- Chain-rule second-derivative formula for $\ell'(u) = -f'(u) b'(\psi(u))$:
$\ell''(u) = -(f''(u) b'(\psi(u)) + f'(u) \psi'(u) b''(\psi(u)))$. -/
theorem hasDerivAt_monopolyPayoffFirstDeriv {f' b' ψ : ℝ → ℝ} {f'' b'' ψ' u : ℝ}
    (hf' : HasDerivAt f' f'' u) (hψ : HasDerivAt ψ ψ' u) (hb' : HasDerivAt b' b'' (ψ u)) :
    HasDerivAt (fun z ↦ -f' z * b' (ψ z)) (-(f'' * b' (ψ u) + f' u * ψ' * b'')) u := by
  convert (hf'.mul (hb'.comp u hψ)).neg using 1
  · ext z; dsimp; ring
  · dsimp; ring

/-- Exhaustive 4-case strict concavity theorem (lines 988–995): in all four sign combinations of
$f'(u)\psi'(u) \ne 0$ and $f''(u)$, choosing the appropriate signs of $b'(\psi(u))$ and
$b''(\psi(u))$ forces $\ell''(u) = -(f''(u) b'(\psi(u)) + f'(u) \psi'(u) b''(\psi(u))) < 0$. -/
theorem ell_second_deriv_neg_of_four_cases {f' f'' ψ' b' b'' : ℝ} :
    ((0 < f' * ψ' ∧ 0 ≤ f'' ∧ 0 < b' ∧ 0 < b'') ∨
      (0 < f' * ψ' ∧ f'' ≤ 0 ∧ b' < 0 ∧ 0 < b'') ∨
      (f' * ψ' < 0 ∧ 0 ≤ f'' ∧ 0 < b' ∧ b'' < 0) ∨
      (f' * ψ' < 0 ∧ f'' ≤ 0 ∧ b' < 0 ∧ b'' < 0)) →
    -(f'' * b' + f' * ψ' * b'') < 0 := by
  rintro (⟨hfp, hf'', hb', hb''⟩ | ⟨hfp, hf'', hb', hb''⟩ |
    ⟨hfp, hf'', hb', hb''⟩ | ⟨hfp, hf'', hb', hb''⟩)
  · linarith [mul_nonneg hf'' hb'.le, mul_pos hfp hb'']
  · linarith [mul_nonneg_of_nonpos_of_nonpos hf'' hb'.le, mul_pos hfp hb'']
  · linarith [mul_nonneg hf'' hb'.le, mul_pos_of_neg_of_neg hfp hb'']
  · linarith [mul_nonneg_of_nonpos_of_nonpos hf'' hb'.le, mul_pos_of_neg_of_neg hfp hb'']

/-- Smooth exponential bequest family $b(x) = s_1 e^{s_2 x}$. -/
noncomputable def signedExpBequest (s₁ s₂ x : ℝ) : ℝ := s₁ * Real.exp (s₂ * x)

theorem signedExpBequest_def (s₁ s₂ x : ℝ) :
    signedExpBequest s₁ s₂ x = s₁ * Real.exp (s₂ * x) := rfl

@[simp, grind =]
theorem signedExpBequest_apply (s₁ s₂ x : ℝ) :
    signedExpBequest s₁ s₂ x = s₁ * Real.exp (s₂ * x) := rfl

theorem hasDerivAt_signedExpBequest (s₁ s₂ x : ℝ) :
    HasDerivAt (signedExpBequest s₁ s₂) (s₁ * s₂ * Real.exp (s₂ * x)) x := by
  unfold signedExpBequest
  convert (((hasDerivAt_id x).const_mul s₂).exp).const_mul s₁ using 1
  · ext z; rfl
  · dsimp; ring

theorem deriv_signedExpBequest (s₁ s₂ x : ℝ) :
    deriv (signedExpBequest s₁ s₂) x = s₁ * s₂ * Real.exp (s₂ * x) :=
  (hasDerivAt_signedExpBequest s₁ s₂ x).deriv

theorem hasDerivAt_deriv_signedExpBequest (s₁ s₂ x : ℝ) :
    HasDerivAt (deriv (signedExpBequest s₁ s₂)) (s₁ * s₂ ^ 2 * Real.exp (s₂ * x)) x := by
  rw [funext (deriv_signedExpBequest s₁ s₂)]
  convert (((hasDerivAt_id x).const_mul s₂).exp).const_mul (s₁ * s₂) using 1
  · ext z; rfl
  · dsimp; ring

theorem deriv_deriv_signedExpBequest (s₁ s₂ x : ℝ) :
    deriv (deriv (signedExpBequest s₁ s₂)) x = s₁ * s₂ ^ 2 * Real.exp (s₂ * x) :=
  (hasDerivAt_deriv_signedExpBequest s₁ s₂ x).deriv

/-- Counterexample to the fourth bullet of Theorem 4 (line 993): when $f(u) = -2u$ and
$\psi(u) = u$ (so $f' \psi' = -2 < 0$ and $f'' = 0 \le 0$), choosing the strictly decreasing
convex bequest $b_{\mathrm{conv}}(x) = \mathrm{signedExpBequest}\,1\,(-1)\,x = e^{-x}$ yields
$\ell_{\mathrm{conv}}''(u) = 2 e^{-u} > 0$ (violating strict concavity of $\ell_{\mathrm{conv}}$),
whereas the strictly decreasing concave bequest
$b_{\mathrm{conc}}(x) = \mathrm{signedExpBequest}\,(-1)\,1\,x = -e^x$ yields
$\ell_{\mathrm{conc}}''(u) = -2 e^u < 0$ and `StrictConcaveOn ℝ Set.univ ℓ_conc`. -/
theorem theorem4_bullet4_convex_counterexample :
    let f : ℝ → ℝ := fun u ↦ -2 * u
    let ψ : ℝ → ℝ := fun u ↦ u
    let b_conv := signedExpBequest 1 (-1)
    let b_conc := signedExpBequest (-1) 1
    let ℓ_conv : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, -deriv f z * deriv b_conv (ψ z)
    let ℓ_conc : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, -deriv f z * deriv b_conc (ψ z)
    (∀ u : ℝ, deriv f u * deriv ψ u < 0 ∧ deriv (deriv f) u ≤ 0) ∧
      (∀ x : ℝ, deriv b_conv x < 0 ∧ 0 < deriv (deriv b_conv) x) ∧
      (∀ u : ℝ, deriv (deriv ℓ_conv) u = 2 * Real.exp (-u) ∧ 0 < deriv (deriv ℓ_conv) u) ∧
      ¬ StrictConcaveOn ℝ Set.univ ℓ_conv ∧
      (∀ x : ℝ, deriv b_conc x < 0 ∧ deriv (deriv b_conc) x < 0) ∧
      (∀ u : ℝ, deriv (deriv ℓ_conc) u = -2 * Real.exp u ∧ deriv (deriv ℓ_conc) u < 0) ∧
      StrictConcaveOn ℝ Set.univ ℓ_conc := by
  dsimp only
  have hf' : deriv (fun u : ℝ ↦ -2 * u) = fun _ ↦ -2 :=
    funext fun u ↦ by simp
  have hf'' : deriv (deriv (fun u : ℝ ↦ -2 * u)) = fun _ ↦ 0 := by rw [hf']; ext u; simp
  have hψ' : deriv (fun u : ℝ ↦ u) = fun _ ↦ 1 := funext fun u ↦ (hasDerivAt_id u).deriv
  have hconv_d1 : ∀ x : ℝ, deriv (signedExpBequest 1 (-1)) x = -Real.exp (-x) := fun x ↦ by
    rw [deriv_signedExpBequest]; simp only [neg_one_mul]; ring
  have hconv_d2 : ∀ x : ℝ, deriv (deriv (signedExpBequest 1 (-1))) x = Real.exp (-x) := fun x ↦ by
    rw [deriv_deriv_signedExpBequest]; simp only [neg_one_mul]; ring
  have hconc_d1 : ∀ x : ℝ, deriv (signedExpBequest (-1) 1) x = -Real.exp x := fun x ↦ by
    rw [deriv_signedExpBequest]; simp only [one_mul]; ring
  have hconc_d2 : ∀ x : ℝ, deriv (deriv (signedExpBequest (-1) 1)) x = -Real.exp x := fun x ↦ by
    rw [deriv_deriv_signedExpBequest]; simp only [one_mul]; ring
  have hℓ_conv_d1 : deriv (fun u ↦ ∫ z in (0 : ℝ)..u,
      -deriv (fun w : ℝ ↦ -2 * w) z * deriv (signedExpBequest 1 (-1)) z) =
      fun z ↦ -2 * Real.exp (-z) := by
    ext u
    have hc : Continuous (fun z ↦ -deriv (fun w : ℝ ↦ -2 * w) z *
        deriv (signedExpBequest 1 (-1)) z) := by
      simp only [hf', hconv_d1]; fun_prop
    rw [(intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv, hf', hconv_d1]
    ring
  have hℓ_conv_d2 : ∀ u : ℝ, deriv (deriv (fun w ↦ ∫ z in (0 : ℝ)..w,
      -deriv (fun v : ℝ ↦ -2 * v) z * deriv (signedExpBequest 1 (-1)) z)) u =
      2 * Real.exp (-u) := fun u ↦ by
    rw [hℓ_conv_d1]
    have hd : HasDerivAt (fun z ↦ -2 * Real.exp (-z)) (2 * Real.exp (-u)) u := by
      convert (((hasDerivAt_id u).neg).exp).const_mul (-2 : ℝ) using 1
      · ext z; rfl
      · dsimp; ring
    exact hd.deriv
  have hℓ_conc_d1 : deriv (fun u ↦ ∫ z in (0 : ℝ)..u,
      -deriv (fun w : ℝ ↦ -2 * w) z * deriv (signedExpBequest (-1) 1) z) =
      fun z ↦ -2 * Real.exp z := by
    ext u
    have hc : Continuous (fun z ↦ -deriv (fun w : ℝ ↦ -2 * w) z *
        deriv (signedExpBequest (-1) 1) z) := by
      simp only [hf', hconc_d1]; fun_prop
    rw [(intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv, hf', hconc_d1]
    ring
  have hℓ_conc_d2 : ∀ u : ℝ, deriv (deriv (fun w ↦ ∫ z in (0 : ℝ)..w,
      -deriv (fun v : ℝ ↦ -2 * v) z * deriv (signedExpBequest (-1) 1) z)) u =
      -2 * Real.exp u := fun u ↦ by
    rw [hℓ_conc_d1]
    have hd : HasDerivAt (fun z ↦ -2 * Real.exp z) (-2 * Real.exp u) u := by
      convert ((hasDerivAt_id u).exp).const_mul (-2 : ℝ) using 1
      · ext z; rfl
      · dsimp; ring
    exact hd.deriv
  have hnot_conc : ¬ StrictConcaveOn ℝ Set.univ (fun u ↦ ∫ z in (0 : ℝ)..u,
      -deriv (fun w : ℝ ↦ -2 * w) z * deriv (signedExpBequest 1 (-1)) z) := by
    intro hsc
    have hscv : StrictConvexOn ℝ Set.univ (fun u ↦ ∫ z in (0 : ℝ)..u,
        -deriv (fun w : ℝ ↦ -2 * w) z * deriv (signedExpBequest 1 (-1)) z) := by
      refine strictConvexOn_of_deriv2_pos' convex_univ ?_ fun u _ ↦ ?_
      · have hc : Continuous (fun z ↦ -deriv (fun w : ℝ ↦ -2 * w) z *
            deriv (signedExpBequest 1 (-1)) z) := by
          simp only [hf', hconv_d1]; fun_prop
        exact (intervalIntegral.differentiable_integral_of_continuous hc).continuous.continuousOn
      · change deriv (deriv _) u > 0; rw [hℓ_conv_d2 u]; positivity
    have h1 := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h2 := hscv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1 h2; linarith
  have hconc_on : StrictConcaveOn ℝ Set.univ (fun u ↦ ∫ z in (0 : ℝ)..u,
      -deriv (fun w : ℝ ↦ -2 * w) z * deriv (signedExpBequest (-1) 1) z) := by
    refine strictConcaveOn_of_deriv2_neg' convex_univ ?_ fun u _ ↦ ?_
    · have hc : Continuous (fun z ↦ -deriv (fun w : ℝ ↦ -2 * w) z *
          deriv (signedExpBequest (-1) 1) z) := by
        simp only [hf', hconc_d1]; fun_prop
      exact (intervalIntegral.differentiable_integral_of_continuous hc).continuous.continuousOn
    · change deriv (deriv _) u < 0; rw [hℓ_conc_d2 u]; linarith [Real.exp_pos u]
  refine ⟨fun u ↦ by rw [hf'', hf', hψ']; norm_num,
    fun x ↦ ⟨by rw [hconv_d1]; linarith [Real.exp_pos (-x)],
      by rw [hconv_d2]; exact Real.exp_pos (-x)⟩,
    fun u ↦ ⟨hℓ_conv_d2 u, by rw [hℓ_conv_d2 u]; positivity⟩, hnot_conc,
    fun x ↦ ⟨by rw [hconc_d1]; linarith [Real.exp_pos x],
      by rw [hconc_d2]; linarith [Real.exp_pos x]⟩,
    fun u ↦ ⟨hℓ_conc_d2 u, by rw [hℓ_conc_d2 u]; linarith [Real.exp_pos u]⟩, hconc_on⟩

/-- Pointwise existence of a smooth bequest function $b$ making $\ell'' < 0$. -/
theorem exists_bequest_for_strictly_concave_payoff {f' f'' ψ' x : ℝ}
    (hf' : f' ≠ 0) (hψ' : ψ' ≠ 0) :
    ∃ b : ℝ → ℝ,
      deriv (deriv b) x ≠ 0 ∧
      -(f'' * deriv b x + f' * ψ' * deriv (deriv b) x) < 0 := by
  rcases lt_or_gt_of_ne (mul_ne_zero hf' hψ') with hfp_neg | hfp_pos
  · rcases le_or_gt f'' 0 with hf''_le | hf''_pos
    · refine ⟨signedExpBequest (-1) 1, ?_, ?_⟩
      · rw [deriv_deriv_signedExpBequest]; linarith [Real.exp_pos (1 * x)]
      · rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
        exact ell_second_deriv_neg_of_four_cases (Or.inr (Or.inr (Or.inr
          ⟨hfp_neg, hf''_le, by linarith [Real.exp_pos (1 * x)],
            by linarith [Real.exp_pos (1 * x)]⟩)))
    · refine ⟨signedExpBequest (-1) (-1), ?_, ?_⟩
      · rw [deriv_deriv_signedExpBequest]; linarith [Real.exp_pos (-1 * x)]
      · rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
        exact ell_second_deriv_neg_of_four_cases (Or.inr (Or.inr (Or.inl
          ⟨hfp_neg, hf''_pos.le, by linarith [Real.exp_pos (-1 * x)],
            by linarith [Real.exp_pos (-1 * x)]⟩)))
  · rcases le_or_gt f'' 0 with hf''_le | hf''_pos
    · refine ⟨signedExpBequest 1 (-1), ?_, ?_⟩
      · rw [deriv_deriv_signedExpBequest]; linarith [Real.exp_pos (-1 * x)]
      · rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
        exact ell_second_deriv_neg_of_four_cases (Or.inr (Or.inl
          ⟨hfp_pos, hf''_le, by linarith [Real.exp_pos (-1 * x)],
            by linarith [Real.exp_pos (-1 * x)]⟩))
    · refine ⟨signedExpBequest 1 1, ?_, ?_⟩
      · rw [deriv_deriv_signedExpBequest]; linarith [Real.exp_pos (1 * x)]
      · rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
        exact ell_second_deriv_neg_of_four_cases (Or.inl
          ⟨hfp_pos, hf''_pos.le, by linarith [Real.exp_pos (1 * x)],
            by linarith [Real.exp_pos (1 * x)]⟩)

/-- Helper constructing the rationalizing payoff $\ell$ and bequest $b = \mathrm{signedExpBequest}\,
s_1\,s_2$ on a nonempty convex interval $I \subseteq U$ given uniform signs of $b'(\psi(u))$ and
$b''(\psi(u))$ making $-(f'' b'(\psi) + f'\psi' b''(\psi)) < 0$ across $I$. -/
private theorem rationalizing_payoff_of_fixed_signs
    {I U : Set ℝ} (hI_conv : Convex ℝ I) (hU_open : IsOpen U) (hIU : I ⊆ U)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) {F E₁ E₁₂ E₂ E₂₁ θ f ψ : ℝ → ℝ}
    (heig : ∀ u ∈ I,
      duopolyAdditiveMatrix (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u) *ᵥ ![1, deriv θ u] =
        f u • ![1, deriv θ u])
    (hf'_diff : DifferentiableOn ℝ (deriv f) U)
    (hψ_diff : DifferentiableOn ℝ ψ U)
    (hf' : ∀ u ∈ I, deriv f u ≠ 0) (hψ' : ∀ u ∈ I, deriv ψ u ≠ 0)
    (s₁ s₂ : ℝ) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h_conc : ∀ u ∈ I,
      -(deriv (deriv f) u * deriv (signedExpBequest s₁ s₂) (ψ u) +
        deriv f u * deriv ψ u * deriv (deriv (signedExpBequest s₁ s₂)) (ψ u)) < 0) :
    let b := signedExpBequest s₁ s₂
    let ℓ : ℝ → ℝ := fun u ↦ ∫ z in u₀..u, -deriv f z * deriv b (ψ z)
    StrictConcaveOn ℝ I ℓ ∧
      (∀ u ∈ I, HasDerivAt ℓ (-deriv f u * deriv b (ψ u)) u) ∧
      (∀ u ∈ I, deriv (deriv ℓ) u < 0) ∧
      (∀ u ∈ I, controlTerminalCondition (deriv ℓ) (deriv f) (deriv b ∘ ψ) id u) ∧
      (∀ u ∈ I, -deriv ℓ u / deriv f u = deriv b (ψ u)) ∧
      (∀ u ∈ I, ∀ (u1_t u1_x : ℝ) (u_t u_x : Fin 2 → ℝ),
        u_t = u1_t • ![1, deriv θ u] → u_x = u1_x • ![1, deriv θ u] →
        let γ' := deriv (deriv b) (ψ u) * deriv ψ u
        (γ' * (u1_t + f u * u1_x) = 0 ↔ u1_t + f u * u1_x = 0) ∧
          (u_t + duopolyAdditiveMatrix (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u) *ᵥ u_x = 0 ↔
            u1_t + f u * u1_x = 0)) := by
  dsimp only
  set b := signedExpBequest s₁ s₂
  set g : ℝ → ℝ := fun z ↦ -deriv f z * deriv b (ψ z)
  set ℓ : ℝ → ℝ := fun u ↦ ∫ z in u₀..u, g z
  have hb'_cont : Continuous (deriv b) := by
    rw [funext (deriv_signedExpBequest s₁ s₂)]; fun_prop
  have hg_contU : ContinuousOn g U :=
    (hf'_diff.continuousOn.neg).mul (hb'_cont.comp_continuousOn hψ_diff.continuousOn)
  have hg_contI : ContinuousOn g I := hg_contU.mono hIU
  have hℓ_deriv_ball : ∀ u ∈ I, ∃ r > 0, Metric.ball u r ⊆ U ∧
      ∀ z ∈ Metric.ball u r, HasDerivAt ℓ (g z) z := by
    intro u hu
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU_open u (hIU hu)
    refine ⟨r, hr_pos, hrU, fun z hz ↦ ?_⟩
    have hint1 : IntervalIntegrable g volume u₀ u :=
      (hg_contI.mono (hI_conv.ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable
    have hint2 : IntervalIntegrable g volume u z :=
      (hg_contU.mono (((convex_ball u r).ordConnected.uIcc_subset
        (Metric.mem_ball_self hr_pos) hz).trans hrU)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right (hint1.trans hint2)
      (hg_contU.stronglyMeasurableAtFilter hU_open z (hrU hz))
      (hg_contU.continuousAt (hU_open.mem_nhds (hrU hz)))
  have hℓ_deriv : ∀ u ∈ I, HasDerivAt ℓ (g u) u := fun u hu ↦ by
    obtain ⟨r, hr_pos, _, hball⟩ := hℓ_deriv_ball u hu
    exact hball u (Metric.mem_ball_self hr_pos)
  have hℓ_deriv2 : ∀ u ∈ I, deriv (deriv ℓ) u < 0 := by
    intro u hu
    obtain ⟨r, hr_pos, _, hball⟩ := hℓ_deriv_ball u hu
    have hev : deriv ℓ =ᶠ[𝓝 u] g :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds u hr_pos) fun z hz ↦ (hball z hz).deriv
    have huU : u ∈ U := hIU hu
    have hb''_at : HasDerivAt (deriv b) (deriv (deriv b) (ψ u)) (ψ u) := by
      dsimp [b]; rw [deriv_deriv_signedExpBequest]
      exact hasDerivAt_deriv_signedExpBequest s₁ s₂ (ψ u)
    have hd_g : HasDerivAt g (-(deriv (deriv f) u * deriv b (ψ u) +
        deriv f u * deriv ψ u * deriv (deriv b) (ψ u))) u :=
      hasDerivAt_monopolyPayoffFirstDeriv
        ((hf'_diff u huU).differentiableAt (hU_open.mem_nhds huU)).hasDerivAt
        ((hψ_diff u huU).differentiableAt (hU_open.mem_nhds huU)).hasDerivAt
        hb''_at
    have hd_ℓ' : HasDerivAt (deriv ℓ) (-(deriv (deriv f) u * deriv b (ψ u) +
        deriv f u * deriv ψ u * deriv (deriv b) (ψ u))) u :=
      hd_g.congr_of_eventuallyEq hev
    rw [hd_ℓ'.deriv]; exact h_conc u hu
  have hℓ_sc : StrictConcaveOn ℝ I ℓ :=
    strictConcaveOn_of_deriv2_neg' hI_conv
      (fun u hu ↦ (hℓ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ hℓ_deriv2 u hu)
  refine ⟨hℓ_sc, hℓ_deriv, hℓ_deriv2, fun u hu ↦ ?_, fun u hu ↦ ?_,
    fun u hu u1_t u1_x u_t u_x hut hux ↦ ?_⟩
  · rw [controlTerminalCondition_iff, Function.comp_apply, id_eq, (hℓ_deriv u hu).deriv]
    dsimp [g]; ring
  · rw [(hℓ_deriv u hu).deriv]; dsimp [g]; field_simp [hf' u hu]
  · have hb''_ne : deriv (deriv b) (ψ u) ≠ 0 := by
      dsimp [b]; rw [deriv_deriv_signedExpBequest]
      exact mul_ne_zero (mul_ne_zero hs₁ (pow_ne_zero 2 hs₂)) (Real.exp_ne_zero _)
    have hγ'_ne : deriv (deriv b) (ψ u) * deriv ψ u ≠ 0 := mul_ne_zero hb''_ne (hψ' u hu)
    exact ⟨mul_eq_zero_iff_left hγ'_ne,
      curve_solution_quasilinear_pde_of_eigenvector
        (duopolyAdditiveMatrix (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u)) ![1, deriv θ u]
        u_t u_x u1_t u1_x (f u) 0 hut hux (heig u hu) rfl⟩

/-- Theorem 4 (`\label{PDEcontrol}`, lines 971–1002): over a convex interval $I \subseteq U$
($U$ open) with basepoint $u_0 \in I$, given $(E_1 - E_{12})(E_2 - E_{21}) > 0$ on $I$, a curve
$\theta$ and dynamics $f$ satisfying either the `+`-eigenvalue branch
($\theta'(u) = \sqrt{(E_1 - E_{12})(E_2 - E_{21})} / (E_1 - E_{12})$, $f(u) = \lambda$) or the
`-`-eigenvalue branch ($\theta'(u) = -\sqrt{(E_1 - E_{12})(E_2 - E_{21})} / (E_1 - E_{12})$,
$f(u) = \mu$), terminal locus $\psi$ with $\psi'(u) \ne 0$, $f'(u) \ne 0$, and constant sign of
$f''$ on $I$, there exist a smooth exponential bequest function $b$ and a strictly concave payoff
function $\ell$ ($\ell(u) = \int_{u_0}^u -f'(z) b'(\psi(z))\,dz$, `StrictConcaveOn ℝ I ℓ`,
$\ell'' < 0$ on $I$) satisfying the terminal condition $\ell'(u) + b'(\psi(u)) f'(u) = 0$, costate
identity $-\ell'(u)/f'(u) = b'(\psi(u))$, and equivalence between the control PDE
`\eqref{PDEcontrol}` and the 2-player MPNE PDE system $u_t + A u_x = 0$. -/
theorem theorem4_additive_duopoly_rationalization
    {I U : Set ℝ} (hI_conv : Convex ℝ I)
    (hU_open : IsOpen U) (hIU : I ⊆ U) {u₀ : ℝ} (hu₀ : u₀ ∈ I)
    {F E₁ E₁₂ E₂ E₂₁ θ f ψ : ℝ → ℝ}
    (hpos : ∀ u ∈ I, 0 < (E₁ u - E₁₂ u) * (E₂ u - E₂₁ u))
    (hode :
      (∀ u ∈ I,
        deriv θ u = Real.sqrt ((E₁ u - E₁₂ u) * (E₂ u - E₂₁ u)) / (E₁ u - E₁₂ u) ∧
          f u = duopolyEigenvaluePlus (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u)) ∨
      (∀ u ∈ I,
        deriv θ u = -(Real.sqrt ((E₁ u - E₁₂ u) * (E₂ u - E₂₁ u)) / (E₁ u - E₁₂ u)) ∧
          f u = duopolyEigenvalueMinus (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u)))
    (hf'_diff : DifferentiableOn ℝ (deriv f) U)
    (hψ_diff : DifferentiableOn ℝ ψ U)
    (hψ'_cont : ContinuousOn (deriv ψ) I)
    (hf' : ∀ u ∈ I, deriv f u ≠ 0)
    (hψ' : ∀ u ∈ I, deriv ψ u ≠ 0)
    (hf''_sign : (∀ u ∈ I, 0 ≤ deriv (deriv f) u) ∨ (∀ u ∈ I, deriv (deriv f) u ≤ 0)) :
    ∃ (ℓ b : ℝ → ℝ),
      StrictConcaveOn ℝ I ℓ ∧
      (∀ u ∈ I, HasDerivAt ℓ (-deriv f u * deriv b (ψ u)) u) ∧
      (∀ u ∈ I, deriv (deriv ℓ) u < 0) ∧
      (∀ u ∈ I, controlTerminalCondition (deriv ℓ) (deriv f) (deriv b ∘ ψ) id u) ∧
      (∀ u ∈ I, -deriv ℓ u / deriv f u = deriv b (ψ u)) ∧
      (∀ u ∈ I, ∀ (u1_t u1_x : ℝ) (u_t u_x : Fin 2 → ℝ),
        u_t = u1_t • ![1, deriv θ u] →
        u_x = u1_x • ![1, deriv θ u] →
        let γ' := deriv (deriv b) (ψ u) * deriv ψ u
        (γ' * (u1_t + f u * u1_x) = 0 ↔ u1_t + f u * u1_x = 0) ∧
          (u_t + duopolyAdditiveMatrix (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u) *ᵥ u_x = 0 ↔
            u1_t + f u * u1_x = 0)) := by
  have heig : ∀ u ∈ I,
      duopolyAdditiveMatrix (F u) (E₁ u) (E₁₂ u) (E₂ u) (E₂₁ u) *ᵥ ![1, deriv θ u] =
        f u • ![1, deriv θ u] := by
    intro u hu
    rcases hode with hplus | hminus
    · obtain ⟨hθ', hf_eq⟩ := hplus u hu
      rw [hθ', hf_eq, ← duopolySignedEigenvectorPlus_def]
      exact duopolyAdditiveMatrix_mulVec_signedEigenvectorPlus (F := F u) (hpos u hu)
    · obtain ⟨hθ', hf_eq⟩ := hminus u hu
      rw [hθ', hf_eq, ← neg_div, ← duopolySignedEigenvectorMinus_def]
      exact duopolyAdditiveMatrix_mulVec_signedEigenvectorMinus (F := F u) (hpos u hu)
  set p : ℝ → ℝ := fun u ↦ deriv f u * deriv ψ u
  have hp_cont : ContinuousOn p I := (hf'_diff.continuousOn.mono hIU).mul hψ'_cont
  have hp_ne : ∀ u ∈ I, p u ≠ 0 := fun u hu ↦ mul_ne_zero (hf' u hu) (hψ' u hu)
  have hp_sign : (∀ u ∈ I, p u < 0) ∨ (∀ u ∈ I, 0 < p u) := by
    rcases lt_or_gt_of_ne (hp_ne u₀ hu₀) with hp₀ | hp₀
    · left; intro u hu; by_contra hnot; push Not at hnot
      have hpu : 0 < p u := lt_of_le_of_ne hnot (hp_ne u hu).symm
      obtain ⟨c, hcI, hpc⟩ := intermediate_value_uIcc
        (hp_cont.mono (hI_conv.ordConnected.uIcc_subset hu₀ hu))
        (by rw [Set.uIcc_of_le (le_of_lt (lt_trans hp₀ hpu))]; exact ⟨hp₀.le, hpu.le⟩)
      exact hp_ne c (hI_conv.ordConnected.uIcc_subset hu₀ hu hcI) hpc
    · right; intro u hu; by_contra hnot; push Not at hnot
      have hpu : p u < 0 := lt_of_le_of_ne hnot (hp_ne u hu)
      obtain ⟨c, hcI, hpc⟩ := intermediate_value_uIcc
        (hp_cont.mono (hI_conv.ordConnected.uIcc_subset hu hu₀))
        (by rw [Set.uIcc_of_le (le_of_lt (lt_trans hpu hp₀))]; exact ⟨hpu.le, hp₀.le⟩)
      exact hp_ne c (hI_conv.ordConnected.uIcc_subset hu hu₀ hcI) hpc
  rcases hp_sign with hp_neg | hp_pos
  · rcases hf''_sign with hf''_ge | hf''_le
    · refine ⟨_, _, rationalizing_payoff_of_fixed_signs hI_conv hU_open hIU hu₀ heig
        hf'_diff hψ_diff hf' hψ' (-1) (-1) (by norm_num) (by norm_num) fun u hu ↦ ?_⟩
      rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
      exact ell_second_deriv_neg_of_four_cases (Or.inr (Or.inr (Or.inl
        ⟨hp_neg u hu, hf''_ge u hu, by linarith [Real.exp_pos (-1 * ψ u)],
          by linarith [Real.exp_pos (-1 * ψ u)]⟩)))
    · refine ⟨_, _, rationalizing_payoff_of_fixed_signs hI_conv hU_open hIU hu₀ heig
        hf'_diff hψ_diff hf' hψ' (-1) 1 (by norm_num) one_ne_zero fun u hu ↦ ?_⟩
      rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
      exact ell_second_deriv_neg_of_four_cases (Or.inr (Or.inr (Or.inr
        ⟨hp_neg u hu, hf''_le u hu, by linarith [Real.exp_pos (1 * ψ u)],
          by linarith [Real.exp_pos (1 * ψ u)]⟩)))
  · rcases hf''_sign with hf''_ge | hf''_le
    · refine ⟨_, _, rationalizing_payoff_of_fixed_signs hI_conv hU_open hIU hu₀ heig
        hf'_diff hψ_diff hf' hψ' 1 1 one_ne_zero one_ne_zero fun u hu ↦ ?_⟩
      rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
      exact ell_second_deriv_neg_of_four_cases (Or.inl
        ⟨hp_pos u hu, hf''_ge u hu, by linarith [Real.exp_pos (1 * ψ u)],
          by linarith [Real.exp_pos (1 * ψ u)]⟩)
    · refine ⟨_, _, rationalizing_payoff_of_fixed_signs hI_conv hU_open hIU hu₀ heig
        hf'_diff hψ_diff hf' hψ' 1 (-1) one_ne_zero (by norm_num) fun u hu ↦ ?_⟩
      rw [deriv_signedExpBequest, deriv_deriv_signedExpBequest]
      exact ell_second_deriv_neg_of_four_cases (Or.inr (Or.inl
        ⟨hp_pos u hu, hf''_le u hu, by linarith [Real.exp_pos (-1 * ψ u)],
          by linarith [Real.exp_pos (-1 * ψ u)]⟩))

/-- Concrete non-degenerate intended-domain witness for Theorem 4: a 2-player CARA duopoly
$L_{1o}(u) = -e^{-\alpha_1 u}$, $L_{2o}(v) = -e^{-\alpha_2 v}$ ($\alpha_1, \alpha_2 > 0$,
$L_{1r} = L_{2r} = 0$) along the feasible equilibrium curve $\theta(u) = \sqrt{\alpha_1 /
\alpha_2}\,u$
($\theta(u) \ge 0$ on $I = [0, \infty)$) with terminal locus $\psi(u) = \alpha_1 u - \log \alpha_1$,
instantiating `theorem4_additive_duopoly_rationalization` to produce concrete $(\ell, b)$ with
`StrictConcaveOn ℝ (Set.Ici 0) ℓ`, `controlTerminalCondition`, and PDE equivalence. -/
theorem theorem4_intended_domain_witness {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    let I := Set.Ici (0 : ℝ)
    let L₁₀ := caraOwnUtility α₁
    let L₂₀ := caraOwnUtility α₂
    let L_r : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ → ℝ := fun z ↦ Real.sqrt (α₁ / α₂) * z
    let f : ℝ → ℝ := fun z ↦ -(1 + Real.sqrt (α₁ / α₂)) * z + 1 / Real.sqrt (α₁ * α₂)
    let ψ : ℝ → ℝ := fun z ↦ α₁ * z - Real.log α₁
    (∀ u ∈ I, 0 ≤ θ u) ∧
      (∀ u ∈ I, ∀ i : Fin 2,
        IsIncreasingConcaveInOwn
          (additiveExternalityUtility (![L₁₀, L₂₀] i) L_r i) i ![u, θ u]) ∧
      ∃ (ℓ b : ℝ → ℝ),
        StrictConcaveOn ℝ I ℓ ∧
        (∀ u ∈ I, HasDerivAt ℓ (-deriv f u * deriv b (ψ u)) u) ∧
        (∀ u ∈ I, deriv (deriv ℓ) u < 0) ∧
        (∀ u ∈ I, controlTerminalCondition (deriv ℓ) (deriv f) (deriv b ∘ ψ) id u) ∧
        (∀ u ∈ I, -deriv ℓ u / deriv f u = deriv b (ψ u)) ∧
        (∀ u ∈ I, ∀ (u1_t u1_x : ℝ) (u_t u_x : Fin 2 → ℝ),
          u_t = u1_t • ![1, deriv θ u] →
          u_x = u1_x • ![1, deriv θ u] →
          let E₁ := additiveOwnRiskIndex L₁₀ u
          let E₁₂ := additiveCrossExternalityIndex L₁₀ L_r u (θ u)
          let E₂ := additiveOwnRiskIndex L₂₀ (θ u)
          let E₂₁ := additiveCrossExternalityIndex L₂₀ L_r (θ u) u
          let A := duopolyAdditiveMatrix (oligopolyDynamics ![u, θ u]) E₁ E₁₂ E₂ E₂₁
          (u_t + A *ᵥ u_x = 0 ↔ u1_t + f u * u1_x = 0)) := by
  dsimp only
  set θ : ℝ → ℝ := fun z ↦ Real.sqrt (α₁ / α₂) * z
  set f : ℝ → ℝ := fun z ↦ -(1 + Real.sqrt (α₁ / α₂)) * z + 1 / Real.sqrt (α₁ * α₂)
  set ψ : ℝ → ℝ := fun z ↦ α₁ * z - Real.log α₁
  have hθ' : deriv θ = fun _ ↦ Real.sqrt (α₁ / α₂) := funext fun z ↦ by
    have hd := ((hasDerivAt_id z).const_mul (Real.sqrt (α₁ / α₂))).deriv
    rw [mul_one] at hd; exact hd
  have hf' : deriv f = fun _ ↦ -(1 + Real.sqrt (α₁ / α₂)) := funext fun z ↦ by
    have hd := (((hasDerivAt_id z).const_mul (-(1 + Real.sqrt (α₁ / α₂)))).add_const
      (1 / Real.sqrt (α₁ * α₂))).deriv
    rw [mul_one] at hd; exact hd
  have hψ' : deriv ψ = fun _ ↦ α₁ := funext fun z ↦ by
    have hd := (((hasDerivAt_id z).const_mul α₁).sub_const (Real.log α₁)).deriv
    rw [mul_one] at hd; exact hd
  have h1_pos : 0 < 1 / α₁ - (0 : ℝ) := by simpa using one_div_pos.mpr hα₁
  have h2_pos : 0 < 1 / α₂ - (0 : ℝ) := by simpa using one_div_pos.mpr hα₂
  have hθ_ode_signed :
      Real.sqrt (α₁ / α₂) = Real.sqrt ((1 / α₁ - 0) * (1 / α₂ - 0)) / (1 / α₁ - 0) := by
    rw [sub_zero, sub_zero, Real.sqrt_mul (one_div_nonneg.mpr hα₁.le),
      Real.sqrt_div hα₁.le, one_div, one_div, Real.sqrt_inv, Real.sqrt_inv]
    have hs1 : Real.sqrt α₁ ≠ 0 := (Real.sqrt_pos.mpr hα₁).ne'
    have hs2 : Real.sqrt α₂ ≠ 0 := (Real.sqrt_pos.mpr hα₂).ne'
    have hsq1 : Real.sqrt α₁ * Real.sqrt α₁ = α₁ := Real.mul_self_sqrt hα₁.le
    field_simp [hα₁.ne', hs1, hs2]
    linarith [hsq1]
  have hf_eq_lam : ∀ u : ℝ,
      f u = duopolyEigenvaluePlus (oligopolyDynamics ![u, θ u]) (1 / α₁) 0 (1 / α₂) 0 := by
    intro u
    rw [duopolyEigenvaluePlus_apply, oligopolyDynamics_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_div_mul_one_div, θ, f]
    rw [one_div, one_div, Real.sqrt_inv]; ring
  have hode_plus : ∀ u ∈ Set.Ici (0 : ℝ),
      deriv θ u =
        Real.sqrt
          ((additiveOwnRiskIndex (caraOwnUtility α₁) u -
              additiveCrossExternalityIndex (caraOwnUtility α₁) (fun _ ↦ 0) u (θ u)) *
            (additiveOwnRiskIndex (caraOwnUtility α₂) (θ u) -
              additiveCrossExternalityIndex (caraOwnUtility α₂) (fun _ ↦ 0) (θ u) u)) /
          (additiveOwnRiskIndex (caraOwnUtility α₁) u -
            additiveCrossExternalityIndex (caraOwnUtility α₁) (fun _ ↦ 0) u (θ u)) ∧
      f u = duopolyEigenvaluePlus (oligopolyDynamics ![u, θ u])
        (additiveOwnRiskIndex (caraOwnUtility α₁) u)
        (additiveCrossExternalityIndex (caraOwnUtility α₁) (fun _ ↦ 0) u (θ u))
        (additiveOwnRiskIndex (caraOwnUtility α₂) (θ u))
        (additiveCrossExternalityIndex (caraOwnUtility α₂) (fun _ ↦ 0) (θ u) u) := by
    intro u _
    rw [additiveOwnRiskIndex_caraOwnUtility hα₁.ne', additiveOwnRiskIndex_caraOwnUtility hα₂.ne',
      additiveCrossExternalityIndex_zero, additiveCrossExternalityIndex_zero, hθ']
    exact ⟨hθ_ode_signed, hf_eq_lam u⟩
  obtain ⟨ℓ, b, hsc, hd1, hd2, htc, hcost, hpde⟩ :=
    theorem4_additive_duopoly_rationalization (convex_Ici 0)
      isOpen_univ (subset_univ _) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (fun u _ ↦ by
        rw [additiveOwnRiskIndex_caraOwnUtility hα₁.ne',
          additiveOwnRiskIndex_caraOwnUtility hα₂.ne',
          additiveCrossExternalityIndex_zero, additiveCrossExternalityIndex_zero]
        exact mul_pos h1_pos h2_pos)
      (Or.inl hode_plus)
      (by rw [hf']; exact differentiableOn_const _)
      (((differentiableOn_id.const_mul α₁).sub_const (Real.log α₁)) : DifferentiableOn ℝ ψ Set.univ)
      (by rw [hψ']; exact continuousOn_const)
      (fun u _ ↦ by rw [hf']; linarith [Real.sqrt_nonneg (α₁ / α₂)])
      (fun u _ ↦ by rw [hψ']; exact hα₁.ne')
      (Or.inr fun u _ ↦ by rw [hf']; simp)
  refine ⟨fun u hu ↦ mul_nonneg (Real.sqrt_nonneg _) hu, fun u _ i ↦ ?_,
    ℓ, b, hsc, hd1, hd2, htc, hcost,
    fun u hu u1_t u1_x u_t u_x hut hux ↦ (hpde u hu u1_t u1_x u_t u_x hut hux).2⟩
  fin_cases i
  · exact isIncreasingConcaveInOwn_caraOwnUtility hα₁ _ 0 _
  · exact isIncreasingConcaveInOwn_caraOwnUtility hα₂ _ 1 _

end Papers.arxiv_2407_20810
