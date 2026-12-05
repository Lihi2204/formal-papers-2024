module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v1), https://arxiv.org/abs/2411.12232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12232.InnerBranch

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Backward (`z → -∞`) Inner Asymptotics and Prefactor `A_I(V_∞)` (`arXiv:2411.12232v1`)

This module formalizes under standard Lean axioms the far-field (`z → -∞`) repeated-eigenvalue
asymptotic expansion `\eqref{eq:UIAsymptoticBehaviour}` and logarithmic prefactor formula
(`article.tex:432--450`) for the repaired `-1`-signed fast-decay inner branch of
`\eqref{eq:innerProblem}` constructed in `Papers.arxiv_2411_12232.InnerBranch`:

1. **Backward asymptotic predicate (`IsInnerBackwardAsymptotic`)**:
   `U_hat(z) - (-A_I (z - z_I) e^{-(z - z_I)}) = o(e^{-z})` as `z → -∞`, global uniqueness
   `inner_asymptotic_constants_unique` whenever `A_I ≠ 0`, and spatial translation law
   `IsInnerBackwardAsymptotic.shift`.
2. **Global `z → -∞` matching asymptotics (`existsUnique_inner_backward_asymptotics`)**:
   for any global inner solution `(U_hat, V, W_hat)` on `ℝ` with `0 < U_hat`, `0 < V < V_∞ < 1`,
   `W_hat < 0`, and `(1 - V) W_hat + U_hat < 0` on `(-∞, z_ref]`, we prove exponential growth
   `U_hat(z) ≥ c_U e^{-z}`, super-exponential decay `V(z) ≤ C_V exp(-(c_U / 2) e^{-z})`,
   convergence of `e^z (U_hat(z) + W_hat(z)) → -B_I` with `B_I > 0` at rate `O(e^{2z})`, and the
   existence of a unique pair `(A_I, z_I)` with `A_I > 0` satisfying `IsInnerBackwardAsymptotic`
   with sharp `O(e^z)` remainder bounds.
3. **Canonical inner branch & prefactor `innerPrefactorAI`**:
   extracts `innerFastSolutionU`, `innerFastSolutionV`, `innerFastSolutionW` from
   `exists_global_innerFastBranch`, defines `innerPrefactorAI V_inf > 0` and `innerShiftZI V_inf`
   for `V_∞ ∈ (0, 1)`, and establishes translation invariance `inner_branch_asymptotic_prefactor_eq`
   across all negative fast-mode amplitudes `r₃ < 0`.
4. **Logarithmic prefactor limit (`innerEll`, `tendsto_innerEll_atBot`)**:
   proves `U_hat(z) / (U_hat(z) + W_hat(z)) + log |U_hat(z) + W_hat(z)| → log A_I` as `z → -∞`.

## Main declarations

* `Papers.arxiv_2411_12232.IsInnerBackwardAsymptotic`,
  `Papers.arxiv_2411_12232.inner_asymptotic_constants_unique`,
  `Papers.arxiv_2411_12232.IsInnerBackwardAsymptotic.shift`: repeated-eigenvalue asymptotic
  relation `\eqref{eq:UIAsymptoticBehaviour}` at `z → -∞` and its global uniqueness/shift laws.
* `Papers.arxiv_2411_12232.existsUnique_inner_backward_asymptotics`,
  `Papers.arxiv_2411_12232.inner_backward_asymptotic_properties`: existence, uniqueness,
  positivity `0 < A_I`, and `O(e^z)` remainder bounds for any physical fast-mode inner branch.
* `Papers.arxiv_2411_12232.innerFastSolutionU`,
  `Papers.arxiv_2411_12232.innerFastSolutionV`,
  `Papers.arxiv_2411_12232.innerFastSolutionW`,
  `Papers.arxiv_2411_12232.innerPrefactorAI`,
  `Papers.arxiv_2411_12232.innerPrefactorAI_pos`,
  `Papers.arxiv_2411_12232.inner_branch_asymptotic_prefactor_eq`: canonical global fast-decay
  solution and strictly positive prefactor `A_I(V_∞)` invariant under negative fast-mode scaling.
* `Papers.arxiv_2411_12232.innerEll`,
  `Papers.arxiv_2411_12232.tendsto_innerEll_atBot`,
  `Papers.arxiv_2411_12232.tendsto_innerEll_innerFastSolution_atBot`: logarithmic limit formula
  `lim_{z → -∞} innerEll = log A_I` (`article.tex:443--446`).

## Source correspondence

* Section 4.2 (`article.tex`, lines 432--450):
  - `\eqref{eq:UIAsymptoticBehaviour}` (`article.tex:437--441`): `IsInnerBackwardAsymptotic`,
    `existsUnique_inner_backward_asymptotics`, `innerFastSolutionU`, `innerFastSolutionV`,
    `innerFastSolutionW`, `innerPrefactorAI`, `innerPrefactorAI_pos`,
    `innerFastSolution_asymptotic_atBot`, `inner_branch_asymptotic_prefactor_eq`.
  - Logarithmic prefactor limit (`article.tex:443--446`): `innerEll`, `tendsto_innerEll_atBot`,
    `tendsto_innerEll_innerFastSolution_atBot`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Filter MeasureTheory Set Topology
open scoped Asymptotics NNReal

/-! ### 1. Backward Asymptotic Predicate (`\eqref{eq:UIAsymptoticBehaviour}`) -/

section InnerBackwardPredicate

/-- Far-field (`z → -∞`) repeated-eigenvalue asymptotic predicate
`\eqref{eq:UIAsymptoticBehaviour}`:
`U_hat(z) - (-A_I * (z - z_I) * exp(-(z - z_I))) = o(exp(-z))` as `z → -∞`. -/
def IsInnerBackwardAsymptotic (A_I z_I : ℝ) (U_hat : ℝ → ℝ) : Prop :=
  (fun z ↦ U_hat z - (-A_I * (z - z_I) * Real.exp (-(z - z_I)))) =o[atBot]
    fun z ↦ Real.exp (-z)

theorem isInnerBackwardAsymptotic_def (A_I z_I : ℝ) (U_hat : ℝ → ℝ) :
    IsInnerBackwardAsymptotic A_I z_I U_hat =
      ((fun z ↦ U_hat z - (-A_I * (z - z_I) * Real.exp (-(z - z_I)))) =o[atBot]
        fun z ↦ Real.exp (-z)) := by rfl

@[simp, grind =]
theorem isInnerBackwardAsymptotic_iff (A_I z_I : ℝ) (U_hat : ℝ → ℝ) :
    IsInnerBackwardAsymptotic A_I z_I U_hat ↔
      (fun z ↦ U_hat z - (-A_I * (z - z_I) * Real.exp (-(z - z_I)))) =o[atBot]
        fun z ↦ Real.exp (-z) := Iff.rfl

private lemma div_exp_neg_eq_mul_exp' (x z : ℝ) : x / Real.exp (-z) = Real.exp z * x := by
  rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

private lemma eq_zero_of_tendsto_linear_atBot {a b : ℝ}
    (h : Tendsto (fun z : ℝ ↦ a * z + b) atBot (𝓝 0)) : a = 0 ∧ b = 0 := by
  have hdiv1 : Tendsto (fun z : ℝ ↦ (a * z + b) * z⁻¹) atBot (𝓝 0) := by
    simpa only [mul_zero] using h.mul tendsto_inv_atBot_zero
  have hdiv2 : Tendsto (fun z : ℝ ↦ a + b * z⁻¹) atBot (𝓝 a) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := a)).add (tendsto_inv_atBot_zero.const_mul b)
  have hev : (fun z : ℝ ↦ (a * z + b) * z⁻¹) =ᶠ[atBot] fun z : ℝ ↦ a + b * z⁻¹ := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz; field_simp [hz.ne]
  have ha : a = 0 := tendsto_nhds_unique (hdiv2.congr' hev.symm) hdiv1
  subst ha
  have hb : Tendsto (fun _ : ℝ ↦ b) atBot (𝓝 0) := h.congr fun z ↦ by ring
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds hb⟩

/-- **Global uniqueness of `(A_I, z_I)` whenever `A_I ≠ 0`**: if `U_hat` satisfies
`\eqref{eq:UIAsymptoticBehaviour}` at `z → -∞` with both `(A_I, z_I)` and `(A_I', z_I')`, then
`A_I = A_I'` and `z_I = z_I'`. -/
theorem inner_asymptotic_constants_unique {U_hat : ℝ → ℝ} {A_I z_I A_I' z_I' : ℝ}
    (hA : A_I ≠ 0)
    (h₁ : IsInnerBackwardAsymptotic A_I z_I U_hat)
    (h₂ : IsInnerBackwardAsymptotic A_I' z_I' U_hat) :
    A_I = A_I' ∧ z_I = z_I' := by
  have ht₁ := (Asymptotics.isLittleO_iff_tendsto'
    (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp h₁
  have ht₂ := (Asymptotics.isLittleO_iff_tendsto'
    (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp h₂
  have hdiff : Tendsto
      (fun z : ℝ ↦ (A_I * Real.exp z_I - A_I' * Real.exp z_I') * z +
        (A_I' * z_I' * Real.exp z_I' - A_I * z_I * Real.exp z_I)) atBot (𝓝 0) := by
    have hsub0 := ht₁.sub ht₂
    rw [sub_self] at hsub0
    refine hsub0.congr fun z ↦ ?_
    rw [div_exp_neg_eq_mul_exp', div_exp_neg_eq_mul_exp']
    have he1 : Real.exp z * Real.exp (-(z - z_I)) = Real.exp z_I := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp z * Real.exp (-(z - z_I')) = Real.exp z_I' := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp z * (U_hat z - -A_I * (z - z_I) * Real.exp (-(z - z_I))) -
          Real.exp z * (U_hat z - -A_I' * (z - z_I') * Real.exp (-(z - z_I')))
        = A_I * (z - z_I) * (Real.exp z * Real.exp (-(z - z_I))) -
            A_I' * (z - z_I') * (Real.exp z * Real.exp (-(z - z_I'))) := by ring
      _ = (A_I * Real.exp z_I - A_I' * Real.exp z_I') * z +
            (A_I' * z_I' * Real.exp z_I' - A_I * z_I * Real.exp z_I) := by rw [he1, he2]; ring
  obtain ⟨hslope, hinter⟩ := eq_zero_of_tendsto_linear_atBot hdiff
  have hAe : A_I * Real.exp z_I = A_I' * Real.exp z_I' := sub_eq_zero.mp hslope
  have hB_ne : A_I * Real.exp z_I ≠ 0 := mul_ne_zero hA (Real.exp_ne_zero z_I)
  have hz : z_I = z_I' := by
    refine mul_left_cancel₀ hB_ne ?_
    calc (A_I * Real.exp z_I) * z_I = A_I' * z_I' * Real.exp z_I' := by
          linear_combination -(sub_eq_zero.mp hinter)
      _ = (A_I' * Real.exp z_I') * z_I' := by ring
      _ = (A_I * Real.exp z_I) * z_I' := by rw [hAe]
  subst hz
  exact ⟨mul_right_cancel₀ (Real.exp_ne_zero z_I) hAe, rfl⟩

/-- Translation law for `\eqref{eq:UIAsymptoticBehaviour}`: shifting `z ↦ z + τ` preserves `A_I`
and shifts the reference location `z_I` to `z_I - τ`. -/
theorem IsInnerBackwardAsymptotic.shift {A_I z_I : ℝ} {U_hat : ℝ → ℝ}
    (h : IsInnerBackwardAsymptotic A_I z_I U_hat) (τ : ℝ) :
    IsInnerBackwardAsymptotic A_I (z_I - τ) (fun z ↦ U_hat (z + τ)) := by
  rw [isInnerBackwardAsymptotic_iff,
    Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))] at h ⊢
  have hmul : Tendsto
      (fun z ↦ Real.exp (-τ) *
        ((U_hat (z + τ) - -A_I * (z + τ - z_I) * Real.exp (-(z + τ - z_I))) /
          Real.exp (-(z + τ)))) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (h.comp (tendsto_id.atBot_add tendsto_const_nhds)).const_mul (Real.exp (-τ))
  refine hmul.congr fun z ↦ ?_
  have hexp : Real.exp (-(z + τ)) = Real.exp (-z) * Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show z - (z_I - τ) = z + τ - z_I by ring, hexp]
  field_simp [Real.exp_ne_zero (-z), Real.exp_ne_zero (-τ)]

end InnerBackwardPredicate

/-! ### 2. Global `z → -∞` Asymptotic Analysis for Physical Fast-Mode Inner Solutions -/

section InnerBackwardAnalysis

private def innerQ (U_hat W_hat : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.exp z * (U_hat z + W_hat z)

private def innerP (U_hat : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.exp z * U_hat z

private lemma hasDerivAt_innerP {U_hat V W_hat : ℝ → ℝ}
    (hsol : IsInnerODESolution U_hat V W_hat) (z : ℝ) :
    HasDerivAt (innerP U_hat) (innerQ U_hat W_hat z) z := by
  obtain ⟨_, hdU, _, _⟩ := (isInnerODESolution_iff_components U_hat V W_hat).mp hsol
  exact ((Real.hasDerivAt_exp z).fun_mul (hdU z)).congr_deriv (by dsimp [innerQ]; ring)

private lemma hasDerivAt_innerQ {U_hat V W_hat : ℝ → ℝ}
    (hsol : IsInnerODESolution U_hat V W_hat) (z : ℝ) :
    HasDerivAt (innerQ U_hat W_hat)
      (Real.exp z * (V z / (1 - V z)) * W_hat z * ((1 / 2) * U_hat z - 2)) z := by
  obtain ⟨hV, hdU, _, hdW⟩ := (isInnerODESolution_iff_components U_hat V W_hat).mp hsol
  have h1V : 1 - V z ≠ 0 := sub_ne_zero.mpr (hV z).ne'
  refine ((Real.hasDerivAt_exp z).fun_mul ((hdU z).fun_add (hdW z))).congr_deriv ?_
  field_simp [h1V]
  ring

private lemma hasDerivAt_exp_barrier {U_hat V W_hat : ℝ → ℝ}
    (hsol : IsInnerODESolution U_hat V W_hat) (z : ℝ) :
    HasDerivAt (fun s ↦ Real.exp s * ((1 - V s) * W_hat s + U_hat s))
      (Real.exp z * V z * (U_hat z - W_hat z)) z := by
  obtain ⟨hV, hdU, hdV, hdW⟩ := (isInnerODESolution_iff_components U_hat V W_hat).mp hsol
  have h1V : 1 - V z ≠ 0 := sub_ne_zero.mpr (hV z).ne'
  have hq : HasDerivAt (fun s ↦ (1 - V s) * W_hat s + U_hat s)
      (-W_hat z - U_hat z * (1 - V z)) z := by
    refine (((hasDerivAt_const z (1 : ℝ)).fun_sub (hdV z)).mul (hdW z)).fun_add (hdU z)
      |>.congr_deriv ?_
    field_simp [h1V]
    ring
  exact ((Real.hasDerivAt_exp z).fun_mul hq).congr_deriv (by ring)

private lemma exists_limit_atBot_of_deriv_le_exp_two {F F' : ℝ → ℝ} {z₃ K : ℝ}
    (hK : 0 ≤ K)
    (hF : ∀ s ≤ z₃, HasDerivAt F (F' s) s)
    (hbound : ∀ s ≤ z₃, |F' s| ≤ K * Real.exp (2 * s)) :
    ∃ L : ℝ, ∀ z ≤ z₃, |F z - L| ≤ (K / 2) * Real.exp (2 * z) := by
  let F_up : ℝ → ℝ := fun s ↦ F s - (K / 2) * Real.exp (2 * s)
  let F_lo : ℝ → ℝ := fun s ↦ F s + (K / 2) * Real.exp (2 * s)
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * s)) s :=
    fun s ↦ by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (2 : ℝ)).exp
  have hF_up_anti : AntitoneOn F_up (Iic z₃) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic z₃)
      (fun s hs ↦
        ((hF s hs).fun_sub ((hexp_d s).const_mul (K / 2))).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hF s (interior_subset hs)).fun_sub
        ((hexp_d s).const_mul (K / 2))).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ≤ z₃ := interior_subset hs
    have hd := (hF s hs').fun_sub ((hexp_d s).const_mul (K / 2))
    rw [hd.deriv]
    have hle : F' s ≤ K * Real.exp (2 * s) := (le_abs_self _).trans (hbound s hs')
    linarith
  have hF_lo_mono : MonotoneOn F_lo (Iic z₃) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic z₃)
      (fun s hs ↦
        ((hF s hs).fun_add ((hexp_d s).const_mul (K / 2))).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hF s (interior_subset hs)).fun_add
        ((hexp_d s).const_mul (K / 2))).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ≤ z₃ := interior_subset hs
    have hd := (hF s hs').fun_add ((hexp_d s).const_mul (K / 2))
    rw [hd.deriv]
    have hge : -(K * Real.exp (2 * s)) ≤ F' s :=
      neg_le.mp ((neg_le_abs _).trans (hbound s hs'))
    linarith
  have hup_le_lo : ∀ s : ℝ, F_up s ≤ F_lo s := fun s ↦ by
    dsimp only [F_up, F_lo]
    have : 0 ≤ (K / 2) * Real.exp (2 * s) := by positivity
    linarith
  have hbdd : BddBelow (F_lo '' Iic z₃) := by
    refine ⟨F_up z₃, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (hF_up_anti hs le_rfl hs).trans (hup_le_lo s)
  set L := sInf (F_lo '' Iic z₃)
  refine ⟨L, fun z hz ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hinf_le : L ≤ F_lo z := csInf_le hbdd ⟨z, hz, rfl⟩
    dsimp only [F_lo] at hinf_le
    exact neg_le_sub_iff_le_add.mpr hinf_le
  · have hle_inf : F_up z ≤ L := by
      refine le_csInf ⟨F_lo z₃, z₃, le_rfl, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      let u := min w z
      have hu_z₃ : u ≤ z₃ := (min_le_right w z).trans hz
      exact (hF_up_anti hu_z₃ hz (min_le_right w z)).trans
        ((hup_le_lo u).trans (hF_lo_mono hu_z₃ hw (min_le_left w z)))
    dsimp only [F_up] at hle_inf
    exact sub_le_comm.mp hle_inf

private lemma exists_inner_backward_bounds {V_inf : ℝ} (_hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hbnd : ∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0)
    (z_ref : ℝ) (hq : ∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0) :
    ∃ (B_I C_I K_Q K_U z₃ : ℝ),
      0 < B_I ∧ 0 ≤ K_Q ∧ 0 ≤ K_U ∧
      (∀ z ≤ z₃, |innerQ U_hat W_hat z + B_I| ≤ K_Q * Real.exp (2 * z)) ∧
      (∀ z ≤ z₃, |(innerP U_hat z + B_I * z) - C_I| ≤ K_U * Real.exp (2 * z)) := by
  obtain ⟨_, hdU, hdV, hdW⟩ := (isInnerODESolution_iff_components U_hat V W_hat).mp hsol
  -- Step 1: Exponential lower bound `U_hat z ≥ c_U * exp(-z)` for `z ≤ z_ref`.
  let c_U : ℝ := Real.exp z_ref * U_hat z_ref
  have hcU_pos : 0 < c_U := mul_pos (Real.exp_pos z_ref) (hbnd z_ref).1
  have hP_anti : AntitoneOn (innerP U_hat) (Iic z_ref) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic z_ref)
      (fun s _ ↦ (hasDerivAt_innerP hsol s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_innerP hsol s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ≤ z_ref := interior_subset hs
    rw [(hasDerivAt_innerP hsol s).deriv]
    have hq_s := hq s hs'
    have hVW : V s * W_hat s < 0 := mul_neg_of_pos_of_neg (hbnd s).2.1 (hbnd s).2.2.2
    have hUW : U_hat s + W_hat s < 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le hUW.le
  have hU_lower : ∀ z ≤ z_ref, c_U * Real.exp (-z) ≤ U_hat z := fun z hz ↦ by
    have hle : c_U ≤ innerP U_hat z := hP_anti hz le_rfl hz
    calc c_U * Real.exp (-z) ≤ innerP U_hat z * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos (-z)).le
      _ = U_hat z := by
          dsimp only [innerP]
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  -- Step 2: Super-exponential decay `V z ≤ C_V * exp(-(c_U / 2) * exp(-z))` for `z ≤ z_ref`.
  let C_V : ℝ := V z_ref * Real.exp ((c_U / 2) * Real.exp (-z_ref))
  have hCV_pos : 0 < C_V := mul_pos (hbnd z_ref).2.1 (Real.exp_pos _)
  let gV : ℝ → ℝ := fun s ↦ Real.log (V s) + (c_U / 2) * Real.exp (-s)
  have hgV_deriv : ∀ s : ℝ, HasDerivAt gV ((1 / 2) * (U_hat s - c_U * Real.exp (-s))) s :=
    fun s ↦ by
      have hlog := (hdV s).log (hbnd s).2.1.ne'
      have hexp : HasDerivAt (fun t : ℝ ↦ (c_U / 2) * Real.exp (-t))
          (-(c_U / 2) * Real.exp (-s)) s := by
        simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id' s).neg.exp).const_mul (c_U / 2)
      refine (hlog.fun_add hexp).congr_deriv ?_
      have hV_ne : V s ≠ 0 := (hbnd s).2.1.ne'
      field_simp [hV_ne]
      ring
  have hgV_mono : MonotoneOn gV (Iic z_ref) :=
    monotoneOn_of_deriv_nonneg (convex_Iic z_ref)
      (fun s _ ↦ (hgV_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hgV_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hgV_deriv s).deriv]
        have := hU_lower s (interior_subset hs)
        linarith)
  have hV_upper : ∀ z ≤ z_ref, V z ≤ C_V * Real.exp (-(c_U / 2) * Real.exp (-z)) := fun z hz ↦ by
    have hle : gV z ≤ gV z_ref := hgV_mono hz le_rfl hz
    have hexp_le : Real.exp (gV z) ≤ Real.exp (gV z_ref) := Real.exp_le_exp.mpr hle
    have hexp_z : Real.exp (gV z) = V z * Real.exp ((c_U / 2) * Real.exp (-z)) := by
      dsimp only [gV]; rw [Real.exp_add, Real.exp_log (hbnd z).2.1]
    have hexp_ref : Real.exp (gV z_ref) = C_V := by
      dsimp only [gV, C_V]; rw [Real.exp_add, Real.exp_log (hbnd z_ref).2.1]
    rw [hexp_z, hexp_ref] at hexp_le
    calc V z = (V z * Real.exp ((c_U / 2) * Real.exp (-z))) *
            Real.exp (-(c_U / 2) * Real.exp (-z)) := by
          rw [mul_assoc, ← Real.exp_add, show (c_U / 2) * Real.exp (-z) +
            -(c_U / 2) * Real.exp (-z) = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ C_V * Real.exp (-(c_U / 2) * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
  -- Step 3: Monotonicity of `V` and exponential bound on `-W_hat z` for `z ≤ z_ref`.
  have hV_mono : Monotone V :=
    monotone_of_deriv_nonneg (fun s ↦ (hdV s).differentiableAt) fun s ↦ by
      rw [(hdV s).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (hbnd s).1.le) (hbnd s).2.1.le
  have h1V_ref_pos : 0 < 1 - V z_ref := by linarith [(hbnd z_ref).2.2.1]
  let M : ℝ := 2 / (1 - V z_ref)
  have hM_pos : 0 < M := by positivity
  let gW : ℝ → ℝ := fun s ↦ Real.exp (M * s) * W_hat s
  have hgW_deriv : ∀ s : ℝ, HasDerivAt gW (Real.exp (M * s) * (
      ((1 / 2) * U_hat s * V s / (1 - V s)) * W_hat s - U_hat s +
      (M - 2 / (1 - V s)) * W_hat s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (M * t)) (M * Real.exp (M * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul M).exp
    have h1V : 1 - V s ≠ 0 := by linarith [(hbnd s).2.2.1]
    refine (hexp.fun_mul (hdW s)).congr_deriv ?_
    field_simp [h1V]
    ring
  have hgW_anti : AntitoneOn gW (Iic z_ref) :=
    antitoneOn_of_deriv_nonpos (convex_Iic z_ref)
      (fun s _ ↦ (hgW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hgW_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ≤ z_ref := interior_subset hs
        rw [(hgW_deriv s).deriv]
        have h1V_pos : 0 < 1 - V s := by linarith [(hbnd s).2.2.1]
        have h1V_le : 1 - V z_ref ≤ 1 - V s := sub_le_sub_left (hV_mono hs') 1
        have hM_ge : 2 / (1 - V s) ≤ M := div_le_div_of_nonneg_left (by norm_num) h1V_ref_pos h1V_le
        have hcoeff_nn : 0 ≤ (1 / 2) * U_hat s * V s / (1 - V s) :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hbnd s).1.le) (hbnd s).2.1.le)
            h1V_pos.le
        have h1 : ((1 / 2) * U_hat s * V s / (1 - V s)) * W_hat s ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (hbnd s).2.2.2.le
        have h2 : (M - 2 / (1 - V s)) * W_hat s ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hM_ge) (hbnd s).2.2.2.le
        have h3 : 0 < U_hat s := (hbnd s).1
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  let C_W : ℝ := Real.exp (M * z_ref) * (-W_hat z_ref)
  have hCW_pos : 0 < C_W := mul_pos (Real.exp_pos _) (neg_pos.mpr (hbnd z_ref).2.2.2)
  have hW_upper : ∀ z ≤ z_ref, -W_hat z ≤ C_W * Real.exp (-M * z) := fun z hz ↦ by
    have hle : gW z_ref ≤ gW z := hgW_anti hz le_rfl hz
    have hneg : Real.exp (M * z) * (-W_hat z) ≤ C_W := by dsimp only [gW, C_W] at hle ⊢; linarith
    calc -W_hat z = (Real.exp (M * z) * (-W_hat z)) * Real.exp (-M * z) := by
          rw [mul_right_comm, ← Real.exp_add,
            show M * z + -M * z = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ C_W * Real.exp (-M * z) := mul_le_mul_of_nonneg_right hneg (Real.exp_pos _).le
  -- Step 4: Bound `|innerQ' z| ≤ C_4 * exp(2 * z)` for `z ≤ z₃ := min z_ref 0`.
  let z₃ : ℝ := min z_ref 0
  have hz₃_ref : z₃ ≤ z_ref := min_le_left _ _
  have hz₃_zero : z₃ ≤ 0 := min_le_right _ _
  let C_U' : ℝ := (1 / 2) * C_W + 2 * Real.exp (M * z_ref)
  have hCU'_pos : 0 < C_U' := by positivity
  let n : ℕ := Nat.ceil (2 * M + 1)
  have hn_ge : 2 * M + 1 ≤ (n : ℝ) := Nat.le_ceil _
  let C_exp : ℝ := ((c_U / 2) ^ n)⁻¹ * (n.factorial : ℝ)
  have hCexp_pos : 0 < C_exp := by positivity
  let C_4 : ℝ := (C_V / (1 - V z_ref)) * C_W * C_U' * C_exp
  have hC4_pos : 0 < C_4 := by positivity
  have hQ'_bound : ∀ z ≤ z₃,
      |Real.exp z * (V z / (1 - V z)) * W_hat z * ((1 / 2) * U_hat z - 2)| ≤
        C_4 * Real.exp (2 * z) := fun z hz ↦ by
    have hz_ref : z ≤ z_ref := hz.trans hz₃_ref
    have hz_zero : z ≤ 0 := hz.trans hz₃_zero
    have h1V_pos : 0 < 1 - V z := by linarith [(hbnd z).2.2.1]
    have h1V_ge : 1 - V z_ref ≤ 1 - V z := sub_le_sub_left (hV_mono hz_ref) 1
    have hV_quot : V z / (1 - V z) ≤ (C_V / (1 - V z_ref)) *
        Real.exp (-(c_U / 2) * Real.exp (-z)) := by
      calc V z / (1 - V z) ≤ V z / (1 - V z_ref) :=
            div_le_div_of_nonneg_left (hbnd z).2.1.le h1V_ref_pos h1V_ge
        _ ≤ (C_V * Real.exp (-(c_U / 2) * Real.exp (-z))) / (1 - V z_ref) :=
            div_le_div_of_nonneg_right (hV_upper z hz_ref) h1V_ref_pos.le
        _ = (C_V / (1 - V z_ref)) * Real.exp (-(c_U / 2) * Real.exp (-z)) := by ring
    have hU_le_W : U_hat z ≤ C_W * Real.exp (-M * z) := by
      have hq_z := hq z hz_ref
      have hU_lt : U_hat z < (1 - V z) * (-W_hat z) := by linarith
      have h1V_lt1 : 1 - V z ≤ 1 := by linarith [(hbnd z).2.1]
      calc U_hat z ≤ (1 - V z) * (-W_hat z) := hU_lt.le
        _ ≤ 1 * (-W_hat z) := mul_le_mul_of_nonneg_right h1V_lt1 (neg_nonneg.mpr (hbnd z).2.2.2.le)
        _ ≤ C_W * Real.exp (-M * z) := by rw [one_mul]; exact hW_upper z hz_ref
    have hlin_abs : |(1 / 2) * U_hat z - 2| ≤ C_U' * Real.exp (-M * z) := by
      have h1_le : (1 : ℝ) ≤ Real.exp (M * (z_ref - z)) :=
        Real.one_le_exp (mul_nonneg hM_pos.le (sub_nonneg.mpr hz_ref))
      have h2_le : (2 : ℝ) ≤ 2 * Real.exp (M * z_ref) * Real.exp (-M * z) := by
        calc (2 : ℝ) ≤ 2 * Real.exp (M * (z_ref - z)) := by linarith
          _ = 2 * Real.exp (M * z_ref) * Real.exp (-M * z) := by
              rw [show M * (z_ref - z) = M * z_ref + -M * z by ring, Real.exp_add]; ring
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have : 0 < U_hat z := (hbnd z).1
        have : 0 ≤ C_W * Real.exp (-M * z) := by positivity
        dsimp only [C_U']
        linarith
      · dsimp only [C_U']
        linarith
    have hexp_tail :
        Real.exp (-(c_U / 2) * Real.exp (-z)) * Real.exp (-2 * M * z) ≤
          C_exp * Real.exp z := by
      let x : ℝ := (c_U / 2) * Real.exp (-z)
      have hx_nn : 0 ≤ x := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hx_nn (n + 1)
      have hterm : x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
        (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx_nn i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans hsum
      have hpow_le : (Real.exp (-z)) ^ n ≤ C_exp * Real.exp x := by
        have hx_pow : x ^ n = (c_U / 2) ^ n * (Real.exp (-z)) ^ n := by dsimp [x]; ring
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have h1 : (c_U / 2) ^ n * (Real.exp (-z)) ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
          rw [← hx_pow, mul_comm]; exact (div_le_iff₀ hfac_pos).mp hterm
        calc (Real.exp (-z)) ^ n = ((c_U / 2) ^ n)⁻¹ * ((c_U / 2) ^ n * (Real.exp (-z)) ^ n) := by
              field_simp [(pow_pos (half_pos hcU_pos) n).ne']
          _ ≤ ((c_U / 2) ^ n)⁻¹ * ((n.factorial : ℝ) * Real.exp x) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = C_exp * Real.exp x := by dsimp [C_exp]; ring
      have h2M_le : Real.exp (-(2 * M + 1) * z) ≤ (Real.exp (-z)) ^ n := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hnegz : 0 ≤ -z := neg_nonneg.mpr hz_zero
        calc -(2 * M + 1) * z = (2 * M + 1) * (-z) := by ring
          _ ≤ (n : ℝ) * (-z) := mul_le_mul_of_nonneg_right hn_ge hnegz
          _ = (n : ℝ) * -z := rfl
      have hcancel : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-(c_U / 2) * Real.exp (-z)) * Real.exp (-2 * M * z)
          = Real.exp (-x) * (Real.exp (-(2 * M + 1) * z) * Real.exp z) := by
            dsimp only [x]
            congr 1
            · congr 1; ring
            · rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-x) * ((C_exp * Real.exp x) * Real.exp z) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (h2M_le.trans hpow_le) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = C_exp * (Real.exp (-x) * Real.exp x) * Real.exp z := by ring
        _ = C_exp * Real.exp z := by rw [hcancel, mul_one]
    have hV_quot_nn : 0 ≤ V z / (1 - V z) := div_nonneg (hbnd z).2.1.le h1V_pos.le
    have hW_nn : 0 ≤ -W_hat z := neg_nonneg.mpr (hbnd z).2.2.2.le
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos z),
      abs_of_pos (div_pos (hbnd z).2.1 h1V_pos), abs_of_neg (hbnd z).2.2.2]
    calc Real.exp z * (V z / (1 - V z)) * (-W_hat z) * |(1 / 2) * U_hat z - 2|
        ≤ Real.exp z * ((C_V / (1 - V z_ref)) * Real.exp (-(c_U / 2) * Real.exp (-z))) *
            (C_W * Real.exp (-M * z)) * (C_U' * Real.exp (-M * z)) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hV_quot (Real.exp_pos z).le)
              (hW_upper z hz_ref) hW_nn (mul_nonneg (Real.exp_pos z).le (by positivity)))
            hlin_abs (abs_nonneg _) (by positivity)
      _ = (C_V / (1 - V z_ref)) * C_W * C_U' *
            (Real.exp (-(c_U / 2) * Real.exp (-z)) *
              (Real.exp (-M * z) * Real.exp (-M * z))) * Real.exp z := by ring
      _ = (C_V / (1 - V z_ref)) * C_W * C_U' *
            (Real.exp (-(c_U / 2) * Real.exp (-z)) * Real.exp (-2 * M * z)) * Real.exp z := by
          rw [← Real.exp_add, show -M * z + -M * z = -2 * M * z by ring]
      _ ≤ (C_V / (1 - V z_ref)) * C_W * C_U' * (C_exp * Real.exp z) * Real.exp z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_tail (by positivity)) (Real.exp_pos z).le
      _ = C_4 * Real.exp (2 * z) := by
          dsimp only [C_4]
          rw [two_mul, Real.exp_add]; ring
  -- Step 5: Convergence `innerQ z → -B_I < 0` and `innerP z + B_I * z → C_I`.
  obtain ⟨L_Q, hLQ⟩ := exists_limit_atBot_of_deriv_le_exp_two hC4_pos.le
    (fun s _ ↦ hasDerivAt_innerQ hsol s) hQ'_bound
  have hbar_mono : StrictMono (fun s ↦ Real.exp s * ((1 - V s) * W_hat s + U_hat s)) :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hasDerivAt_exp_barrier hsol s).deriv]
      have hUW_pos : 0 < U_hat s - W_hat s := by linarith [(hbnd s).1, (hbnd s).2.2.2]
      exact mul_pos (mul_pos (Real.exp_pos s) (hbnd s).2.1) hUW_pos
  let η : ℝ := -(Real.exp z_ref * ((1 - V z_ref) * W_hat z_ref + U_hat z_ref))
  have hη_pos : 0 < η := neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos z_ref) (hq z_ref le_rfl))
  have hQ_lt_neg_η : ∀ z < z_ref, innerQ U_hat W_hat z ≤ -η := fun z hz ↦ by
    have h1 := (hbar_mono hz).le
    dsimp only at h1
    have h2 : Real.exp z * (V z * W_hat z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z).le
        (mul_nonpos_of_nonneg_of_nonpos (hbnd z).2.1.le (hbnd z).2.2.2.le)
    dsimp only [innerQ, η] at *
    linarith
  have hQ_tendsto : Tendsto (innerQ U_hat W_hat) atBot (𝓝 L_Q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hub : Tendsto (fun z : ℝ ↦ (C_4 / 2) * Real.exp (2 * z)) atBot (𝓝 0) := by
      have h2z : Tendsto (fun z : ℝ ↦ 2 * z) atBot atBot :=
        Tendsto.const_mul_atBot zero_lt_two tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h2z).const_mul (C_4 / 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
    filter_upwards [eventually_le_atBot z₃] with z hz
    rw [Real.norm_eq_abs]
    exact hLQ z hz
  have hLQ_le : L_Q ≤ -η :=
    le_of_tendsto hQ_tendsto ((eventually_lt_atBot z_ref).mono fun z hz ↦ hQ_lt_neg_η z hz)
  let B_I : ℝ := -L_Q
  have hBI_pos : 0 < B_I := by dsimp [B_I]; linarith
  have hQ_err : ∀ z ≤ z₃, |innerQ U_hat W_hat z + B_I| ≤ (C_4 / 2) * Real.exp (2 * z) :=
    fun z hz ↦ by
      have h := hLQ z hz
      dsimp only [B_I]
      rwa [sub_eq_add_neg] at h
  obtain ⟨C_I, hCI⟩ := exists_limit_atBot_of_deriv_le_exp_two (by positivity : 0 ≤ C_4 / 2)
    (fun s _ ↦ ((hasDerivAt_innerP hsol s).fun_add
      ((hasDerivAt_id' s).const_mul B_I)).congr_deriv (by ring))
    hQ_err
  exact ⟨B_I, C_I, C_4 / 2, (C_4 / 2) / 2, z₃, hBI_pos, by positivity, by positivity, hQ_err, hCI⟩

private lemma canonical_backward_asymptotic {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hbnd : ∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0)
    (z_ref : ℝ) (hq : ∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0) :
    ∃ (B_I C_I K_Q K_U z₃ : ℝ),
      0 < B_I ∧ 0 ≤ K_Q ∧ 0 ≤ K_U ∧
      (∀ z ≤ z₃, |innerQ U_hat W_hat z + B_I| ≤ K_Q * Real.exp (2 * z)) ∧
      (∀ z ≤ z₃, |(innerP U_hat z + B_I * z) - C_I| ≤ K_U * Real.exp (2 * z)) ∧
      IsInnerBackwardAsymptotic (B_I * Real.exp (-(C_I / B_I))) (C_I / B_I) U_hat := by
  obtain ⟨B_I, C_I, K_Q, K_U, z₃, hBI_pos, hKQ_nn, hKU_nn, hQ_err, hP_err⟩ :=
    exists_inner_backward_bounds hV0 hV1 hsol hbnd z_ref hq
  let z₁ : ℝ := C_I / B_I
  let A₁ : ℝ := B_I * Real.exp (-z₁)
  have hAz₁ : A₁ * Real.exp z₁ = B_I := by
    dsimp only [A₁]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hBz₁ : B_I * z₁ = C_I := by dsimp only [z₁]; field_simp [hBI_pos.ne']
  have hBigO : (fun z ↦ U_hat z - (-A₁ * (z - z₁) * Real.exp (-(z - z₁)))) =O[atBot]
      (fun z ↦ Real.exp z) := by
    refine Asymptotics.IsBigO.of_bound K_U ?_
    filter_upwards [eventually_le_atBot z₃] with z hz
    have hid : U_hat z - (-A₁ * (z - z₁) * Real.exp (-(z - z₁))) =
        Real.exp (-z) * ((innerP U_hat z + B_I * z) - C_I) := by
      have hp : Real.exp (-z) * innerP U_hat z = U_hat z := by
        simp only [innerP, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have he_sh : Real.exp (-z) * Real.exp z₁ = Real.exp (-(z - z₁)) := by
        rw [← Real.exp_add]; congr 1; ring
      have ha : -A₁ * (z - z₁) * Real.exp (-(z - z₁)) = Real.exp (-z) * (-B_I * z + C_I) := by
        calc -A₁ * (z - z₁) * Real.exp (-(z - z₁))
            = Real.exp (-z) * (-(A₁ * Real.exp z₁) * z + (A₁ * Real.exp z₁) * z₁) := by
              rw [← he_sh]; ring
          _ = Real.exp (-z) * (-B_I * z + C_I) := by rw [hAz₁, hBz₁]
      linear_combination -hp - ha
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z), hid, abs_mul,
      abs_of_pos (Real.exp_pos (-z))]
    calc Real.exp (-z) * |(innerP U_hat z + B_I * z) - C_I|
        ≤ Real.exp (-z) * (K_U * Real.exp (2 * z)) :=
          mul_le_mul_of_nonneg_left (hP_err z hz) (Real.exp_pos _).le
      _ = K_U * (Real.exp (-z) * Real.exp (2 * z)) := by ring
      _ = K_U * Real.exp z := by rw [← Real.exp_add]; congr 2; ring
  have hscale : (fun z : ℝ ↦ Real.exp z) =o[atBot] (fun z : ℝ ↦ Real.exp (-z)) := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))]
    refine (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot zero_lt_two tendsto_id)).congr fun z ↦ ?_
    simp only [Function.comp_def, id_eq, two_mul, Real.exp_add, Real.exp_neg, div_inv_eq_mul]
  exact ⟨B_I, C_I, K_Q, K_U, z₃, hBI_pos, hKQ_nn, hKU_nn, hQ_err, hP_err,
    hBigO.trans_isLittleO hscale⟩

/-- Detailed properties of the unique backward asymptotic constants `(A_I, z_I)` of any physical
fast-mode inner branch `(U_hat, V, W_hat)`: strict positivity `0 < A_I`, sharp `O(e^z)` remainder
bounds for both `U_hat` and `U_hat + W_hat`, and `o(e^{-z})` decay. -/
theorem inner_backward_asymptotic_properties {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hbnd : ∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0)
    (z_ref : ℝ) (hq : ∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0)
    {A_I z_I : ℝ} (hasymp : IsInnerBackwardAsymptotic A_I z_I U_hat) :
    0 < A_I ∧
      (fun z ↦ U_hat z - (-A_I * (z - z_I) * Real.exp (-(z - z_I)))) =O[atBot]
        (fun z ↦ Real.exp z) ∧
      (fun z ↦ (U_hat z + W_hat z) - (-A_I * Real.exp (-(z - z_I)))) =O[atBot]
        (fun z ↦ Real.exp z) ∧
      (fun z ↦ (U_hat z + W_hat z) - (-A_I * Real.exp (-(z - z_I)))) =o[atBot]
        (fun z ↦ Real.exp (-z)) := by
  obtain ⟨B_I, C_I, K_Q, K_U, z₃, hBI_pos, hKQ_nn, hKU_nn, hQ_err, hP_err, hasymp₁⟩ :=
    canonical_backward_asymptotic hV0 hV1 hsol hbnd z_ref hq
  let z₁ : ℝ := C_I / B_I
  let A₁ : ℝ := B_I * Real.exp (-z₁)
  have hA₁_pos : 0 < A₁ := mul_pos hBI_pos (Real.exp_pos _)
  have hAz₁ : A₁ * Real.exp z₁ = B_I := by
    dsimp only [A₁]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hBz₁ : B_I * z₁ = C_I := by dsimp only [z₁]; field_simp [hBI_pos.ne']
  obtain ⟨hA_eq, hz_eq⟩ := inner_asymptotic_constants_unique hA₁_pos.ne' hasymp₁ hasymp
  subst hA_eq hz_eq
  have he_inv : ∀ z, Real.exp (-z) * Real.exp z = 1 := fun z ↦ by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he_sh : ∀ z, Real.exp (-z) * Real.exp z₁ = Real.exp (-(z - z₁)) := fun z ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hid_U : ∀ z, U_hat z - (-A₁ * (z - z₁) * Real.exp (-(z - z₁))) =
      Real.exp (-z) * ((innerP U_hat z + B_I * z) - C_I) := fun z ↦ by
    have hp : Real.exp (-z) * innerP U_hat z = U_hat z := by
      simp only [innerP, ← mul_assoc, he_inv z, one_mul]
    have ha : -A₁ * (z - z₁) * Real.exp (-(z - z₁)) = Real.exp (-z) * (-B_I * z + C_I) := by
      calc -A₁ * (z - z₁) * Real.exp (-(z - z₁))
          = Real.exp (-z) * (-(A₁ * Real.exp z₁) * z + (A₁ * Real.exp z₁) * z₁) := by
            rw [← he_sh z]; ring
        _ = Real.exp (-z) * (-B_I * z + C_I) := by rw [hAz₁, hBz₁]
    linear_combination -hp - ha
  have hid_Q : ∀ z, (U_hat z + W_hat z) - (-A₁ * Real.exp (-(z - z₁))) =
      Real.exp (-z) * (innerQ U_hat W_hat z + B_I) := fun z ↦ by
    have hq_id : Real.exp (-z) * innerQ U_hat W_hat z = U_hat z + W_hat z := by
      simp only [innerQ, ← mul_assoc, he_inv z, one_mul]
    have hb : Real.exp (-z) * B_I = A₁ * Real.exp (-(z - z₁)) := by
      rw [← hAz₁, mul_left_comm, he_sh z]
    linear_combination -hq_id - hb
  have hBigO_U : (fun z ↦ U_hat z - (-A₁ * (z - z₁) * Real.exp (-(z - z₁)))) =O[atBot]
      (fun z ↦ Real.exp z) := by
    refine Asymptotics.IsBigO.of_bound K_U ?_
    filter_upwards [eventually_le_atBot z₃] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z), hid_U z, abs_mul,
      abs_of_pos (Real.exp_pos (-z))]
    calc Real.exp (-z) * |(innerP U_hat z + B_I * z) - C_I|
        ≤ Real.exp (-z) * (K_U * Real.exp (2 * z)) :=
          mul_le_mul_of_nonneg_left (hP_err z hz) (Real.exp_pos _).le
      _ = K_U * (Real.exp (-z) * Real.exp (2 * z)) := by ring
      _ = K_U * Real.exp z := by rw [← Real.exp_add]; congr 2; ring
  have hBigO_Q : (fun z ↦ (U_hat z + W_hat z) - (-A₁ * Real.exp (-(z - z₁)))) =O[atBot]
      (fun z ↦ Real.exp z) := by
    refine Asymptotics.IsBigO.of_bound K_Q ?_
    filter_upwards [eventually_le_atBot z₃] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z), hid_Q z, abs_mul,
      abs_of_pos (Real.exp_pos (-z))]
    calc Real.exp (-z) * |innerQ U_hat W_hat z + B_I|
        ≤ Real.exp (-z) * (K_Q * Real.exp (2 * z)) :=
          mul_le_mul_of_nonneg_left (hQ_err z hz) (Real.exp_pos _).le
      _ = K_Q * (Real.exp (-z) * Real.exp (2 * z)) := by ring
      _ = K_Q * Real.exp z := by rw [← Real.exp_add]; congr 2; ring
  have hscale : (fun z : ℝ ↦ Real.exp z) =o[atBot] (fun z : ℝ ↦ Real.exp (-z)) := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))]
    refine (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot zero_lt_two tendsto_id)).congr fun z ↦ ?_
    simp only [Function.comp_def, id_eq, two_mul, Real.exp_add, Real.exp_neg, div_inv_eq_mul]
  exact ⟨hA₁_pos, hBigO_U, hBigO_Q, hBigO_Q.trans_isLittleO hscale⟩

/-- **Global `z → -∞` matching asymptotics (`\eqref{eq:UIAsymptoticBehaviour}`)**:
for every `V_∞ ∈ (0, 1)` and every global inner ODE solution `(U_hat, V, W_hat)` on `ℝ` satisfying
`0 < U_hat`, `0 < V < V_∞`, `W_hat < 0`, and `(1 - V) W_hat + U_hat < 0` on `(-∞, z_ref]`, there
exists a globally unique pair `(A_I, z_I) : ℝ × ℝ` with `A_I > 0` such that
`U_hat(z) = -A_I (z - z_I) e^{-(z - z_I)} + o(e^{-z})` as `z → -∞`. -/
theorem existsUnique_inner_backward_asymptotics {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hbnd : ∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0)
    (z_ref : ℝ) (hq : ∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0) :
    ∃! p : ℝ × ℝ, IsInnerBackwardAsymptotic p.1 p.2 U_hat := by
  obtain ⟨B_I, C_I, _, _, _, hBI_pos, _, _, _, _, hasymp₁⟩ :=
    canonical_backward_asymptotic hV0 hV1 hsol hbnd z_ref hq
  let z₁ : ℝ := C_I / B_I
  let A₁ : ℝ := B_I * Real.exp (-z₁)
  have hA₁_pos : 0 < A₁ := mul_pos hBI_pos (Real.exp_pos _)
  refine ⟨(A₁, z₁), hasymp₁, fun ⟨A, ζ⟩ hAζ ↦ ?_⟩
  obtain ⟨hA, hζ⟩ := inner_asymptotic_constants_unique hA₁_pos.ne' hasymp₁ hAζ
  exact Prod.ext hA.symm hζ.symm

end InnerBackwardAnalysis

/-! ### 3. Canonical Fast-Decay Inner Branch, Prefactor `A_I`, and Translation Invariance -/

section CanonicalInnerBranch

/-- Canonical global `U_hat` profile along the repaired `-1`-signed fast-decay inner branch
(`article.tex:423--435`) for `V_∞ ∈ (0, 1)`. -/
def innerFastSolutionU (V_inf : ℝ) : ℝ → ℝ :=
  if h : 0 < V_inf ∧ V_inf < 1 then
    (exists_global_innerFastBranch h.1 h.2).choose_spec.choose
  else fun _ ↦ 0

/-- Canonical global `V` profile along the repaired `-1`-signed fast-decay inner branch
(`article.tex:423--435`) for `V_∞ ∈ (0, 1)`. -/
def innerFastSolutionV (V_inf : ℝ) : ℝ → ℝ :=
  if h : 0 < V_inf ∧ V_inf < 1 then
    (exists_global_innerFastBranch h.1 h.2).choose_spec.choose_spec.choose
  else fun _ ↦ 0

/-- Canonical global `W_hat` profile along the repaired `-1`-signed fast-decay inner branch
(`article.tex:423--435`) for `V_∞ ∈ (0, 1)`. -/
def innerFastSolutionW (V_inf : ℝ) : ℝ → ℝ :=
  if h : 0 < V_inf ∧ V_inf < 1 then
    (exists_global_innerFastBranch h.1 h.2).choose_spec.choose_spec.choose_spec.choose
  else fun _ ↦ 0

/-- The canonical profiles `(innerFastSolutionU V_inf, innerFastSolutionV V_inf,
innerFastSolutionW V_inf)` form a global `IsInnerODESolution` on `ℝ` for every `V_∞ ∈ (0, 1)`. -/
theorem innerFastSolution_isInnerODESolution {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    IsInnerODESolution (innerFastSolutionU V_inf) (innerFastSolutionV V_inf)
      (innerFastSolutionW V_inf) := by
  have h : 0 < V_inf ∧ V_inf < 1 := ⟨hV0, hV1⟩
  simp only [innerFastSolutionU, innerFastSolutionV, innerFastSolutionW, dite_eq_left h]
  exact (exists_global_innerFastBranch hV0 hV1).choose_spec.choose_spec.choose_spec.choose_spec.1

/-- Global sign and barrier bounds along the canonical fast-decay inner branch for `V_∞ ∈ (0, 1)`:
`0 < U_hat z`, `0 < V z < V_∞`, and `W_hat z < 0` for all `z : ℝ`. -/
theorem innerFastSolution_bounds {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) (z : ℝ) :
    0 < innerFastSolutionU V_inf z ∧
      0 < innerFastSolutionV V_inf z ∧
      innerFastSolutionV V_inf z < V_inf ∧
      innerFastSolutionW V_inf z < 0 := by
  have h : 0 < V_inf ∧ V_inf < 1 := ⟨hV0, hV1⟩
  simp only [innerFastSolutionU, innerFastSolutionV, innerFastSolutionW, dite_eq_left h]
  exact (exists_global_innerFastBranch hV0 hV1).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    z

/-- Existence of a backward reference threshold `z_ref` below which the invariant barrier
`(1 - V z) * W_hat z + U_hat z < 0` holds along the canonical fast-decay inner branch. -/
theorem innerFastSolution_exists_barrier {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    ∃ z_ref : ℝ, ∀ z ≤ z_ref,
      (1 - innerFastSolutionV V_inf z) * innerFastSolutionW V_inf z +
        innerFastSolutionU V_inf z < 0 := by
  have h : 0 < V_inf ∧ V_inf < 1 := ⟨hV0, hV1⟩
  refine ⟨(exists_global_innerFastBranch hV0 hV1).choose, fun z hz ↦ ?_⟩
  simp only [innerFastSolutionU, innerFastSolutionV, innerFastSolutionW, dite_eq_left h]
  exact
    (exists_global_innerFastBranch hV0 hV1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      z hz

/-- Repaired `-1`-signed `+∞` exponential asymptotic `\eqref{eq:innerProblemIC}` for the canonical
inner solution `(innerFastSolutionU V_inf, innerFastSolutionV V_inf, innerFastSolutionW V_inf)`. -/
theorem innerFastSolution_asymptotic_atTop {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    (fun z ↦ ![innerFastSolutionU V_inf z, innerFastSolutionV V_inf z,
        innerFastSolutionW V_inf z] -
      (residentEquilibrium V_inf -
        Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
      fun z ↦ Real.exp (innerFastEigenvalue V_inf * z) := by
  have h : 0 < V_inf ∧ V_inf < 1 := ⟨hV0, hV1⟩
  simp only [innerFastSolutionU, innerFastSolutionV, innerFastSolutionW, dite_eq_left h]
  exact
    (exists_global_innerFastBranch hV0 hV1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2

/-- Canonical positive far-field prefactor `A_I(V_∞)` (`\eqref{eq:UIAsymptoticBehaviour}`) for
`V_∞ ∈ (0, 1)`. -/
def innerPrefactorAI (V_inf : ℝ) : ℝ :=
  if h : 0 < V_inf ∧ V_inf < 1 then
    (existsUnique_inner_backward_asymptotics h.1 h.2
      (innerFastSolution_isInnerODESolution h.1 h.2)
      (innerFastSolution_bounds h.1 h.2)
      (innerFastSolution_exists_barrier h.1 h.2).choose
      (innerFastSolution_exists_barrier h.1 h.2).choose_spec).choose.1
  else 0

/-- Canonical reference location `z_I(V_∞)` (`\eqref{eq:UIAsymptoticBehaviour}`) for the normalized
(`r₃ = -1`) fast-decay inner trajectory `innerFastSolutionU V_inf`. -/
def innerShiftZI (V_inf : ℝ) : ℝ :=
  if h : 0 < V_inf ∧ V_inf < 1 then
    (existsUnique_inner_backward_asymptotics h.1 h.2
      (innerFastSolution_isInnerODESolution h.1 h.2)
      (innerFastSolution_bounds h.1 h.2)
      (innerFastSolution_exists_barrier h.1 h.2).choose
      (innerFastSolution_exists_barrier h.1 h.2).choose_spec).choose.2
  else 0

/-- Far-field `o(e^{-z})` backward asymptotic expansion `\eqref{eq:UIAsymptoticBehaviour}` of the
canonical inner profile `innerFastSolutionU V_inf` as `z → -∞`. -/
theorem innerFastSolution_asymptotic_atBot {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    IsInnerBackwardAsymptotic (innerPrefactorAI V_inf) (innerShiftZI V_inf)
      (innerFastSolutionU V_inf) := by
  have h : 0 < V_inf ∧ V_inf < 1 := ⟨hV0, hV1⟩
  simp only [innerPrefactorAI, innerShiftZI, dite_eq_left h]
  exact (existsUnique_inner_backward_asymptotics h.1 h.2
    (innerFastSolution_isInnerODESolution h.1 h.2)
    (innerFastSolution_bounds h.1 h.2)
    (innerFastSolution_exists_barrier h.1 h.2).choose
    (innerFastSolution_exists_barrier h.1 h.2).choose_spec).choose_spec.1

/-- Strict positivity `0 < innerPrefactorAI V_inf` (`article.tex:443`) for every `V_∞ ∈ (0, 1)`. -/
theorem innerPrefactorAI_pos {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    0 < innerPrefactorAI V_inf :=
  (inner_backward_asymptotic_properties hV0 hV1
    (innerFastSolution_isInnerODESolution hV0 hV1)
    (innerFastSolution_bounds hV0 hV1)
    (innerFastSolution_exists_barrier hV0 hV1).choose
    (innerFastSolution_exists_barrier hV0 hV1).choose_spec
    (innerFastSolution_asymptotic_atBot hV0 hV1)).1

/-- Sharp `O(e^z)` backward remainder bound for the canonical inner profile `innerFastSolutionU`. -/
theorem innerFastSolution_asymptotic_isBigO {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    (fun z ↦ innerFastSolutionU V_inf z -
        (-innerPrefactorAI V_inf * (z - innerShiftZI V_inf) *
          Real.exp (-(z - innerShiftZI V_inf)))) =O[atBot]
      (fun z ↦ Real.exp z) :=
  (inner_backward_asymptotic_properties hV0 hV1
    (innerFastSolution_isInnerODESolution hV0 hV1)
    (innerFastSolution_bounds hV0 hV1)
    (innerFastSolution_exists_barrier hV0 hV1).choose
    (innerFastSolution_exists_barrier hV0 hV1).choose_spec
    (innerFastSolution_asymptotic_atBot hV0 hV1)).2.1

private lemma innerFastBranch_unique_global {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U₁ V₁ W₁ U₂ V₂ W₂ : ℝ → ℝ}
    (hsol₁ : IsInnerODESolution U₁ V₁ W₁)
    (hsol₂ : IsInnerODESolution U₂ V₂ W₂)
    (hasymp₁ : (fun z ↦ ![U₁ z, V₁ z, W₁ z] -
        (residentEquilibrium V_inf -
          Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
      fun z ↦ Real.exp (innerFastEigenvalue V_inf * z))
    (hasymp₂ : (fun z ↦ ![U₂ z, V₂ z, W₂ z] -
        (residentEquilibrium V_inf -
          Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
      fun z ↦ Real.exp (innerFastEigenvalue V_inf * z)) :
    ∀ z : ℝ, ![U₁ z, V₁ z, W₁ z] = ![U₂ z, V₂ z, W₂ z] := by
  obtain ⟨hV₁_lt, hd₁⟩ := (isInnerODESolution_def U₁ V₁ W₁).mp hsol₁
  obtain ⟨hV₂_lt, hd₂⟩ := (isInnerODESolution_def U₂ V₂ W₂).mp hsol₂
  let A := innerLinearMap V_inf
  let N := innerNonlin V_inf
  let lam := innerFastEigenvalue V_inf
  let E3 := innerFastEigenvector V_inf
  have hlam_lt : lam < -1 := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hlam_neg : lam < 0 := by linarith
  have hmlam_pos : 0 < -lam := neg_pos.mpr hlam_neg
  let w₁ : ℝ → Fin 3 → ℝ := fun z ↦ ![U₁ z, V₁ z, W₁ z] - residentEquilibrium V_inf
  let w₂ : ℝ → Fin 3 → ℝ := fun z ↦ ![U₂ z, V₂ z, W₂ z] - residentEquilibrium V_inf
  have hw₁_deriv : ∀ z : ℝ, HasDerivAt w₁ (A (w₁ z) + N (w₁ z)) z := fun z ↦ by
    have h1 : HasDerivAt w₁ (innerODEField ![U₁ z, V₁ z, W₁ z]) z :=
      (hd₁ z).sub_const (residentEquilibrium V_inf)
    refine h1.congr_deriv ?_
    dsimp only [N, w₁]
    rw [innerNonlin_def, add_sub_cancel, add_sub_cancel]
  have hw₂_deriv : ∀ z : ℝ, HasDerivAt w₂ (A (w₂ z) + N (w₂ z)) z := fun z ↦ by
    have h2 : HasDerivAt w₂ (innerODEField ![U₂ z, V₂ z, W₂ z]) z :=
      (hd₂ z).sub_const (residentEquilibrium V_inf)
    refine h2.congr_deriv ?_
    dsimp only [N, w₂]
    rw [innerNonlin_def, add_sub_cancel, add_sub_cancel]
  have hy₁_lim : Tendsto (fun z : ℝ ↦ Real.exp (-lam * z) • w₁ z) atTop (𝓝 (-E3)) := by
    have ht := (Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp hasymp₁.norm_left
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    simp only [sub_zero] at ht ⊢
    refine ht.congr fun z ↦ ?_
    have hexp_inv : Real.exp (-lam * z) * Real.exp (lam * z) = 1 := by
      rw [← Real.exp_add, show -lam * z + lam * z = 0 by ring, Real.exp_zero]
    have hsmul : Real.exp (-lam * z) • w₁ z - (-E3) =
        Real.exp (-lam * z) •
          (![U₁ z, V₁ z, W₁ z] - (residentEquilibrium V_inf - Real.exp (lam * z) • E3)) := by
      ext i
      simp only [w₁, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      calc Real.exp (-lam * z) * (![U₁ z, V₁ z, W₁ z] i - residentEquilibrium V_inf i) - -E3 i
          = Real.exp (-lam * z) * (![U₁ z, V₁ z, W₁ z] i - residentEquilibrium V_inf i) +
              (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 i := by rw [hexp_inv]; ring
        _ = Real.exp (-lam * z) *
              (![U₁ z, V₁ z, W₁ z] i -
                (residentEquilibrium V_inf i - Real.exp (lam * z) * E3 i)) := by
            ring
    rw [hsmul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le),
      div_eq_inv_mul, mul_comm]
    dsimp only [lam, E3]
    rw [neg_mul, Real.exp_neg]
    exact mul_comm _ _
  have hy₂_lim : Tendsto (fun z : ℝ ↦ Real.exp (-lam * z) • w₂ z) atTop (𝓝 (-E3)) := by
    have ht := (Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp hasymp₂.norm_left
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    simp only [sub_zero] at ht ⊢
    refine ht.congr fun z ↦ ?_
    have hexp_inv : Real.exp (-lam * z) * Real.exp (lam * z) = 1 := by
      rw [← Real.exp_add, show -lam * z + lam * z = 0 by ring, Real.exp_zero]
    have hsmul : Real.exp (-lam * z) • w₂ z - (-E3) =
        Real.exp (-lam * z) •
          (![U₂ z, V₂ z, W₂ z] - (residentEquilibrium V_inf - Real.exp (lam * z) • E3)) := by
      ext i
      simp only [w₂, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      calc Real.exp (-lam * z) * (![U₂ z, V₂ z, W₂ z] i - residentEquilibrium V_inf i) - -E3 i
          = Real.exp (-lam * z) * (![U₂ z, V₂ z, W₂ z] i - residentEquilibrium V_inf i) +
              (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 i := by rw [hexp_inv]; ring
        _ = Real.exp (-lam * z) *
              (![U₂ z, V₂ z, W₂ z] i -
                (residentEquilibrium V_inf i - Real.exp (lam * z) * E3 i)) := by
            ring
    rw [hsmul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le),
      div_eq_inv_mul, mul_comm]
    dsimp only [lam, E3]
    rw [neg_mul, Real.exp_neg]
    exact mul_comm _ _
  let R : ℝ := ‖E3‖ + 1
  have hR_pos : 0 < R := by positivity
  let δ₀ : ℝ := (1 - V_inf) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hV1)
  obtain ⟨L, hL_pos, hN_lip⟩ := innerNonlin_lipschitz_const hV0 hV1
  obtain ⟨K, hK_pos, hexp_bound⟩ := norm_exp_innerLinearMap_le hV0 hV1
  let ε_max : ℝ := min (δ₀ / R) ((-lam) / (2 * K * L * R))
  have hε_pos : 0 < ε_max := lt_min (div_pos hδ₀ hR_pos) (by positivity)
  have hev₁ : ∀ᶠ z in atTop, ‖Real.exp (-lam * z) • w₁ z‖ ≤ R := by
    have hball : Metric.closedBall (-E3) 1 ∈ 𝓝 (-E3) := Metric.closedBall_mem_nhds _ zero_lt_one
    filter_upwards [hy₁_lim.eventually hball] with z hz
    have hd : ‖Real.exp (-lam * z) • w₁ z - (-E3)‖ ≤ 1 := by simpa [dist_eq_norm] using hz
    calc ‖Real.exp (-lam * z) • w₁ z‖
        = ‖(Real.exp (-lam * z) • w₁ z - (-E3)) + (-E3)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Real.exp (-lam * z) • w₁ z - (-E3)‖ + ‖-E3‖ := norm_add_le _ _
      _ ≤ 1 + ‖E3‖ := by rw [norm_neg]; linarith
      _ = R := by dsimp [R]; ring
  have hev₂ : ∀ᶠ z in atTop, ‖Real.exp (-lam * z) • w₂ z‖ ≤ R := by
    have hball : Metric.closedBall (-E3) 1 ∈ 𝓝 (-E3) := Metric.closedBall_mem_nhds _ zero_lt_one
    filter_upwards [hy₂_lim.eventually hball] with z hz
    have hd : ‖Real.exp (-lam * z) • w₂ z - (-E3)‖ ≤ 1 := by simpa [dist_eq_norm] using hz
    calc ‖Real.exp (-lam * z) • w₂ z‖
        = ‖(Real.exp (-lam * z) • w₂ z - (-E3)) + (-E3)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Real.exp (-lam * z) • w₂ z - (-E3)‖ + ‖-E3‖ := norm_add_le _ _
      _ ≤ 1 + ‖E3‖ := by rw [norm_neg]; linarith
      _ = R := by dsimp [R]; ring
  obtain ⟨z₁, hz₁⟩ := eventually_atTop.mp hev₁
  obtain ⟨z₂, hz₂⟩ := eventually_atTop.mp hev₂
  let z₀ : ℝ := max (max z₁ z₂) (Real.log ε_max / lam)
  have hε_le : Real.exp (lam * z₀) ≤ ε_max := by
    have hlog : Real.log ε_max / lam ≤ z₀ := le_max_right _ _
    have hmul : lam * z₀ ≤ Real.log ε_max := by
      have := mul_le_mul_of_nonpos_left hlog hlam_neg.le
      rwa [mul_div_cancel₀ _ hlam_neg.ne] at this
    calc Real.exp (lam * z₀) ≤ Real.exp (Real.log ε_max) := Real.exp_le_exp.mpr hmul
      _ = ε_max := Real.exp_log hε_pos
  have hw_le_R : ∀ z ≥ z₀, ‖w₁ z‖ ≤ R * Real.exp (lam * z) ∧ ‖w₂ z‖ ≤ R * Real.exp (lam * z) := by
    intro z hz
    have hz1 : z₁ ≤ z := ((le_max_left z₁ z₂).trans (le_max_left _ _)).trans hz
    have hz2 : z₂ ≤ z := ((le_max_right z₁ z₂).trans (le_max_left _ _)).trans hz
    have hexp_inv : Real.exp (lam * z) * Real.exp (-lam * z) = 1 := by
      rw [← Real.exp_add, show lam * z + -lam * z = 0 by ring, Real.exp_zero]
    refine ⟨?_, ?_⟩
    · calc ‖w₁ z‖ = ‖Real.exp (lam * z) • (Real.exp (-lam * z) • w₁ z)‖ := by
              rw [smul_smul, hexp_inv, one_smul]
        _ = Real.exp (lam * z) * ‖Real.exp (-lam * z) • w₁ z‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (lam * z) * R := mul_le_mul_of_nonneg_left (hz₁ z hz1) (Real.exp_pos _).le
        _ = R * Real.exp (lam * z) := by ring
    · calc ‖w₂ z‖ = ‖Real.exp (lam * z) • (Real.exp (-lam * z) • w₂ z)‖ := by
              rw [smul_smul, hexp_inv, one_smul]
        _ = Real.exp (lam * z) * ‖Real.exp (-lam * z) • w₂ z‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (lam * z) * R := mul_le_mul_of_nonneg_left (hz₂ z hz2) (Real.exp_pos _).le
        _ = R * Real.exp (lam * z) := by ring
  let η : ℝ → Fin 3 → ℝ := fun s ↦ Real.exp (-lam * s) • (w₁ s - w₂ s)
  have hη_cont : Continuous η :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((continuous_iff_continuousAt.mpr fun s ↦ (hw₁_deriv s).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun s ↦ (hw₂_deriv s).continuousAt))
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hsub : Tendsto (fun s ↦ Real.exp (-lam * s) • w₁ s - Real.exp (-lam * s) • w₂ s)
        atTop (𝓝 (-E3 - (-E3))) := hy₁_lim.sub hy₂_lim
    rw [sub_self] at hsub
    exact hsub.congr fun s ↦ (smul_sub (Real.exp (-lam * s)) (w₁ s) (w₂ s)).symm
  have hη_bdd : BddAbove ((fun s ↦ ‖η s‖) '' Ici z₀) := by
    obtain ⟨z_big, hz_big⟩ := eventually_atTop.mp
      ((tendsto_norm_zero.comp hη_lim).eventually (eventually_le_nhds zero_lt_one))
    let Z_hi := max z₀ z_big
    obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := z₀) (b := Z_hi)).bddAbove_image
      (continuous_norm.comp hη_cont).continuousOn
    refine ⟨max B₁ 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s Z_hi with hle | hge
    · exact (hB₁ ⟨s, ⟨hs, hle⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hz_big s ((le_max_right z₀ z_big).trans hge)).trans (le_max_right _ _)
  let M_η : ℝ := sSup ((fun s ↦ ‖η s‖) '' Ici z₀)
  have hM_nn : 0 ≤ M_η := (norm_nonneg (η z₀)).trans (le_csSup hη_bdd ⟨z₀, le_rfl, rfl⟩)
  have hη_le_M : ∀ s ≥ z₀, ‖η s‖ ≤ M_η := fun s hs ↦ le_csSup hη_bdd ⟨s, hs, rfl⟩
  have hcontr : ∀ s ≥ z₀, ‖η s‖ ≤ (1 / 2) * M_η := by
    intro s hs
    let φ : ℝ → Fin 3 → ℝ := fun u ↦ NormedSpace.exp ((-u) • A) (w₁ (s + u) - w₂ (s + u))
    let ψ : ℝ → Fin 3 → ℝ := fun u ↦ NormedSpace.exp ((-u) • A) (N (w₁ (s + u)) - N (w₂ (s + u)))
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (ψ u) u := fun u ↦ by
      have hexp_d : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • A))
          (NormedSpace.exp ((-u) • A) * (-A)) u := by
        have hc := (hasDerivAt_exp_smul_const A (-u)).hasFDerivAt.comp_hasDerivAt u
          (hasDerivAt_id' u).neg
        exact hc.congr_deriv (by simp [neg_smul])
      have hw_d : HasDerivAt (fun t : ℝ ↦ w₁ (s + t) - w₂ (s + t))
          ((A (w₁ (s + u)) + N (w₁ (s + u))) - (A (w₂ (s + u)) + N (w₂ (s + u)))) u := by
        have hs_add : HasDerivAt (fun t : ℝ ↦ s + t) 1 u := by
          simpa using (hasDerivAt_id' u).const_add s
        have h1d := (hw₁_deriv (s + u)).scomp u hs_add
        have h2d := (hw₂_deriv (s + u)).scomp u hs_add
        have hsub_d : HasDerivAt (fun t : ℝ ↦ w₁ (s + t) - w₂ (s + t))
            ((1 : ℝ) • (A (w₁ (s + u)) + N (w₁ (s + u))) -
              (1 : ℝ) • (A (w₂ (s + u)) + N (w₂ (s + u)))) u := h1d.sub h2d
        simpa using hsub_d
      refine (hexp_d.clm_apply hw_d).congr_deriv ?_
      change (NormedSpace.exp ((-u) • A) * (-A)) (w₁ (s + u) - w₂ (s + u)) +
        NormedSpace.exp ((-u) • A) ((A (w₁ (s + u)) + N (w₁ (s + u))) -
          (A (w₂ (s + u)) + N (w₂ (s + u)))) = ψ u
      have h1 : (NormedSpace.exp ((-u) • A) * (-A)) (w₁ (s + u) - w₂ (s + u)) =
          -(NormedSpace.exp ((-u) • A) (A (w₁ (s + u))) -
            NormedSpace.exp ((-u) • A) (A (w₂ (s + u)))) := by
        rw [mul_apply_eq_comp, neg_apply, map_neg (NormedSpace.exp ((-u) • A)),
          map_sub A, map_sub (NormedSpace.exp ((-u) • A))]
      rw [h1, map_sub (NormedSpace.exp ((-u) • A)), map_add (NormedSpace.exp ((-u) • A)),
        map_add (NormedSpace.exp ((-u) • A))]
      dsimp only [ψ]
      rw [map_sub (NormedSpace.exp ((-u) • A))]
      abel
    have hφ_lim : Tendsto φ atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hlim_rhs : Tendsto (fun u : ℝ ↦ K * Real.exp (lam * s) * ‖η (s + u)‖) atTop (𝓝 0) := by
        have hcomp := (tendsto_norm_zero.comp hη_lim).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := s)))
        simpa [Function.comp_def, id_eq, add_comm] using hcomp.const_mul (K * Real.exp (lam * s))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      dsimp only [φ]
      have hexp_inv : Real.exp (lam * (s + u)) * Real.exp (-lam * (s + u)) = 1 := by
        rw [← Real.exp_add, show lam * (s + u) + -lam * (s + u) = 0 by ring, Real.exp_zero]
      have hw_norm : ‖w₁ (s + u) - w₂ (s + u)‖ = Real.exp (lam * (s + u)) * ‖η (s + u)‖ := by
        dsimp only [η]
        have : w₁ (s + u) - w₂ (s + u) =
            Real.exp (lam * (s + u)) • (Real.exp (-lam * (s + u)) • (w₁ (s + u) - w₂ (s + u))) := by
          rw [smul_smul, hexp_inv, one_smul]
        conv_lhs => rw [this]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc ‖NormedSpace.exp ((-u) • A) (w₁ (s + u) - w₂ (s + u))‖
          ≤ K * Real.exp (lam * (-u)) * ‖w₁ (s + u) - w₂ (s + u)‖ :=
            hexp_bound (-u) (neg_nonpos.mpr hu) _
        _ = K * (Real.exp (lam * (-u)) * Real.exp (lam * (s + u))) * ‖η (s + u)‖ := by
            rw [hw_norm]; ring
        _ = K * Real.exp (lam * s) * ‖η (s + u)‖ := by
            rw [← Real.exp_add, show lam * (-u) + lam * (s + u) = lam * s by ring]
    have hψ_bound : ∀ u ≥ 0,
        ‖ψ u‖ ≤
          K * L * R * M_η * Real.exp (lam * z₀) * Real.exp (lam * s) * Real.exp (lam * u) := by
      intro u hu
      have hsu_ge : z₀ ≤ s + u := by linarith
      obtain ⟨hw1_u, hw2_u⟩ := hw_le_R (s + u) hsu_ge
      have hexp_su_le : Real.exp (lam * (s + u)) ≤ Real.exp (lam * z₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsu_ge hlam_neg.le)
      have hw1_δ : ‖w₁ (s + u)‖ ≤ δ₀ := by
        calc ‖w₁ (s + u)‖ ≤ R * Real.exp (lam * (s + u)) := hw1_u
          _ ≤ R * Real.exp (lam * z₀) := mul_le_mul_of_nonneg_left hexp_su_le hR_pos.le
          _ ≤ R * ε_max := mul_le_mul_of_nonneg_left hε_le hR_pos.le
          _ ≤ R * (δ₀ / R) := mul_le_mul_of_nonneg_left (min_le_left _ _) hR_pos.le
          _ = δ₀ := mul_div_cancel₀ _ hR_pos.ne'
      have hw2_δ : ‖w₂ (s + u)‖ ≤ δ₀ := by
        calc ‖w₂ (s + u)‖ ≤ R * Real.exp (lam * (s + u)) := hw2_u
          _ ≤ R * Real.exp (lam * z₀) := mul_le_mul_of_nonneg_left hexp_su_le hR_pos.le
          _ ≤ R * ε_max := mul_le_mul_of_nonneg_left hε_le hR_pos.le
          _ ≤ R * (δ₀ / R) := mul_le_mul_of_nonneg_left (min_le_left _ _) hR_pos.le
          _ = δ₀ := mul_div_cancel₀ _ hR_pos.ne'
      have hexp_inv : Real.exp (lam * (s + u)) * Real.exp (-lam * (s + u)) = 1 := by
        rw [← Real.exp_add, show lam * (s + u) + -lam * (s + u) = 0 by ring, Real.exp_zero]
      have hw_diff : ‖w₁ (s + u) - w₂ (s + u)‖ ≤ Real.exp (lam * (s + u)) * M_η := by
        have : w₁ (s + u) - w₂ (s + u) = Real.exp (lam * (s + u)) • η (s + u) := by
          dsimp only [η]; rw [smul_smul, hexp_inv, one_smul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hη_le_M (s + u) hsu_ge) (Real.exp_pos _).le
      have hN_diff : ‖N (w₁ (s + u)) - N (w₂ (s + u))‖ ≤
          L * (R * Real.exp (lam * (s + u))) * (Real.exp (lam * (s + u)) * M_η) :=
        (hN_lip _ _ hw1_δ hw2_δ).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (max_le hw1_u hw2_u) hL_pos.le)
            hw_diff (norm_nonneg _) (by positivity))
      dsimp only [ψ]
      have hexp_s_le : Real.exp (lam * s) ≤ Real.exp (lam * z₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs hlam_neg.le)
      calc ‖NormedSpace.exp ((-u) • A) (N (w₁ (s + u)) - N (w₂ (s + u)))‖
          ≤ K * Real.exp (lam * (-u)) * ‖N (w₁ (s + u)) - N (w₂ (s + u))‖ :=
            hexp_bound (-u) (neg_nonpos.mpr hu) _
        _ ≤ K * Real.exp (lam * (-u)) *
              (L * (R * Real.exp (lam * (s + u))) * (Real.exp (lam * (s + u)) * M_η)) := by
            gcongr
        _ = K * L * R * M_η * (Real.exp (lam * s) * Real.exp (lam * u)) *
              (Real.exp (lam * (-u)) * Real.exp (lam * (s + u))) := by
            rw [show lam * (s + u) = lam * s + lam * u by ring, Real.exp_add]; ring
        _ ≤ K * L * R * M_η * (Real.exp (lam * z₀) * Real.exp (lam * u)) *
              (Real.exp (lam * (-u)) * Real.exp (lam * (s + u))) := by
            gcongr
        _ = K * L * R * M_η * Real.exp (lam * z₀) * Real.exp (lam * s) * Real.exp (lam * u) := by
            have h1 : Real.exp (lam * (-u)) * Real.exp (lam * (s + u)) = Real.exp (lam * s) := by
              rw [← Real.exp_add, show lam * (-u) + lam * (s + u) = lam * s by ring]
            rw [h1]; ring
    let C_int : ℝ := K * L * R * M_η * Real.exp (lam * z₀) * Real.exp (lam * s)
    have hCint_nn : 0 ≤ C_int := by positivity
    let f_dom : ℝ → ℝ := fun u ↦ C_int * Real.exp (lam * u)
    have hf_dom_int : IntegrableOn f_dom (Ioi (0 : ℝ)) := by
      have hf_d : ∀ u : ℝ,
          HasDerivAt (fun t : ℝ ↦ C_int * lam⁻¹ * Real.exp (lam * t)) (f_dom u) u :=
        fun u ↦ by
          refine (((hasDerivAt_id' u).const_mul lam).exp.const_mul (C_int * lam⁻¹)).congr_deriv ?_
          dsimp [f_dom]; field_simp [hlam_neg.ne]
      have hf_lim : Tendsto (fun t : ℝ ↦ C_int * lam⁻¹ * Real.exp (lam * t)) atTop (𝓝 0) := by
        have hmul := Tendsto.const_mul_atTop_of_neg hlam_neg tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (C_int * lam⁻¹)
      exact integrableOn_Ioi_deriv_of_nonneg
        (hf_d 0).continuousAt.continuousWithinAt (fun u _ ↦ hf_d u)
        (fun u _ ↦ by dsimp [f_dom]; positivity) hf_lim
    have hf_dom_val : ∫ u in Ioi (0 : ℝ), f_dom u = C_int * (-lam)⁻¹ := by
      have hf_d : ∀ u : ℝ,
          HasDerivAt (fun t : ℝ ↦ C_int * lam⁻¹ * Real.exp (lam * t)) (f_dom u) u :=
        fun u ↦ by
          refine (((hasDerivAt_id' u).const_mul lam).exp.const_mul (C_int * lam⁻¹)).congr_deriv ?_
          dsimp [f_dom]; field_simp [hlam_neg.ne]
      have hf_lim : Tendsto (fun t : ℝ ↦ C_int * lam⁻¹ * Real.exp (lam * t)) atTop (𝓝 0) := by
        have hmul := Tendsto.const_mul_atTop_of_neg hlam_neg tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (C_int * lam⁻¹)
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hf_d u) hf_dom_int hf_lim]
      simp only [mul_zero, Real.exp_zero, mul_one, zero_sub]
      rw [inv_neg, mul_neg]
    have hψ_eq_deriv : deriv φ = ψ := funext fun u ↦ (hφ_deriv u).deriv
    have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi (0 : ℝ))) := by
      rw [← hψ_eq_deriv]; exact aestronglyMeasurable_deriv φ _
    have hψ_ae_bound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖ψ u‖ ≤ f_dom u :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hψ_bound u hu.out.le
    have hψ_int : IntegrableOn ψ (Ioi (0 : ℝ)) := hf_dom_int.mono' hψ_meas hψ_ae_bound
    have hint_eq : ∫ u in Ioi (0 : ℝ), ψ u = -(w₁ s - w₂ s) := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hφ_deriv u) hψ_int hφ_lim]
      simp [φ, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    have hnorm_le : ‖w₁ s - w₂ s‖ ≤ C_int * (-lam)⁻¹ := by
      calc ‖w₁ s - w₂ s‖ = ‖-(w₁ s - w₂ s)‖ := (norm_neg _).symm
        _ = ‖∫ u in Ioi (0 : ℝ), ψ u‖ := by rw [hint_eq]
        _ ≤ ∫ u in Ioi (0 : ℝ), f_dom u := norm_integral_le_of_norm_le hf_dom_int hψ_ae_bound
        _ = C_int * (-lam)⁻¹ := hf_dom_val
    have hexp_inv : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
      rw [← Real.exp_add, show -lam * s + lam * s = 0 by ring, Real.exp_zero]
    have hC2_le : K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹ ≤ 1 / 2 := by
      have h1 : Real.exp (lam * z₀) ≤ (-lam) / (2 * K * L * R) := hε_le.trans (min_le_right _ _)
      calc K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹
          ≤ K * L * R * ((-lam) / (2 * K * L * R)) * (-lam)⁻¹ := by gcongr
        _ = 1 / 2 := by field_simp [hK_pos.ne', hL_pos.ne', hR_pos.ne', hlam_neg.ne]
    dsimp only [η]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * s) * ‖w₁ s - w₂ s‖
        ≤ Real.exp (-lam * s) * (C_int * (-lam)⁻¹) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
      _ = (K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹) *
            (Real.exp (-lam * s) * Real.exp (lam * s)) * M_η := by
          dsimp only [C_int]; ring
      _ = (K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹) * M_η := by rw [hexp_inv, mul_one]
      _ ≤ (1 / 2) * M_η := mul_le_mul_of_nonneg_right hC2_le hM_nn
  have hM_le : M_η ≤ (1 / 2) * M_η := by
    refine csSup_le ⟨‖η z₀‖, ⟨z₀, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hcontr s hs
  have hM_zero : M_η = 0 := by linarith
  have hw_eq_ge : ∀ z ≥ z₀, ![U₁ z, V₁ z, W₁ z] = ![U₂ z, V₂ z, W₂ z] := by
    intro z hz
    have hη_zero : η z = 0 := norm_le_zero_iff.mp ((hη_le_M z hz).trans hM_zero.le)
    have hexp_inv : Real.exp (lam * z) * Real.exp (-lam * z) = 1 := by
      rw [← Real.exp_add, show lam * z + -lam * z = 0 by ring, Real.exp_zero]
    have hw_sub : w₁ z - w₂ z = 0 := by
      calc w₁ z - w₂ z = Real.exp (lam * z) • η z := by
            dsimp only [η]; rw [smul_smul, hexp_inv, one_smul]
        _ = 0 := by rw [hη_zero, smul_zero]
    have hw_eq : w₁ z = w₂ z := sub_eq_zero.mp hw_sub
    dsimp only [w₁, w₂] at hw_eq
    exact sub_left_injective hw_eq
  -- Extend uniqueness from `z₀` backward to all `z ≤ z₀` using `ODE.eqOn_Ici_of_contDiffOn_open`.
  let U_open : Set (Fin 3 → ℝ) := {p | p 1 < 1}
  have hU_open : IsOpen U_open := isOpen_lt (continuous_apply 1) continuous_const
  let v_back : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ -innerODEField p
  have hv_back_cd : ContDiffOn ℝ 1 v_back U_open := fun p hp ↦
    (contDiffAt_innerODEField 1 (ne_of_lt hp)).neg.contDiffWithinAt
  let γ₁ : ℝ → Fin 3 → ℝ := fun t ↦ ![U₁ (z₀ - t), V₁ (z₀ - t), W₁ (z₀ - t)]
  let γ₂ : ℝ → Fin 3 → ℝ := fun t ↦ ![U₂ (z₀ - t), V₂ (z₀ - t), W₂ (z₀ - t)]
  have hγ₁ : ∀ t ∈ Ici (0 : ℝ), γ₁ t ∈ U_open ∧ HasDerivWithinAt γ₁ (v_back (γ₁ t)) (Ici 0) t := by
    intro t _
    refine ⟨hV₁_lt (z₀ - t), ?_⟩
    have hc := (hd₁ (z₀ - t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).const_sub z₀)
    exact (hc.congr_deriv (by simp [v_back, γ₁, neg_smul])).hasDerivWithinAt
  have hγ₂ : ∀ t ∈ Ici (0 : ℝ), γ₂ t ∈ U_open ∧ HasDerivWithinAt γ₂ (v_back (γ₂ t)) (Ici 0) t := by
    intro t _
    refine ⟨hV₂_lt (z₀ - t), ?_⟩
    have hc := (hd₂ (z₀ - t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).const_sub z₀)
    exact (hc.congr_deriv (by simp [v_back, γ₂, neg_smul])).hasDerivWithinAt
  have hγ_eq : EqOn γ₁ γ₂ (Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open hU_open hv_back_cd hγ₁ hγ₂ (by
      dsimp only [γ₁, γ₂]; rw [sub_zero]; exact hw_eq_ge z₀ le_rfl)
  intro z
  rcases le_total z₀ z with hz | hz
  · exact hw_eq_ge z hz
  · have h := hγ_eq (sub_nonneg.mpr hz)
    dsimp only [γ₁, γ₂] at h
    rwa [sub_sub_cancel] at h

/-- **Universal translation invariance of `innerPrefactorAI` (`article.tex:441--446`)**:
for any `V_∞ ∈ (0, 1)`, any negative fast-mode amplitude `r₃ < 0`, and any global inner ODE
solution `(U_hat, V, W_hat)` on `ℝ` approaching `(0, V_∞, 0)` along `r₃ e^{Λ z} [Λ, V_∞/2, Λ²]^T`
as `z → +∞`, the backward (`z → -∞`) prefactor equals `innerPrefactorAI V_inf` identically,
independent of `r₃ < 0`. -/
theorem inner_branch_asymptotic_prefactor_eq {V_inf r₃ : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    (hr₃ : r₃ < 0) {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hasymp_top :
      (fun z ↦ ![U_hat z, V z, W_hat z] -
        (residentEquilibrium V_inf +
          r₃ • (Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf))) =o[atTop]
        fun z ↦ Real.exp (innerFastEigenvalue V_inf * z)) :
    (∃! z_I : ℝ, IsInnerBackwardAsymptotic (innerPrefactorAI V_inf) z_I U_hat) ∧
      ∀ A_I z_I : ℝ, IsInnerBackwardAsymptotic A_I z_I U_hat → A_I = innerPrefactorAI V_inf := by
  let lam := innerFastEigenvalue V_inf
  let E3 := innerFastEigenvector V_inf
  have hlam_lt : lam < -1 := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hlam_neg : lam < 0 := by linarith
  have hnr3_pos : 0 < -r₃ := neg_pos.mpr hr₃
  let τ : ℝ := Real.log (-r₃) / lam
  have hexp_τ : Real.exp (lam * τ) = -r₃ := by
    dsimp only [τ]
    rw [mul_div_cancel₀ _ hlam_neg.ne, Real.exp_log hnr3_pos]
  let U_sh : ℝ → ℝ := fun z ↦ U_hat (z - τ)
  let V_sh : ℝ → ℝ := fun z ↦ V (z - τ)
  let W_sh : ℝ → ℝ := fun z ↦ W_hat (z - τ)
  have hsol_sh : IsInnerODESolution U_sh V_sh W_sh := by
    simpa [U_sh, V_sh, W_sh, sub_eq_add_neg] using hsol.shift (-τ)
  have hasymp_sh : (fun z ↦ ![U_sh z, V_sh z, W_sh z] -
      (residentEquilibrium V_inf - Real.exp (lam * z) • E3)) =o[atTop]
      fun z ↦ Real.exp (lam * z) := by
    change (fun z ↦ ![U_hat z, V z, W_hat z] -
      (residentEquilibrium V_inf + r₃ • (Real.exp (lam * z) • E3))) =o[atTop]
      fun z ↦ Real.exp (lam * z) at hasymp_top
    have ht_top := (Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mp hasymp_top.norm_left
    refine Asymptotics.isLittleO_norm_left.mp
      ((Asymptotics.isLittleO_iff_tendsto'
        (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero _))).mpr ?_)
    have hcomp := (ht_top.comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -τ)))).const_mul (-r₃)⁻¹
    rw [mul_zero] at hcomp
    refine hcomp.congr fun z ↦ ?_
    have hexp_split : Real.exp (lam * (z - τ)) = Real.exp (lam * z) * (-r₃)⁻¹ := by
      have : lam * (z - τ) = lam * z + -(lam * τ) := by ring
      rw [this, Real.exp_add, Real.exp_neg, hexp_τ]
    have hsmul_eq :
        r₃ • (Real.exp (lam * (z - τ)) • E3) = -(Real.exp (lam * z) • E3) := by
      rw [hexp_split, smul_smul, ← neg_smul]
      congr 1
      field_simp [hr₃.ne]
    simp only [Function.comp_def, id_eq, ← sub_eq_add_neg, U_sh, V_sh, W_sh]
    rw [hsmul_eq, ← sub_eq_add_neg, hexp_split]
    field_simp [hr₃.ne, (Real.exp_pos (lam * z)).ne']
  have hvec_eq := innerFastBranch_unique_global hV0 hV1 hsol_sh
    (innerFastSolution_isInnerODESolution hV0 hV1) hasymp_sh
    (innerFastSolution_asymptotic_atTop hV0 hV1)
  have hU_eq : ∀ z : ℝ, U_hat z = innerFastSolutionU V_inf (z + τ) := fun z ↦ by
    have h0 := congrArg (fun p : Fin 3 → ℝ ↦ p 0) (hvec_eq (z + τ))
    dsimp only [U_sh] at h0
    rwa [add_sub_cancel_right] at h0
  have hU_asymp :
      IsInnerBackwardAsymptotic (innerPrefactorAI V_inf) (innerShiftZI V_inf - τ) U_hat := by
    simpa only [funext hU_eq] using (innerFastSolution_asymptotic_atBot hV0 hV1).shift τ
  have hAI_pos : 0 < innerPrefactorAI V_inf := innerPrefactorAI_pos hV0 hV1
  refine ⟨⟨innerShiftZI V_inf - τ, hU_asymp, fun z_I hz_I ↦ ?_⟩, fun A_I z_I hAz ↦ ?_⟩
  · exact (inner_asymptotic_constants_unique hAI_pos.ne' hU_asymp hz_I).2.symm
  · exact (inner_asymptotic_constants_unique hAI_pos.ne' hU_asymp hAz).1.symm

end CanonicalInnerBranch

/-! ### 4. Logarithmic Prefactor Limit Formula (`article.tex:443--446`) -/

section InnerEll

/-- Logarithmic prefactor diagnostic (`article.tex:443--446`):
`innerEll U_hat W_hat z = U_hat(z) / (U_hat(z) + W_hat(z)) + log |U_hat(z) + W_hat(z)|`. -/
def innerEll (U_hat W_hat : ℝ → ℝ) (z : ℝ) : ℝ :=
  U_hat z / (U_hat z + W_hat z) + Real.log |U_hat z + W_hat z|

theorem innerEll_def (U_hat W_hat : ℝ → ℝ) (z : ℝ) :
    innerEll U_hat W_hat z = U_hat z / (U_hat z + W_hat z) + Real.log |U_hat z + W_hat z| := by rfl

/-- **Logarithmic prefactor limit formula (`article.tex:443--446`)**:
along any physical fast-mode inner solution `(U_hat, V, W_hat)` with backward asymptotic constants
`(A_I, z_I)`, `innerEll U_hat W_hat z → log A_I` as `z → -∞`, independently of `z_I`. -/
theorem tendsto_innerEll_atBot {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hbnd : ∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0)
    (z_ref : ℝ) (hq : ∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0)
    {A_I z_I : ℝ} (hasymp : IsInnerBackwardAsymptotic A_I z_I U_hat) :
    Tendsto (innerEll U_hat W_hat) atBot (𝓝 (Real.log A_I)) := by
  obtain ⟨B_I, C_I, K_Q, K_U, z₃, hBI_pos, hKQ_nn, hKU_nn, hQ_err, hP_err, hasymp₁⟩ :=
    canonical_backward_asymptotic hV0 hV1 hsol hbnd z_ref hq
  let z₁ : ℝ := C_I / B_I
  let A₁ : ℝ := B_I * Real.exp (-z₁)
  have hA₁_pos : 0 < A₁ := mul_pos hBI_pos (Real.exp_pos _)
  have hAz₁ : A₁ * Real.exp z₁ = B_I := by
    dsimp only [A₁]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hBz₁ : B_I * z₁ = C_I := by dsimp only [z₁]; field_simp [hBI_pos.ne']
  obtain ⟨hA_eq, hz_eq⟩ := inner_asymptotic_constants_unique hA₁_pos.ne' hasymp₁ hasymp
  subst hA_eq hz_eq
  have hQ_lim : Tendsto (innerQ U_hat W_hat) atBot (𝓝 (-B_I)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hub : Tendsto (fun z : ℝ ↦ K_Q * Real.exp (2 * z)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot zero_lt_two tendsto_id)).const_mul K_Q
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
    filter_upwards [eventually_le_atBot z₃] with z hz
    rw [Real.norm_eq_abs, sub_neg_eq_add]
    exact hQ_err z hz
  have hnegQ_lim : Tendsto (fun z ↦ -innerQ U_hat W_hat z) atBot (𝓝 B_I) := by
    simpa only [neg_neg] using hQ_lim.neg
  have hlog_Q : Tendsto (fun z ↦ Real.log (-innerQ U_hat W_hat z)) atBot
      (𝓝 (Real.log A₁ + z₁)) := by
    have h1 : Tendsto (fun z ↦ Real.log (-innerQ U_hat W_hat z)) atBot (𝓝 (Real.log B_I)) :=
      (Real.continuousAt_log hBI_pos.ne').tendsto.comp hnegQ_lim
    rwa [← hAz₁, Real.log_mul hA₁_pos.ne' (Real.exp_ne_zero z₁), Real.log_exp] at h1
  have hnum_lim : Tendsto
      (fun z ↦ ((innerP U_hat z + B_I * z) - C_I) - (z - z₁) * (innerQ U_hat W_hat z + B_I))
      atBot (𝓝 0) := by
    have hP_lim : Tendsto (fun z ↦ (innerP U_hat z + B_I * z) - C_I) atBot (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hub : Tendsto (fun z : ℝ ↦ K_U * Real.exp (2 * z)) atBot (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atBot zero_lt_two tendsto_id)).const_mul K_U
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
      filter_upwards [eventually_le_atBot z₃] with z hz
      rw [Real.norm_eq_abs]
      exact hP_err z hz
    have hprod_lim : Tendsto (fun z ↦ (z - z₁) * (innerQ U_hat W_hat z + B_I)) atBot (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hub : Tendsto (fun z : ℝ ↦ K_Q * Real.exp z + |z₁| * K_Q * Real.exp (2 * z)) atBot
          (𝓝 0) := by
        have t1 := Real.tendsto_exp_atBot.const_mul K_Q
        have t2 := (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atBot zero_lt_two tendsto_id)).const_mul (|z₁| * K_Q)
        simpa using t1.add t2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
      filter_upwards [eventually_le_atBot (min z₃ 0)] with z hz
      have hz_z₃ : z ≤ z₃ := hz.trans (min_le_left _ _)
      have hz_0 : z ≤ 0 := hz.trans (min_le_right _ _)
      have hnegz_le : |z| ≤ Real.exp (-z) := by
        rw [abs_of_nonpos hz_0]
        linarith [Real.add_one_le_exp (-z)]
      have habs_sub : |z - z₁| ≤ Real.exp (-z) + |z₁| :=
        (abs_sub z z₁).trans (add_le_add_left hnegz_le |z₁|)
      rw [Real.norm_eq_abs, abs_mul]
      calc |z - z₁| * |innerQ U_hat W_hat z + B_I|
          ≤ (Real.exp (-z) + |z₁|) * (K_Q * Real.exp (2 * z)) :=
            mul_le_mul habs_sub (hQ_err z hz_z₃) (abs_nonneg _) (by positivity)
        _ = K_Q * (Real.exp (-z) * Real.exp (2 * z)) + |z₁| * K_Q * Real.exp (2 * z) := by ring
        _ = K_Q * Real.exp z + |z₁| * K_Q * Real.exp (2 * z) := by
            rw [← Real.exp_add]; congr 3; ring
    simpa only [sub_self] using hP_lim.sub hprod_lim
  have hquot_lim : Tendsto
      (fun z ↦ (((innerP U_hat z + B_I * z) - C_I) - (z - z₁) * (innerQ U_hat W_hat z + B_I)) /
        innerQ U_hat W_hat z) atBot (𝓝 0) := by
    have hq := hnum_lim.div hQ_lim (neg_ne_zero.mpr hBI_pos.ne')
    rwa [zero_div] at hq
  have hcomb : Tendsto
      (fun z ↦
        ((((innerP U_hat z + B_I * z) - C_I) - (z - z₁) * (innerQ U_hat W_hat z + B_I)) /
          innerQ U_hat W_hat z) - z₁ + Real.log (-innerQ U_hat W_hat z))
      atBot (𝓝 (Real.log A₁)) := by
    have hraw := (hquot_lim.sub (tendsto_const_nhds (x := z₁))).add hlog_Q
    rwa [show (0 : ℝ) - z₁ + (Real.log A₁ + z₁) = Real.log A₁ by ring] at hraw
  refine hcomb.congr' ?_
  filter_upwards [eventually_le_atBot z_ref] with z hz
  have hq_z := hq z hz
  have hVW : V z * W_hat z < 0 := mul_neg_of_pos_of_neg (hbnd z).2.1 (hbnd z).2.2.2
  have hUW_neg : U_hat z + W_hat z < 0 := by linarith
  have hUW_ne : U_hat z + W_hat z ≠ 0 := hUW_neg.ne
  have hQ_ne : innerQ U_hat W_hat z ≠ 0 := mul_ne_zero (Real.exp_ne_zero z) hUW_ne
  have hdiv_id :
      (((innerP U_hat z + B_I * z) - C_I) - (z - z₁) * (innerQ U_hat W_hat z + B_I)) /
        innerQ U_hat W_hat z =
      U_hat z / (U_hat z + W_hat z) - (z - z₁) := by
    have hnum_eq :
        ((innerP U_hat z + B_I * z) - C_I) - (z - z₁) * (innerQ U_hat W_hat z + B_I) =
        innerP U_hat z - (z - z₁) * innerQ U_hat W_hat z := by
      rw [← hBz₁]; ring
    rw [hnum_eq]
    dsimp only [innerP, innerQ]
    field_simp [hUW_ne, Real.exp_ne_zero z]
  have hlog_id : Real.log (-innerQ U_hat W_hat z) = z + Real.log |U_hat z + W_hat z| := by
    rw [abs_of_neg hUW_neg]
    have hneg_eq : -innerQ U_hat W_hat z = Real.exp z * (-(U_hat z + W_hat z)) := by
      dsimp only [innerQ]; ring
    rw [hneg_eq, Real.log_mul (Real.exp_ne_zero z) (neg_ne_zero.mpr hUW_ne), Real.log_exp]
  rw [hdiv_id, hlog_id, innerEll_def]
  ring

/-- Exponential form of the logarithmic prefactor limit formula (`article.tex:443--446`):
`exp (innerEll U_hat W_hat z) → A_I` as `z → -∞`. -/
theorem tendsto_exp_innerEll_atBot {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1)
    {U_hat V W_hat : ℝ → ℝ} (hsol : IsInnerODESolution U_hat V W_hat)
    (hbnd : ∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0)
    (z_ref : ℝ) (hq : ∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0)
    {A_I z_I : ℝ} (hasymp : IsInnerBackwardAsymptotic A_I z_I U_hat) :
    Tendsto (fun z ↦ Real.exp (innerEll U_hat W_hat z)) atBot (𝓝 A_I) := by
  have hAI_pos : 0 < A_I :=
    (inner_backward_asymptotic_properties hV0 hV1 hsol hbnd z_ref hq hasymp).1
  simpa only [Function.comp_def, Real.exp_log hAI_pos] using
    (Real.continuous_exp.tendsto (Real.log A_I)).comp
      (tendsto_innerEll_atBot hV0 hV1 hsol hbnd z_ref hq hasymp)

/-- Canonical logarithmic prefactor limit on `(innerFastSolutionU V_inf, innerFastSolutionW V_inf)`:
`innerEll (innerFastSolutionU V_inf) (innerFastSolutionW V_inf) z → log (innerPrefactorAI V_inf)`
as `z → -∞` for every `V_∞ ∈ (0, 1)`. -/
theorem tendsto_innerEll_innerFastSolution_atBot {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    Tendsto (innerEll (innerFastSolutionU V_inf) (innerFastSolutionW V_inf)) atBot
      (𝓝 (Real.log (innerPrefactorAI V_inf))) :=
  tendsto_innerEll_atBot hV0 hV1
    (innerFastSolution_isInnerODESolution hV0 hV1)
    (innerFastSolution_bounds hV0 hV1)
    (innerFastSolution_exists_barrier hV0 hV1).choose
    (innerFastSolution_exists_barrier hV0 hV1).choose_spec
    (innerFastSolution_asymptotic_atBot hV0 hV1)

/-- Canonical exponential prefactor limit on `(innerFastSolutionU V_inf, innerFastSolutionW V_inf)`:
`exp (innerEll (innerFastSolutionU V_inf) (innerFastSolutionW V_inf) z) → innerPrefactorAI V_inf`
as `z → -∞` for every `V_∞ ∈ (0, 1)`. -/
theorem tendsto_exp_innerEll_innerFastSolution_atBot {V_inf : ℝ}
    (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    Tendsto (fun z ↦ Real.exp (innerEll (innerFastSolutionU V_inf) (innerFastSolutionW V_inf) z))
      atBot (𝓝 (innerPrefactorAI V_inf)) :=
  tendsto_exp_innerEll_atBot hV0 hV1
    (innerFastSolution_isInnerODESolution hV0 hV1)
    (innerFastSolution_bounds hV0 hV1)
    (innerFastSolution_exists_barrier hV0 hV1).choose
    (innerFastSolution_exists_barrier hV0 hV1).choose_spec
    (innerFastSolution_asymptotic_atBot hV0 hV1)

end InnerEll

end Papers.arxiv_2411_12232


