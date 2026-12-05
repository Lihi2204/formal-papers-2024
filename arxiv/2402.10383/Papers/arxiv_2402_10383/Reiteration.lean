module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2402_10383.Foundations

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Interpolation.WeightedSequence
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Reiteration Theorems for Quaternionic Real Interpolation Spaces

This module formalizes the reiteration theory at the end of Section 2 of Colombo and Schlosser,
*Interpolation between domains of powers of operators in quaternionic Banach spaces*
(`arXiv:2402.10383v1`), under standard Lean axioms:

1. **Reiteration between intermediate spaces**: for a quaternionic interpolation couple $(X, Y)$
   embedded in a Hausdorff topological right $\mathbb{H}$-module $Z$, parameters
   $\theta_0, \theta_1, \theta \in (0, 1)$ with $\theta_0 \neq \theta_1$, $p \in [1, \infty]$,
   and right quaternionic Banach spaces $E_0 \in J_{\theta_0}(X, Y) \cap K_{\theta_0}(X, Y)$ and
   $E_1 \in J_{\theta_1}(X, Y) \cap K_{\theta_1}(X, Y)$, we construct the continuous right
   $\mathbb{H}$-linear isomorphism
   `(E₀, E₁)_{θ, p} ≃L[ℍᵐᵒᵖ] (X, Y)_{(1 - θ)θ₀ + θθ₁, p}`
   (`QuatCompatibleCouple.reiterateInterpEquiv`) preserving underlying elements in $X + Y$ and
   establishing two-sided norm equivalence.
2. **Reiteration along the real interpolation scale**: for right quaternionic Banach spaces
   $X, Y$, $\theta_0, \theta_1, \theta \in (0, 1)$ with $\theta_0 \neq \theta_1$, and
   $p_0, p_1, p \in [1, \infty]$, we form the couple `QuatCompatibleCouple.interpCouple` of
   $((X, Y)_{\theta_0, p_0}, (X, Y)_{\theta_1, p_1})$ inside $X + Y$ and deduce the continuous
   right $\mathbb{H}$-linear isomorphism
   `((X, Y)_{θ₀, p₀}, (X, Y)_{θ₁, p₁})_{θ, p} ≃L[ℍᵐᵒᵖ] (X, Y)_{(1 - θ)θ₀ + θθ₁, p}`
   (`QuatCompatibleCouple.interpScaleReiterateEquiv`) with two-sided norm equivalence.
3. **Counterexample for equal exponents $\theta_0 = \theta_1$**: we construct the infinite-
   dimensional weighted quaternionic $\ell^2$ couple `weightedQuatL2Couple` embedded in
   $\mathbb{N} \to \mathbb{H}$ and prove that at $\theta_0 = \theta_1 = \theta = 1/2$,
   $p_0 = p_1 = 1$, and $p = 2$, the reiterated space is strictly smaller than $(X, Y)_{1/2, 2}$.

## Main declarations

- `Papers.arxiv_2402_10383.QuatCompatibleCouple.reiterateInterpEquiv`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.toSum_reiterateInterpEquiv`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.range_reiterateInterp_eq`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.exists_norm_equiv_reiterateInterpEquiv`
- `Papers.arxiv_2402_10383.QuatCompatibleCouple.interpCouple`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.interpScaleReiterateEquiv`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.toSum_interpScaleReiterateEquiv`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.range_interpScaleReiterate_eq`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.exists_norm_equiv_interpScaleReiterateEquiv`,
  `Papers.arxiv_2402_10383.QuatCompatibleCouple.range_interpCouple_same_eq`
- `Papers.arxiv_2402_10383.weightedQuatL2Couple`,
  `Papers.arxiv_2402_10383.counterexample_corollary_2_12_theta_eq`,
  `Papers.arxiv_2402_10383.counterexample_theorem_2_11_theta_eq`,
  `Papers.arxiv_2402_10383.nonvacuity_reiteration_weightedQuatL2Couple`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10383v1`), Section 2
(`\label{sec_Interpolation_theory_of_quaternionic_Banach_spaces}`, lines 269–288):
- Theorem 2.11 (lines 271–280, with `hθne : θ₀ ≠ θ₁`): `reiterateInterpEquiv`,
  `toSum_reiterateInterpEquiv`, `sumSpaceEmbed_toSum_reiterateInterpEquiv_symm`,
  `range_reiterateInterp_eq`, `exists_norm_equiv_reiterateInterpEquiv`.
- Corollary 2.12 (lines 282–287, with `hθne : θ₀ ≠ θ₁`): `interpCouple`,
  `interpCouple_realCouple`, `interpCouple_embed₀`, `interpCouple_embed₁`,
  `interpScaleReiterateEquiv`, `toSum_interpScaleReiterateEquiv`,
  `sumSpaceEmbed_toSum_interpScaleReiterateEquiv_symm`, `range_interpScaleReiterate_eq`,
  `exists_norm_equiv_interpScaleReiterateEquiv`.
- Counterexample anchors for `θ₀ = θ₁` (`README.md#formalization-notes`) and intended-domain
  non-vacuity: `range_interpCouple_same_eq`, `weightedQuatL2Couple`,
  `weightedQuatL2Couple_realCouple`, `weightedQuatL2Couple_embed₀_apply`,
  `weightedQuatL2Couple_embed₁_apply`, `counterexample_corollary_2_12_theta_eq`,
  `counterexample_theorem_2_11_theta_eq`, `nonvacuity_reiteration_weightedQuatL2Couple`.

## Formalization Notes

In `main.tex` (`arXiv:2402.10383v1`), Theorem 2.11 (lines 271–280)
and Corollary 2.12 (lines 282–287) state the reiteration identity
$(E_0, E_1)_{\theta, p} = (X, Y)_{(1 - \theta)\theta_0 + \theta\theta_1, p}$ (and its
specialization to $E_i = (X, Y)_{\theta_i, p_i}$) for arbitrary $\theta_0, \theta_1, \theta \in
(0, 1)$ without requiring $\theta_0 \neq \theta_1$ (a hypothesis explicitly present in the cited
reference A. Lunardi, *Interpolation Theory*, Theorem 1.3.5 and Corollary 1.3.6). When
$\theta_0 = \theta_1$, the secondary exponent does not re-interpolate to $p$: for instance,
`range_interpCouple_same_eq` shows that $((X, Y)_{\theta_0, p_0}, (X, Y)_{\theta_0, p_0})_{\theta,
p}$ coincides in $X + Y$ with $(X, Y)_{\theta_0, p_0}$. On the infinite-dimensional right
quaternionic Banach couple `weightedQuatL2Couple` ($\ell^2(\mathbb{N}; \mathbb{H})$ and
$\ell^2_1(\mathbb{N}; \mathbb{H})$ embedded in $\mathbb{N} \to \mathbb{H}$), taking
$\theta_0 = \theta_1 = \theta = 1/2$, $p_0 = p_1 = 1$, and $p = 2$ yields a strict inclusion
$((X, Y)_{1/2, 1}, (X, Y)_{1/2, 1})_{1/2, 2} \subsetneq (X, Y)_{1/2, 2}$ in $X + Y$ (witnessed by
$a_j = 2^{-j/2}(j + 1)^{-1}$, formalized in `counterexample_corollary_2_12_theta_eq` and
`counterexample_theorem_2_11_theta_eq`). Including `hθne : θ₀ ≠ θ₁` restores full validity,
matching the distinct-exponent regime where reiteration is applied in Section 3 of the paper.
-/

public noncomputable section

open MeasureTheory Set
open scoped Quaternion RightActions ENNReal Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

private theorem exists_pos_norm_bounds_of_cle {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [Module ℍᵐᵒᵖ A] [IsScalarTower ℝ ℍᵐᵒᵖ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Module ℍᵐᵒᵖ B] [IsScalarTower ℝ ℍᵐᵒᵖ B]
    (e : A ≃L[ℍᵐᵒᵖ] B) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ w : A, c₁ * ‖w‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ c₂ * ‖w‖ := by
  let f : A →L[ℝ] B := toRealCLM e.toContinuousLinearMap
  let g : B →L[ℝ] A := toRealCLM e.symm.toContinuousLinearMap
  refine ⟨(‖g‖ + 1)⁻¹, by positivity, ‖f‖ + 1, by positivity, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc ‖w‖ = ‖g (e w)‖ := by change ‖w‖ = ‖e.symm (e w)‖; rw [e.symm_apply_apply]
      _ ≤ ‖g‖ * ‖e w‖ := g.le_opNorm (e w)
      _ ≤ (‖g‖ + 1) * ‖e w‖ := by nlinarith [norm_nonneg (e w)]
  · calc ‖e w‖ = ‖f w‖ := rfl
      _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
      _ ≤ (‖f‖ + 1) * ‖w‖ := by nlinarith [norm_nonneg w]

namespace QuatCompatibleCouple

/-! ### 1. Reiteration for Intermediate Spaces in $J_{\theta_i}(X, Y) \cap K_{\theta_i}(X, Y)$ -/

section Reiteration

variable {X Y Z E₀ E₁ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y] [NormSMulClass ℍᵐᵒᵖ Y]
  [IsScalarTower ℝ ℍᵐᵒᵖ Y]
  [AddCommGroup Z] [Module ℝ Z] [Module ℍᵐᵒᵖ Z] [IsScalarTower ℝ ℍᵐᵒᵖ Z]
  [TopologicalSpace Z] [ContinuousAdd Z] [T2Space Z]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [Module ℍᵐᵒᵖ E₀] [NormSMulClass ℍᵐᵒᵖ E₀]
  [IsScalarTower ℝ ℍᵐᵒᵖ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Module ℍᵐᵒᵖ E₁] [NormSMulClass ℍᵐᵒᵖ E₁]
  [IsScalarTower ℝ ℍᵐᵒᵖ E₁] [CompleteSpace E₁]
  (C : QuatCompatibleCouple X Y Z) (D : QuatCompatibleCouple E₀ E₁ C.SumSpace)

private theorem isClassC_realCouple_of_inClassJK {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {j : C.InterSpace →L[ℍᵐᵒᵖ] E} {ι : E →L[ℍᵐᵒᵖ] C.SumSpace}
    (h : C.InClassJ θ j ι ∧ C.InClassK θ j ι) :
    C.realCouple.IsClassC θ (toRealCLM ι) := by
  have hInt : C.IsQuatIntermediate j ι := (C.inClassJ_iff.mp h.1).1
  rw [TauCeti.CompatibleCouple.isClassC_iff]
  exact ⟨(C.inClassK_iff_isClassCK hInt).mp h.2, (C.inClassJ_iff_isClassCJ hθ hInt).mp h.1⟩

/-- **Reiteration isomorphism for quaternionic intermediate spaces.** For a quaternionic
interpolation couple `C` of right normed spaces in a Hausdorff topological right `ℍ`-module `Z`,
parameters `θ₀, θ₁, θ ∈ (0, 1)` with `θ₀ ≠ θ₁`, `p ∈ [1, ∞]`, and right quaternionic Banach spaces
`E₀ ∈ J_{θ₀}(X, Y) ∩ K_{θ₀}(X, Y)` and `E₁ ∈ J_{θ₁}(X, Y) ∩ K_{θ₁}(X, Y)` forming a couple `D`
in `C.SumSpace`, `(E₀, E₁)_{θ, p}` is isomorphic as a topological right `ℍ`-module to
`(X, Y)_{(1 - θ)θ₀ + θθ₁, p}` with equivalent norms. -/
def reiterateInterpEquiv {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {j₀ : C.InterSpace →L[ℍᵐᵒᵖ] E₀} {j₁ : C.InterSpace →L[ℍᵐᵒᵖ] E₁}
    (hE₀ : C.InClassJ θ₀ j₀ D.embed₀ ∧ C.InClassK θ₀ j₀ D.embed₀)
    (hE₁ : C.InClassJ θ₁ j₁ D.embed₁ ∧ C.InClassK θ₁ j₁ D.embed₁) :
    D.InterpSpace θ p ≃L[ℍᵐᵒᵖ] C.InterpSpace ((1 - θ) * θ₀ + θ * θ₁) p :=
  let hC₀ : C.realCouple.IsClassC θ₀ D.realCouple.embed₀ := by
    have he₀ : toRealCLM D.embed₀ = D.realCouple.embed₀ := by ext x; simp
    exact he₀ ▸ C.isClassC_realCouple_of_inClassJK hθ₀ hE₀
  let hC₁ : C.realCouple.IsClassC θ₁ D.realCouple.embed₁ := by
    have he₁ : toRealCLM D.embed₁ = D.realCouple.embed₁ := by ext y; simp
    exact he₁ ▸ C.isClassC_realCouple_of_inClassJK hθ₁ hE₁
  let eReal : D.InterpSpace θ p ≃L[ℝ] C.InterpSpace ((1 - θ) * θ₀ + θ * θ₁) p :=
    TauCeti.CompatibleCouple.reiterateEquivOfClassC C.realCouple D.realCouple
      (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hθ hC₀ hC₁
  mkQuatCLE (X := D.InterpSpace θ p) (Y := C.InterpSpace ((1 - θ) * θ₀ + θ * θ₁) p) eReal (by
    intro w s
    refine C.toSum_injective ((1 - θ) * θ₀ + θ * θ₁) p ?_
    rw [toSum_apply, toSum_apply, C.toSumₗ_op_smul]
    change TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (eReal (w <• s)) =
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (eReal w)) <• s
    rw [TauCeti.CompatibleCouple.toSumₗ_reiterateEquivOfClassC,
      TauCeti.CompatibleCouple.toSumₗ_reiterateEquivOfClassC,
      ← D.toSum_apply, ← D.toSum_apply]
    change D.sumSpaceEmbed (D.toSum θ p (w <• s)) = (D.sumSpaceEmbed (D.toSum θ p w)) <• s
    rw [(D.toSum θ p).map_smul, D.sumSpaceEmbed.map_smul])

/-- `reiterateInterpEquiv` commutes with the canonical inclusions into `C.SumSpace`. -/
@[simp, grind =]
theorem toSum_reiterateInterpEquiv {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {j₀ : C.InterSpace →L[ℍᵐᵒᵖ] E₀} {j₁ : C.InterSpace →L[ℍᵐᵒᵖ] E₁}
    (hE₀ : C.InClassJ θ₀ j₀ D.embed₀ ∧ C.InClassK θ₀ j₀ D.embed₀)
    (hE₁ : C.InClassJ θ₁ j₁ D.embed₁ ∧ C.InClassK θ₁ j₁ D.embed₁)
    (w : D.InterpSpace θ p) :
    C.toSum ((1 - θ) * θ₀ + θ * θ₁) p (C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁ w) =
      D.sumSpaceEmbed (D.toSum θ p w) := by
  rw [toSum_apply, reiterateInterpEquiv, mkQuatCLE_apply,
    TauCeti.CompatibleCouple.toSumₗ_reiterateEquivOfClassC, ← D.toSum_apply]
  rfl

/-- `(reiterateInterpEquiv ...).symm` lifts elements of `(X, Y)_{(1 - θ)θ₀ + θθ₁, p}` across
`D.sumSpaceEmbed ∘ D.toSum θ p`. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSum_reiterateInterpEquiv_symm {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1)
    (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {j₀ : C.InterSpace →L[ℍᵐᵒᵖ] E₀} {j₁ : C.InterSpace →L[ℍᵐᵒᵖ] E₁}
    (hE₀ : C.InClassJ θ₀ j₀ D.embed₀ ∧ C.InClassK θ₀ j₀ D.embed₀)
    (hE₁ : C.InClassJ θ₁ j₁ D.embed₁ ∧ C.InClassK θ₁ j₁ D.embed₁)
    (u : C.InterpSpace ((1 - θ) * θ₀ + θ * θ₁) p) :
    D.sumSpaceEmbed (D.toSum θ p
      ((C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁).symm u)) =
      C.toSum ((1 - θ) * θ₀ + θ * θ₁) p u := by
  rw [← C.toSum_reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Set equality in `X + Y` between `(E₀, E₁)_{θ, p}` and `(X, Y)_{(1 - θ)θ₀ + θθ₁, p}` for
`θ₀ ≠ θ₁`. -/
theorem range_reiterateInterp_eq {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {j₀ : C.InterSpace →L[ℍᵐᵒᵖ] E₀} {j₁ : C.InterSpace →L[ℍᵐᵒᵖ] E₁}
    (hE₀ : C.InClassJ θ₀ j₀ D.embed₀ ∧ C.InClassK θ₀ j₀ D.embed₀)
    (hE₁ : C.InClassJ θ₁ j₁ D.embed₁ ∧ C.InClassK θ₁ j₁ D.embed₁) :
    Set.range (D.sumSpaceEmbed ∘ D.toSum θ p) =
      Set.range (C.toSum ((1 - θ) * θ₀ + θ * θ₁) p) := by
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁ w,
      C.toSum_reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁ w⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁).symm v,
      C.sumSpaceEmbed_toSum_reiterateInterpEquiv_symm D hθ₀ hθ₁ hθne hθ p hE₀ hE₁ v⟩

/-- Two-sided norm equivalence between `(E₀, E₁)_{θ, p}` and `(X, Y)_{(1 - θ)θ₀ + θθ₁, p}`. -/
theorem exists_norm_equiv_reiterateInterpEquiv {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1)
    (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {j₀ : C.InterSpace →L[ℍᵐᵒᵖ] E₀} {j₁ : C.InterSpace →L[ℍᵐᵒᵖ] E₁}
    (hE₀ : C.InClassJ θ₀ j₀ D.embed₀ ∧ C.InClassK θ₀ j₀ D.embed₀)
    (hE₁ : C.InClassJ θ₁ j₁ D.embed₁ ∧ C.InClassK θ₁ j₁ D.embed₁) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ w : D.InterpSpace θ p,
      c₁ * ‖w‖ ≤ ‖C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁ w‖ ∧
      ‖C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁ w‖ ≤ c₂ * ‖w‖ :=
  exists_pos_norm_bounds_of_cle (C.reiterateInterpEquiv D hθ₀ hθ₁ hθne hθ p hE₀ hE₁)

end Reiteration

/-! ### 2. Reiteration Along the Quaternionic Real Interpolation Scale -/

section RealScale

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [NormSMulClass ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module ℍᵐᵒᵖ Y] [NormSMulClass ℍᵐᵒᵖ Y]
  [IsScalarTower ℝ ℍᵐᵒᵖ Y]
  [AddCommGroup Z] [Module ℝ Z] [Module ℍᵐᵒᵖ Z] [IsScalarTower ℝ ℍᵐᵒᵖ Z]
  [TopologicalSpace Z] [ContinuousAdd Z] [T2Space Z]
  (C : QuatCompatibleCouple X Y Z)

/-- The quaternionic compatible couple `((X, Y)_{θ₀, p₀}, (X, Y)_{θ₁, p₁})` embedded in `X + Y`
via `C.toSum θ₀ p₀` and `C.toSum θ₁ p₁`. -/
@[expose]
def interpCouple (θ₀ θ₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] :
    QuatCompatibleCouple (C.InterpSpace θ₀ p₀) (C.InterpSpace θ₁ p₁) C.SumSpace where
  realCouple := C.realCouple.kMethodCouple θ₀ θ₁ p₀ p₁
  embed₀_op_smul u s := by
    rw [TauCeti.CompatibleCouple.kMethodCouple_embed₀,
      TauCeti.CompatibleCouple.KMethodSpace.toSum_apply,
      TauCeti.CompatibleCouple.KMethodSpace.toSum_apply, ← C.toSum_apply, ← C.toSum_apply]
    exact (C.toSum θ₀ p₀).map_smul (MulOpposite.op s) u
  embed₁_op_smul u s := by
    rw [TauCeti.CompatibleCouple.kMethodCouple_embed₁,
      TauCeti.CompatibleCouple.KMethodSpace.toSum_apply,
      TauCeti.CompatibleCouple.KMethodSpace.toSum_apply, ← C.toSum_apply, ← C.toSum_apply]
    exact (C.toSum θ₁ p₁).map_smul (MulOpposite.op s) u

/-- The underlying `ℝ`-couple of `C.interpCouple θ₀ θ₁ p₀ p₁` is `C.realCouple.kMethodCouple`. -/
@[simp, grind =]
theorem interpCouple_realCouple (θ₀ θ₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] :
    (C.interpCouple θ₀ θ₁ p₀ p₁).realCouple = C.realCouple.kMethodCouple θ₀ θ₁ p₀ p₁ := rfl

/-- First endpoint embedding of `C.interpCouple θ₀ θ₁ p₀ p₁`. -/
@[simp, grind =]
theorem interpCouple_embed₀ (θ₀ θ₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] :
    (C.interpCouple θ₀ θ₁ p₀ p₁).embed₀ = C.toSum θ₀ p₀ := by
  ext u
  rw [embed₀_apply, interpCouple_realCouple, TauCeti.CompatibleCouple.kMethodCouple_embed₀,
    toSum_apply, TauCeti.CompatibleCouple.KMethodSpace.toSum_apply]

/-- Second endpoint embedding of `C.interpCouple θ₀ θ₁ p₀ p₁`. -/
@[simp, grind =]
theorem interpCouple_embed₁ (θ₀ θ₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] :
    (C.interpCouple θ₀ θ₁ p₀ p₁).embed₁ = C.toSum θ₁ p₁ := by
  ext u
  rw [embed₁_apply, interpCouple_realCouple, TauCeti.CompatibleCouple.kMethodCouple_embed₁,
    toSum_apply, TauCeti.CompatibleCouple.KMethodSpace.toSum_apply]

/-- **Reiteration isomorphism for the quaternionic real interpolation scale.** For a couple `C` of
right quaternionic Banach spaces in `Z`, `θ₀, θ₁, θ ∈ (0, 1)` with `θ₀ ≠ θ₁`, and
`p₀, p₁, p ∈ [1, ∞]`, `((X, Y)_{θ₀, p₀}, (X, Y)_{θ₁, p₁})_{θ, p}` is isomorphic as a topological
right `ℍ`-module to `(X, Y)_{(1 - θ)θ₀ + θθ₁, p}` with equivalent norms. -/
def interpScaleReiterateEquiv [CompleteSpace X] [CompleteSpace Y]
    {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hθ : θ ∈ Ioo 0 1) (p₀ p₁ p : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] :
    (C.interpCouple θ₀ θ₁ p₀ p₁).InterpSpace θ p ≃L[ℍᵐᵒᵖ]
      C.InterpSpace ((1 - θ) * θ₀ + θ * θ₁) p :=
  C.reiterateInterpEquiv (C.interpCouple θ₀ θ₁ p₀ p₁) hθ₀ hθ₁ hθne hθ p
    (by simpa only [interpCouple_embed₀] using C.interpSpace_inClassJ_and_inClassK hθ₀ p₀)
    (by simpa only [interpCouple_embed₁] using C.interpSpace_inClassJ_and_inClassK hθ₁ p₁)

/-- `interpScaleReiterateEquiv` commutes with the canonical inclusions into `C.SumSpace`. -/
@[simp, grind =]
theorem toSum_interpScaleReiterateEquiv [CompleteSpace X] [CompleteSpace Y]
    {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hθ : θ ∈ Ioo 0 1) (p₀ p₁ p : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    (w : (C.interpCouple θ₀ θ₁ p₀ p₁).InterpSpace θ p) :
    C.toSum ((1 - θ) * θ₀ + θ * θ₁) p (C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ p₀ p₁ p w) =
      (C.interpCouple θ₀ θ₁ p₀ p₁).sumSpaceEmbed ((C.interpCouple θ₀ θ₁ p₀ p₁).toSum θ p w) :=
  C.toSum_reiterateInterpEquiv (C.interpCouple θ₀ θ₁ p₀ p₁) hθ₀ hθ₁ hθne hθ p _ _ w

/-- `(interpScaleReiterateEquiv ...).symm` lifts elements of `(X, Y)_{(1 - θ)θ₀ + θθ₁, p}` across
`sumSpaceEmbed ∘ toSum θ p`. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSum_interpScaleReiterateEquiv_symm [CompleteSpace X] [CompleteSpace Y]
    {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hθ : θ ∈ Ioo 0 1) (p₀ p₁ p : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    (u : C.InterpSpace ((1 - θ) * θ₀ + θ * θ₁) p) :
    (C.interpCouple θ₀ θ₁ p₀ p₁).sumSpaceEmbed
      ((C.interpCouple θ₀ θ₁ p₀ p₁).toSum θ p
        ((C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ p₀ p₁ p).symm u)) =
      C.toSum ((1 - θ) * θ₀ + θ * θ₁) p u :=
  C.sumSpaceEmbed_toSum_reiterateInterpEquiv_symm (C.interpCouple θ₀ θ₁ p₀ p₁)
    hθ₀ hθ₁ hθne hθ p _ _ u

/-- Set equality in `X + Y` between `((X, Y)_{θ₀, p₀}, (X, Y)_{θ₁, p₁})_{θ, p}` and
`(X, Y)_{(1 - θ)θ₀ + θθ₁, p}` for `θ₀ ≠ θ₁`. -/
theorem range_interpScaleReiterate_eq [CompleteSpace X] [CompleteSpace Y]
    {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hθ : θ ∈ Ioo 0 1) (p₀ p₁ p : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] :
    Set.range ((C.interpCouple θ₀ θ₁ p₀ p₁).sumSpaceEmbed ∘
        (C.interpCouple θ₀ θ₁ p₀ p₁).toSum θ p) =
      Set.range (C.toSum ((1 - θ) * θ₀ + θ * θ₁) p) :=
  C.range_reiterateInterp_eq (C.interpCouple θ₀ θ₁ p₀ p₁) hθ₀ hθ₁ hθne hθ p
    (by simpa only [interpCouple_embed₀] using C.interpSpace_inClassJ_and_inClassK hθ₀ p₀)
    (by simpa only [interpCouple_embed₁] using C.interpSpace_inClassJ_and_inClassK hθ₁ p₁)

/-- Two-sided norm equivalence for the reiterated real interpolation scale (`θ₀ ≠ θ₁`). -/
theorem exists_norm_equiv_interpScaleReiterateEquiv [CompleteSpace X] [CompleteSpace Y]
    {θ₀ θ₁ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hθ : θ ∈ Ioo 0 1) (p₀ p₁ p : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ w : (C.interpCouple θ₀ θ₁ p₀ p₁).InterpSpace θ p,
      c₁ * ‖w‖ ≤ ‖C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ p₀ p₁ p w‖ ∧
      ‖C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ p₀ p₁ p w‖ ≤ c₂ * ‖w‖ :=
  exists_pos_norm_bounds_of_cle (C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ p₀ p₁ p)

/-- **Diagonal collapse along the real interpolation scale**: when both endpoints coincide at
`(X, Y)_{θ₀, p₀}`, the image of `((X, Y)_{θ₀, p₀}, (X, Y)_{θ₀, p₀})_{θ, p}` in `X + Y` equals
`(X, Y)_{θ₀, p₀}` rather than `(X, Y)_{θ₀, p}`. -/
theorem range_interpCouple_same_eq (θ₀ : ℝ) (p₀ p : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p)]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Set.range ((C.interpCouple θ₀ θ₀ p₀ p₀).sumSpaceEmbed ∘
        (C.interpCouple θ₀ θ₀ p₀ p₀).toSum θ p) =
      Set.range (C.toSum θ₀ p₀) := by
  set D := C.interpCouple θ₀ θ₀ p₀ p₀
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨a, b, hab⟩ := D.realCouple.exists_fstToSum_add_sndToSum_eq (D.toSum θ p w)
    refine ⟨a + b, ?_⟩
    change (C.toSum θ₀ p₀) (a + b) = D.sumSpaceEmbed (D.toSum θ p w)
    rw [← hab, ← D.fstToSum_apply, ← D.sndToSum_apply, D.sumSpaceEmbed.map_add,
      D.sumSpaceEmbed_fstToSum, D.sumSpaceEmbed_sndToSum,
      C.interpCouple_embed₀, C.interpCouple_embed₁, (C.toSum θ₀ p₀).map_add]
  · rintro ⟨x, rfl⟩
    have hx_mem : (x, x) ∈ D.realCouple.inter := by
      rw [TauCeti.CompatibleCouple.mem_inter_iff]
      change D.embed₀ x = D.embed₁ x
      rw [C.interpCouple_embed₀, C.interpCouple_embed₁]
    refine ⟨D.ofInter θ p hθ ⟨(x, x), hx_mem⟩, ?_⟩
    change D.sumSpaceEmbed (D.toSum θ p (D.ofInter θ p hθ ⟨(x, x), hx_mem⟩)) = C.toSum θ₀ p₀ x
    rw [D.toSum_ofInter hθ, D.sumSpaceEmbed_fstToSum, D.interFst_apply, C.interpCouple_embed₀]

end RealScale

end QuatCompatibleCouple

/-! ### 3. Counterexample for $\theta_0 = \theta_1$ on Weighted Quaternionic $\ell^2$ -/

/-- Weighted quaternionic sequence couple $(\ell^2(\mathbb{N}; \mathbb{H}),
\ell^2_1(\mathbb{N}; \mathbb{H}))$ of infinite-dimensional right quaternionic Banach spaces
embedded into the Hausdorff topological right $\mathbb{H}$-module $\mathbb{N} \to \mathbb{H}$ via
`x ↦ (x j)_j` and `y ↦ (2 ^ (-j) • y j)_j`. -/
@[expose]
def weightedQuatL2Couple :
    QuatCompatibleCouple (lp (fun _ : ℕ ↦ ℍ) 2) (lp (fun _ : ℕ ↦ ℍ) 2) (ℕ → ℍ) where
  realCouple := TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1
  embed₀_op_smul x s := by
    funext j
    change (TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1).embed₀ (x <• s) j =
      ((TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1).embed₀ x j) <• s
    rw [TauCeti.CompatibleCouple.weightedLp_embed₀_apply,
      TauCeti.CompatibleCouple.weightedLp_embed₀_apply, lp.coeFn_smul, Pi.smul_apply]
    exact smul_comm _ _ _
  embed₁_op_smul y s := by
    funext j
    change (TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1).embed₁ (y <• s) j =
      ((TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1).embed₁ y j) <• s
    rw [TauCeti.CompatibleCouple.weightedLp_embed₁_apply,
      TauCeti.CompatibleCouple.weightedLp_embed₁_apply, lp.coeFn_smul, Pi.smul_apply]
    exact smul_comm _ _ _

/-- Underlying `ℝ`-couple of `weightedQuatL2Couple`. -/
@[simp, grind =]
theorem weightedQuatL2Couple_realCouple :
    weightedQuatL2Couple.realCouple = TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1 := rfl

/-- First embedding of `weightedQuatL2Couple`: `embed₀ x j = x j`. -/
@[simp, grind =]
theorem weightedQuatL2Couple_embed₀_apply (x : lp (fun _ : ℕ ↦ ℍ) 2) (j : ℕ) :
    weightedQuatL2Couple.embed₀ x j = x j := by
  rw [QuatCompatibleCouple.embed₀_apply, weightedQuatL2Couple_realCouple,
    TauCeti.CompatibleCouple.weightedLp_embed₀_apply]
  simp

/-- Second embedding of `weightedQuatL2Couple`: `embed₁ y j = (2 ^ (-j)) • y j`. -/
@[simp, grind =]
theorem weightedQuatL2Couple_embed₁_apply (y : lp (fun _ : ℕ ↦ ℍ) 2) (j : ℕ) :
    weightedQuatL2Couple.embed₁ y j = ((2 : ℝ) ^ (-(j : ℝ))) • y j := by
  rw [QuatCompatibleCouple.embed₁_apply, weightedQuatL2Couple_realCouple,
    TauCeti.CompatibleCouple.weightedLp_embed₁_apply]
  simp [Real.rpow_neg two_pos.le]

private def counterexampleSeq : ℕ → ℍ :=
  fun j ↦ ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (j : ℝ))) * ((j : ℝ) + 1)⁻¹) • (1 : ℍ)

private def harmonicQuatSeq : ℕ → ℍ :=
  fun j ↦ ((j : ℝ) + 1)⁻¹ • (1 : ℍ)

private theorem weighted_counterexampleSeq_eq :
    (fun j : ℕ ↦ ((2 : ℝ) ^ (((1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1) * (j : ℝ))) •
      counterexampleSeq j) = harmonicQuatSeq := by
  funext j
  dsimp only [counterexampleSeq, harmonicQuatSeq]
  rw [smul_smul]
  congr 1
  have hpow : (2 : ℝ) ^ (((1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1) * (j : ℝ)) *
      (2 : ℝ) ^ (-((1 / 2 : ℝ) * (j : ℝ))) = 1 := by
    rw [← Real.rpow_add two_pos]
    have hexp : ((1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1) * (j : ℝ) +
        -((1 / 2 : ℝ) * (j : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [← mul_assoc, hpow, one_mul]

private theorem norm_harmonicQuatSeq (j : ℕ) : ‖harmonicQuatSeq j‖ = ((j : ℝ) + 1)⁻¹ := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  rw [harmonicQuatSeq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hj.le), norm_one, mul_one]

private theorem memℓp_harmonicQuatSeq_two : Memℓp harmonicQuatSeq 2 := by
  refine memℓp_gen (p := 2) ?_
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  have hshift : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hsum
  refine hshift.congr fun j ↦ ?_
  rw [norm_harmonicQuatSeq, ENNReal.toReal_ofNat, Real.rpow_two, inv_pow,
    Nat.cast_add, Nat.cast_one]

private theorem not_memℓp_harmonicQuatSeq_one : ¬ Memℓp harmonicQuatSeq 1 := by
  intro h
  have hsum := h.summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  have hshift : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)⁻¹) :=
    hsum.congr fun j ↦ by
      rw [norm_harmonicQuatSeq, ENNReal.toReal_one, Real.rpow_one, Nat.cast_add, Nat.cast_one]
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp hshift)

private theorem exists_sumSpace_mem_two_not_mem_one :
    ∃ u : weightedQuatL2Couple.SumSpace,
      weightedQuatL2Couple.sumSpaceEmbed u = counterexampleSeq ∧
      u ∈ Set.range (weightedQuatL2Couple.toSum
        ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) ∧
      u ∉ Set.range (weightedQuatL2Couple.toSum (1 / 2) 1) := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have heLp : eLpNorm (fun j : ℕ ↦
      (RCLike.ofReal ((2 : ℝ) ^ (((1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1) * (j : ℝ))) : ℝ) •
        counterexampleSeq j) 2 Measure.count < ∞ := by
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [weighted_counterexampleSeq_eq]
    exact (MeasureTheory.memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mp memℓp_harmonicQuatSeq_two
  obtain ⟨u, hu_eq⟩ := TauCeti.CompatibleCouple.mem_range_sumSpaceEmbed_weightedLp
    (𝕜 := ℝ) (A := ℍ) (q₀ := 2) (q₁ := 2) zero_ne_one hθ two_ne_zero heLp
  have hθ_comb : (1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2 := by norm_num
  have hu_k2 : u ∈ weightedQuatL2Couple.realCouple.kMethod (1 / 2) 2 := by
    change u ∈ (TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1).kMethod (1 / 2) 2
    rw [TauCeti.CompatibleCouple.mem_kMethod_weightedLp_iff zero_ne_one hθ one_le_two]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hu_eq, weighted_counterexampleSeq_eq]
    exact memℓp_harmonicQuatSeq_two
  have hu_not_k1 : u ∉ weightedQuatL2Couple.realCouple.kMethod (1 / 2) 1 := by
    change u ∉ (TauCeti.CompatibleCouple.weightedLp ℝ ℍ 2 2 0 1).kMethod (1 / 2) 1
    rw [TauCeti.CompatibleCouple.mem_kMethod_weightedLp_iff zero_ne_one hθ le_rfl]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hu_eq, weighted_counterexampleSeq_eq]
    exact not_memℓp_harmonicQuatSeq_one
  refine ⟨u, hu_eq, ?_, ?_⟩
  · rw [hθ_comb]
    exact ⟨TauCeti.CompatibleCouple.KMethodSpace.mk u hu_k2,
      (weightedQuatL2Couple.toSum_apply _).trans
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk u hu_k2)⟩
  · rintro ⟨v, hv⟩
    rw [← hv, weightedQuatL2Couple.toSum_apply] at hu_not_k1
    exact hu_not_k1 (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem v)

/-- **Counterexample to real-scale reiteration at equal exponents $\theta_0 = \theta_1$.**
On the right quaternionic Banach couple `weightedQuatL2Couple`, taking
`θ₀ = θ₁ = θ = 1 / 2 ∈ (0, 1)`, `p₀ = p₁ = 1`, and `p = 2` yields a strict subset inclusion
`((X, Y)_{1/2, 1}, (X, Y)_{1/2, 1})_{1/2, 2} ⊂ (X, Y)_{(1 - 1/2)(1/2) + (1/2)(1/2), 2}`
both in `X + Y` and in the ambient sequence space `ℕ → ℍ` (hence `≠`). -/
theorem counterexample_corollary_2_12_theta_eq :
    let C := weightedQuatL2Couple
    let D := C.interpCouple (1 / 2) (1 / 2) 1 1
    (1 / 2 : ℝ) ∈ Ioo 0 1 ∧
      Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) ⊂
        Set.range (C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) ∧
      Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) ≠
        Set.range (C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) ∧
      Set.range (C.sumSpaceEmbed ∘ D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) ≠
        Set.range (C.sumSpaceEmbed ∘
          C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) := by
  intro C D
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hθ_comb : (1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2 := by norm_num
  have hrange_D : Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) =
      Set.range (C.toSum (1 / 2) 1) :=
    C.range_interpCouple_same_eq (1 / 2) 1 2 hθ
  have hsub : Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) ⊆
      Set.range (C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) := by
    rw [hrange_D, hθ_comb]
    rintro _ ⟨v, rfl⟩
    exact ⟨C.interpInclusion (1 / 2) one_le_two v, C.toSum_interpInclusion one_le_two v⟩
  obtain ⟨u, _, hu_in2, hu_notin1⟩ := exists_sumSpace_mem_two_not_mem_one
  have hu_notinD : u ∉ Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) := by
    rwa [hrange_D]
  have hssub : Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) ⊂
      Set.range (C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) :=
    ssubset_of_subset_not_subset hsub fun hrev ↦ hu_notinD (hrev hu_in2)
  refine ⟨hθ, hssub, hssub.ne, fun hamb ↦ hu_notinD ?_⟩
  obtain ⟨v, hv⟩ := hu_in2
  have hmem_amb : C.sumSpaceEmbed (C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2 v) ∈
      Set.range (C.sumSpaceEmbed ∘ D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) := by
    rw [hamb]
    exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := hmem_amb
  exact ⟨w, C.sumSpaceEmbed_injective (hw.trans (congrArg C.sumSpaceEmbed hv))⟩

/-- **Counterexample to intermediate-space reiteration at equal exponents $\theta_0 = \theta_1$.**
For `C = weightedQuatL2Couple`, `θ₀ = θ₁ = θ = 1 / 2 ∈ (0, 1)`, `p = 2`, and the right quaternionic
Banach space `E₀ = E₁ = (X, Y)_{1/2, 1}`, both `E₀` and `E₁` belong to `J_{1/2}(X, Y) ∩
K_{1/2}(X, Y)`, yet `(E₀, E₁)_{1/2, 2}` is strictly smaller than
`(X, Y)_{(1 - 1/2)(1/2) + (1/2)(1/2), 2}` inside `X + Y` (and admits no isomorphism commuting with
the inclusions into `X + Y`). -/
theorem counterexample_theorem_2_11_theta_eq :
    let C := weightedQuatL2Couple
    let hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    let D := C.interpCouple (1 / 2) (1 / 2) 1 1
    let j := C.ofInter (1 / 2) 1 hθ
    CompleteSpace (C.InterpSpace (1 / 2) 1) ∧
      (C.InClassJ (1 / 2) j D.embed₀ ∧ C.InClassK (1 / 2) j D.embed₀) ∧
      (C.InClassJ (1 / 2) j D.embed₁ ∧ C.InClassK (1 / 2) j D.embed₁) ∧
      Set.range (D.sumSpaceEmbed ∘ D.toSum (1 / 2) 2) ⊂
        Set.range (C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2) ∧
      ¬ ∃ e : D.InterpSpace (1 / 2) 2 ≃L[ℍᵐᵒᵖ]
          C.InterpSpace ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2,
          ∀ w, C.toSum ((1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)) 2 (e w) =
            D.sumSpaceEmbed (D.toSum (1 / 2) 2 w) := by
  intro C hθ D j
  have hJK := C.interpSpace_inClassJ_and_inClassK hθ 1
  obtain ⟨_, hssub, hne, _⟩ := counterexample_corollary_2_12_theta_eq
  refine ⟨inferInstance, ?_, ?_, hssub, ?_⟩
  · simpa only [D, QuatCompatibleCouple.interpCouple_embed₀] using hJK
  · simpa only [D, QuatCompatibleCouple.interpCouple_embed₁] using hJK
  · rintro ⟨e, he⟩
    refine hne (Set.ext fun u ↦ ⟨?_, ?_⟩)
    · rintro ⟨w, rfl⟩
      exact ⟨e w, he w⟩
    · rintro ⟨v, rfl⟩
      refine ⟨e.symm v, ?_⟩
      change D.sumSpaceEmbed (D.toSum (1 / 2) 2 (e.symm v)) = _
      rw [← he (e.symm v), e.apply_symm_apply]

/-- **Intended-domain non-vacuity witness** for `reiterateInterpEquiv` and
`interpScaleReiterateEquiv` on the infinite-dimensional non-commutative right quaternionic Banach
couple `weightedQuatL2Couple` at distinct exponents `θ₀ = 1 / 4 ≠ 3 / 4 = θ₁`, `θ = 1 / 2`,
`p₀ = 1`, `p₁ = ∞`, `p = 2`. -/
theorem nonvacuity_reiteration_weightedQuatL2Couple :
    let C := weightedQuatL2Couple
    let hθ₀ : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    let hθ₁ : (3 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    let hθne : (1 / 4 : ℝ) ≠ 3 / 4 := by norm_num
    let hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    (∃ w : (C.interpCouple (1 / 4) (3 / 4) 1 ∞).InterpSpace (1 / 2) 2,
      w ≠ 0 ∧ C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ 1 ∞ 2 w ≠ 0) ∧
    (∃ (x : lp (fun _ : ℕ ↦ ℍ) 2) (s q : ℍ), (x <• s) <• q ≠ (x <• q) <• s) := by
  intro C hθ₀ hθ₁ hθne hθ
  set e := C.interpScaleReiterateEquiv hθ₀ hθ₁ hθne hθ 1 ∞ 2
  obtain ⟨u, _, ⟨v, hv⟩, hu_notin1⟩ := exists_sumSpace_mem_two_not_mem_one
  have hu0 : u ≠ 0 := fun h0 ↦ hu_notin1 ⟨0, h0 ▸ map_zero _⟩
  have hexp : (1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2) =
      (1 - (1 / 2 : ℝ)) * (1 / 4) + (1 / 2) * (3 / 4) := by norm_num
  have hu_mem : u ∈ C.realCouple.kMethod ((1 - (1 / 2 : ℝ)) * (1 / 4) + (1 / 2) * (3 / 4)) 2 := by
    rw [← hexp, ← hv, C.toSum_apply]
    exact TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem v
  set v' : C.InterpSpace ((1 - (1 / 2 : ℝ)) * (1 / 4) + (1 / 2) * (3 / 4)) 2 :=
    TauCeti.CompatibleCouple.KMethodSpace.mk u hu_mem
  have hv'_ne : v' ≠ 0 := fun h0 ↦ hu0 <| by
    have hs := congrArg TauCeti.CompatibleCouple.KMethodSpace.toSumₗ h0
    rwa [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk, map_zero] at hs
  refine ⟨⟨e.symm v', fun hw0 ↦ hv'_ne (by rw [← e.apply_symm_apply v', hw0, map_zero]),
    by rw [e.apply_symm_apply]; exact hv'_ne⟩,
    ⟨lp.single 2 0 (1 : ℍ), ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩⟩
  intro hcomm
  have h0 := congr_fun (congrArg Subtype.val hcomm) 0
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self] at h0
  have hval : ((1 : ℍ) * ⟨0, 1, 0, 0⟩) * ⟨0, 0, 1, 0⟩ =
      ((1 : ℍ) * ⟨0, 0, 1, 0⟩) * ⟨0, 1, 0, 0⟩ := h0
  have hk := congrArg QuaternionAlgebra.imK hval
  norm_num at hk

end Papers.arxiv_2402_10383
