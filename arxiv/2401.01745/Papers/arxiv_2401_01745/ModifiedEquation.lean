module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeanoDissipative
public import Papers.arxiv_2401_01745.ExponentialMultirate
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Modified Equation, Averaged Force, and Linear Stiffness Reduction

Formalization of Sections 3.2 and 3.3 (`src/mES.tex`) of `arXiv:2401.01745` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Modified equation (`eq:modeq`), averaged force `averagedForce` (`eq:defavgf`), auxiliary flow
  `auxFlow` (`eq:auxp`), integral identity (`eq:feta_avg`), and `O(η)` consistency estimates.
* Global Lipschitz regularity of `averagedForce` and existence/derivative identity of
  `modifiedFlow` (`eq:modeq`).
* Modified-equation contractivity stability (`eq:stab_mod_eq`) via one-sided Lipschitz
  comparison in real inner product spaces (`isOneSidedLipschitzOn_averagedForce_of_isDissipativeOn`,
  `norm_sub_modifiedFlow_le_integral`, `norm_sub_modifiedFlow_le_of_dissipative`).
* Linear stiffness reduction (`eq:stiffness_condition_eta`): exact linear auxiliary flow,
  monotonicity of `expPhi`, antitone stiffness in `η`, and
  `|modifiedLinearEigenvalue η λ_F λ_S| ≤ |λ_S|` for `(-λ_F)⁻¹ + (-λ_S)⁻¹ ≤ η`.
-/

public section

namespace Papers.arxiv_2401_01745

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

/-! ### Modified Equation, Averaged Force, and Contractivity Stability (`src/mES.tex` §3.2) -/

section ModifiedEquation

private lemma lipschitzWith_add_const_me {E : Type*} [NormedAddCommGroup E] {f : E → E}
    {K : ℝ≥0} (hf : LipschitzWith K f) (c : E) : LipschitzWith K (fun u ↦ f u + c) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hf.dist_le_mul u v

section AuxAndAvg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Auxiliary ODE flow `u'(s) = f_F(u(s)) + f_S(y)` starting from `u(0) = y` (`eq:auxp`). -/
noncomputable def auxFlow (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF) (y : E) :
    Flow ℝ E :=
  TauCeti.flowOfLipschitz (fun u ↦ fF u + fS y) (lipschitzWith_add_const_me hfF (fS y))

/-- Definitional characterization of `auxFlow` via `TauCeti.flowOfLipschitz_congr`. -/
theorem auxFlow_def (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF) (y : E)
    {K' : ℝ≥0} (hadd : LipschitzWith K' (fun u ↦ fF u + fS y)) :
    auxFlow fF fS hfF y = TauCeti.flowOfLipschitz (fun u ↦ fF u + fS y) hadd :=
  TauCeti.flowOfLipschitz_congr _ hadd

/-- Evaluation characterization of `auxFlow`. -/
theorem auxFlow_apply (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF) (y : E)
    {K' : ℝ≥0} (hadd : LipschitzWith K' (fun u ↦ fF u + fS y)) (s : ℝ) (u₀ : E) :
    auxFlow fF fS hfF y s u₀ = TauCeti.flowOfLipschitz (fun u ↦ fF u + fS y) hadd s u₀ := by
  rw [auxFlow_def fF fS hfF y hadd]

/-- Every trajectory of `auxFlow` satisfies `u'(s) = f_F (u s) + f_S y`. -/
theorem hasDerivAt_auxFlow (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (y u₀ : E) (s : ℝ) :
    HasDerivAt (fun τ ↦ auxFlow fF fS hfF y τ u₀)
      (fF (auxFlow fF fS hfF y s u₀) + fS y) s := by
  rw [auxFlow_def fF fS hfF y (lipschitzWith_add_const_me hfF (fS y))]
  exact TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_add_const_me hfF (fS y)) u₀ s

/-- Integral equation for `auxFlow`. -/
theorem auxFlow_eq_add_integral (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (y u₀ : E) (s : ℝ) :
    auxFlow fF fS hfF y s u₀ =
      u₀ + ∫ τ in (0 : ℝ)..s, (fF (auxFlow fF fS hfF y τ u₀) + fS y) := by
  rw [auxFlow_def fF fS hfF y (lipschitzWith_add_const_me hfF (fS y))]
  exact TauCeti.flowOfLipschitz_eq_add_integral (lipschitzWith_add_const_me hfF (fS y)) u₀ s

/-- Averaged force `f_η(y) = η⁻¹ (u(η) - y)` (`eq:defavgf`), defined at `η = 0` as the limit
`f_F y + f_S y`. -/
noncomputable def averagedForce (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (η : ℝ) (y : E) : E :=
  if η = 0 then fF y + fS y else η⁻¹ • (auxFlow fF fS hfF y η y - y)

/-- Definitional unfolding of `averagedForce`. -/
theorem averagedForce_def (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (η : ℝ) (y : E) :
    averagedForce fF fS hfF η y =
      if η = 0 then fF y + fS y else η⁻¹ • (auxFlow fF fS hfF y η y - y) := by rfl

@[simp, grind =]
theorem averagedForce_zero (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF) (y : E) :
    averagedForce fF fS hfF 0 y = fF y + fS y := by simp [averagedForce_def]

@[simp, grind =]
theorem averagedForce_of_ne_zero (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    {η : ℝ} (hη : η ≠ 0) (y : E) :
    averagedForce fF fS hfF η y = η⁻¹ • (auxFlow fF fS hfF y η y - y) := by
  simp [averagedForce_def, hη]

/-- Integral representation `f_η(y) = f_S(y) + η⁻¹ ∫_0^η f_F(u(s)) ds` (`eq:feta_avg`). -/
theorem averagedForce_eq_integral_avg (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    {η : ℝ} (hη : η ≠ 0) (y : E) :
    averagedForce fF fS hfF η y =
      fS y + η⁻¹ • ∫ s in (0 : ℝ)..η, fF (auxFlow fF fS hfF y s y) := by
  rw [averagedForce_of_ne_zero fF fS hfF hη y, auxFlow_eq_add_integral fF fS hfF y y η,
    add_sub_cancel_left]
  have hu_cont : Continuous fun s : ℝ ↦ auxFlow fF fS hfF y s y :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_auxFlow fF fS hfF y y s).continuousAt
  have hint_F : IntervalIntegrable (fun s : ℝ ↦ fF (auxFlow fF fS hfF y s y)) volume 0 η :=
    (hfF.continuous.comp hu_cont).intervalIntegrable 0 η
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ fS y) volume 0 η :=
    continuous_const.intervalIntegrable 0 η
  rw [intervalIntegral.integral_add hint_F hint_c, intervalIntegral.integral_const, sub_zero,
    smul_add, smul_smul, inv_mul_cancel₀ hη, one_smul, add_comm]

/-- Quantitative growth bound on `auxFlow`: `‖u(s) - y‖ ≤ s * exp(K_F * s) * ‖f_F y + f_S y‖`
for `0 ≤ s`. -/
theorem norm_auxFlow_sub_self_le (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (y : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖auxFlow fF fS hfF y s y - y‖ ≤ s * Real.exp ((KF : ℝ) * s) * ‖fF y + fS y‖ := by
  let u : ℝ → E := fun τ ↦ auxFlow fF fS hfF y τ y
  let φ : ℝ → ℝ := fun τ ↦ ‖u τ - y‖
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_auxFlow fF fS hfF y y τ).continuousAt
  have hφ_cont : ContinuousOn φ (Set.Icc 0 s) := (hu_cont.sub continuous_const).norm.continuousOn
  have hle : ∀ τ ∈ Set.Icc (0 : ℝ) s,
      φ τ ≤ s * ‖fF y + fS y‖ + (KF : ℝ) * ∫ r in (0 : ℝ)..τ, φ r := by
    intro τ hτ
    have hint_diff : IntervalIntegrable (fun r : ℝ ↦ fF (u r) - fF y) volume 0 τ :=
      ((hfF.continuous.comp hu_cont).sub continuous_const).intervalIntegrable 0 τ
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ fF y + fS y) volume 0 τ :=
      continuous_const.intervalIntegrable 0 τ
    have hint_norm : IntervalIntegrable (fun r : ℝ ↦ ‖fF (u r) - fF y‖) volume 0 τ :=
      hint_diff.norm
    have hint_φ : IntervalIntegrable φ volume 0 τ :=
      (hu_cont.sub continuous_const).norm.intervalIntegrable 0 τ
    have heq : u τ - y =
        (∫ r in (0 : ℝ)..τ, (fF (u r) - fF y)) + τ • (fF y + fS y) := by
      have h1 := auxFlow_eq_add_integral fF fS hfF y y τ
      have hsub : u τ - y = ∫ r in (0 : ℝ)..τ, (fF (u r) + fS y) := by
        change auxFlow fF fS hfF y τ y - y = _
        rw [h1, add_sub_cancel_left]
      rw [hsub]
      have hsplit : (fun r : ℝ ↦ fF (u r) + fS y) =
          fun r ↦ (fF (u r) - fF y) + (fF y + fS y) := by
        ext r; abel
      rw [hsplit, intervalIntegral.integral_add hint_diff hint_const,
        intervalIntegral.integral_const, sub_zero]
    have htri := heq ▸ norm_add_le (∫ r in (0 : ℝ)..τ, (fF (u r) - fF y)) (τ • (fF y + fS y))
    have h1 : ‖∫ r in (0 : ℝ)..τ, (fF (u r) - fF y)‖ ≤
        (KF : ℝ) * ∫ r in (0 : ℝ)..τ, φ r := by
      calc ‖∫ r in (0 : ℝ)..τ, (fF (u r) - fF y)‖
          ≤ ∫ r in (0 : ℝ)..τ, ‖fF (u r) - fF y‖ :=
              intervalIntegral.norm_integral_le_integral_norm hτ.1
        _ ≤ ∫ r in (0 : ℝ)..τ, (KF : ℝ) * φ r :=
            intervalIntegral.integral_mono_on hτ.1 hint_norm (hint_φ.const_mul (KF : ℝ))
              fun r _ ↦ by simpa [φ, dist_eq_norm] using hfF.dist_le_mul (u r) y
        _ = (KF : ℝ) * ∫ r in (0 : ℝ)..τ, φ r := intervalIntegral.integral_const_mul _ _
    have h2 : ‖τ • (fF y + fS y)‖ ≤ s * ‖fF y + fS y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont KF.coe_nonneg hle s
    ⟨hs, le_rfl⟩
  simpa only [sub_zero] using hgron.trans_eq (by ring)

/-- Quantitative `O(η)` consistency bound for `averagedForce` (`eq:feta_avg`):
`‖f_η(y) - (f_F y + f_S y)‖ ≤ (1 / 2) K_F exp(K_F η) ‖f_F y + f_S y‖ η` for `0 ≤ η`. -/
theorem norm_averagedForce_sub_rhs_le (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (y : E) {η : ℝ} (hη : 0 ≤ η) :
    ‖averagedForce fF fS hfF η y - (fF y + fS y)‖ ≤
      (1 / 2 : ℝ) * (KF : ℝ) * Real.exp ((KF : ℝ) * η) * ‖fF y + fS y‖ * η := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · simp
  · have hu_cont : Continuous fun s : ℝ ↦ auxFlow fF fS hfF y s y :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_auxFlow fF fS hfF y y s).continuousAt
    have hint_diff :
        IntervalIntegrable (fun s : ℝ ↦ fF (auxFlow fF fS hfF y s y) - fF y) volume 0 η :=
      ((hfF.continuous.comp hu_cont).sub continuous_const).intervalIntegrable 0 η
    have hint_F : IntervalIntegrable (fun s : ℝ ↦ fF (auxFlow fF fS hfF y s y)) volume 0 η :=
      (hfF.continuous.comp hu_cont).intervalIntegrable 0 η
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ fF y) volume 0 η :=
      continuous_const.intervalIntegrable 0 η
    have hrew : averagedForce fF fS hfF η y - (fF y + fS y) =
        η⁻¹ • ∫ s in (0 : ℝ)..η, (fF (auxFlow fF fS hfF y s y) - fF y) := by
      rw [averagedForce_eq_integral_avg fF fS hfF hη_pos.ne' y,
        intervalIntegral.integral_sub hint_F hint_c, smul_sub,
        intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hη_pos.ne',
        one_smul]
      abel
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη_pos)]
    let K := (KF : ℝ) * Real.exp ((KF : ℝ) * η) * ‖fF y + fS y‖
    have hmono : ∀ s ∈ Set.Icc (0 : ℝ) η,
        ‖fF (auxFlow fF fS hfF y s y) - fF y‖ ≤ K * s := fun s hs ↦ by
      have h1 : ‖fF (auxFlow fF fS hfF y s y) - fF y‖ ≤
          (KF : ℝ) * ‖auxFlow fF fS hfF y s y - y‖ := by
        simpa [dist_eq_norm] using hfF.dist_le_mul (auxFlow fF fS hfF y s y) y
      have h2 := norm_auxFlow_sub_self_le fF fS hfF y hs.1
      have hexp : Real.exp ((KF : ℝ) * s) ≤ Real.exp ((KF : ℝ) * η) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 KF.coe_nonneg)
      have hmul : s * Real.exp ((KF : ℝ) * s) * ‖fF y + fS y‖ ≤
          s * Real.exp ((KF : ℝ) * η) * ‖fF y + fS y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hs.1) (norm_nonneg _)
      calc ‖fF (auxFlow fF fS hfF y s y) - fF y‖
          ≤ (KF : ℝ) * (s * Real.exp ((KF : ℝ) * s) * ‖fF y + fS y‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 KF.coe_nonneg)
        _ ≤ (KF : ℝ) * (s * Real.exp ((KF : ℝ) * η) * ‖fF y + fS y‖) :=
            mul_le_mul_of_nonneg_left hmul KF.coe_nonneg
        _ = K * s := by dsimp [K]; ring
    have hint_lin : IntervalIntegrable (fun s : ℝ ↦ K * s) volume 0 η :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 η
    have hint_bd : ‖∫ s in (0 : ℝ)..η, (fF (auxFlow fF fS hfF y s y) - fF y)‖ ≤
        (1 / 2 : ℝ) * K * η ^ 2 := by
      calc ‖∫ s in (0 : ℝ)..η, (fF (auxFlow fF fS hfF y s y) - fF y)‖
          ≤ ∫ s in (0 : ℝ)..η, ‖fF (auxFlow fF fS hfF y s y) - fF y‖ :=
              intervalIntegral.norm_integral_le_integral_norm hη_pos.le
        _ ≤ ∫ s in (0 : ℝ)..η, K * s :=
            intervalIntegral.integral_mono_on hη_pos.le hint_diff.norm hint_lin hmono
        _ = (1 / 2 : ℝ) * K * η ^ 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    calc η⁻¹ * ‖∫ s in (0 : ℝ)..η, (fF (auxFlow fF fS hfF y s y) - fF y)‖
        ≤ η⁻¹ * ((1 / 2 : ℝ) * K * η ^ 2) :=
            mul_le_mul_of_nonneg_left hint_bd (inv_pos.mpr hη_pos).le
      _ = (1 / 2 : ℝ) * (KF : ℝ) * Real.exp ((KF : ℝ) * η) * ‖fF y + fS y‖ * η := by
          dsimp [K]; field_simp [hη_pos.ne']

/-- Existential `O(η)` consistency of `averagedForce` (`eq:feta_avg`) on `[0, η₀]`. -/
theorem averagedForce_sub_rhs_isBigO (fF fS : E → E) {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    (y : E) (η₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Icc (0 : ℝ) η₀,
      ‖averagedForce fF fS hfF η y - (fF y + fS y)‖ ≤ C * η := by
  refine ⟨(1 / 2 : ℝ) * (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * ‖fF y + fS y‖,
    by positivity, fun η hη ↦ ?_⟩
  have h1 := norm_averagedForce_sub_rhs_le fF fS hfF y hη.1
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη.2 KF.coe_nonneg)
  have hη0 := hη.1
  exact h1.trans (by gcongr)

/-- Lipschitz dependence of `auxFlow` on the initial/frozen vector `y`. -/
theorem norm_auxFlow_sub_auxFlow_le {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS) (y₁ y₂ : E) {η : ℝ} (hη : 0 ≤ η) :
    ∀ s ∈ Set.Icc (0 : ℝ) η,
      ‖auxFlow fF fS hfF y₁ s y₁ - auxFlow fF fS hfF y₂ s y₂‖ ≤
        (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * s) * ‖y₁ - y₂‖ := by
  let u₁ : ℝ → E := fun s ↦ auxFlow fF fS hfF y₁ s y₁
  let u₂ : ℝ → E := fun s ↦ auxFlow fF fS hfF y₂ s y₂
  let φ : ℝ → ℝ := fun s ↦ ‖u₁ s - u₂ s‖
  have hu₁_cont : Continuous u₁ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_auxFlow fF fS hfF y₁ y₁ s).continuousAt
  have hu₂_cont : Continuous u₂ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_auxFlow fF fS hfF y₂ y₂ s).continuousAt
  have hφ_cont : ContinuousOn φ (Set.Icc 0 η) := (hu₁_cont.sub hu₂_cont).norm.continuousOn
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) η,
      φ s ≤ (1 + η * (KS : ℝ)) * ‖y₁ - y₂‖ + (KF : ℝ) * ∫ τ in (0 : ℝ)..s, φ τ := by
    intro s hs
    have hint₁ : IntervalIntegrable (fun τ : ℝ ↦ fF (u₁ τ) + fS y₁) volume 0 s :=
      ((hfF.continuous.comp hu₁_cont).add continuous_const).intervalIntegrable 0 s
    have hint₂ : IntervalIntegrable (fun τ : ℝ ↦ fF (u₂ τ) + fS y₂) volume 0 s :=
      ((hfF.continuous.comp hu₂_cont).add continuous_const).intervalIntegrable 0 s
    have hint_F : IntervalIntegrable (fun τ : ℝ ↦ fF (u₁ τ) - fF (u₂ τ)) volume 0 s :=
      ((hfF.continuous.comp hu₁_cont).sub (hfF.continuous.comp hu₂_cont)).intervalIntegrable 0 s
    have hint_S : IntervalIntegrable (fun _ : ℝ ↦ fS y₁ - fS y₂) volume 0 s :=
      continuous_const.intervalIntegrable 0 s
    have heq : u₁ s - u₂ s =
        (y₁ - y₂) + s • (fS y₁ - fS y₂) + ∫ τ in (0 : ℝ)..s, (fF (u₁ τ) - fF (u₂ τ)) := by
      have h1 := auxFlow_eq_add_integral fF fS hfF y₁ y₁ s
      have h2 := auxFlow_eq_add_integral fF fS hfF y₂ y₂ s
      change u₁ s = _ at h1
      change u₂ s = _ at h2
      calc u₁ s - u₂ s
          = (y₁ - y₂) + ((∫ τ in (0 : ℝ)..s, (fF (u₁ τ) + fS y₁)) -
              ∫ τ in (0 : ℝ)..s, (fF (u₂ τ) + fS y₂)) := by rw [h1, h2]; abel
        _ = (y₁ - y₂) + ∫ τ in (0 : ℝ)..s, ((fF (u₁ τ) - fF (u₂ τ)) + (fS y₁ - fS y₂)) := by
            rw [← intervalIntegral.integral_sub hint₁ hint₂]
            congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by abel
        _ = (y₁ - y₂) + ((∫ τ in (0 : ℝ)..s, (fF (u₁ τ) - fF (u₂ τ))) + s • (fS y₁ - fS y₂)) := by
            rw [intervalIntegral.integral_add hint_F hint_S, intervalIntegral.integral_const,
              sub_zero]
        _ = (y₁ - y₂) + s • (fS y₁ - fS y₂) + ∫ τ in (0 : ℝ)..s, (fF (u₁ τ) - fF (u₂ τ)) := by
            abel
    have htri1 := heq ▸ norm_add_le ((y₁ - y₂) + s • (fS y₁ - fS y₂))
      (∫ τ in (0 : ℝ)..s, (fF (u₁ τ) - fF (u₂ τ)))
    have htri2 := norm_add_le (y₁ - y₂) (s • (fS y₁ - fS y₂))
    have hS : ‖s • (fS y₁ - fS y₂)‖ ≤ η * (KS : ℝ) * ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have hlip : ‖fS y₁ - fS y₂‖ ≤ (KS : ℝ) * ‖y₁ - y₂‖ := by
        simpa [dist_eq_norm] using hfS.dist_le_mul y₁ y₂
      calc s * ‖fS y₁ - fS y₂‖ ≤ η * ((KS : ℝ) * ‖y₁ - y₂‖) :=
            mul_le_mul hs.2 hlip (norm_nonneg _) hη
        _ = η * (KS : ℝ) * ‖y₁ - y₂‖ := by ring
    have hF : ‖∫ τ in (0 : ℝ)..s, (fF (u₁ τ) - fF (u₂ τ))‖ ≤
        (KF : ℝ) * ∫ τ in (0 : ℝ)..s, φ τ := by
      have hint_φ : IntervalIntegrable φ volume 0 s :=
        (hu₁_cont.sub hu₂_cont).norm.intervalIntegrable 0 s
      calc ‖∫ τ in (0 : ℝ)..s, (fF (u₁ τ) - fF (u₂ τ))‖
          ≤ ∫ τ in (0 : ℝ)..s, ‖fF (u₁ τ) - fF (u₂ τ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ τ in (0 : ℝ)..s, (KF : ℝ) * φ τ :=
            intervalIntegral.integral_mono_on hs.1 hint_F.norm (hint_φ.const_mul (KF : ℝ))
              fun τ _ ↦ by simpa [φ, dist_eq_norm] using hfF.dist_le_mul (u₁ τ) (u₂ τ)
        _ = (KF : ℝ) * ∫ τ in (0 : ℝ)..s, φ τ := intervalIntegral.integral_const_mul _ _
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont KF.coe_nonneg hle
  intro s hs
  exact (hgron s hs).trans_eq (by simp only [sub_zero]; ring)

/-- Global Lipschitz continuity of `averagedForce fF fS hfF η` for any `η ≥ 0`. -/
theorem lipschitzWith_averagedForce {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS) {η : ℝ} (hη : 0 ≤ η) :
    LipschitzWith
      ⟨(KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) + (KS : ℝ), by positivity⟩
      (averagedForce fF fS hfF η) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖averagedForce fF fS hfF η y₁ - averagedForce fF fS hfF η y₂‖ ≤
    ((KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) + (KS : ℝ)) * ‖y₁ - y₂‖
  rcases hη.eq_or_lt with rfl | hη_pos
  · simp only [averagedForce_zero, mul_zero, zero_mul, add_zero, mul_one, Real.exp_zero]
    have h1 := norm_add_le (fF y₁ - fF y₂) (fS y₁ - fS y₂)
    have hF : ‖fF y₁ - fF y₂‖ ≤ (KF : ℝ) * ‖y₁ - y₂‖ := by
      simpa [dist_eq_norm] using hfF.dist_le_mul y₁ y₂
    have hS : ‖fS y₁ - fS y₂‖ ≤ (KS : ℝ) * ‖y₁ - y₂‖ := by
      simpa [dist_eq_norm] using hfS.dist_le_mul y₁ y₂
    calc ‖fF y₁ + fS y₁ - (fF y₂ + fS y₂)‖
        = ‖(fF y₁ - fF y₂) + (fS y₁ - fS y₂)‖ := by congr 1; abel
      _ ≤ ((KF : ℝ) + (KS : ℝ)) * ‖y₁ - y₂‖ := by linarith
  · let u₁ : ℝ → E := fun s ↦ auxFlow fF fS hfF y₁ s y₁
    let u₂ : ℝ → E := fun s ↦ auxFlow fF fS hfF y₂ s y₂
    have hu₁_cont : Continuous u₁ := continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_auxFlow fF fS hfF y₁ y₁ s).continuousAt
    have hu₂_cont : Continuous u₂ := continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_auxFlow fF fS hfF y₂ y₂ s).continuousAt
    have hint_diff : IntervalIntegrable (fun s : ℝ ↦ fF (u₁ s) - fF (u₂ s)) volume 0 η :=
      ((hfF.continuous.comp hu₁_cont).sub (hfF.continuous.comp hu₂_cont)).intervalIntegrable 0 η
    have hint_F₁ : IntervalIntegrable (fun s : ℝ ↦ fF (u₁ s)) volume 0 η :=
      (hfF.continuous.comp hu₁_cont).intervalIntegrable 0 η
    have hint_F₂ : IntervalIntegrable (fun s : ℝ ↦ fF (u₂ s)) volume 0 η :=
      (hfF.continuous.comp hu₂_cont).intervalIntegrable 0 η
    have hsub : averagedForce fF fS hfF η y₁ - averagedForce fF fS hfF η y₂ =
        (fS y₁ - fS y₂) + η⁻¹ • ∫ s in (0 : ℝ)..η, (fF (u₁ s) - fF (u₂ s)) := by
      rw [averagedForce_eq_integral_avg fF fS hfF hη_pos.ne' y₁,
        averagedForce_eq_integral_avg fF fS hfF hη_pos.ne' y₂]
      change (fS y₁ + η⁻¹ • ∫ s in (0 : ℝ)..η, fF (u₁ s)) -
        (fS y₂ + η⁻¹ • ∫ s in (0 : ℝ)..η, fF (u₂ s)) = _
      rw [show (fS y₁ + η⁻¹ • ∫ s in (0 : ℝ)..η, fF (u₁ s)) -
          (fS y₂ + η⁻¹ • ∫ s in (0 : ℝ)..η, fF (u₂ s)) =
          (fS y₁ - fS y₂) + η⁻¹ • ((∫ s in (0 : ℝ)..η, fF (u₁ s)) -
            ∫ s in (0 : ℝ)..η, fF (u₂ s)) by rw [smul_sub]; abel,
        intervalIntegral.integral_sub hint_F₁ hint_F₂]
    have hS : ‖fS y₁ - fS y₂‖ ≤ (KS : ℝ) * ‖y₁ - y₂‖ := by
      simpa [dist_eq_norm] using hfS.dist_le_mul y₁ y₂
    have hF_bd : ∀ s ∈ Set.Icc (0 : ℝ) η,
        ‖fF (u₁ s) - fF (u₂ s)‖ ≤
          (KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖ := fun s hs ↦ by
      have h1 : ‖fF (u₁ s) - fF (u₂ s)‖ ≤ (KF : ℝ) * ‖u₁ s - u₂ s‖ := by
        simpa [dist_eq_norm] using hfF.dist_le_mul (u₁ s) (u₂ s)
      have h2 := norm_auxFlow_sub_auxFlow_le hfF hfS y₁ y₂ hη_pos.le s hs
      have hexp : Real.exp ((KF : ℝ) * s) ≤ Real.exp ((KF : ℝ) * η) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 KF.coe_nonneg)
      have hmul : (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * s) * ‖y₁ - y₂‖ ≤
          (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖ := by gcongr
      calc ‖fF (u₁ s) - fF (u₂ s)‖
          ≤ (KF : ℝ) * ((1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * s) * ‖y₁ - y₂‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 KF.coe_nonneg)
        _ ≤ (KF : ℝ) * ((1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖) :=
            mul_le_mul_of_nonneg_left hmul KF.coe_nonneg
        _ = (KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖ := by ring
    have hint_int : ‖η⁻¹ • ∫ s in (0 : ℝ)..η, (fF (u₁ s) - fF (u₂ s))‖ ≤
        (KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη_pos)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η)
        fun s hs ↦ hF_bd s (by rw [Set.uIoc_of_le hη_pos.le] at hs; exact ⟨hs.1.le, hs.2⟩)
      rw [sub_zero, abs_of_nonneg hη_pos.le] at hbd
      calc η⁻¹ * ‖∫ s in (0 : ℝ)..η, (fF (u₁ s) - fF (u₂ s))‖
          ≤ η⁻¹ * ((KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖ * η) :=
              mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hη_pos).le
        _ = (KF : ℝ) * (1 + η * (KS : ℝ)) * Real.exp ((KF : ℝ) * η) * ‖y₁ - y₂‖ := by
            field_simp [hη_pos.ne']
    have htri := hsub ▸
      norm_add_le (fS y₁ - fS y₂) (η⁻¹ • ∫ s in (0 : ℝ)..η, (fF (u₁ s) - fF (u₂ s)))
    linarith

/-- Solution flow of the modified equation `ỹ' = f_η(ỹ)` (`eq:modeq`). -/
noncomputable def modifiedFlow {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS) {η : ℝ} (hη : 0 ≤ η) :
    Flow ℝ E :=
  TauCeti.flowOfLipschitz (averagedForce fF fS hfF η) (lipschitzWith_averagedForce hfF hfS hη)

/-- Definitional characterization of `modifiedFlow`. -/
theorem modifiedFlow_def {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS) {η : ℝ} (hη : 0 ≤ η)
    {K' : ℝ≥0} (havg : LipschitzWith K' (averagedForce fF fS hfF η)) :
    modifiedFlow hfF hfS hη = TauCeti.flowOfLipschitz (averagedForce fF fS hfF η) havg :=
  TauCeti.flowOfLipschitz_congr _ havg

/-- Derivative identity `ỹ'(t) = f_η(ỹ(t))` (`eq:modeq`). -/
theorem hasDerivAt_modifiedFlow {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS) {η : ℝ} (hη : 0 ≤ η)
    (y₀ : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ modifiedFlow hfF hfS hη τ y₀)
      (averagedForce fF fS hfF η (modifiedFlow hfF hfS hη t y₀)) t := by
  rw [modifiedFlow_def hfF hfS hη (lipschitzWith_averagedForce hfF hfS hη)]
  exact TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_averagedForce hfF hfS hη) y₀ t

end AuxAndAvg

section ModifiedStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `f_F` is dissipative on `univ` and `f_S` is `K_S`-Lipschitz, then `averagedForce η` is
one-sided Lipschitz on `univ` with constant `K_S` (independent of `K_F`). -/
theorem isOneSidedLipschitzOn_averagedForce_of_isDissipativeOn {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (hF_diss : ODE.IsDissipativeOn fF Set.univ) {η : ℝ} (hη : 0 ≤ η) :
    ODE.IsOneSidedLipschitzOn (averagedForce fF fS hfF η) (KS : ℝ) Set.univ := by
  rw [ODE.isOneSidedLipschitzOn_iff]
  intro y₁ _ y₂ _
  rcases hη.eq_or_lt with rfl | hη_pos
  · simp only [averagedForce_zero]
    have hsplit : (fF y₁ + fS y₁) - (fF y₂ + fS y₂) = (fF y₁ - fF y₂) + (fS y₁ - fS y₂) := by abel
    rw [hsplit, inner_add_left]
    have h1 : ⟪fF y₁ - fF y₂, y₁ - y₂⟫_ℝ ≤ 0 := by
      simpa using hF_diss y₁ (Set.mem_univ y₁) y₂ (Set.mem_univ y₂)
    have h2 : ⟪fS y₁ - fS y₂, y₁ - y₂⟫_ℝ ≤ (KS : ℝ) * ‖y₁ - y₂‖ ^ 2 :=
      hfS.isOneSidedLipschitzOn Set.univ y₁ (Set.mem_univ y₁) y₂ (Set.mem_univ y₂)
    linarith
  · let u₁ : ℝ → E := fun s ↦ auxFlow fF fS hfF y₁ s y₁
    let u₂ : ℝ → E := fun s ↦ auxFlow fF fS hfF y₂ s y₂
    have hv : ∀ s ∈ Set.Ico (0 : ℝ) η,
        ODE.IsOneSidedLipschitzOn (fun z ↦ fF z + fS y₁) 0 Set.univ := fun _ _ ↦ by
      rw [ODE.isOneSidedLipschitzOn_iff]
      intro a _ b _
      simpa only [add_sub_add_right_eq_sub, zero_mul] using
        hF_diss a (Set.mem_univ a) b (Set.mem_univ b)
    have hu₁_cont : ContinuousOn u₁ (Set.Icc 0 η) :=
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_auxFlow fF fS hfF y₁ y₁ s).continuousAt).continuousOn
    have hu₂_cont : ContinuousOn u₂ (Set.Icc 0 η) :=
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_auxFlow fF fS hfF y₂ y₂ s).continuousAt).continuousOn
    have hu₁_d : ∀ s ∈ Set.Ico (0 : ℝ) η,
        HasDerivWithinAt u₁ (fF (u₁ s) + fS y₁) (Set.Ici s) s := fun s _ ↦
      (hasDerivAt_auxFlow fF fS hfF y₁ y₁ s).hasDerivWithinAt
    have hu₂_d : ∀ s ∈ Set.Ico (0 : ℝ) η,
        HasDerivWithinAt u₂ (fF (u₂ s) + fS y₂) (Set.Ici s) s := fun s _ ↦
      (hasDerivAt_auxFlow fF fS hfF y₂ y₂ s).hasDerivWithinAt
    have hS_lip : ‖fS y₂ - fS y₁‖ ≤ (KS : ℝ) * ‖y₁ - y₂‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hfS.dist_le_mul y₂ y₁
    have hgron := ODE.norm_sub_le_gronwallBound_of_isOneSidedLipschitzOn
      (v := fun _ z ↦ fF z + fS y₁) (s := fun _ ↦ Set.univ) (L := 0) (εx := 0)
      (εy := (KS : ℝ) * ‖y₁ - y₂‖) (δ := ‖y₁ - y₂‖) (a := 0) (b := η)
      hv hu₁_cont hu₁_d (fun _ _ ↦ by simp) (fun _ _ ↦ Set.mem_univ _)
      hu₂_cont hu₂_d (fun s _ ↦ by simpa [add_sub_add_left_eq_sub] using hS_lip)
      (fun _ _ ↦ Set.mem_univ _) (by simp [u₁, u₂]) η ⟨hη_pos.le, le_rfl⟩
    simp only [gronwallBound, ↓reduceIte, zero_add, sub_zero] at hgron
    rw [averagedForce_of_ne_zero fF fS hfF hη_pos.ne' y₁,
      averagedForce_of_ne_zero fF fS hfF hη_pos.ne' y₂, ← smul_sub, inner_smul_left,
      conj_trivial]
    have hinner : ⟪(u₁ η - y₁) - (u₂ η - y₂), y₁ - y₂⟫_ℝ ≤
        η * (KS : ℝ) * ‖y₁ - y₂‖ ^ 2 := by
      have hsub : (u₁ η - y₁) - (u₂ η - y₂) = (u₁ η - u₂ η) - (y₁ - y₂) := by abel
      rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : ⟪u₁ η - u₂ η, y₁ - y₂⟫_ℝ ≤ ‖u₁ η - u₂ η‖ * ‖y₁ - y₂‖ := real_inner_le_norm _ _
      have hmul := mul_le_mul_of_nonneg_right hgron (norm_nonneg (y₁ - y₂))
      nlinarith
    calc η⁻¹ * ⟪(u₁ η - y₁) - (u₂ η - y₂), y₁ - y₂⟫_ℝ
        ≤ η⁻¹ * (η * (KS : ℝ) * ‖y₁ - y₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (inv_pos.mpr hη_pos).le
      _ = (KS : ℝ) * ‖y₁ - y₂‖ ^ 2 := by field_simp [hη_pos.ne']

/-- Modified-equation contractivity stability (`eq:stab_mod_eq`): if `f_η` is one-sided Lipschitz
with constant `μ : ℝ` on `univ`, then the exact ODE trajectory `y(t)` and modified trajectory
`y_η(t)` satisfy `‖y(t) - y_η(t)‖ ≤ C(η) ∫_0^t exp(μ (t - s)) ‖f_F(y(s)) + f_S(y(s))‖ ds`
with `C(η) = (1 / 2) K_F exp(K_F η) η = O(η)`. -/
theorem norm_sub_modifiedFlow_le_integral {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS) {η μ : ℝ} (hη : 0 ≤ η)
    (hμ : ODE.IsOneSidedLipschitzOn (averagedForce fF fS hfF η) μ Set.univ)
    (y₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    let y := TauCeti.flowOfLipschitz (fun z ↦ fF z + fS z) (hfF.add hfS)
    let yEta := modifiedFlow hfF hfS hη
    let C := (1 / 2 : ℝ) * (KF : ℝ) * Real.exp ((KF : ℝ) * η) * η
    ‖y t y₀ - yEta t y₀‖ ≤
      C * ∫ s in (0 : ℝ)..t, Real.exp (μ * (t - s)) * ‖fF (y s y₀) + fS (y s y₀)‖ := by
  intro y yEta C
  let w : ℝ → E := fun s ↦ y s y₀ - yEta s y₀
  let w' : ℝ → E := fun s ↦ (fF (y s y₀) + fS (y s y₀)) - averagedForce fF fS hfF η (yEta s y₀)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (w' s) s := fun s ↦
    (TauCeti.hasDerivAt_flowOfLipschitz (hfF.add hfS) y₀ s).sub
      (hasDerivAt_modifiedFlow hfF hfS hη y₀ s)
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt
  have hy_cont : Continuous fun s : ℝ ↦ y s y₀ := continuous_iff_continuousAt.mpr fun s ↦
    (TauCeti.hasDerivAt_flowOfLipschitz (hfF.add hfS) y₀ s).continuousAt
  have hyEta_cont : Continuous fun s : ℝ ↦ yEta s y₀ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_modifiedFlow hfF hfS hη y₀ s).continuousAt
  have hw'_cont : Continuous w' :=
    ((hfF.add hfS).continuous.comp hy_cont).sub
      ((lipschitzWith_averagedForce hfF hfS hη).continuous.comp hyEta_cont)
  have hbound_δ : ∀ δ : ℝ, 0 < δ →
      ‖w t‖ ≤ δ * Real.exp (μ * t) * (1 + |μ| * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s)) +
        C * ∫ s in (0 : ℝ)..t, Real.exp (μ * (t - s)) * ‖fF (y s y₀) + fS (y s y₀)‖ := by
    intro δ hδ
    let ψ : ℝ → ℝ := fun s ↦ Real.sqrt (‖w s‖ ^ 2 + δ ^ 2)
    let ψ' : ℝ → ℝ := fun s ↦ ⟪w' s, w s⟫_ℝ / ψ s
    have hψ_pos : ∀ s : ℝ, 0 < ψ s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hψ_cont : Continuous ψ :=
      ((hw_cont.norm.pow 2).add continuous_const).sqrt
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
      have hinner_d : HasDerivAt (fun τ ↦ ‖w τ‖ ^ 2) (2 * ⟪w' s, w s⟫_ℝ) s := by
        have hi := (hw_deriv s).inner ℝ (hw_deriv s)
        have heq : (fun τ ↦ ⟪w τ, w τ⟫_ℝ) = fun τ ↦ ‖w τ‖ ^ 2 := by
          ext τ; exact real_inner_self_eq_norm_sq _
        rw [heq] at hi
        exact hi.congr_deriv (by rw [real_inner_comm (w s) (w' s)]; ring)
      refine ((hinner_d.add_const (δ ^ 2)).sqrt (by positivity)).congr_deriv ?_
      change 2 * ⟪w' s, w s⟫_ℝ / (2 * ψ s) = ψ' s
      dsimp [ψ']; field_simp [(hψ_pos s).ne']
    let g : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * ψ s
    let g' : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * (ψ' s - μ * ψ s)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-μ * τ)) (-μ * Real.exp (-μ * s)) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -μ * τ) (-μ) s := by
          simpa using (hasDerivAt_id' s).const_mul (-μ)
        exact (hlin.exp).congr_deriv (by ring)
      exact (hexp.mul (hψ_deriv s)).congr_deriv (by dsimp [g']; ring)
    have hψ'_cont : Continuous ψ' :=
      (hw'_cont.inner hw_cont).div hψ_cont fun s ↦ (hψ_pos s).ne'
    have hg'_cont : Continuous g' :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hψ'_cont.sub (continuous_const.mul hψ_cont))
    let rhs : ℝ → ℝ := fun s ↦
      Real.exp (-μ * s) * (|μ| * δ + C * ‖fF (y s y₀) + fS (y s y₀)‖)
    have hrhs_cont : Continuous rhs :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add (continuous_const.mul ((hfF.add hfS).continuous.comp hy_cont).norm))
    have hmono_le : ∀ s ∈ Set.Icc (0 : ℝ) t, g' s ≤ rhs s := fun s _ ↦ by
      have hψs_pos : 0 < ψ s := hψ_pos s
      have hw_le_ψ : ‖w s‖ ≤ ψ s := by
        rw [← Real.sqrt_sq (norm_nonneg (w s))]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hδ_le_ψ : δ ≤ ψ s := by
        rw [← Real.sqrt_sq hδ.le]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w s‖])
      have hinner_bd : ⟪w' s, w s⟫_ℝ ≤
          μ * ‖w s‖ ^ 2 + C * ‖fF (y s y₀) + fS (y s y₀)‖ * ‖w s‖ := by
        have hsplit : w' s =
            (averagedForce fF fS hfF η (y s y₀) - averagedForce fF fS hfF η (yEta s y₀)) +
              ((fF (y s y₀) + fS (y s y₀)) - averagedForce fF fS hfF η (y s y₀)) := by
          dsimp [w']; abel
        rw [hsplit, inner_add_left]
        have h1 : ⟪averagedForce fF fS hfF η (y s y₀) -
            averagedForce fF fS hfF η (yEta s y₀), w s⟫_ℝ ≤ μ * ‖w s‖ ^ 2 :=
          hμ (y s y₀) (Set.mem_univ _) (yEta s y₀) (Set.mem_univ _)
        have herr : ‖(fF (y s y₀) + fS (y s y₀)) - averagedForce fF fS hfF η (y s y₀)‖ ≤
            C * ‖fF (y s y₀) + fS (y s y₀)‖ := by
          rw [norm_sub_rev]
          exact (norm_averagedForce_sub_rhs_le fF fS hfF (y s y₀) hη).trans_eq
            (by dsimp [C]; ring)
        have h2 : ⟪(fF (y s y₀) + fS (y s y₀)) -
            averagedForce fF fS hfF η (y s y₀), w s⟫_ℝ ≤
            C * ‖fF (y s y₀) + fS (y s y₀)‖ * ‖w s‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
        linarith
      have hdiv_bd : ψ' s - μ * ψ s ≤ |μ| * δ + C * ‖fF (y s y₀) + fS (y s y₀)‖ := by
        rw [show ψ' s - μ * ψ s = (⟪w' s, w s⟫_ℝ - μ * ψ s ^ 2) / ψ s by
          dsimp [ψ']; field_simp [hψs_pos.ne']]
        rw [div_le_iff₀ hψs_pos]
        have hψ_sq : ψ s ^ 2 = ‖w s‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
        have hterm1 : μ * ‖w s‖ ^ 2 - μ * ψ s ^ 2 ≤ |μ| * δ * ψ s := by
          rw [hψ_sq]
          have heq : μ * ‖w s‖ ^ 2 - μ * (‖w s‖ ^ 2 + δ ^ 2) = (-μ) * δ * δ := by ring
          rw [heq]
          have hμ_le : -μ ≤ |μ| := neg_le_abs μ
          have h1 : (-μ) * δ * δ ≤ |μ| * δ * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ_le hδ.le) hδ.le
          exact h1.trans (mul_le_mul_of_nonneg_left hδ_le_ψ (by positivity))
        have hterm2 : C * ‖fF (y s y₀) + fS (y s y₀)‖ * ‖w s‖ ≤
            C * ‖fF (y s y₀) + fS (y s y₀)‖ * ψ s :=
          mul_le_mul_of_nonneg_left hw_le_ψ (by dsimp [C]; positivity)
        linarith
      exact mul_le_mul_of_nonneg_left hdiv_bd (Real.exp_pos _).le
    have hftc : g t - g 0 = ∫ s in (0 : ℝ)..t, g' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
        (hg'_cont.intervalIntegrable 0 t)).symm
    have hint_le : g t - g 0 ≤ ∫ s in (0 : ℝ)..t, rhs s := by
      rw [hftc]
      exact intervalIntegral.integral_mono_on ht (hg'_cont.intervalIntegrable 0 t)
        (hrhs_cont.intervalIntegrable 0 t) hmono_le
    have hg0 : g 0 = δ := by
      have hw0 : w 0 = 0 := by simp [w, y, yEta]
      simp [g, ψ, hw0, hδ.le]
    have hrhs_split : ∫ s in (0 : ℝ)..t, rhs s =
        |μ| * δ * (∫ s in (0 : ℝ)..t, Real.exp (-μ * s)) +
          C * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖ := by
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (|μ| * δ) * Real.exp (-μ * s)) volume 0 t :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t
      have h2 : IntervalIntegrable
          (fun s : ℝ ↦ C * (Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖)) volume 0 t :=
        (continuous_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).mul
          ((hfF.add hfS).continuous.comp hy_cont).norm)).intervalIntegrable 0 t
      have hcongr : rhs = fun s ↦ (|μ| * δ) * Real.exp (-μ * s) +
          C * (Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖) := by
        ext s; dsimp [rhs]; ring
      rw [hcongr, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hgt_le : Real.exp (-μ * t) * ψ t ≤ δ + (|μ| * δ * (∫ s in (0 : ℝ)..t, Real.exp (-μ * s)) +
        C * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖) := by
      rw [← hrhs_split, ← hg0]; change g t ≤ _; linarith
    have hw_le_ψt : ‖w t‖ ≤ ψ t := by
      rw [← Real.sqrt_sq (norm_nonneg (w t))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hexp_mul := mul_le_mul_of_nonneg_left hgt_le (Real.exp_pos (μ * t)).le
    have hleft : ‖w t‖ ≤ Real.exp (μ * t) * (Real.exp (-μ * t) * ψ t) := by
      have hc : Real.exp (μ * t) * (Real.exp (-μ * t) * ψ t) = ψ t := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    have hC_term : Real.exp (μ * t) *
        (C * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖) =
        C * ∫ s in (0 : ℝ)..t, Real.exp (μ * (t - s)) * ‖fF (y s y₀) + fS (y s y₀)‖ := by
      rw [show Real.exp (μ * t) * (C * ∫ s in (0 : ℝ)..t,
          Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖) =
          C * (Real.exp (μ * t) * ∫ s in (0 : ℝ)..t,
            Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖) by ring,
        ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hright : Real.exp (μ * t) *
        (δ + (|μ| * δ * (∫ s in (0 : ℝ)..t, Real.exp (-μ * s)) +
          C * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s) * ‖fF (y s y₀) + fS (y s y₀)‖)) =
        δ * Real.exp (μ * t) * (1 + |μ| * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s)) +
          C * ∫ s in (0 : ℝ)..t, Real.exp (μ * (t - s)) * ‖fF (y s y₀) + fS (y s y₀)‖ := by
      rw [mul_add, mul_add, hC_term]
      ring
    linarith
  let K0 : ℝ := Real.exp (μ * t) * (1 + |μ| * ∫ s in (0 : ℝ)..t, Real.exp (-μ * s))
  let target : ℝ := C * ∫ s in (0 : ℝ)..t, Real.exp (μ * (t - s)) * ‖fF (y s y₀) + fS (y s y₀)‖
  have hseq : ∀ n : ℕ, 1 ≤ n → ‖w t‖ ≤ (1 / (n : ℝ)) * K0 + target := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    exact (hbound_δ (1 / (n : ℝ)) hn_pos).trans_eq (by dsimp [K0, target]; ring)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * K0 + target) Filter.atTop
      (𝓝 (0 * K0 + target)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.mul_const K0).add tendsto_const_nhds
  rw [zero_mul, zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hseq⟩)

/-- Contractivity stability (`eq:stab_mod_eq`) directly from `ODE.IsDissipativeOn fF Set.univ`. -/
theorem norm_sub_modifiedFlow_le_of_dissipative {fF fS : E → E} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (hF_diss : ODE.IsDissipativeOn fF Set.univ) {η : ℝ} (hη : 0 ≤ η) (y₀ : E) {t : ℝ}
    (ht : 0 ≤ t) :
    let y := TauCeti.flowOfLipschitz (fun z ↦ fF z + fS z) (hfF.add hfS)
    let yEta := modifiedFlow hfF hfS hη
    let C := (1 / 2 : ℝ) * (KF : ℝ) * Real.exp ((KF : ℝ) * η) * η
    ‖y t y₀ - yEta t y₀‖ ≤
      C * ∫ s in (0 : ℝ)..t, Real.exp ((KS : ℝ) * (t - s)) * ‖fF (y s y₀) + fS (y s y₀)‖ :=
  norm_sub_modifiedFlow_le_integral hfF hfS hη
    (isOneSidedLipschitzOn_averagedForce_of_isDissipativeOn hfF hfS hF_diss hη) y₀ ht

end ModifiedStability

end ModifiedEquation

/-! ### Linear Stiffness Reduction (`src/mES.tex` §3.3, `eq:stiffness_condition_eta`) -/

section LinearStiffnessReduction

/-- Eigenvalue `φ(η λ_F)(λ_F + λ_S)` of the modified equation for `y' = λ_F y + λ_S y`. -/
noncomputable def modifiedLinearEigenvalue (η lamF lamS : ℝ) : ℝ :=
  expPhi (η * lamF) * (lamF + lamS)

/-- Definitional unfolding of `modifiedLinearEigenvalue`. -/
theorem modifiedLinearEigenvalue_def (η lamF lamS : ℝ) :
    modifiedLinearEigenvalue η lamF lamS = expPhi (η * lamF) * (lamF + lamS) := by rfl

@[simp, grind =]
theorem modifiedLinearEigenvalue_zero_eta (lamF lamS : ℝ) :
    modifiedLinearEigenvalue 0 lamF lamS = lamF + lamS := by
  simp [modifiedLinearEigenvalue_def]

/-- Exact linear auxiliary flow `u(s) = (e^{s λ_F} + s φ(s λ_F) λ_S) y`. -/
theorem auxFlow_linear_eq {lamF lamS : ℝ} (hfF : LipschitzWith ‖lamF‖₊ fun u : ℝ ↦ lamF * u)
    (y s : ℝ) :
    auxFlow (fun u : ℝ ↦ lamF * u) (fun u : ℝ ↦ lamS * u) hfF y s y =
      (Real.exp (s * lamF) + s * expPhi (s * lamF) * lamS) * y := by
  let ψ : ℝ → ℝ := fun τ ↦ (Real.exp (τ * lamF) + τ * expPhi (τ * lamF) * lamS) * y
  have hderiv : ∀ τ : ℝ, HasDerivAt ψ (lamF * ψ τ + lamS * y) τ := fun τ ↦ by
    have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * lamF)) (lamF * Real.exp (τ * lamF)) τ := by
      have hl : HasDerivAt (fun t : ℝ ↦ t * lamF) lamF τ := by
        simpa using (hasDerivAt_id' τ).mul_const lamF
      exact (hl.exp).congr_deriv (by ring)
    by_cases hlam : lamF = 0
    · subst hlam
      have hψ_eq : ψ = fun t : ℝ ↦ (1 + t * lamS) * y := by
        ext t; simp [ψ]
      rw [hψ_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * lamS) lamS τ := by
        simpa using ((hasDerivAt_id' τ).mul_const lamS).const_add 1
      have hd : HasDerivAt (fun t : ℝ ↦ (1 + t * lamS) * y) (lamS * y) τ :=
        h1.mul_const y
      simpa using hd
    · have hψ_eq : ψ = fun t : ℝ ↦
          (Real.exp (t * lamF) + (Real.exp (t * lamF) - 1) / lamF * lamS) * y := by
        ext t; dsimp [ψ]
        have hmul := mul_expPhi_real (t * lamF)
        have hm : t * expPhi (t * lamF) = (Real.exp (t * lamF) - 1) / lamF := by
          field_simp [hlam]; linarith
        rw [hm]
      rw [hψ_eq]
      have he2 : HasDerivAt (fun t : ℝ ↦ (Real.exp (t * lamF) - 1) / lamF * lamS)
          (Real.exp (τ * lamF) * lamS) τ := by
        have hsub : HasDerivAt (fun t : ℝ ↦ Real.exp (t * lamF) - 1)
            (lamF * Real.exp (τ * lamF)) τ := he1.sub_const 1
        exact ((hsub.div_const lamF).mul_const lamS).congr_deriv (by field_simp [hlam])
      have hsum := ((he1.add he2).mul_const y)
      refine hsum.congr_deriv ?_
      field_simp [hlam]; ring
  have h0 : ψ 0 = y := by simp [ψ]
  have heq := TauCeti.eq_flowOfLipschitz (lipschitzWith_add_const_me hfF (lamS * y)) hderiv s
  rw [h0] at heq
  rw [auxFlow_def _ _ hfF y (lipschitzWith_add_const_me hfF (lamS * y))]
  exact heq.symm

/-- Exact evaluation `averagedForce (lamF * ·) (lamS * ·) η y = modifiedLinearEigenvalue η lamF
lamS * y`. -/
theorem averagedForce_linear {lamF lamS : ℝ} (hfF : LipschitzWith ‖lamF‖₊ fun u : ℝ ↦ lamF * u)
    (η y : ℝ) :
    averagedForce (fun u : ℝ ↦ lamF * u) (fun u : ℝ ↦ lamS * u) hfF η y =
      modifiedLinearEigenvalue η lamF lamS * y := by
  by_cases hη : η = 0
  · subst hη; simp [modifiedLinearEigenvalue_zero_eta]; ring
  · rw [averagedForce_of_ne_zero _ _ hfF hη y, auxFlow_linear_eq hfF y η,
      modifiedLinearEigenvalue_def, smul_eq_mul]
    have hmul := mul_expPhi_real (η * lamF)
    have hphi : (Real.exp (η * lamF) - 1) * η⁻¹ = lamF * expPhi (η * lamF) := by
      field_simp [hη]; linarith
    calc η⁻¹ * ((Real.exp (η * lamF) + η * expPhi (η * lamF) * lamS) * y - y)
        = ((Real.exp (η * lamF) - 1) * η⁻¹ + expPhi (η * lamF) * lamS) * y := by
            field_simp [hη]; ring
      _ = (lamF * expPhi (η * lamF) + expPhi (η * lamF) * lamS) * y := by rw [hphi]
      _ = expPhi (η * lamF) * (lamF + lamS) * y := by ring

/-- Integral identity `expPhi x = ∫ θ in 0..1, Real.exp (θ * x)`. -/
theorem expPhi_eq_integral (x : ℝ) : expPhi x = ∫ θ in (0 : ℝ)..1, Real.exp (θ * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [expPhi_real_eq_div hx]
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ x⁻¹ * Real.exp (t * x)) (Real.exp (θ * x)) θ :=
      fun θ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ t * x) x θ := by
          simpa using (hasDerivAt_id' θ).mul_const x
        exact ((hlin.exp).const_mul x⁻¹).congr_deriv (by field_simp [hx])
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (θ * x)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hint]
    simp only [one_mul, zero_mul, Real.exp_zero]
    field_simp [hx]

/-- Monotonicity of `expPhi` on `ℝ`. -/
theorem monotone_expPhi : Monotone (expPhi : ℝ → ℝ) := by
  intro x₁ x₂ hx
  rw [expPhi_eq_integral x₁, expPhi_eq_integral x₂]
  have hi₁ : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (θ * x₁)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (θ * x₂)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  refine intervalIntegral.integral_mono_on zero_le_one hi₁ hi₂ fun θ hθ ↦ ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ.1)

/-- Monotonic decrease of the modified linear stiffness `|φ(η λ_F)(λ_F + λ_S)|` as `η ≥ 0`
increases, when `λ_F ≤ 0`. -/
theorem antitone_abs_modifiedLinearEigenvalue {lamF : ℝ} (lamS : ℝ) (hF : lamF ≤ 0) :
    AntitoneOn (fun η ↦ |modifiedLinearEigenvalue η lamF lamS|) (Set.Ici 0) := by
  intro η₁ _ η₂ _ hη
  dsimp only
  rw [modifiedLinearEigenvalue_def, modifiedLinearEigenvalue_def, abs_mul, abs_mul,
    abs_of_pos (expPhi_pos _), abs_of_pos (expPhi_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact monotone_expPhi (mul_le_mul_of_nonpos_right hη hF)

/-- Linear stiffness reduction (`eq:stiffness_condition_eta`): if `λ_F < 0`, `λ_S < 0`, and
`(-λ_F)⁻¹ + (-λ_S)⁻¹ ≤ η`, then `|modifiedLinearEigenvalue η lamF lamS| ≤ |λ_S|`. -/
theorem abs_modifiedLinearEigenvalue_le_of_inv_add_inv_le {η lamF lamS : ℝ}
    (hF : lamF < 0) (hS : lamS < 0) (hη : (-lamF)⁻¹ + (-lamS)⁻¹ ≤ η) :
    |modifiedLinearEigenvalue η lamF lamS| ≤ |lamS| := by
  have hF_pos : 0 < -lamF := neg_pos.mpr hF
  have hS_pos : 0 < -lamS := neg_pos.mpr hS
  have hη_pos : 0 < η := lt_of_lt_of_le (add_pos (inv_pos.mpr hF_pos) (inv_pos.mpr hS_pos)) hη
  have hphi_le : expPhi (η * lamF) ≤ (η * (-lamF))⁻¹ := by
    have hneg : η * lamF < 0 := mul_neg_of_pos_of_neg hη_pos hF
    rw [expPhi_real_eq_div hneg.ne]
    have hexp_pos : 0 < Real.exp (η * lamF) := Real.exp_pos _
    rw [show (Real.exp (η * lamF) - 1) / (η * lamF) = (1 - Real.exp (η * lamF)) / (η * (-lamF))
      from by field_simp [hη_pos.ne', hF.ne]; ring, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hη_pos hF_pos).le
  have hsum : -lamF + -lamS ≤ η * (-lamF) * (-lamS) := by
    have hmul := mul_le_mul_of_nonneg_right hη (mul_pos hF_pos hS_pos).le
    calc -lamF + -lamS = ((-lamF)⁻¹ + (-lamS)⁻¹) * (-lamF * -lamS) := by
          field_simp [hF.ne, hS.ne]; ring
      _ ≤ η * (-lamF * -lamS) := hmul
      _ = η * (-lamF) * (-lamS) := by ring
  rw [modifiedLinearEigenvalue_def, abs_mul, abs_of_pos (expPhi_pos _),
    abs_of_neg (by linarith : lamF + lamS < 0), abs_of_neg hS]
  calc expPhi (η * lamF) * -(lamF + lamS)
      ≤ (η * (-lamF))⁻¹ * (-lamF + -lamS) := by
          refine mul_le_mul_of_nonneg_right hphi_le (by linarith) |>.trans_eq (by ring)
    _ ≤ -lamS := by
        rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hη_pos hF_pos)]
        linarith

end LinearStiffnessReduction

/-! ### Non-Vacuity Witness for Modified Equation and Stiffness Reduction -/

section Witness

/-- Concrete witness instantiating `modifiedFlow` (`norm_sub_modifiedFlow_le_of_dissipative`)
and linear stiffness reduction (`abs_modifiedLinearEigenvalue_le_of_inv_add_inv_le`). -/
theorem exists_modified_equation_witness :
    ∃ (hfF : LipschitzWith 4 fun u : ℝ ↦ -4 * u) (hfS : LipschitzWith 1 fun u : ℝ ↦ -1 * u),
      ODE.IsDissipativeOn (fun u : ℝ ↦ -4 * u) Set.univ ∧
      |modifiedLinearEigenvalue (5 / 4) (-4) (-1)| ≤ |(-1 : ℝ)| ∧
      (let x := TauCeti.flowOfLipschitz (fun u : ℝ ↦ -4 * u + -1 * u) (hfF.add hfS) 1 1
       let xEta := modifiedFlow hfF hfS (by norm_num : (0 : ℝ) ≤ 1 / 10) 1 1
       ‖x - xEta‖ ≤ ((1 / 2 : ℝ) * 4 * Real.exp (4 * (1 / 10)) * (1 / 10)) *
         ∫ s in (0 : ℝ)..1, Real.exp (1 * (1 - s)) *
           ‖(-4 : ℝ) * TauCeti.flowOfLipschitz (fun u : ℝ ↦ -4 * u + -1 * u)
               (hfF.add hfS) s 1 +
             (-1 : ℝ) * TauCeti.flowOfLipschitz (fun u : ℝ ↦ -4 * u + -1 * u)
               (hfF.add hfS) s 1‖) := by
  have hfF : LipschitzWith 4 fun u : ℝ ↦ -4 * u := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show -4 * u - -4 * v = -4 * (u - v) by ring, abs_mul]
    norm_num
  have hfS : LipschitzWith 1 fun u : ℝ ↦ -1 * u := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show -1 * u - -1 * v = -(u - v) by ring, abs_neg]
    simp
  have hF_diss : ODE.IsDissipativeOn (fun u : ℝ ↦ -4 * u) Set.univ := by
    rw [ODE.isDissipativeOn_iff]
    intro u _ v _
    rw [show (-4 : ℝ) * u - (-4 : ℝ) * v = (-4 : ℝ) • (u - v) by ring, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖u - v‖]
  refine ⟨hfF, hfS, hF_diss, ?_, ?_⟩
  · exact abs_modifiedLinearEigenvalue_le_of_inv_add_inv_le
      (by norm_num) (by norm_num) (by norm_num)
  · exact norm_sub_modifiedFlow_le_of_dissipative hfF hfS hF_diss
      (by norm_num : (0 : ℝ) ≤ 1 / 10) 1 (by norm_num : (0 : ℝ) ≤ 1)

end Witness

end Papers.arxiv_2401_01745
