module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.SimpleIteration
public import Papers.arxiv_2401_00310.VariationalLemmas

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kantorovich Constants and First Derivative of the Periodic Defect Operator

This module formalizes the constants $\rho_0(x, u)$ and $\rho_2$ in equations (3.14)–(3.15),
the Appendix norm estimate (A.3), and the first Fréchet derivative of the periodic defect
operator $P(x) = \mathcal{F}(x) - x$ in Zuyev and Benner (`arXiv:2401.00310v1`):

- The defect norm bound $\rho_0(x, u)$ in (3.14) (`newtonBoundRho0`) and Appendix inequality
  (A.3) (`norm_periodicDefectOperator_le_newtonBoundRho0`), together with the second-derivative
  constant $\rho_2$ in (3.15) (`newtonBoundRho2`).
- Equivalence of zeros of $P(x)$ with periodic Carathéodory solutions
  (`periodicDefectOperator_eq_zero_iff_periodic_solution`), Fréchet differentiability of $P$
  (`hasFDerivAt_periodicDefectOperator`), and the periodic boundary lifting operator
  (`periodicBoundaryLiftCLM`, `periodicDefectDerivCLM_eq_comp_lift`).

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Part 2: Constants $\rho_0(x, u)$ and $\rho_2$ (Equations (3.14)–(3.15), (A.3)) -/

/-- **Equation (3.14)**: upper bound $\rho_0(x, u)$ on $\|P(x)\|$:
$$\rho_0(x, u) = \|x\| + \frac{M (e^{\omega \tau} - 1)(1 + M R_\tau e^{\omega \tau})}{\omega}
\left(\|u\|_{L^\infty[0, \tau]} + \sup_{t \in [0, \tau]} \|g(x(t))\|\right).$$ -/
noncomputable def newtonBoundRho0 {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M ω : ℝ) : ℝ :=
  ‖x‖ + (M * (Real.exp (ω * τ) - 1) * (1 + M * resolventNormR A τ * Real.exp (ω * τ)) / ω) *
    (controlEssSupNorm τ u + ⨆ t : TimeInterval τ, ‖g (x t)‖)

theorem newtonBoundRho0_def {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n)
    (u : ℝ → StateVec n) (x : TrajSpace n τ) (M ω : ℝ) :
    newtonBoundRho0 A g u x M ω =
      ‖x‖ + (M * (Real.exp (ω * τ) - 1) * (1 + M * resolventNormR A τ * Real.exp (ω * τ)) / ω) *
        (controlEssSupNorm τ u + ⨆ t : TimeInterval τ, ‖g (x t)‖) := by rfl

theorem newtonBoundRho0_nonneg {n : ℕ} {τ M ω : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g : StateVec n → StateVec n}
    (u : ℝ → StateVec n) {x : TrajSpace n τ} (hg : ContinuousOn g (Set.range x))
    (hM : 1 ≤ M) (hω : 0 < ω) :
    0 ≤ newtonBoundRho0 A g u x M ω := by
  rw [newtonBoundRho0_def]
  have hM0 : 0 ≤ M := by linarith
  have hR0 : 0 ≤ resolventNormR A τ := resolventNormR_nonneg A τ
  have hexp0 : 0 ≤ Real.exp (ω * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω.le hτ))
  have hcont_gx : Continuous (fun t : TimeInterval τ ↦ ‖g (x t)‖) :=
    (hg.comp_continuous x.continuous fun t ↦ Set.mem_range_self t).norm
  have hbdd : BddAbove (Set.range fun t : TimeInterval τ ↦ ‖g (x t)‖) :=
    (isCompact_range hcont_gx).bddAbove
  have hsup0 : 0 ≤ ⨆ t : TimeInterval τ, ‖g (x t)‖ :=
    le_ciSup_of_le hbdd (initTime hτ) (norm_nonneg _)
  have hu0 : 0 ≤ controlEssSupNorm τ u := controlEssSupNorm_nonneg τ u
  positivity

/-- **Equation (3.15)**: upper bound $\rho_2$ on $\|P''(x)\|$:
$$\rho_2 = \frac{\sqrt{n} \bar H M (e^{\omega \tau} - 1)(1 + M R_\tau e^{\omega \tau})}{\omega}.$$
-/
noncomputable def newtonBoundRho2 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ Hbar M ω : ℝ) : ℝ :=
  Real.sqrt n * Hbar * M * (Real.exp (ω * τ) - 1) *
    (1 + M * resolventNormR A τ * Real.exp (ω * τ)) / ω

theorem newtonBoundRho2_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (τ Hbar M ω : ℝ) :
    newtonBoundRho2 n A τ Hbar M ω =
      Real.sqrt n * Hbar * M * (Real.exp (ω * τ) - 1) *
        (1 + M * resolventNormR A τ * Real.exp (ω * τ)) / ω := by rfl

theorem newtonBoundRho2_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {τ Hbar M ω : ℝ}
    (hτ : 0 ≤ τ) (hHbar : 0 ≤ Hbar) (hM : 1 ≤ M) (hω : 0 < ω) :
    0 ≤ newtonBoundRho2 n A τ Hbar M ω := by
  rw [newtonBoundRho2_def]
  have hM0 : 0 ≤ M := by linarith
  have hR0 : 0 ≤ resolventNormR A τ := resolventNormR_nonneg A τ
  have hexp0 : 0 ≤ Real.exp (ω * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω.le hτ))
  positivity

private lemma integral_exp_omega_sub_local {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s))) = (Real.exp (ω * t) - 1) / ω := by
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r ↦ -Real.exp (ω * (t - r)) / ω) (Real.exp (ω * (t - s))) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ ω * (t - r)) (-ω) s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul ω
      have h2 := (h1.exp.neg).div_const ω
      simpa [mul_div_cancel_right₀ _ hω.ne'] using h2
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ω * (t - s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

private lemma integral_exp_omega_local {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (ω * s)) = (Real.exp (ω * t) - 1) / ω := by
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r ↦ Real.exp (ω * r) / ω) (Real.exp (ω * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r ↦ ω * r) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have h2 := h1.exp.div_const ω
    simpa [mul_div_cancel_right₀ _ hω.ne'] using h2
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ω * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.exp_zero, sub_div]

private lemma integrableOn_exp_clm_apply {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc 0 τ) volume) (t : ℝ) :
    IntegrableOn (fun s ↦ matExpCLM A (t - s) (f s)) (Set.Icc 0 τ) volume := by
  have hcont : Continuous (fun s ↦ matExpCLM A (t - s)) :=
    (continuous_matExpCLM A).comp (continuous_const.sub continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
    (f := fun s ↦ matExpCLM A (t - s)) hcont.continuousOn
  refine Integrable.mono' (g := fun s ↦ C * ‖f s‖) (hf.norm.const_mul C) ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hcont.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    exact ((matExpCLM A (t - s)).le_opNorm (f s)).trans
      (mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg (f s)))

/-- Exponential trajectory norm bound under assumption $(A2)$:
$\|e^{tA} \xi_0\|_X \le M e^{\omega \tau} \|\xi_0\|$. -/
theorem norm_expTrajCLM_apply_le_local {n : ℕ} {τ M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA2 : HasExpGrowthBound A τ M ω) (ξ₀ : StateVec n) :
    ‖(expTrajCLM A ξ₀ : TrajSpace n τ)‖ ≤ M * Real.exp (ω * τ) * ‖ξ₀‖ := by
  rcases hasExpGrowthBound_iff.mp hA2 with ⟨hM, hω, hexp⟩
  have hM0 : 0 ≤ M := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [expTrajCLM_apply]
  have ht_mem : (t : ℝ) ∈ Set.Icc (-τ) τ := ⟨by linarith [t.2.1, hτ], t.2.2⟩
  have h1 : ‖matExpCLM A (t : ℝ)‖ ≤ M * Real.exp (ω * τ) := by
    rw [norm_matExpCLM]
    refine (hexp (t : ℝ) ht_mem).trans ?_
    rw [abs_of_nonneg t.2.1]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hω.le)) hM0
  exact ((matExpCLM A (t : ℝ)).le_opNorm ξ₀).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ₀))

/-- Volterra forcing trajectory norm bound under assumption $(A2)$ and an a.e. $L^\infty$ forcing
bound on $[0, \tau]$. -/
theorem norm_volterraForcingTraj_le_ae {n : ℕ} {τ M ω C : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA2 : HasExpGrowthBound A τ M ω)
    {f : ℝ → StateVec n} (hf : IntegrableOn f (Set.Icc 0 τ) volume)
    (hC : 0 ≤ C) (hbnd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖f s‖ ≤ C) :
    ‖volterraForcingTraj hτ A f‖ ≤ (M * (Real.exp (ω * τ) - 1) / ω) * C := by
  rcases hasExpGrowthBound_iff.mp hA2 with ⟨hM, hω, hexp⟩
  have hM0 : 0 ≤ M := by linarith
  have hexp_nn : 0 ≤ Real.exp (ω * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω.le hτ))
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [volterraForcingTraj_apply_of_integrableOn hτ A hf t]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have htτ : (t : ℝ) ≤ τ := t.2.2
  have hsub : Set.Ioc 0 (t : ℝ) ⊆ Set.Icc 0 τ := fun s hs ↦ ⟨hs.1.le, hs.2.trans htτ⟩
  have hint_lhs : IntegrableOn (fun s ↦ ‖matExpCLM A ((t : ℝ) - s) (f s)‖)
      (Set.Ioc 0 (t : ℝ)) volume :=
    ((integrableOn_exp_clm_apply A hf (t : ℝ)).mono_set hsub).norm
  have hint_rhs : IntegrableOn (fun s ↦ M * C * Real.exp (ω * ((t : ℝ) - s)))
      (Set.Ioc 0 (t : ℝ)) volume := by
    have hcont : Continuous (fun s ↦ M * C * Real.exp (ω * ((t : ℝ) - s))) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (t : ℝ)),
      ‖matExpCLM A ((t : ℝ) - s) (f s)‖ ≤ M * C * Real.exp (ω * ((t : ℝ) - s)) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hbnd
    have h2 : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (t : ℝ)), s ∈ Set.Ioc 0 (t : ℝ) :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1, h2] with s hfs hs
    have hts_mem : (t : ℝ) - s ∈ Set.Icc (-τ) τ :=
      ⟨by linarith [hs.2, ht0, htτ], by linarith [hs.1, htτ]⟩
    have hts_nn : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
    have hE : ‖matExpCLM A ((t : ℝ) - s)‖ ≤ M * Real.exp (ω * ((t : ℝ) - s)) := by
      rw [norm_matExpCLM]
      simpa [abs_of_nonneg hts_nn] using hexp ((t : ℝ) - s) hts_mem
    calc ‖matExpCLM A ((t : ℝ) - s) (f s)‖
        ≤ ‖matExpCLM A ((t : ℝ) - s)‖ * ‖f s‖ := (matExpCLM A ((t : ℝ) - s)).le_opNorm (f s)
      _ ≤ (M * Real.exp (ω * ((t : ℝ) - s))) * C :=
          mul_le_mul hE hfs (norm_nonneg _) (by positivity)
      _ = M * C * Real.exp (ω * ((t : ℝ) - s)) := by ring
  calc ‖∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (f s)‖
      ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖matExpCLM A ((t : ℝ) - s) (f s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ = ∫ s in Set.Ioc 0 (t : ℝ), ‖matExpCLM A ((t : ℝ) - s) (f s)‖ :=
        intervalIntegral.integral_of_le ht0
    _ ≤ ∫ s in Set.Ioc 0 (t : ℝ), M * C * Real.exp (ω * ((t : ℝ) - s)) :=
        setIntegral_mono_ae_restrict hint_lhs hint_rhs hae
    _ = ∫ s in (0 : ℝ)..(t : ℝ), M * C * Real.exp (ω * ((t : ℝ) - s)) :=
        (intervalIntegral.integral_of_le ht0).symm
    _ = M * C * ((Real.exp (ω * (t : ℝ)) - 1) / ω) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_omega_sub_local hω (t : ℝ)]
    _ ≤ M * C * ((Real.exp (ω * τ) - 1) / ω) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htτ hω.le)) 1) hω.le
    _ = (M * (Real.exp (ω * τ) - 1) / ω) * C := by ring

/-- Exponentially weighted integral norm bound $\left\|\int_0^\tau e^{-sA} f(s)\,ds\right\| \le
\frac{M(e^{\omega\tau} - 1)}{\omega} C$ under assumption $(A2)$. -/
theorem norm_exp_neg_integral_le_ae {n : ℕ} {τ M ω C : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA2 : HasExpGrowthBound A τ M ω)
    {f : ℝ → StateVec n} (hf : IntegrableOn f (Set.Icc 0 τ) volume)
    (hbnd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖f s‖ ≤ C) :
    ‖∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s)‖ ≤ (M * (Real.exp (ω * τ) - 1) / ω) * C := by
  rcases hasExpGrowthBound_iff.mp hA2 with ⟨hM, hω, hexp⟩
  have hM0 : 0 ≤ M := by linarith
  have hint0 : IntegrableOn (fun s ↦ matExpCLM A (-s) (f s)) (Set.Icc 0 τ) volume := by
    simpa [zero_sub] using integrableOn_exp_clm_apply A hf 0
  have hint_lhs : IntegrableOn (fun s ↦ ‖matExpCLM A (-s) (f s)‖) (Set.Ioc 0 τ) volume :=
    (hint0.mono_set Set.Ioc_subset_Icc_self).norm
  have hint_rhs : IntegrableOn (fun s ↦ M * C * Real.exp (ω * s)) (Set.Ioc 0 τ) volume :=
    ((continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 τ),
      ‖matExpCLM A (-s) (f s)‖ ≤ M * C * Real.exp (ω * s) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hbnd
    have h2 : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 τ), s ∈ Set.Ioc 0 τ :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1, h2] with s hfs hs
    have hns_mem : -s ∈ Set.Icc (-τ) τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hE : ‖matExpCLM A (-s)‖ ≤ M * Real.exp (ω * s) := by
      rw [norm_matExpCLM]
      simpa [abs_neg, abs_of_nonneg hs.1.le] using hexp (-s) hns_mem
    calc ‖matExpCLM A (-s) (f s)‖
        ≤ ‖matExpCLM A (-s)‖ * ‖f s‖ := (matExpCLM A (-s)).le_opNorm (f s)
      _ ≤ (M * Real.exp (ω * s)) * C :=
          mul_le_mul hE hfs (norm_nonneg _) (by positivity)
      _ = M * C * Real.exp (ω * s) := by ring
  calc ‖∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (f s)‖
      ≤ ∫ s in (0 : ℝ)..τ, ‖matExpCLM A (-s) (f s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hτ
    _ = ∫ s in Set.Ioc 0 τ, ‖matExpCLM A (-s) (f s)‖ :=
        intervalIntegral.integral_of_le hτ
    _ ≤ ∫ s in Set.Ioc 0 τ, M * C * Real.exp (ω * s) :=
        setIntegral_mono_ae_restrict hint_lhs hint_rhs hae
    _ = ∫ s in (0 : ℝ)..τ, M * C * Real.exp (ω * s) :=
        (intervalIntegral.integral_of_le hτ).symm
    _ = M * C * ((Real.exp (ω * τ) - 1) / ω) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_omega_local hω τ]
    _ = (M * (Real.exp (ω * τ) - 1) / ω) * C := by ring

/-- **Appendix equation (A.3)**: under assumptions $(A1)$ and $(A2)$, for any
continuous trajectory $x$ on which $g$ is continuous and any admissible control
$u \in L^\infty([0, \tau]; \mathbb{R}^n)$, $\|P(x)\| \le \rho_0(x, u)$. -/
theorem norm_periodicDefectOperator_le_newtonBoundRho0 {n : ℕ} {τ M ω : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g : StateVec n → StateVec n} {u : ℝ → StateVec n}
    {x : TrajSpace n τ} (hA1 : HasNonresonantPeriod A τ) (hA2 : HasExpGrowthBound A τ M ω)
    (hg : ContinuousOn g (Set.range x)) (hu : IsAdmissibleControl τ u) :
    ‖periodicDefectOperator hτ A g u x‖ ≤ newtonBoundRho0 A g u x M ω := by
  have hM0 : 0 ≤ M := by linarith [(hasExpGrowthBound_iff.mp hA2).1]
  have hcont_gx : Continuous (fun t : TimeInterval τ ↦ ‖g (x t)‖) :=
    (hg.comp_continuous x.continuous fun t ↦ Set.mem_range_self t).norm
  have hbdd : BddAbove (Set.range fun t : TimeInterval τ ↦ ‖g (x t)‖) :=
    (isCompact_range hcont_gx).bddAbove
  let G : ℝ := ⨆ t : TimeInterval τ, ‖g (x t)‖
  have hG0 : 0 ≤ G := le_ciSup_of_le hbdd (initTime hτ) (norm_nonneg _)
  let C : ℝ := controlEssSupNorm τ u + G
  have hC0 : 0 ≤ C := add_nonneg (controlEssSupNorm_nonneg τ u) hG0
  have hcont_g : Continuous (fun s ↦ g (trajAt hτ x s)) :=
    hg.comp_continuous (continuous_trajAt hτ x) fun s ↦ by
      rw [trajAt_def]
      exact Set.mem_range_self _
  have hint_f : IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume :=
    hcont_g.continuousOn.integrableOn_Icc.add hu.integrableOn
  have hae_f : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖g (trajAt hτ x s) + u s‖ ≤ C := by
    have hmem : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), s ∈ Set.Icc 0 τ :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hu.ae_norm_le, hmem] with s hus hs
    have hgs : ‖g (trajAt hτ x s)‖ ≤ G := by
      rw [trajAt_of_mem hτ x hs]
      exact le_ciSup hbdd ⟨s, hs⟩
    calc ‖g (trajAt hτ x s) + u s‖
        ≤ ‖g (trajAt hτ x s)‖ + ‖u s‖ := norm_add_le _ _
      _ ≤ G + controlEssSupNorm τ u := add_le_add hgs hus
      _ = C := add_comm _ _
  have hvol : ‖volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)‖ ≤
      (M * (Real.exp (ω * τ) - 1) / ω) * C :=
    norm_volterraForcingTraj_le_ae hτ hA2 hint_f hC0 hae_f
  have hc_norm : ‖periodicInitialValue hτ A g u x‖ ≤
      resolventNormR A τ * ((M * (Real.exp (ω * τ) - 1) / ω) * C) := by
    have hunit : IsUnit (matExp A (-τ) - 1).det :=
      isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)
    have hc_mul : matCLM (matExp A (-τ) - 1) (periodicInitialValue hτ A g u x) =
        ∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s) := by
      rw [periodicInitialValue_def, ← matCLM_mul_apply, Matrix.mul_nonsing_inv _ hunit,
        matCLM_one, ContinuousLinearMap.id_apply]
    have hc_eq : periodicInitialValue hτ A g u x =
        matCLM (matExp A (-τ) - 1)⁻¹
          (matCLM (matExp A (-τ) - 1) (periodicInitialValue hτ A g u x)) := by
      rw [← matCLM_mul_apply, Matrix.nonsing_inv_mul _ hunit, matCLM_one,
        ContinuousLinearMap.id_apply]
    rw [hc_eq, hc_mul]
    calc ‖matCLM (matExp A (-τ) - 1)⁻¹
            (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s))‖
        ≤ ‖matCLM (matExp A (-τ) - 1)⁻¹‖ *
            ‖∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s)‖ :=
          (matCLM (matExp A (-τ) - 1)⁻¹).le_opNorm _
      _ ≤ resolventNormR A τ * ((M * (Real.exp (ω * τ) - 1) / ω) * C) := by
          rw [norm_matCLM, ← resolventNormR_def]
          exact mul_le_mul_of_nonneg_left
            (norm_exp_neg_integral_le_ae hτ hA2 hint_f hae_f) (resolventNormR_nonneg A τ)
  rw [periodicDefectOperator_def, periodicPicardOperator_def, newtonBoundRho0_def]
  calc ‖expTrajCLM A (periodicInitialValue hτ A g u x) +
          volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s) - x‖
      ≤ ‖expTrajCLM A (periodicInitialValue hτ A g u x) +
          volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)‖ + ‖x‖ := norm_sub_le _ _
    _ ≤ (‖expTrajCLM A (periodicInitialValue hτ A g u x)‖ +
          ‖volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)‖) + ‖x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (M * Real.exp (ω * τ) * ‖periodicInitialValue hτ A g u x‖ +
          (M * (Real.exp (ω * τ) - 1) / ω) * C) + ‖x‖ :=
        add_le_add (add_le_add (norm_expTrajCLM_apply_le_local hτ hA2 _) hvol) le_rfl
    _ ≤ (M * Real.exp (ω * τ) *
            (resolventNormR A τ * ((M * (Real.exp (ω * τ) - 1) / ω) * C)) +
          (M * (Real.exp (ω * τ) - 1) / ω) * C) + ‖x‖ := by
        refine add_le_add (add_le_add ?_ le_rfl) le_rfl
        exact mul_le_mul_of_nonneg_left hc_norm (by positivity)
    _ = ‖x‖ + (M * (Real.exp (ω * τ) - 1) *
          (1 + M * resolventNormR A τ * Real.exp (ω * τ)) / ω) * C := by ring

/-! ### Part 3: Periodic Zeros, First Derivative $P'(x)$, and Boundary Lift -/

/-- Zeros of the periodic defect operator $P(x) = \mathcal{F}(x) - x$ coincide with $\tau$-periodic
Carathéodory solutions of system (1.1)–(1.2) under nonresonance $(A1)$. -/
theorem periodicDefectOperator_eq_zero_iff_periodic_solution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g : StateVec n → StateVec n} {u : ℝ → StateVec n}
    {x : TrajSpace n τ} (hA1 : HasNonresonantPeriod A τ)
    (hint : IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume) :
    periodicDefectOperator hτ A g u x = 0 ↔
      IsCaratheodorySolution hτ A g u x ∧ SatisfiesPeriodicBC hτ x := by
  have hB : (boundaryMatrix (periodicBoundaryFunctional hτ) A).det ≠ 0 :=
    (det_boundaryMatrix_periodicBoundaryFunctional_ne_zero_iff hτ A).mpr hA1
  have hF_eq : picardBoundaryOperator hτ (periodicBoundaryFunctional hτ) A g u 0 x =
      periodicPicardOperator hτ A g u x := by
    rw [picardBoundaryOperator_def, periodicPicardOperator_def,
      boundaryConstFunctional_periodicBoundaryFunctional_eq hτ g u x hA1 hint]
  rw [periodicDefectOperator_eq_zero_iff, ← hF_eq,
    ← isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint hτ
      (periodicBoundaryFunctional hτ) A g u 0 x hB hint,
    satisfiesAffineBC_periodicBoundaryFunctional_zero_iff]

/-- Existence of a compact neighborhood $K \subseteq D$ containing uniform closed balls of radius
$\delta > 0$ around all points of a trajectory $x \in X_D$ in an open domain $D$. -/
theorem exists_compact_nbhd_subset_isOpen {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Set (StateVec n)} (hD_open : IsOpen D)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    ∃ K : Set (StateVec n), IsCompact K ∧ K ⊆ D ∧
      ∃ δ > 0, ∀ t : TimeInterval τ, Metric.closedBall (x t) δ ⊆ K := by
  have hball : ∀ t : TimeInterval τ,
      ∃ r > 0, Metric.closedBall (x t) (2 * r) ⊆ D := by
    intro t
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hD_open (x t) (trajectoryInDomain_iff.mp hx t)
    refine ⟨R / 3, by positivity, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  choose r hr_pos hr_sub using hball
  obtain ⟨s, hs⟩ := (isCompact_range x.continuous).elim_finite_subcover
    (fun t : TimeInterval τ ↦ Metric.ball (x t) (r t))
    (fun _ ↦ Metric.isOpen_ball)
    (fun ξ ⟨t, ht⟩ ↦ Set.mem_iUnion.mpr ⟨t, ht ▸ Metric.mem_ball_self (hr_pos t)⟩)
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmem := hs ⟨initTime hτ, rfl⟩
    simp [hempty] at hmem
  refine ⟨⋃ t ∈ s, Metric.closedBall (x t) (2 * r t),
    s.isCompact_biUnion fun t _ ↦ isCompact_closedBall _ _,
    Set.iUnion₂_subset fun t _ ↦ hr_sub t,
    s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ hr_pos t, ?_⟩
  intro t y hy
  obtain ⟨t₀, ht₀s, ht₀⟩ := Set.mem_iUnion₂.mp (hs ⟨t, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨t₀, ht₀s, ?_⟩
  rw [Metric.mem_closedBall] at hy ⊢
  rw [Metric.mem_ball] at ht₀
  have hδ_le : s.inf' hs_ne r ≤ r t₀ := Finset.inf'_le r ht₀s
  linarith [dist_triangle y (x t) (x t₀)]

/-- Openness of $X_D$ in $X$: any trajectory $x$ in an open domain $D$ has a neighborhood in $X$
whose elements remain in $D$. -/
theorem eventually_trajectoryInDomain {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Set (StateVec n)} (hD_open : IsOpen D)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    ∀ᶠ y in 𝓝 x, TrajectoryInDomain D y := by
  obtain ⟨K, -, hK_sub, δ, hδ_pos, hK_ball⟩ :=
    exists_compact_nbhd_subset_isOpen hτ hD_open hx
  filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy
  rw [trajectoryInDomain_iff]
  intro t
  have hdist : dist (y t) (x t) ≤ δ :=
    (ContinuousMap.dist_apply_le_dist t).trans (Metric.mem_ball.mp hy).le
  exact hK_sub (hK_ball t (Metric.mem_closedBall.mpr hdist))

private lemma picardBoundaryDerivCLM_periodic_eq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hA1 : HasNonresonantPeriod A τ)
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) :
    picardBoundaryDerivCLM hτ (periodicBoundaryFunctional hτ) A g' x =
      periodicPicardDerivCLM hτ A g' x := by
  ext δx t : 2
  rw [picardBoundaryDerivCLM_apply_of_continuous hτ (periodicBoundaryFunctional hτ) A hcont δx,
    picardBoundaryDeriv_def, boundaryConstDeriv_periodicBoundaryFunctional_eq hτ hA1 hcont δx,
    periodicPicardDerivCLM_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousMap.add_apply,
    periodicConstDerivCLM_apply hτ A hcont δx, volterraLinearTraj_def,
    periodicVolterraLinearCLM_apply_of_continuous hτ A hcont δx]

/-- **First Fréchet derivative of $P(x) = \mathcal{F}(x) - x$**: on an open domain $D$, under
$(A1)$ and $(A2)$ and admissibility of $u$, $P$ is Fréchet differentiable at every $x \in X_D$ with
derivative `periodicDefectDerivCLM hτ A g' x`. -/
theorem hasFDerivAt_periodicDefectOperator {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Set (StateVec n)} (hD_open : IsOpen D)
    {g : StateVec n → StateVec n} {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → StateVec n} (hA1 : HasNonresonantPeriod A τ)
    (hA2_jac : HasJacobianBoundOn D g g' L) (hu : IsAdmissibleControl τ u)
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) :
    HasFDerivAt (periodicDefectOperator hτ A g u)
      (periodicDefectDerivCLM hτ A g' x) x := by
  have hcont : Continuous (fun s ↦ g' (trajAt hτ x s)) :=
    (hasJacobianBoundOn_iff.mp hA2_jac).2.1.comp_continuous (continuous_trajAt hτ x) fun s ↦
      hx.trajAt_mem hτ s
  have hB : (boundaryMatrix (periodicBoundaryFunctional hτ) A).det ≠ 0 :=
    (det_boundaryMatrix_periodicBoundaryFunctional_ne_zero_iff hτ A).mpr hA1
  have hF_deriv : HasFDerivAt (picardBoundaryOperator hτ (periodicBoundaryFunctional hτ) A g u 0)
      (periodicPicardDerivCLM hτ A g' x) x := by
    rw [← picardBoundaryDerivCLM_periodic_eq hτ hA1 hcont]
    exact hasFDerivAt_picardBoundaryOperator hτ (periodicBoundaryFunctional hτ) A hD_open 0 hB
      hA2_jac hu hx
  have hF_eq : periodicPicardOperator hτ A g u =ᶠ[𝓝 x]
      picardBoundaryOperator hτ (periodicBoundaryFunctional hτ) A g u 0 := by
    filter_upwards [eventually_trajectoryInDomain hτ hD_open hx] with y hy
    have hint_y := hA2_jac.integrableOn_add_control hτ Set.Subset.rfl hy hu
    rw [periodicPicardOperator_def, picardBoundaryOperator_def,
      boundaryConstFunctional_periodicBoundaryFunctional_eq hτ g u y hA1 hint_y]
  have hP_deriv : HasFDerivAt (periodicPicardOperator hτ A g u)
      (periodicPicardDerivCLM hτ A g' x) x :=
    hF_deriv.congr_of_eventuallyEq hF_eq
  have hfun : periodicDefectOperator hτ A g u = fun y ↦ periodicPicardOperator hτ A g u y - y :=
    funext (periodicDefectOperator_def hτ A g u)
  rw [hfun, periodicDefectDerivCLM_def]
  exact hP_deriv.sub (hasFDerivAt_id x)

/-- Bounded linear lifting operator sending a Volterra trajectory $v \in X$ to
$t \mapsto v(t) + e^{tA}(e^{-\tau A} - I)^{-1} e^{-\tau A} v(\tau)$. -/
noncomputable def periodicBoundaryLiftCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) : TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  ContinuousLinearMap.id ℝ (TrajSpace n τ) +
    (expTrajCLM A).comp
      ((matCLM (matExp A (-τ) - 1)⁻¹).comp
        ((matExpCLM A (-τ)).comp (evalTrajCLM (finalTime hτ))))

theorem periodicBoundaryLiftCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    periodicBoundaryLiftCLM hτ A =
      ContinuousLinearMap.id ℝ (TrajSpace n τ) +
        (expTrajCLM A).comp
          ((matCLM (matExp A (-τ) - 1)⁻¹).comp
            ((matExpCLM A (-τ)).comp (evalTrajCLM (finalTime hτ)))) := by rfl

/-- Decomposition of $P'(x)$ in terms of `periodicBoundaryLiftCLM` and
`periodicVolterraLinearCLM`. -/
theorem periodicDefectDerivCLM_eq_comp_lift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    periodicDefectDerivCLM hτ A g' x =
      (periodicBoundaryLiftCLM hτ A).comp (periodicVolterraLinearCLM hτ A g' x) -
        ContinuousLinearMap.id ℝ (TrajSpace n τ) := by
  ext δx t : 2
  rw [periodicDefectDerivCLM_def, periodicPicardDerivCLM_def, periodicConstDerivCLM_def,
    periodicBoundaryLiftCLM_def]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousMap.sub_apply, ContinuousMap.add_apply]
  abel

end Papers.arxiv_2401_00310
