module

public import PaperLib.Analysis.ODE.RetardedEquation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Delay Differential Equations for Data-Driven Discovery

Formalization of the four benchmark delay differential equations (Examples 1–4), the Section 6.1–6.4
model parameter regimes, and the Section 6.2 Footnote 4 trigonometric collinearity identity from
Pecile, Demo, Tezzele, Rozza, and Breda, *Data-driven Discovery of Delay Differential Equations with
Discrete Delays* (`arXiv:2407.19640`).

## Main declarations

* **Example 1**: `Papers.arxiv_2407_19640.delayLogisticRHS`,
  `Papers.arxiv_2407_19640.delayLogisticRHS_def`,
  `Papers.arxiv_2407_19640.delayLogisticRHS_apply`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_delayLogistic_zero`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_delayLogistic_one`,
  `Papers.arxiv_2407_19640.eqOn_of_isGlobalRetardedSol_delayLogistic`,
  `Papers.arxiv_2407_19640.existsUnique_isGlobalRetardedSol_delayLogistic`,
  `Papers.arxiv_2407_19640.pos_of_isGlobalRetardedSol_delayLogistic`,
  `Papers.arxiv_2407_19640.nonneg_of_isGlobalRetardedSol_delayLogistic`,
  `Papers.arxiv_2407_19640.logisticCharReal`, `Papers.arxiv_2407_19640.logisticCharReal_def`,
  `Papers.arxiv_2407_19640.logisticCharReal_apply`,
  `Papers.arxiv_2407_19640.logisticCharReal_ne_zero_of_exp_inv_lt`,
  `Papers.arxiv_2407_19640.exists_neg_root_logisticCharReal_of_le`,
  `Papers.arxiv_2407_19640.logisticCharPureImag`,
  `Papers.arxiv_2407_19640.logisticCharPureImag_def`,
  `Papers.arxiv_2407_19640.logisticCharPureImag_apply`,
  `Papers.arxiv_2407_19640.logisticCharPureImag_eq_zero_iff`,
  `Papers.arxiv_2407_19640.exp_neg_one_lt_pi_div_two`,
  `Papers.arxiv_2407_19640.pi_div_two_lt_logistic_params`,
  `Papers.arxiv_2407_19640.delayLogistic_sec6_osc_wellposed`,
  `Papers.arxiv_2407_19640.delayLogistic_sec6_cycle_wellposed`.
* **Example 2**: `Papers.arxiv_2407_19640.sirRHS`, `Papers.arxiv_2407_19640.sirRHS_def`,
  `Papers.arxiv_2407_19640.sirRHS_apply`, `Papers.arxiv_2407_19640.sirRHS_zero`,
  `Papers.arxiv_2407_19640.sirRHS_one`, `Papers.arxiv_2407_19640.sirRHS_two`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_sir_diseaseFree`,
  `Papers.arxiv_2407_19640.sir_total_population_eq`,
  `Papers.arxiv_2407_19640.sir_total_population_global`,
  `Papers.arxiv_2407_19640.sir_sec6_total_population`,
  `Papers.arxiv_2407_19640.sir_finite_horizon_negativity_of_strictPos`,
  `Papers.arxiv_2407_19640.sir_global_negativity_of_nonneg`.
* **Example 3**: `Papers.arxiv_2407_19640.hillResponse`,
  `Papers.arxiv_2407_19640.hillResponse_def`, `Papers.arxiv_2407_19640.hillResponse_apply`,
  `Papers.arxiv_2407_19640.hillResponse_pos_of_nonneg`, `Papers.arxiv_2407_19640.mackeyGlassRHS`,
  `Papers.arxiv_2407_19640.mackeyGlassRHS_def`, `Papers.arxiv_2407_19640.mackeyGlassRHS_apply`,
  `Papers.arxiv_2407_19640.mackeyGlassClampedRHS`,
  `Papers.arxiv_2407_19640.mackeyGlassClampedRHS_def`,
  `Papers.arxiv_2407_19640.mackeyGlassClampedRHS_apply`,
  `Papers.arxiv_2407_19640.mackeyGlassClampedRHS_eq_of_nonneg`,
  `Papers.arxiv_2407_19640.abs_hill_feedback_sub_le`,
  `Papers.arxiv_2407_19640.isRetardedLipschitz_mackeyGlassClampedRHS`,
  `Papers.arxiv_2407_19640.nonneg_of_isGlobalRetardedSol_mackeyGlassClamped`,
  `Papers.arxiv_2407_19640.existsUnique_nonneg_isGlobalRetardedSol_mackeyGlass`,
  `Papers.arxiv_2407_19640.mackeyGlass_positive_equilibrium`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_mackeyGlass_sec6_eq_one`,
  `Papers.arxiv_2407_19640.existsUnique_nonneg_isGlobalRetardedSol_mackeyGlass_sec6`.
* **Example 4**: `Papers.arxiv_2407_19640.multiDelayRHS`,
  `Papers.arxiv_2407_19640.multiDelayRHS_def`, `Papers.arxiv_2407_19640.multiDelayRHS_apply`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_multiDelay_zero`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_multiDelay_const`,
  `Papers.arxiv_2407_19640.isGlobalRetardedSol_multiDelay_sec6_eq_neg_two`,
  `Papers.arxiv_2407_19640.eqOn_of_isGlobalRetardedSol_multiDelay`,
  `Papers.arxiv_2407_19640.existsUnique_isGlobalRetardedSol_multiDelay`,
  `Papers.arxiv_2407_19640.existsUnique_isGlobalRetardedSol_multiDelay_sec6`.
* **Footnote 4**: `Papers.arxiv_2407_19640.cos_three_mul_eq_exact_collinear`,
  `Papers.arxiv_2407_19640.cos_three_mul_eq_chebyshev`,
  `Papers.arxiv_2407_19640.abs_sub_footnote4_coeffs_lt`.

## Source correspondence

* Source: `main_with_bib.tex`.
* Section 2 (`\label{sec:dde}`): Examples 1–4 (`\label{ex:logistic}`, `\eqref{eq:logistic}`,
  `\label{ex:sir}`, `\eqref{eq:sir}`, `\label{ex:mg}`, `\eqref{eq:mg}`, `\eqref{eq:hill}`,
  `\label{ex:multiple}`, `\eqref{eq:multiple}`, lines 126–165).
* Section 6 (`\label{sec:results}`, lines 340–445): Sections 6.1–6.4 parameters and
  Section 6.2 Footnote 4 (line 365).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2407_19640

section Helpers

private lemma hasDerivWithinAt_integral_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume a t :=
    (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hmem : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma eqOn_const_of_hasDerivWithinAt_Icc_zero {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a :=
  constant_of_has_deriv_right_zero hcont fun t ht ↦
    (hderiv t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

private noncomputable def patchSteps (δ : ℝ) (φ : ℝ → ℝ) (step : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then φ t else step (Nat.floor (t / δ) + 1) t

private lemma patchSteps_agree_of_le {τ δ : ℝ} {step : ℕ → ℝ → ℝ}
    (hδ : 0 < δ)
    (hagree : ∀ n : ℕ, EqOn (step (n + 1)) (step n) (Icc (-τ) ((n : ℝ) * δ))) :
    ∀ {m n : ℕ}, m ≤ n → EqOn (step n) (step m) (Icc (-τ) ((m : ℝ) * δ))
  | m, 0, hmn => by obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact eqOn_refl _ _
  | m, n + 1, hmn => by
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact eqOn_refl _ _
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hsub : Icc (-τ) ((m : ℝ) * δ) ⊆ Icc (-τ) ((n : ℝ) * δ) :=
          Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hδ.le)
        exact ((hagree n).mono hsub).trans (patchSteps_agree_of_le hδ hagree hle)

private lemma patchSteps_eqOn {τ δ : ℝ} {φ : ℝ → ℝ} {step : ℕ → ℝ → ℝ}
    (hδ : 0 < δ) (h0 : EqOn (step 0) φ (Icc (-τ) 0))
    (hagree : ∀ n : ℕ, EqOn (step (n + 1)) (step n) (Icc (-τ) ((n : ℝ) * δ))) :
    ∀ n : ℕ, EqOn (patchSteps δ φ step) (step n) (Icc (-τ) ((n : ℝ) * δ)) := by
  intro n t ht
  by_cases ht0 : t ≤ 0
  · simp only [patchSteps, ht0, ↓reduceIte]
    have hmem0 : t ∈ Icc (-τ) ((0 : ℕ) * δ) := by simpa using ⟨ht.1, ht0⟩
    exact (h0 ⟨ht.1, ht0⟩).symm.trans
      ((patchSteps_agree_of_le hδ hagree (Nat.zero_le n) hmem0).symm)
  · simp only [patchSteps, ht0, ↓reduceIte]
    let k := Nat.floor (t / δ) + 1
    have hk_gt : t < (k : ℝ) * δ := by
      have hdiv : t / δ < (k : ℝ) := by
        simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / δ)
      exact (div_lt_iff₀ hδ).mp hdiv
    rcases le_or_gt k n with hkn | hnk
    · exact (patchSteps_agree_of_le hδ hagree hkn ⟨ht.1, hk_gt.le⟩).symm
    · have hfl : Nat.floor (t / δ) ≤ n :=
        Nat.floor_le_of_le (by exact_mod_cast (div_le_iff₀ hδ).mpr ht.2)
      have hk_eq : k = n + 1 := Nat.le_antisymm (Nat.succ_le_succ hfl) hnk
      change step k t = step n t
      rw [hk_eq]
      exact hagree n ht

private lemma isGlobalRetardedSol_patchSteps {τ δ : ℝ} {f : (ℝ → ℝ) → ℝ} {φ : ℝ → ℝ}
    {step : ℕ → ℝ → ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (hf_congr : ∀ {ψ₁ ψ₂ : ℝ → ℝ}, EqOn ψ₁ ψ₂ (Icc (-τ) 0) → f ψ₁ = f ψ₂)
    (h0 : EqOn (step 0) φ (Icc (-τ) 0))
    (hcont : ∀ n : ℕ, ContinuousOn (step n) (Icc (-τ) ((n : ℝ) * δ)))
    (hagree : ∀ n : ℕ, EqOn (step (n + 1)) (step n) (Icc (-τ) ((n : ℝ) * δ)))
    (hderiv : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt (step (n + 1)) (f (ODE.historySegment (step (n + 1)) t))
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t) :
    ODE.IsGlobalRetardedSol τ f φ (patchSteps δ φ step) := by
  let x := patchSteps δ φ step
  have hx_eq_step := patchSteps_eqOn hδ h0 hagree
  have hx_eq_phi : EqOn x φ (Icc (-τ) 0) := fun t ht ↦ by simp [x, patchSteps, ht.2]
  have hx_cont : ContinuousOn x (Ici (-τ)) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have htn : t < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    have hsub : Icc (-τ) ((n : ℝ) * δ) ∈ 𝓝[Ici (-τ)] t :=
      mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) * δ), isOpen_Iio, mem_Iio.mpr htn,
        fun u ⟨hu1, hu2⟩ ↦ ⟨hu2, hu1.le⟩⟩
    exact ((hcont n).congr (fun u hu ↦ hx_eq_step n hu) t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin
      hsub
  have hf_eq (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (m : ℝ) * δ) :
      f (ODE.historySegment x t) = f (ODE.historySegment (step m) t) :=
    hf_congr fun θ hθ ↦ hx_eq_step m ⟨by linarith [hθ.1, ht0], by linarith [hθ.2]⟩
  refine (ODE.isGlobalRetardedSol_iff τ f φ x).mpr ⟨hx_eq_phi, hx_cont, fun t ht ↦ ?_⟩
  let m := Nat.floor (t / δ)
  have hm_le : (m : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
  have hm_lt : t < (((m + 1 : ℕ) : ℝ) * δ) := by
    have hdiv : t / δ < ((m + 1 : ℕ) : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / δ)
    exact (div_lt_iff₀ hδ).mp hdiv
  have hd_step (n : ℕ) {u : ℝ} (hu : u ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) :
      HasDerivWithinAt x (f (ODE.historySegment x u))
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) u := by
    have hn0 : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have heq : EqOn x (step (n + 1)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) :=
      fun s hs ↦ hx_eq_step (n + 1) ⟨by linarith [hs.1, hn0, hτ], hs.2⟩
    rw [hf_eq (n + 1) (le_trans hn0 hu.1) hu.2]
    exact (hderiv n u hu).congr heq (heq hu)
  rcases hm_le.eq_or_lt with hm_eq | hm_gt
  · rcases m with _ | k
    · have hmem : Icc (0 : ℝ) (((0 + 1 : ℕ) : ℝ) * δ) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
        refine mem_nhdsWithin.mpr ⟨Iio (((0 + 1 : ℕ) : ℝ) * δ), isOpen_Iio, ?_, ?_⟩
        · simpa using hδ
        · intro u ⟨hu1, hu2⟩; exact ⟨hu2, hu1.le⟩
      have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ) := by simpa using hδ.le
      rw [← hm_eq]
      simpa only [Nat.cast_zero, zero_mul] using
        (hd_step 0 h0_mem).mono_of_mem_nhdsWithin (by simpa using hmem)
    · have hk_mem1 : t ∈ Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) :=
        ⟨by rw [← hm_eq]; exact mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ.le, hm_eq.ge⟩
      have hk_mem2 : t ∈ Icc (((k + 1 : ℕ) : ℝ) * δ) (((k + 2 : ℕ) : ℝ) * δ) :=
        ⟨hm_eq.le, hm_lt.le⟩
      have hunion := (hd_step k hk_mem1).union (hd_step (k + 1) hk_mem2)
      rw [Icc_union_Icc_eq_Icc (mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ.le)
        (mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ.le)] at hunion
      have hnhds : Icc ((k : ℝ) * δ) (((k + 2 : ℕ) : ℝ) * δ) ∈ 𝓝 t :=
        Icc_mem_nhds (by rw [← hm_eq]; exact mul_lt_mul_of_pos_right (by norm_cast; omega) hδ)
          (by rw [← hm_eq]; exact mul_lt_mul_of_pos_right (by norm_cast; omega) hδ)
      exact (hunion.hasDerivAt hnhds).hasDerivWithinAt
  · have hmem : t ∈ Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) := ⟨hm_gt.le, hm_lt.le⟩
    exact ((hd_step m hmem).hasDerivAt (Icc_mem_nhds hm_gt hm_lt)).hasDerivWithinAt

end Helpers

/-! ### Example 1: Delay Logistic / Hutchinson Equation -/

section DelayLogistic

/-- Right-hand side of the delay logistic (Hutchinson) equation
$x'(t) = \rho\,x(t)\,(1 - x(t - \tau))$. -/
def delayLogisticRHS (ρ τ : ℝ) (φ : ℝ → ℝ) : ℝ := ρ * φ 0 * (1 - φ (-τ))

/-- Definitional unfolding of `delayLogisticRHS`. -/
lemma delayLogisticRHS_def (ρ τ : ℝ) :
    delayLogisticRHS ρ τ = fun φ ↦ ρ * φ 0 * (1 - φ (-τ)) := rfl

@[simp, grind =] lemma delayLogisticRHS_apply (ρ τ : ℝ) (φ : ℝ → ℝ) :
    delayLogisticRHS ρ τ φ = ρ * φ 0 * (1 - φ (-τ)) := rfl

/-- The zero function $x \equiv 0$ is a global equilibrium of the delay logistic equation. -/
theorem isGlobalRetardedSol_delayLogistic_zero (ρ τ : ℝ) :
    ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) (fun _ ↦ 0) (fun _ ↦ 0) :=
  (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ by
    simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)⟩

/-- The unit function $x \equiv 1$ is a global equilibrium of the delay logistic equation. -/
theorem isGlobalRetardedSol_delayLogistic_one (ρ τ : ℝ) :
    ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) (fun _ ↦ 1) (fun _ ↦ 1) :=
  (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ by
    simpa using hasDerivWithinAt_const t (Ici 0) (1 : ℝ)⟩

private noncomputable def delayLogisticStep (ρ τ : ℝ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => φ t
  | n + 1, t =>
      if t ≤ (n : ℝ) * τ then delayLogisticStep ρ τ φ n t
      else delayLogisticStep ρ τ φ n ((n : ℝ) * τ) *
        Real.exp (∫ s in ((n : ℝ) * τ)..t, ρ * (1 - delayLogisticStep ρ τ φ n (s - τ)))

private lemma delayLogisticStep_props {ρ τ : ℝ} {φ : ℝ → ℝ}
    (hτ : 0 < τ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∀ n : ℕ, ContinuousOn (delayLogisticStep ρ τ φ n) (Icc (-τ) ((n : ℝ) * τ)) := by
  intro n
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact hφ
  | succ n ih =>
      let a := (n : ℝ) * τ
      let b := ((n + 1 : ℕ) : ℝ) * τ
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
      have hab : a ≤ b := mul_le_mul_of_nonneg_right (by norm_cast; omega) hτ.le
      have hsub_cont : ContinuousOn (fun s ↦ ρ * (1 - delayLogisticStep ρ τ φ n (s - τ)))
          (Icc a b) := by
        refine continuousOn_const.fun_mul (continuousOn_const.fun_sub (ih.comp
          (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_))
        have hba : b - τ = a := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
        exact ⟨by linarith [hs.1, ha0], by linarith [hs.2, hba]⟩
      have hint_cont : ContinuousOn
          (fun t ↦ delayLogisticStep ρ τ φ n a *
            Real.exp (∫ s in a..t, ρ * (1 - delayLogisticStep ρ τ φ n (s - τ))))
          (Icc a b) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le hab ▸ hsub_cont.integrableOn_Icc (μ := volume))
        rw [uIcc_of_le hab] at hprim
        exact continuousOn_const.fun_mul (Real.continuous_exp.comp_continuousOn hprim)
      have hleft : ContinuousOn (delayLogisticStep ρ τ φ (n + 1)) (Icc (-τ) a) :=
        ih.congr fun t ht ↦ by simp [delayLogisticStep, ht.2]
      have hright : ContinuousOn (delayLogisticStep ρ τ φ (n + 1)) (Icc a b) :=
        hint_cont.congr fun t ht ↦ by
          rcases ht.1.eq_or_lt with rfl | hlt
          · simp [delayLogisticStep, a]
          · simp [delayLogisticStep, a, not_le.mpr hlt]
      rw [← Icc_union_Icc_eq_Icc (by linarith) hab]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

private lemma delayLogistic_step_formula {ρ τ : ℝ} {φ x : ℝ → ℝ} (hτ : 0 < τ)
    (hx : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ x) (n : ℕ) :
    ∀ t ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ),
      x t = x ((n : ℝ) * τ) * Real.exp (∫ s in ((n : ℝ) * τ)..t, ρ * (1 - x (s - τ))) := by
  let a := (n : ℝ) * τ
  let b := ((n + 1 : ℕ) : ℝ) * τ
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hsub_cont : ContinuousOn (fun s ↦ ρ * (1 - x (s - τ))) (Icc a b) :=
    continuousOn_const.fun_mul (continuousOn_const.fun_sub (hx.continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1, ha0]))
  let I : ℝ → ℝ := fun u ↦ ∫ s in a..u, ρ * (1 - x (s - τ))
  let z : ℝ → ℝ := fun u ↦ x u * Real.exp (-I u)
  have hI_deriv : ∀ u ∈ Icc a b, HasDerivWithinAt I (ρ * (1 - x (u - τ))) (Icc a b) u :=
    fun u hu ↦ hasDerivWithinAt_integral_Icc hsub_cont hu
  have hI_cont : ContinuousOn I (Icc a b) := fun u hu ↦ (hI_deriv u hu).continuousWithinAt
  have hz_cont : ContinuousOn z (Icc a b) :=
    (hx.continuousOn.mono fun u hu ↦ by simp only [mem_Ici]; linarith [hu.1, ha0]).fun_mul
      (Real.continuous_exp.comp_continuousOn hI_cont.fun_neg)
  have hz_deriv : ∀ u ∈ Ico a b, HasDerivWithinAt z 0 (Icc a b) u := fun u hu ↦ by
    have hu_mem : u ∈ Icc a b := Ico_subset_Icc_self hu
    have hu0 : 0 ≤ u := le_trans ha0 hu.1
    have hx_d : HasDerivWithinAt x (ρ * x u * (1 - x (u - τ))) (Icc a b) u := by
      have hsol := hx.hasDerivWithinAt u hu0
      simp only [delayLogisticRHS_apply, ODE.historySegment_apply, add_zero, sub_eq_add_neg] at hsol
      exact hsol.mono fun s hs ↦ le_trans ha0 hs.1
    have hexp_d : HasDerivWithinAt (fun s ↦ Real.exp (-I s))
        (Real.exp (-I u) * -(ρ * (1 - x (u - τ)))) (Icc a b) u :=
      (hI_deriv u hu_mem).neg.exp
    have hzero : ρ * x u * (1 - x (u - τ)) * Real.exp (-I u) +
        x u * (Real.exp (-I u) * -(ρ * (1 - x (u - τ)))) = 0 := by ring
    exact hzero ▸ hx_d.fun_mul hexp_d
  intro t ht
  have hz_eq := eqOn_const_of_hasDerivWithinAt_Icc_zero hz_cont hz_deriv t ht
  have hz_a : z a = x a := by simp [z, I]
  rw [hz_a] at hz_eq
  calc x t = z t * Real.exp (I t) := by simp [z, mul_assoc, ← Real.exp_add]
    _ = x a * Real.exp (I t) := by rw [hz_eq]

/-- **Global uniqueness for the delay logistic equation**: any two global solutions from initial
histories agreeing on $[-\tau, 0]$ coincide on $[-\tau, \infty)$. -/
theorem eqOn_of_isGlobalRetardedSol_delayLogistic {ρ τ : ℝ} {φ₁ φ₂ x₁ x₂ : ℝ → ℝ}
    (hτ : 0 < τ) (hx₁ : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ₁ x₁)
    (hx₂ : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ₂ x₂)
    (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) : EqOn x₁ x₂ (Ici (-τ)) := by
  have hstep : ∀ n : ℕ, EqOn x₁ x₂ (Icc (-τ) ((n : ℝ) * τ)) := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact fun t ht ↦ (hx₁.eqOn ht).trans ((hφ ht).trans (hx₂.eqOn ht).symm)
    | succ n ih =>
        intro t ht
        have ha0 : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ.le
        by_cases htn : t ≤ (n : ℝ) * τ
        · exact ih ⟨ht.1, htn⟩
        · have hmem : t ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) := ⟨(not_le.mp htn).le, ht.2⟩
          rw [delayLogistic_step_formula hτ hx₁ n t hmem,
            delayLogistic_step_formula hτ hx₂ n t hmem]
          have ha : x₁ ((n : ℝ) * τ) = x₂ ((n : ℝ) * τ) := ih ⟨by linarith, le_rfl⟩
          have hint : ∫ s in ((n : ℝ) * τ)..t, ρ * (1 - x₁ (s - τ)) =
              ∫ s in ((n : ℝ) * τ)..t, ρ * (1 - x₂ (s - τ)) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hmem.1] at hs
            have hb : ((n + 1 : ℕ) : ℝ) * τ - τ = (n : ℝ) * τ := by
              simp only [Nat.cast_add, Nat.cast_one]; ring
            rw [ih ⟨by linarith [hs.1, ha0], by linarith [hs.2, hmem.2, hb]⟩]
          rw [ha, hint]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hstep n ⟨ht, ((div_lt_iff₀ hτ).mp hn).le⟩

/-- **Step-method global existence and uniqueness for the delay logistic equation**: for every
$\rho \in \mathbb{R}$, $\tau > 0$, and continuous initial history $\varphi$ on $[-\tau, 0]$, there
exists a unique global solution on $[-\tau, \infty)$. -/
theorem existsUnique_isGlobalRetardedSol_delayLogistic (ρ : ℝ) {τ : ℝ} {φ : ℝ → ℝ}
    (hτ : 0 < τ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ x ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ y → EqOn y x (Ici (-τ)) := by
  let step := delayLogisticStep ρ τ φ
  have hcont := delayLogisticStep_props (ρ := ρ) hτ hφ
  have hagree : ∀ n : ℕ, EqOn (step (n + 1)) (step n) (Icc (-τ) ((n : ℝ) * τ)) :=
    fun n t ht ↦ by simp [step, delayLogisticStep, ht.2]
  have hf_congr : ∀ {ψ₁ ψ₂ : ℝ → ℝ}, EqOn ψ₁ ψ₂ (Icc (-τ) 0) →
      delayLogisticRHS ρ τ ψ₁ = delayLogisticRHS ρ τ ψ₂ := fun h ↦ by
    simp only [delayLogisticRHS_apply]
    rw [h ⟨neg_nonpos.mpr hτ.le, le_rfl⟩, h ⟨le_rfl, neg_nonpos.mpr hτ.le⟩]
  have hderiv : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ),
      HasDerivWithinAt (step (n + 1)) (delayLogisticRHS ρ τ (ODE.historySegment (step (n + 1)) t))
        (Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) t := by
    intro n t ht
    let a := (n : ℝ) * τ
    let b := ((n + 1 : ℕ) : ℝ) * τ
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
    have hba : b - τ = a := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
    have hsub_cont : ContinuousOn (fun s ↦ ρ * (1 - step n (s - τ))) (Icc a b) :=
      continuousOn_const.fun_mul (continuousOn_const.fun_sub ((hcont n).comp
        (continuous_id.sub continuous_const).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, ha0], by linarith [hs.2, hba]⟩))
    let g : ℝ → ℝ := fun u ↦ step n a * Real.exp (∫ s in a..u, ρ * (1 - step n (s - τ)))
    have hg_eq : EqOn (step (n + 1)) g (Icc a b) := fun u hu ↦ by
      rcases hu.1.eq_or_lt with rfl | hlt
      · simp [step, delayLogisticStep, g, a]
      · simp [step, delayLogisticStep, g, a, not_le.mpr hlt]
    have hg_d := (hasDerivWithinAt_integral_Icc hsub_cont ht).exp.const_mul (step n a)
    have ht_sub : t - τ ∈ Icc (-τ) a := ⟨by linarith [ht.1, ha0], by linarith [ht.2, hba]⟩
    have hd_eq : step n a * (Real.exp (∫ s in a..t, ρ * (1 - step n (s - τ))) *
          (ρ * (1 - step n (t - τ)))) =
        delayLogisticRHS ρ τ (ODE.historySegment (step (n + 1)) t) := by
      have h1 : step n a * Real.exp (∫ s in a..t, ρ * (1 - step n (s - τ))) = step (n + 1) t :=
        (hg_eq ht).symm
      have h2 : step n (t - τ) = step (n + 1) (t - τ) := (hagree n ht_sub).symm
      simp only [delayLogisticRHS_apply, ODE.historySegment_apply, add_zero, ← sub_eq_add_neg]
      rw [← mul_assoc, h1, h2]
      ring
    rw [hd_eq] at hg_d
    exact hg_d.congr hg_eq (hg_eq ht)
  have hx := isGlobalRetardedSol_patchSteps hτ.le hτ hf_congr (eqOn_refl _ _) hcont hagree hderiv
  exact ⟨patchSteps τ φ step, hx, fun y hy ↦
    eqOn_of_isGlobalRetardedSol_delayLogistic hτ hy hx (eqOn_refl _ _)⟩

/-- **Strict positivity invariance for the delay logistic equation**: strictly positive initial
history on $[-\tau, 0]$ produces a strictly positive solution on $[-\tau, \infty)$. -/
theorem pos_of_isGlobalRetardedSol_delayLogistic {ρ τ : ℝ} {φ x : ℝ → ℝ}
    (hτ : 0 < τ) (hx : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ x)
    (hφ : ∀ θ ∈ Icc (-τ) 0, 0 < φ θ) : ∀ t ≥ -τ, 0 < x t := by
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc (-τ) ((n : ℝ) * τ), 0 < x t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        have ht0 : t ∈ Icc (-τ) 0 := by simpa using ht
        simpa [hx.eqOn ht0] using hφ t ht0
    | succ n ih =>
        intro t ht
        by_cases htn : t ≤ (n : ℝ) * τ
        · exact ih t ⟨ht.1, htn⟩
        · have hmem : t ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) := ⟨(not_le.mp htn).le, ht.2⟩
          rw [delayLogistic_step_formula hτ hx n t hmem]
          exact mul_pos (ih ((n : ℝ) * τ) ⟨by nlinarith [hτ.le], le_rfl⟩) (Real.exp_pos _)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hstep n t ⟨ht, ((div_lt_iff₀ hτ).mp hn).le⟩

/-- **Nonnegativity invariance for the delay logistic equation**: nonnegative initial history on
$[-\tau, 0]$ produces a nonnegative solution on $[-\tau, \infty)$. -/
theorem nonneg_of_isGlobalRetardedSol_delayLogistic {ρ τ : ℝ} {φ x : ℝ → ℝ}
    (hτ : 0 < τ) (hx : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ x)
    (hφ : ∀ θ ∈ Icc (-τ) 0, 0 ≤ φ θ) : ∀ t ≥ -τ, 0 ≤ x t := by
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc (-τ) ((n : ℝ) * τ), 0 ≤ x t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        have ht0 : t ∈ Icc (-τ) 0 := by simpa using ht
        simpa [hx.eqOn ht0] using hφ t ht0
    | succ n ih =>
        intro t ht
        by_cases htn : t ≤ (n : ℝ) * τ
        · exact ih t ⟨ht.1, htn⟩
        · have hmem : t ∈ Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) := ⟨(not_le.mp htn).le, ht.2⟩
          rw [delayLogistic_step_formula hτ hx n t hmem]
          exact mul_nonneg (ih ((n : ℝ) * τ) ⟨by nlinarith [hτ.le], le_rfl⟩) (Real.exp_pos _).le
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hstep n t ⟨ht, ((div_lt_iff₀ hτ).mp hn).le⟩

/-- Real characteristic function $\lambda \mapsto \lambda + \rho e^{-\lambda \tau}$ for the
linearization of the delay logistic equation around $\bar x = 1$. -/
noncomputable def logisticCharReal (ρ τ lam : ℝ) : ℝ := lam + ρ * Real.exp (-lam * τ)

/-- Definitional unfolding of `logisticCharReal`. -/
lemma logisticCharReal_def (ρ τ : ℝ) :
    logisticCharReal ρ τ = fun lam ↦ lam + ρ * Real.exp (-lam * τ) := rfl

@[simp, grind =] lemma logisticCharReal_apply (ρ τ lam : ℝ) :
    logisticCharReal ρ τ lam = lam + ρ * Real.exp (-lam * τ) := rfl

/-- Above the $1/e$ threshold ($\rho \tau > e^{-1}$), the characteristic equation has no real
roots. -/
theorem logisticCharReal_ne_zero_of_exp_inv_lt {ρ τ : ℝ}
    (hgt : Real.exp (-1) < ρ * τ) : ∀ lam : ℝ, logisticCharReal ρ τ lam ≠ 0 := by
  intro lam hroot
  simp only [logisticCharReal_apply] at hroot
  have h1 : -lam * τ = (ρ * τ) * Real.exp (-lam * τ) := by
    have hlam : lam = -(ρ * Real.exp (-lam * τ)) := eq_neg_of_add_eq_zero_left hroot
    conv_lhs => rw [hlam]
    ring
  have h2 : -lam * τ ≤ Real.exp (-lam * τ - 1) := by linarith [Real.add_one_le_exp (-lam * τ - 1)]
  have h3 : Real.exp (-lam * τ - 1) = Real.exp (-lam * τ) * Real.exp (-1) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_pos : 0 < Real.exp (-lam * τ) := Real.exp_pos _
  have hle : ρ * τ ≤ Real.exp (-1) := by nlinarith [h1, h2, h3]
  linarith

/-- Below or at the $1/e$ threshold ($0 < \rho \tau \le e^{-1}$), the characteristic equation has
a real root and every real root is strictly negative. -/
theorem exists_neg_root_logisticCharReal_of_le {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hle : ρ * τ ≤ Real.exp (-1)) :
    (∃ lam < 0, logisticCharReal ρ τ lam = 0) ∧
      (∀ lam : ℝ, logisticCharReal ρ τ lam = 0 → lam < 0) := by
  have hall_neg : ∀ lam : ℝ, logisticCharReal ρ τ lam = 0 → lam < 0 := fun lam hroot ↦ by
    simp only [logisticCharReal_apply] at hroot
    linarith [mul_pos hρ (Real.exp_pos (-lam * τ))]
  refine ⟨?_, hall_neg⟩
  have hcont : ContinuousOn (logisticCharReal ρ τ) (Icc (-1 / τ) 0) :=
    (continuous_id.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)))).continuousOn
  have hleft : logisticCharReal ρ τ (-1 / τ) ≤ 0 := by
    simp only [logisticCharReal_apply]
    have hmul : -(-1 / τ) * τ = 1 := by field_simp
    rw [hmul]
    have hexp1 : ρ * Real.exp 1 ≤ 1 / τ := by
      have h1 : ρ * τ * Real.exp 1 ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos 1).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      exact (le_div_iff₀ hτ).mpr (by linarith)
    linarith [show -1 / τ = -(1 / τ) by ring]
  have hright : 0 ≤ logisticCharReal ρ τ 0 := by
    simp only [logisticCharReal_apply, neg_zero, zero_mul, Real.exp_zero, mul_one, zero_add]
    exact hρ.le
  obtain ⟨lam, _, hroot⟩ := intermediate_value_Icc
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hτ.le) hcont ⟨hleft, hright⟩
  exact ⟨lam, hall_neg lam hroot, hroot⟩

/-- Pure-imaginary characteristic function $i\omega + \rho e^{-i\omega\tau}$ for the delay logistic
equation around $\bar x = 1$. -/
noncomputable def logisticCharPureImag (ρ τ ω : ℝ) : ℂ :=
  Complex.I * (ω : ℂ) + (ρ : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ)))

/-- Definitional unfolding of `logisticCharPureImag`. -/
lemma logisticCharPureImag_def (ρ τ : ℝ) :
    logisticCharPureImag ρ τ =
      fun ω : ℝ ↦ Complex.I * (ω : ℂ) + (ρ : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) :=
  rfl

@[simp, grind =] lemma logisticCharPureImag_apply (ρ τ ω : ℝ) :
    logisticCharPureImag ρ τ ω =
      Complex.I * (ω : ℂ) + (ρ : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) :=
  rfl

/-- First Hopf crossing on $0 < \omega \tau < \pi$: $i\omega + \rho e^{-i\omega\tau} = 0$ if and
only if $\rho \tau = \pi/2$ and $\omega \tau = \pi/2$. -/
theorem logisticCharPureImag_eq_zero_iff {ρ τ ω : ℝ}
    (hρ : 0 < ρ) (hτ : 0 < τ) (hω : 0 < ω) (hωτ : ω * τ < Real.pi) :
    logisticCharPureImag ρ τ ω = 0 ↔ ρ * τ = Real.pi / 2 ∧ ω * τ = Real.pi / 2 := by
  have hexp_eq : Complex.exp (-(Complex.I * ω * τ)) =
      ↑(Real.cos (ω * τ)) - Complex.I * ↑(Real.sin (ω * τ)) := by
    have harg : -(Complex.I * ↑ω * ↑τ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hre : (logisticCharPureImag ρ τ ω).re = ρ * Real.cos (ω * τ) := by
    rw [logisticCharPureImag_apply, hexp_eq]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re]
    ring
  have him : (logisticCharPureImag ρ τ ω).im = ω - ρ * Real.sin (ω * τ) := by
    rw [logisticCharPureImag_apply, hexp_eq]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  constructor
  · intro hz
    have hre0 : ρ * Real.cos (ω * τ) = 0 := by rw [← hre, hz, Complex.zero_re]
    have him0 : ω - ρ * Real.sin (ω * τ) = 0 := by rw [← him, hz, Complex.zero_im]
    have hcos0 : Real.cos (ω * τ) = 0 := (mul_eq_zero.mp hre0).resolve_left hρ.ne'
    have hθ_pos : 0 < ω * τ := mul_pos hω hτ
    have hθ_eq : ω * τ = Real.pi / 2 := by
      rcases lt_trichotomy (ω * τ) (Real.pi / 2) with hlt | heq | hgt
      · exact ((Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' hcos0).elim
      · exact heq
      · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)).ne hcos0).elim
    have hsin1 : Real.sin (ω * τ) = 1 := by rw [hθ_eq, Real.sin_pi_div_two]
    have hρω : ρ = ω := by linarith [hsin1 ▸ him0]
    exact ⟨by rw [hρω, hθ_eq], hθ_eq⟩
  · rintro ⟨h1, h2⟩
    have hρω : ρ = ω := mul_right_cancel₀ hτ.ne' (h1.trans h2.symm)
    apply Complex.ext
    · rw [Complex.zero_re, hre, h2, Real.cos_pi_div_two, mul_zero]
    · rw [Complex.zero_im, him, h2, hρω, Real.sin_pi_div_two, mul_one, sub_self]

/-- Strict ordering between the monotonicity and Hopf thresholds: $e^{-1} < \pi / 2$. -/
theorem exp_neg_one_lt_pi_div_two : Real.exp (-1) < Real.pi / 2 := by
  have hexp : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  linarith [Real.pi_gt_three]

/-- Both Section 6.1 parameter choices ($\rho = 1.8$ and $\rho = 3.0$, at $\tau = 1$) lie strictly
above the Hopf threshold $\pi / 2$. -/
theorem pi_div_two_lt_logistic_params : Real.pi / 2 < 1.8 ∧ Real.pi / 2 < 3.0 := by
  have hpi := Real.pi_lt_d2
  constructor <;> linarith

/-- Section 6.1 oscillatory regime ($\rho = 1.8, \tau = 1, \varphi \equiv 0.1$): unique strictly
positive global solution and absence of real characteristic roots. -/
theorem delayLogistic_sec6_osc_wellposed :
    (∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (delayLogisticRHS 1.8 1) (fun _ ↦ 0.1) x ∧
      (∀ t ≥ -1, 0 < x t) ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (delayLogisticRHS 1.8 1) (fun _ ↦ 0.1) y →
        EqOn y x (Ici (-1))) ∧
    (∀ lam : ℝ, logisticCharReal 1.8 1 lam ≠ 0) := by
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_isGlobalRetardedSol_delayLogistic 1.8 zero_lt_one continuousOn_const
  exact ⟨⟨x, hx, pos_of_isGlobalRetardedSol_delayLogistic zero_lt_one hx
    (fun _ _ ↦ by norm_num), huniq⟩, logisticCharReal_ne_zero_of_exp_inv_lt
    (by linarith [exp_neg_one_lt_pi_div_two, pi_div_two_lt_logistic_params.1])⟩

/-- Section 6.1 limit-cycle regime ($\rho = 3.0, \tau = 1, \varphi \equiv 0.1$): unique strictly
positive global solution and absence of real characteristic roots. -/
theorem delayLogistic_sec6_cycle_wellposed :
    (∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (delayLogisticRHS 3.0 1) (fun _ ↦ 0.1) x ∧
      (∀ t ≥ -1, 0 < x t) ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (delayLogisticRHS 3.0 1) (fun _ ↦ 0.1) y →
        EqOn y x (Ici (-1))) ∧
    (∀ lam : ℝ, logisticCharReal 3.0 1 lam ≠ 0) := by
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_isGlobalRetardedSol_delayLogistic 3.0 zero_lt_one continuousOn_const
  exact ⟨⟨x, hx, pos_of_isGlobalRetardedSol_delayLogistic zero_lt_one hx
    (fun _ _ ↦ by norm_num), huniq⟩, logisticCharReal_ne_zero_of_exp_inv_lt
    (by linarith [exp_neg_one_lt_pi_div_two, pi_div_two_lt_logistic_params.2])⟩

end DelayLogistic

/-! ### Example 2: Delayed SIR System -/

section DelayedSIR

/-- Right-hand side of the delayed SIR system on `EuclideanSpace ℝ (Fin 3)` with components
`0 = s` (susceptible), `1 = i` (infectious), `2 = r` (recovered). -/
def sirRHS (β μ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(β * φ 0 0 * φ 0 1), β * φ 0 0 * φ 0 1 - μ * φ (-τ) 1, μ * φ (-τ) 1]

/-- Definitional unfolding of `sirRHS`. -/
lemma sirRHS_def (β μ τ : ℝ) :
    sirRHS β μ τ = fun φ ↦
      WithLp.toLp 2 ![-(β * φ 0 0 * φ 0 1), β * φ 0 0 * φ 0 1 - μ * φ (-τ) 1, μ * φ (-τ) 1] :=
  rfl

/-- Pointwise evaluation of `sirRHS`. -/
lemma sirRHS_apply (β μ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    sirRHS β μ τ φ =
      WithLp.toLp 2 ![-(β * φ 0 0 * φ 0 1), β * φ 0 0 * φ 0 1 - μ * φ (-τ) 1, μ * φ (-τ) 1] :=
  rfl

@[simp, grind =] lemma sirRHS_zero (β μ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    sirRHS β μ τ φ 0 = -(β * φ 0 0 * φ 0 1) := rfl

@[simp, grind =] lemma sirRHS_one (β μ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    sirRHS β μ τ φ 1 = β * φ 0 0 * φ 0 1 - μ * φ (-τ) 1 := rfl

@[simp, grind =] lemma sirRHS_two (β μ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    sirRHS β μ τ φ 2 = μ * φ (-τ) 1 := rfl

private lemma hasDerivWithinAt_euclidean3 {s i r : ℝ → ℝ} {ds di dr : ℝ} {S : Set ℝ} {t : ℝ}
    (hs : HasDerivWithinAt s ds S t) (hi : HasDerivWithinAt i di S t)
    (hr : HasDerivWithinAt r dr S t) :
    HasDerivWithinAt (fun u ↦ WithLp.toLp 2 ![s u, i u, r u])
      (WithLp.toLp 2 ![ds, di, dr]) S t := by
  have hpi : HasDerivWithinAt (fun u ↦ ![s u, i u, r u]) ![ds, di, dr] S t := by
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    fin_cases j <;> simpa using ‹_›
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivWithinAt t hpi

private lemma hasDerivWithinAt_coord_euclidean3 {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x d S t) (j : Fin 3) :
    HasDerivWithinAt (fun u ↦ x u j) (d j) S t :=
  (hasDerivWithinAt_pi.mp
    ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
      t hx)) j

/-- Every disease-free constant state $(s_0, 0, r_0)$ is a global equilibrium of the delayed
SIR system. -/
theorem isGlobalRetardedSol_sir_diseaseFree (β μ τ s₀ r₀ : ℝ) :
    ODE.IsGlobalRetardedSol τ (sirRHS β μ τ)
      (fun _ ↦ WithLp.toLp 2 ![s₀, 0, r₀]) (fun _ ↦ WithLp.toLp 2 ![s₀, 0, r₀]) := by
  refine (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ ?_⟩
  have hrhs : sirRHS β μ τ (ODE.historySegment (fun _ ↦ WithLp.toLp 2 ![s₀, 0, r₀]) t) =
      WithLp.toLp 2 ![0, 0, 0] := by ext j; fin_cases j <;> simp
  rw [hrhs]
  exact hasDerivWithinAt_euclidean3 (hasDerivWithinAt_const t (Ici 0) s₀)
    (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)) (hasDerivWithinAt_const t (Ici 0) r₀)

/-- **Total population conservation on a finite horizon**: for any solution of the delayed SIR
system on $[-\tau, T]$, $s(t) + i(t) + r(t) = s(0) + i(0) + r(0)$ for all $t \in [0, T]$. -/
theorem sir_total_population_eq {β μ τ T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Icc (-τ) T)) (hτ : 0 ≤ τ)
    (hx_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x (sirRHS β μ τ (ODE.historySegment x t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, x t 0 + x t 1 + x t 2 = x 0 0 + x 0 1 + x 0 2 := by
  let tot : ℝ → ℝ := fun u ↦ x u 0 + x u 1 + x u 2
  have hcont_tot : ContinuousOn tot (Icc 0 T) := by
    have hcoord := continuousOn_pi.mp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp_continuousOn
      (hx_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ))))
    exact ((hcoord 0).fun_add (hcoord 1)).fun_add (hcoord 2)
  have hderiv_tot : ∀ u ∈ Ico 0 T, HasDerivWithinAt tot 0 (Icc 0 T) u := fun u hu ↦ by
    have hd := hx_deriv u (Ico_subset_Icc_self hu)
    have hsum := ((hasDerivWithinAt_coord_euclidean3 hd 0).fun_add
      (hasDerivWithinAt_coord_euclidean3 hd 1)).fun_add (hasDerivWithinAt_coord_euclidean3 hd 2)
    have hzero : sirRHS β μ τ (ODE.historySegment x u) 0 +
        sirRHS β μ τ (ODE.historySegment x u) 1 +
        sirRHS β μ τ (ODE.historySegment x u) 2 = 0 := by
      simp [sirRHS_zero, sirRHS_one, sirRHS_two]; ring
    exact hzero ▸ hsum
  exact eqOn_const_of_hasDerivWithinAt_Icc_zero hcont_tot hderiv_tot

/-- **Global total population conservation**: any global solution of the delayed SIR system
preserves $s(t) + i(t) + r(t) = \varphi(0)_0 + \varphi(0)_1 + \varphi(0)_2$ for all $t \ge 0$. -/
theorem sir_total_population_global {β μ τ : ℝ} {φ x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hτ : 0 ≤ τ) (hx : ODE.IsGlobalRetardedSol τ (sirRHS β μ τ) φ x) :
    ∀ t ≥ 0, x t 0 + x t 1 + x t 2 = φ 0 0 + φ 0 1 + φ 0 2 := fun t ht ↦ by
  have hcons := sir_total_population_eq (hx.continuousOn.mono Icc_subset_Ici_self) hτ
    (fun u hu ↦ (hx.hasDerivWithinAt u hu.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
  rwa [hx.apply_zero hτ] at hcons

/-- **Section 6.2 normalized population identity**: with parameters $\beta = 3, \mu = 1, \tau = 1$
and initial history $\varphi \equiv (0.9, 0.1, 0)^T$, any global solution satisfies
$r(t) = 1 - s(t) - i(t)$ for all $t \ge 0$. -/
theorem sir_sec6_total_population {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalRetardedSol 1 (sirRHS 3 1 1) (fun _ ↦ WithLp.toLp 2 ![0.9, 0.1, 0]) x) :
    ∀ t ≥ 0, x t 0 + x t 1 + x t 2 = 1 ∧ x t 2 = 1 - x t 0 - x t 1 := fun t ht ↦ by
  have htot := sir_total_population_global zero_le_one hx t ht
  have hinit : (WithLp.toLp 2 ![0.9, 0.1, 0] : EuclideanSpace ℝ (Fin 3)) 0 +
      (WithLp.toLp 2 ![0.9, 0.1, 0] : EuclideanSpace ℝ (Fin 3)) 1 +
      (WithLp.toLp 2 ![0.9, 0.1, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by norm_num
  rw [hinit] at htot
  exact ⟨htot, by linarith⟩

/-- **Positivity failure from strictly positive initial history** on $[-1, 1]$: for
$\beta = 1, \mu = 2, \tau = 1$ and $\varphi \equiv (1/4, 1/2, 1/4)$, the exact solution on
$[-1, 1]$ constructed via the Bernoulli integrating factor for $1/s(t)$ satisfies $s(t) > 0$ on
$[-1, 1]$ and $i(1) < -1/4 < 0$. -/
theorem sir_finite_horizon_negativity_of_strictPos :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      EqOn x (fun _ ↦ WithLp.toLp 2 ![1 / 4, 1 / 2, 1 / 4]) (Icc (-1) 0) ∧
      ContinuousOn x (Icc (-1) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (sirRHS 1 2 1 (ODE.historySegment x t)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, 0 < x t 0) ∧
      x 1 1 < -1 / 4 ∧ x 1 1 < 0 := by
  let P : ℝ → ℝ := fun t ↦ 3 / 4 * t - t ^ 2 / 2
  let J : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, Real.exp (-P u)
  let w : ℝ → ℝ := fun t ↦ Real.exp (P t) * (4 - J t)
  let s : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 / 4 else 1 / w t
  let i : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 / 2 else (3 / 4 - t) - s t
  let r : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 / 4 else 1 / 4 + t
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![s t, i t, r t]
  have hP_d : ∀ t : ℝ, HasDerivAt P (3 / 4 - t) t := fun t ↦ by
    have hp := ((hasDerivAt_id t).const_mul (3 / 4 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    have hmul : (3 / 4 : ℝ) * 1 - (2 : ℝ) * t ^ (2 - 1) / 2 = 3 / 4 - t := by norm_num
    exact hmul ▸ hp
  have hJ_d : ∀ t : ℝ, HasDerivAt J (Real.exp (-P t)) t := fun t ↦ by
    have hc : Continuous (fun u ↦ Real.exp (-P u)) := Real.continuous_exp.comp (by fun_prop)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hw_d : ∀ t : ℝ, HasDerivAt w ((3 / 4 - t) * w t - 1) t := fun t ↦ by
    have hprod := (hP_d t).exp.fun_mul ((hasDerivAt_const t (4 : ℝ)).fun_sub (hJ_d t))
    have hsimp : Real.exp (P t) * (3 / 4 - t) * (4 - J t) +
        Real.exp (P t) * (0 - Real.exp (-P t)) = (3 / 4 - t) * w t - 1 := by
      have hexp1 : Real.exp (P t) * Real.exp (-P t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [w]
      linear_combination -hexp1
    exact hsimp ▸ hprod
  have hJ_le : ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ 1 := fun t ht ↦ by
    have hint1 : IntervalIntegrable (fun u ↦ Real.exp (-P u)) volume 0 t :=
      (Real.continuous_exp.comp (by fun_prop : Continuous fun u ↦ -P u)).intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on ht.1 hint1 intervalIntegrable_const fun u hu ↦
      Real.exp_le_one_iff.mpr (by dsimp only [P]; nlinarith [hu.1, hu.2, ht.2])
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hmono
    exact hmono.trans ht.2
  have hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t := fun t ht ↦
    mul_pos (Real.exp_pos _) (by linarith [hJ_le t ht])
  have hw0 : w 0 = 4 := by simp [w, P, J]
  have hs_eq : EqOn s (fun t ↦ 1 / w t) (Icc 0 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [s, hw0]
    · simp [s, not_le.mpr hlt]
  have hi_eq : EqOn i (fun t ↦ (3 / 4 - t) - 1 / w t) (Icc 0 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [i, s, hw0]; norm_num
    · simp [i, s, not_le.mpr hlt]
  have hr_eq : EqOn r (fun t ↦ 1 / 4 + t) (Icc 0 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [r]
    · simp [r, not_le.mpr hlt]
  have hw_cont : ContinuousOn w (Icc 0 1) := fun t _ ↦ (hw_d t).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn s (Icc (-1) 1) := by
    have h1 : ContinuousOn s (Icc (-1) 0) :=
      (continuousOn_const (c := (1 / 4 : ℝ))).congr fun t ht ↦ by simp [s, ht.2]
    have h2 : ContinuousOn s (Icc 0 1) :=
      (continuousOn_const.div hw_cont fun t ht ↦ (hw_pos t ht).ne').congr hs_eq
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hi_cont : ContinuousOn i (Icc (-1) 1) := by
    have h1 : ContinuousOn i (Icc (-1) 0) :=
      (continuousOn_const (c := (1 / 2 : ℝ))).congr fun t ht ↦ by simp [i, ht.2]
    have h2 : ContinuousOn i (Icc 0 1) :=
      (((continuousOn_const (c := (3 / 4 : ℝ))).fun_sub continuousOn_id).fun_sub
        (hs_cont.mono (Icc_subset_Icc_left (by norm_num)))).congr fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hlt
        · simp [i, s]; norm_num
        · simp [i, not_le.mpr hlt]
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hr_cont : ContinuousOn r (Icc (-1) 1) := by
    have h1 : ContinuousOn r (Icc (-1) 0) :=
      (continuousOn_const (c := (1 / 4 : ℝ))).congr fun t ht ↦ by simp [r, ht.2]
    have h2 : ContinuousOn r (Icc 0 1) :=
      ((continuousOn_const (c := (1 / 4 : ℝ))).fun_add continuousOn_id).congr hr_eq
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hx_cont : ContinuousOn x (Icc (-1) 1) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ ?_)
    fin_cases j
    · exact hs_cont
    · exact hi_cont
    · exact hr_cont
  have hx_eq : EqOn x (fun _ ↦ WithLp.toLp 2 ![1 / 4, 1 / 2, 1 / 4]) (Icc (-1) 0) :=
    fun t ht ↦ by ext j; fin_cases j <;> simp [x, s, i, r, ht.2]
  have hx_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt x (sirRHS 1 2 1 (ODE.historySegment x t)) (Icc 0 1) t := fun t ht ↦ by
    have hwt_pos : 0 < w t := hw_pos t ht
    have hs_inv_d : HasDerivWithinAt (fun u ↦ 1 / w u)
        (-((3 / 4 - t) * w t - 1) / (w t) ^ 2) (Icc 0 1) t := by
      simpa using (hasDerivWithinAt_const t (Icc 0 1) (1 : ℝ)).fun_div
        (hw_d t).hasDerivWithinAt hwt_pos.ne'
    have hs_d_val : -((3 / 4 - t) * w t - 1) / (w t) ^ 2 = -(1 * s t * i t) := by
      rw [hs_eq ht, hi_eq ht]; field_simp [hwt_pos.ne']
    have hs_d : HasDerivWithinAt s (-(1 * x t 0 * x t 1)) (Icc 0 1) t :=
      (hs_d_val ▸ hs_inv_d).congr hs_eq (hs_eq ht)
    have hdel : x (t - 1) 1 = 1 / 2 := by
      have hmem : t - 1 ≤ 0 := by linarith [ht.2]
      simp [x, i, hmem]
    have hi_d : HasDerivWithinAt i (1 * x t 0 * x t 1 - 2 * x (t - 1) 1) (Icc 0 1) t := by
      have hlin := (hasDerivWithinAt_const t (Icc 0 1) (3 / 4 : ℝ)).fun_sub
        (hasDerivWithinAt_id t (Icc 0 1))
      have hsub := hlin.fun_sub hs_d
      have hd_eq : 0 - 1 - -(1 * x t 0 * x t 1) = 1 * x t 0 * x t 1 - 2 * x (t - 1) 1 := by
        rw [hdel]; ring
      rw [hd_eq] at hsub
      exact hsub.congr (fun u hu ↦ by
        rcases hu.1.eq_or_lt with rfl | hlt
        · simp [i, s]; norm_num
        · simp [i, not_le.mpr hlt]) (by
        rcases ht.1.eq_or_lt with rfl | hlt
        · simp [i, s]; norm_num
        · simp [i, not_le.mpr hlt])
    have hr_d : HasDerivWithinAt r (2 * x (t - 1) 1) (Icc 0 1) t := by
      have hlin := (hasDerivWithinAt_const t (Icc 0 1) (1 / 4 : ℝ)).fun_add
        (hasDerivWithinAt_id t (Icc 0 1))
      have hd_eq : (0 : ℝ) + 1 = 2 * x (t - 1) 1 := by rw [hdel]; norm_num
      rw [hd_eq] at hlin
      exact hlin.congr hr_eq (hr_eq ht)
    have hrhs : sirRHS 1 2 1 (ODE.historySegment x t) =
        WithLp.toLp 2 ![-(1 * x t 0 * x t 1), 1 * x t 0 * x t 1 - 2 * x (t - 1) 1,
          2 * x (t - 1) 1] := by
      ext j; fin_cases j <;> simp [sub_eq_add_neg]
    rw [hrhs]
    exact hasDerivWithinAt_euclidean3 hs_d hi_d hr_d
  have hs_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < x t 0 := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · simp [x, s, ht0]
    · have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨(not_le.mp ht0).le, ht.2⟩
      change 0 < s t; rw [hs_eq hmem]; exact div_pos one_pos (hw_pos t hmem)
  have hs1_pos : 0 < x 1 0 := hs_pos 1 ⟨by norm_num, le_rfl⟩
  have hi1_eq : x 1 1 = -1 / 4 - x 1 0 := by
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    change i 1 = -1 / 4 - s 1; rw [hi_eq h1, hs_eq h1]; ring
  exact ⟨x, hx_eq, hx_cont, hx_deriv, hs_pos, by linarith, by linarith⟩

/-- **Global positivity failure from nonnegative initial history**: for $\beta = 1, \mu = 2,
\tau = 1$ and $\varphi \equiv (0, 1, 0)$, the unique global solution satisfies $s \equiv 0$ and
$i(1) = -1 < 0$. -/
theorem sir_global_negativity_of_nonneg :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalRetardedSol 1 (sirRHS 1 2 1) (fun _ ↦ WithLp.toLp 2 ![0, 1, 0]) x ∧
      x 1 1 < 0 := by
  let f : (ℝ → ℝ) → ℝ := fun ψ ↦ -2 * ψ (-1)
  have hf_lip : ODE.IsRetardedLipschitz f 1 2 := by
    refine (ODE.isRetardedLipschitz_iff f 1 2).mpr ⟨by norm_num, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
    have hsub : f φ₁ - f φ₂ = -2 * (φ₁ - φ₂) (-1) := by simp [f]; ring
    rw [hsub, Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (ODE.norm_apply_le_historySupNorm (h₁.sub h₂) ⟨le_rfl, by norm_num⟩) (by norm_num)
  obtain ⟨iSol, hi⟩ :=
    ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz zero_le_one hf_lip continuousOn_const
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, iSol t, 1 - iSol t]
  have hx_eq : EqOn x (fun _ ↦ WithLp.toLp 2 ![0, 1, 0]) (Icc (-1) 0) := fun t ht ↦ by
    have hit : iSol t = 1 := hi.eqOn ht
    ext j; fin_cases j <;> simp [x, hit]
  have hx_cont : ContinuousOn x (Ici (-1)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ ?_)
    fin_cases j
    · exact continuousOn_const
    · exact hi.continuousOn
    · exact continuousOn_const.fun_sub hi.continuousOn
  have hx_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (sirRHS 1 2 1 (ODE.historySegment x t)) (Ici 0) t := fun t ht ↦ by
    have hid := hi.hasDerivWithinAt t ht
    have hrhs : sirRHS 1 2 1 (ODE.historySegment x t) =
        WithLp.toLp 2 ![0, -2 * iSol (t - 1), 2 * iSol (t - 1)] := by
      ext j; fin_cases j <;> simp [x, sub_eq_add_neg]
    rw [hrhs]
    refine hasDerivWithinAt_euclidean3 (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)) ?_ ?_
    · simpa [f, sub_eq_add_neg] using hid
    · have hsub := (hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).fun_sub hid
      simpa [f, sub_eq_add_neg] using hsub
  have hi_int := (ODE.isGlobalRetardedSol_iff_integral zero_le_one hf_lip hi.continuousOn).mp hi
  have hi1 : iSol 1 = -1 := by
    rw [hi_int.2 1 zero_le_one]
    have hcongr : ∫ s in (0 : ℝ)..1, f (ODE.historySegment iSol s) =
        ∫ _ in (0 : ℝ)..1, (-2 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hs1 : s - 1 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [f, ODE.historySegment_apply]
      rw [← sub_eq_add_neg, hi.eqOn hs1]
      ring
    rw [hcongr]; norm_num
  refine ⟨x, (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨hx_eq, hx_cont, hx_deriv⟩, ?_⟩
  change iSol 1 < 0; linarith

end DelayedSIR

/-! ### Example 3: Mackey–Glass Equation -/

section MackeyGlass

/-- Hill-type response $u \mapsto 1 / (1 + u^\alpha)$. -/
noncomputable def hillResponse (α : ℕ) (u : ℝ) : ℝ := 1 / (1 + u ^ α)

/-- Definitional unfolding of `hillResponse`. -/
lemma hillResponse_def (α : ℕ) : hillResponse α = fun u ↦ 1 / (1 + u ^ α) := rfl

@[simp, grind =] lemma hillResponse_apply (α : ℕ) (u : ℝ) :
    hillResponse α u = 1 / (1 + u ^ α) := rfl

/-- Strict positivity of the Hill response on $[0, \infty)$. -/
theorem hillResponse_pos_of_nonneg (α : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < hillResponse α u := by
  simp only [hillResponse_apply]; positivity

/-- Right-hand side of the Mackey–Glass equation
$x'(t) = \beta \frac{x(t - \tau)}{1 + x(t - \tau)^\alpha} - \gamma x(t)$. -/
noncomputable def mackeyGlassRHS (β γ τ : ℝ) (α : ℕ) (φ : ℝ → ℝ) : ℝ :=
  β * φ (-τ) * hillResponse α (φ (-τ)) - γ * φ 0

/-- Definitional unfolding of `mackeyGlassRHS`. -/
lemma mackeyGlassRHS_def (β γ τ : ℝ) (α : ℕ) :
    mackeyGlassRHS β γ τ α = fun φ ↦ β * φ (-τ) * hillResponse α (φ (-τ)) - γ * φ 0 := rfl

@[simp, grind =] lemma mackeyGlassRHS_apply (β γ τ : ℝ) (α : ℕ) (φ : ℝ → ℝ) :
    mackeyGlassRHS β γ τ α φ = β * φ (-τ) * hillResponse α (φ (-τ)) - γ * φ 0 := rfl

/-- Nonnegatively clamped right-hand side of the Mackey–Glass equation, replacing $x(t - \tau)$
inside the Hill feedback by $\max(x(t - \tau), 0)$ to make the field globally history-Lipschitz. -/
noncomputable def mackeyGlassClampedRHS (β γ τ : ℝ) (α : ℕ) (φ : ℝ → ℝ) : ℝ :=
  β * max (φ (-τ)) 0 * hillResponse α (max (φ (-τ)) 0) - γ * φ 0

/-- Definitional unfolding of `mackeyGlassClampedRHS`. -/
lemma mackeyGlassClampedRHS_def (β γ τ : ℝ) (α : ℕ) :
    mackeyGlassClampedRHS β γ τ α =
      fun φ ↦ β * max (φ (-τ)) 0 * hillResponse α (max (φ (-τ)) 0) - γ * φ 0 := rfl

@[simp, grind =] lemma mackeyGlassClampedRHS_apply (β γ τ : ℝ) (α : ℕ) (φ : ℝ → ℝ) :
    mackeyGlassClampedRHS β γ τ α φ =
      β * max (φ (-τ)) 0 * hillResponse α (max (φ (-τ)) 0) - γ * φ 0 := rfl

/-- On nonnegative delayed states $\varphi(-\tau) \ge 0$, the clamped and unclamped Mackey–Glass
fields coincide. -/
theorem mackeyGlassClampedRHS_eq_of_nonneg {β γ τ : ℝ} {α : ℕ} {φ : ℝ → ℝ} (hφ : 0 ≤ φ (-τ)) :
    mackeyGlassClampedRHS β γ τ α φ = mackeyGlassRHS β γ τ α φ := by
  simp [max_eq_left hφ]

/-- Global Lipschitz estimate for the Hill feedback $u \mapsto u / (1 + u^\alpha)$ on
$[0, \infty)$ with sharp algebraic constant $1 + \alpha$. -/
theorem abs_hill_feedback_sub_le (α : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u / (1 + u ^ α) - v / (1 + v ^ α)| ≤ (1 + (α : ℝ)) * |u - v| := by
  have hdu : 1 ≤ 1 + u ^ α := le_add_of_nonneg_right (pow_nonneg hu α)
  have hdv : 1 ≤ 1 + v ^ α := le_add_of_nonneg_right (pow_nonneg hv α)
  have hden_pos : 0 < (1 + u ^ α) * (1 + v ^ α) := mul_pos (by linarith) (by linarith)
  have hsum_id : v * (u ^ α - v ^ α) =
      (u - v) * ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k) := by
    have hgeom := (Commute.all u v).mul_geom_sum₂ α
    rw [← hgeom, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < α := Finset.mem_range.mp hk
    have hexp : α - 1 - k + 1 = α - k := by omega
    calc (u - v) * (v * (u ^ k * v ^ (α - 1 - k)))
        = (u - v) * (u ^ k * (v ^ (α - 1 - k) * v)) := by ring
      _ = (u - v) * (u ^ k * v ^ (α - 1 - k + 1)) := by rw [← pow_succ]
      _ = (u - v) * (u ^ k * v ^ (α - k)) := by rw [hexp]
  have hdiff_id : u / (1 + u ^ α) - v / (1 + v ^ α) =
      (u - v) * ((1 + v ^ α) - ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k)) /
        ((1 + u ^ α) * (1 + v ^ α)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    congr 1; linear_combination -hsum_id
  have hterm_le : ∀ k ∈ Finset.range α, u ^ k * v ^ (α - k) ≤ (1 + u ^ α) * (1 + v ^ α) := by
    intro k hk
    have hk_le : k ≤ α := (Finset.mem_range.mp hk).le
    have hpow : u ^ k * v ^ (α - k) ≤ u ^ α + v ^ α := by
      rcases le_total u v with huv | hvu
      · have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv k) (pow_nonneg hv (α - k))
        rw [← pow_add, Nat.add_sub_of_le hk_le] at h1
        exact h1.trans (le_add_of_nonneg_left (pow_nonneg hu α))
      · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu (α - k)) (pow_nonneg hu k)
        rw [← pow_add, Nat.add_sub_of_le hk_le] at h1
        exact h1.trans (le_add_of_nonneg_right (pow_nonneg hv α))
    exact hpow.trans (by nlinarith [pow_nonneg hu α, pow_nonneg hv α])
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
  have hsum_le : ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k) ≤
      (α : ℝ) * ((1 + u ^ α) * (1 + v ^ α)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
  have hnum_le : |(1 + v ^ α) - ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k)| ≤
      (1 + (α : ℝ)) * ((1 + u ^ α) * (1 + v ^ α)) := by
    have hv_le : 1 + v ^ α ≤ (1 + u ^ α) * (1 + v ^ α) := le_mul_of_one_le_left (by linarith) hdu
    have habs : |(1 + v ^ α) - ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k)| ≤
        (1 + v ^ α) + ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k) := by
      simpa [abs_of_nonneg (by linarith : 0 ≤ 1 + v ^ α), abs_of_nonneg hsum_nonneg] using
        abs_sub (1 + v ^ α) (∑ k ∈ Finset.range α, u ^ k * v ^ (α - k))
    linarith
  rw [hdiff_id, abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |u - v| * |(1 + v ^ α) - ∑ k ∈ Finset.range α, u ^ k * v ^ (α - k)|
      ≤ |u - v| * ((1 + (α : ℝ)) * ((1 + u ^ α) * (1 + v ^ α))) :=
        mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _)
    _ = (1 + (α : ℝ)) * |u - v| * ((1 + u ^ α) * (1 + v ^ α)) := by ring

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp [ha, hb] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- The clamped Mackey–Glass vector field is globally history-Lipschitz on $[-\tau, 0]$ with
constant $|\beta|(1 + \alpha) + |\gamma|$. -/
theorem isRetardedLipschitz_mackeyGlassClampedRHS (β γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (α : ℕ) :
    ODE.IsRetardedLipschitz (mackeyGlassClampedRHS β γ τ α) τ (|β| * (1 + (α : ℝ)) + |γ|) := by
  refine (ODE.isRetardedLipschitz_iff _ _ _).mpr ⟨by positivity, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  let u := max (φ₁ (-τ)) 0
  let v := max (φ₂ (-τ)) 0
  have hdiff : mackeyGlassClampedRHS β γ τ α φ₁ - mackeyGlassClampedRHS β γ τ α φ₂ =
      β * (u / (1 + u ^ α) - v / (1 + v ^ α)) - γ * (φ₁ 0 - φ₂ 0) := by
    simp [mackeyGlassClampedRHS_apply, hillResponse_apply, u, v]; ring
  rw [Real.norm_eq_abs, hdiff]
  have h1 : |β * (u / (1 + u ^ α) - v / (1 + v ^ α))| ≤
      |β| * (1 + (α : ℝ)) * ODE.historySupNorm τ (φ₁ - φ₂) := by
    rw [abs_mul]
    calc |β| * |u / (1 + u ^ α) - v / (1 + v ^ α)|
        ≤ |β| * ((1 + (α : ℝ)) * |u - v|) :=
          mul_le_mul_of_nonneg_left (abs_hill_feedback_sub_le α (le_max_right _ _)
            (le_max_right _ _)) (abs_nonneg _)
      _ ≤ |β| * ((1 + (α : ℝ)) * |φ₁ (-τ) - φ₂ (-τ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_max_zero_sub_max_zero_le _ _) (by positivity)) (abs_nonneg _)
      _ ≤ |β| * ((1 + (α : ℝ)) * ODE.historySupNorm τ (φ₁ - φ₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ODE.norm_apply_le_historySupNorm (h₁.sub h₂) ⟨le_rfl, neg_nonpos.mpr hτ⟩)
            (by positivity)) (abs_nonneg _)
      _ = |β| * (1 + (α : ℝ)) * ODE.historySupNorm τ (φ₁ - φ₂) := by ring
  have h2 : |γ * (φ₁ 0 - φ₂ 0)| ≤ |γ| * ODE.historySupNorm τ (φ₁ - φ₂) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (ODE.norm_apply_le_historySupNorm (h₁.sub h₂) ⟨neg_nonpos.mpr hτ, le_rfl⟩) (abs_nonneg _)
  calc |β * (u / (1 + u ^ α) - v / (1 + v ^ α)) - γ * (φ₁ 0 - φ₂ 0)|
      ≤ |β * (u / (1 + u ^ α) - v / (1 + v ^ α))| + |γ * (φ₁ 0 - φ₂ 0)| := abs_sub _ _
    _ ≤ |β| * (1 + (α : ℝ)) * ODE.historySupNorm τ (φ₁ - φ₂) +
          |γ| * ODE.historySupNorm τ (φ₁ - φ₂) := add_le_add h1 h2
    _ = (|β| * (1 + (α : ℝ)) + |γ|) * ODE.historySupNorm τ (φ₁ - φ₂) := by ring

/-- **Nonnegativity invariance for the clamped Mackey–Glass equation**: for $\beta \ge 0$,
$\tau \ge 0$, and $\varphi(0) \ge 0$, every global solution satisfies $x(t) \ge 0$ for all
$t \ge 0$, via the integrating factor $e^{\gamma t} x(t)$. -/
theorem nonneg_of_isGlobalRetardedSol_mackeyGlassClamped {β γ τ : ℝ} {α : ℕ} {φ x : ℝ → ℝ}
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hφ0 : 0 ≤ φ 0)
    (hx : ODE.IsGlobalRetardedSol τ (mackeyGlassClampedRHS β γ τ α) φ x) :
    ∀ t ≥ 0, 0 ≤ x t := by
  let F : ℝ → ℝ := fun u ↦ Real.exp (γ * u) * x u
  have hF_cont : ContinuousOn F (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.fun_mul
      (hx.continuousOn.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)))
  have hF_deriv : ∀ u ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt F
        (Real.exp (γ * u) * (β * max (x (u - τ)) 0 * hillResponse α (max (x (u - τ)) 0)))
        (interior (Ici 0)) u := fun u hu ↦ by
    have hu0 : 0 ≤ u := by simp only [interior_Ici, mem_Ioi] at hu; exact hu.le
    have hexp_d : HasDerivWithinAt (fun s ↦ Real.exp (γ * s))
        (Real.exp (γ * u) * γ) (interior (Ici 0)) u :=
      (((hasDerivAt_id u).const_mul γ).congr_deriv (by simp)).exp.hasDerivWithinAt
    have hx_d := (hx.hasDerivWithinAt u hu0).mono interior_subset
    have hd_eq : Real.exp (γ * u) * γ * x u +
          Real.exp (γ * u) * mackeyGlassClampedRHS β γ τ α (ODE.historySegment x u) =
        Real.exp (γ * u) * (β * max (x (u - τ)) 0 * hillResponse α (max (x (u - τ)) 0)) := by
      simp only [mackeyGlassClampedRHS_apply, ODE.historySegment_apply, add_zero, sub_eq_add_neg]
      ring
    exact hd_eq ▸ hexp_d.fun_mul hx_d
  have hF_nonneg : ∀ u ∈ interior (Ici (0 : ℝ)),
      0 ≤ Real.exp (γ * u) * (β * max (x (u - τ)) 0 * hillResponse α (max (x (u - τ)) 0)) :=
    fun u _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hβ (le_max_right _ _))
      (hillResponse_pos_of_nonneg α (le_max_right _ _)).le)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hF_cont hF_deriv hF_nonneg
  intro t ht
  have h0F : 0 ≤ F 0 := by simp [F, hx.apply_zero hτ, hφ0]
  exact nonneg_of_mul_nonneg_right (h0F.trans (hmono le_rfl ht ht)) (Real.exp_pos _)

/-- **Nonnegative global existence and uniqueness for the unclamped Mackey–Glass equation**: for
$\beta \ge 0$, $\tau \ge 0$, and continuous $\varphi \ge 0$ on $[-\tau, 0]$, there exists a unique
nonnegative global solution $x$ on $[-\tau, \infty)$. -/
theorem existsUnique_nonneg_isGlobalRetardedSol_mackeyGlass {β γ τ : ℝ} (α : ℕ) {φ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hφ_cont : ContinuousOn φ (Icc (-τ) 0))
    (hφ_nonneg : ∀ θ ∈ Icc (-τ) 0, 0 ≤ φ θ) :
    ∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol τ (mackeyGlassRHS β γ τ α) φ x ∧
      (∀ t ≥ -τ, 0 ≤ x t) ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol τ (mackeyGlassRHS β γ τ α) φ y →
        (∀ t ≥ -τ, 0 ≤ y t) → EqOn y x (Ici (-τ)) := by
  have hlip := isRetardedLipschitz_mackeyGlassClampedRHS β γ hτ α
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ hlip hφ_cont
  have hx_nonneg : ∀ t ≥ -τ, 0 ≤ x t := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · exact (hx.eqOn ⟨ht, ht0⟩).symm ▸ hφ_nonneg t ⟨ht, ht0⟩
    · exact nonneg_of_isGlobalRetardedSol_mackeyGlassClamped hβ hτ
        (hφ_nonneg 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩) hx t (not_le.mp ht0).le
  have hclamp_eq : ∀ z : ℝ → ℝ, (∀ t ≥ -τ, 0 ≤ z t) →
      ODE.IsGlobalRetardedSol τ (mackeyGlassRHS β γ τ α) φ z →
      ODE.IsGlobalRetardedSol τ (mackeyGlassClampedRHS β γ τ α) φ z := fun z hz_nn hz ↦
    (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨hz.eqOn, hz.continuousOn, fun t ht ↦ by
      have ht0 : 0 ≤ t := ht
      have hnonneg : 0 ≤ ODE.historySegment z t (-τ) := by
        simpa only [ODE.historySegment_apply, ← sub_eq_add_neg] using hz_nn (t - τ) (by linarith)
      rw [mackeyGlassClampedRHS_eq_of_nonneg (β := β) (γ := γ) hnonneg]
      exact hz.hasDerivWithinAt t ht⟩
  have hx_unclamp : ODE.IsGlobalRetardedSol τ (mackeyGlassRHS β γ τ α) φ x :=
    (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨hx.eqOn, hx.continuousOn, fun t ht ↦ by
      have ht0 : 0 ≤ t := ht
      have hnonneg : 0 ≤ ODE.historySegment x t (-τ) := by
        simpa only [ODE.historySegment_apply, ← sub_eq_add_neg] using
          hx_nonneg (t - τ) (by linarith)
      rw [← mackeyGlassClampedRHS_eq_of_nonneg (β := β) (γ := γ) hnonneg]
      exact hx.hasDerivWithinAt t ht⟩
  exact ⟨x, hx_unclamp, hx_nonneg, fun y hy hy_nn ↦
    ODE.eqOn_of_isGlobalRetardedSol hτ hlip (hclamp_eq y hy_nn hy) hx (eqOn_refl _ _)⟩

/-- Positive equilibrium $\bar x = (\beta / \gamma - 1)^{1/\alpha}$ of the Mackey–Glass equation
for $0 < \gamma < \beta$ and $\alpha \ge 1$. -/
theorem mackeyGlass_positive_equilibrium {β γ τ : ℝ} {α : ℕ}
    (hγ : 0 < γ) (hβγ : γ < β) (hα : 0 < α) :
    ODE.IsGlobalRetardedSol τ (mackeyGlassRHS β γ τ α)
      (fun _ ↦ (β / γ - 1) ^ ((α : ℝ)⁻¹)) (fun _ ↦ (β / γ - 1) ^ ((α : ℝ)⁻¹)) := by
  let xBar : ℝ := (β / γ - 1) ^ ((α : ℝ)⁻¹)
  have hbase : 0 < β / γ - 1 := sub_pos.mpr ((one_lt_div hγ).mpr hβγ)
  have hxBar_pow : xBar ^ α = β / γ - 1 := by
    dsimp only [xBar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hα.ne'), Real.rpow_one]
  refine (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ ?_⟩
  have hrhs : mackeyGlassRHS β γ τ α (ODE.historySegment (fun _ ↦ xBar) t) = 0 := by
    simp only [mackeyGlassRHS_apply, ODE.historySegment_apply, hillResponse_apply, hxBar_pow]
    field_simp [hγ.ne']; ring
  rw [hrhs]
  exact hasDerivWithinAt_const t (Ici 0) xBar

/-- Section 6.3 equilibrium: for $\beta = 6, \gamma = 3, \alpha = 10$, $\bar x = 1$ is a global
equilibrium of the Mackey–Glass equation. -/
theorem isGlobalRetardedSol_mackeyGlass_sec6_eq_one (τ : ℝ) :
    ODE.IsGlobalRetardedSol τ (mackeyGlassRHS 6 3 τ 10) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have heq := mackeyGlass_positive_equilibrium (β := 6) (γ := 3) (τ := τ) (α := 10)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : (((6 : ℝ) / 3 - 1) ^ (((10 : ℕ) : ℝ)⁻¹)) = 1 := by
    norm_num [Real.one_rpow]
  simpa only [h1] using heq

/-- Section 6.3 Mackey–Glass IVP
($\beta = 6, \gamma = 3, \alpha = 10, \tau = 1, \varphi \equiv 0.1$):
existence and uniqueness of a nonnegative global solution. -/
theorem existsUnique_nonneg_isGlobalRetardedSol_mackeyGlass_sec6 :
    ∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (mackeyGlassRHS 6 3 1 10) (fun _ ↦ 0.1) x ∧
      (∀ t ≥ -1, 0 ≤ x t) ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (mackeyGlassRHS 6 3 1 10) (fun _ ↦ 0.1) y →
        (∀ t ≥ -1, 0 ≤ y t) → EqOn y x (Ici (-1)) :=
  existsUnique_nonneg_isGlobalRetardedSol_mackeyGlass 10 (by norm_num) zero_le_one
    continuousOn_const (fun _ _ ↦ by norm_num)

end MackeyGlass

/-! ### Example 4: Multiple Delays Equation -/

section MultipleDelays

/-- Right-hand side of the two-delay polynomial equation
$x'(t) = a\,x(t - \tau_1)^2 + b\,x(t - \tau_2)^3$. -/
def multiDelayRHS (a b τ₁ τ₂ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  a * (φ (-τ₁)) ^ 2 + b * (φ (-τ₂)) ^ 3

/-- Definitional unfolding of `multiDelayRHS`. -/
lemma multiDelayRHS_def (a b τ₁ τ₂ : ℝ) :
    multiDelayRHS a b τ₁ τ₂ = fun φ ↦ a * (φ (-τ₁)) ^ 2 + b * (φ (-τ₂)) ^ 3 := rfl

@[simp, grind =] lemma multiDelayRHS_apply (a b τ₁ τ₂ : ℝ) (φ : ℝ → ℝ) :
    multiDelayRHS a b τ₁ τ₂ φ = a * (φ (-τ₁)) ^ 2 + b * (φ (-τ₂)) ^ 3 := rfl

/-- The zero function $x \equiv 0$ is a global equilibrium of the multiple-delay equation. -/
theorem isGlobalRetardedSol_multiDelay_zero (a b τ₁ τ₂ : ℝ) :
    ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS a b τ₁ τ₂) (fun _ ↦ 0) (fun _ ↦ 0) :=
  (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ by
    simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)⟩

/-- Nonzero constant equilibrium $x \equiv -a / b$ of the multiple-delay equation for $b \neq 0$. -/
theorem isGlobalRetardedSol_multiDelay_const {a b : ℝ} (τ₁ τ₂ : ℝ) (hb : b ≠ 0) :
    ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS a b τ₁ τ₂)
      (fun _ ↦ -a / b) (fun _ ↦ -a / b) := by
  refine (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ ?_⟩
  have hrhs : multiDelayRHS a b τ₁ τ₂ (ODE.historySegment (fun _ ↦ -a / b) t) = 0 := by
    simp only [multiDelayRHS_apply, ODE.historySegment_apply]; field_simp [hb]; ring
  rw [hrhs]
  exact hasDerivWithinAt_const t (Ici 0) (-a / b)

/-- Section 6.4 equilibrium: for $a = -1, b = -0.5$, the constant equilibrium $-a / b$
equals $-2$. -/
theorem isGlobalRetardedSol_multiDelay_sec6_eq_neg_two (τ₁ τ₂ : ℝ) :
    ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS (-1) (-0.5) τ₁ τ₂)
      (fun _ ↦ -2) (fun _ ↦ -2) := by
  have heq := isGlobalRetardedSol_multiDelay_const (a := -1) (b := -0.5) τ₁ τ₂ (by norm_num)
  have h2 : -(-1 : ℝ) / (-0.5) = -2 := by norm_num
  simpa only [h2] using heq

private noncomputable def multiDelayStep (a b τ₁ τ₂ : ℝ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => φ t
  | n + 1, t =>
      let δ := min τ₁ τ₂
      if t ≤ (n : ℝ) * δ then multiDelayStep a b τ₁ τ₂ φ n t
      else multiDelayStep a b τ₁ τ₂ φ n ((n : ℝ) * δ) +
        ∫ s in ((n : ℝ) * δ)..t,
          multiDelayRHS a b τ₁ τ₂ (ODE.historySegment (multiDelayStep a b τ₁ τ₂ φ n) s)

private lemma sub_delay_mem_step_Icc {τ₁ τ₂ : ℝ} {n : ℕ} {s t : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hs : s ∈ Icc ((n : ℝ) * min τ₁ τ₂) t) (ht : t ≤ ((n + 1 : ℕ) : ℝ) * min τ₁ τ₂) :
    s - τ₁ ∈ Icc (-(max τ₁ τ₂)) ((n : ℝ) * min τ₁ τ₂) ∧
      s - τ₂ ∈ Icc (-(max τ₁ τ₂)) ((n : ℝ) * min τ₁ τ₂) := by
  let δ := min τ₁ τ₂
  have hδ0 : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (lt_min hτ₁ hτ₂).le
  have hb : ((n + 1 : ℕ) : ℝ) * δ - δ = (n : ℝ) * δ := by
    simp only [Nat.cast_add, Nat.cast_one]; ring
  exact ⟨⟨by linarith [hs.1, hδ0, le_max_left τ₁ τ₂],
      by linarith [hs.2, ht, hb, min_le_left τ₁ τ₂]⟩,
    ⟨by linarith [hs.1, hδ0, le_max_right τ₁ τ₂],
      by linarith [hs.2, ht, hb, min_le_right τ₁ τ₂]⟩⟩

private lemma multiDelayStep_rhs_cont {a b τ₁ τ₂ : ℝ} {n : ℕ} {u : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hu : ContinuousOn u (Icc (-(max τ₁ τ₂)) ((n : ℝ) * min τ₁ τ₂))) :
    ContinuousOn (fun s ↦ multiDelayRHS a b τ₁ τ₂ (ODE.historySegment u s))
      (Icc ((n : ℝ) * min τ₁ τ₂) (((n + 1 : ℕ) : ℝ) * min τ₁ τ₂)) := by
  have hc1 : ContinuousOn (fun s ↦ u (s - τ₁)) _ :=
    hu.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
      (sub_delay_mem_step_Icc hτ₁ hτ₂ hs le_rfl).1
  have hc2 : ContinuousOn (fun s ↦ u (s - τ₂)) _ :=
    hu.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
      (sub_delay_mem_step_Icc hτ₁ hτ₂ hs le_rfl).2
  simpa [multiDelayRHS_apply, sub_eq_add_neg] using
    (continuousOn_const.fun_mul (hc1.fun_pow 2)).fun_add
      (continuousOn_const.fun_mul (hc2.fun_pow 3))

private lemma multiDelayStep_cont {a b τ₁ τ₂ : ℝ} {φ : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hφ : ContinuousOn φ (Icc (-(max τ₁ τ₂)) 0)) :
    ∀ n : ℕ, ContinuousOn (multiDelayStep a b τ₁ τ₂ φ n)
      (Icc (-(max τ₁ τ₂)) ((n : ℝ) * min τ₁ τ₂)) := by
  let δ := min τ₁ τ₂
  let τ := max τ₁ τ₂
  have hδ : 0 < δ := lt_min hτ₁ hτ₂
  intro n
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact hφ
  | succ n ih =>
      let A := (n : ℝ) * δ
      let B := ((n + 1 : ℕ) : ℝ) * δ
      have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hδ.le
      have hτ0 : 0 ≤ τ := le_max_of_le_left hτ₁.le
      have hAB : A ≤ B := mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ.le
      have hsub_cont := multiDelayStep_rhs_cont (a := a) (b := b) hτ₁ hτ₂ ih
      have hint_cont : ContinuousOn (fun t ↦ multiDelayStep a b τ₁ τ₂ φ n A +
          ∫ s in A..t, multiDelayRHS a b τ₁ τ₂
            (ODE.historySegment (multiDelayStep a b τ₁ τ₂ φ n) s)) (Icc A B) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le hAB ▸ hsub_cont.integrableOn_Icc (μ := volume))
        rw [uIcc_of_le hAB] at hprim
        exact continuousOn_const.fun_add hprim
      have hleft : ContinuousOn (multiDelayStep a b τ₁ τ₂ φ (n + 1)) (Icc (-τ) A) :=
        ih.congr fun t ht ↦ by simp [multiDelayStep, ht.2]
      have hright : ContinuousOn (multiDelayStep a b τ₁ τ₂ φ (n + 1)) (Icc A B) :=
        hint_cont.congr fun t ht ↦ by
          rcases ht.1.eq_or_lt with rfl | hlt
          · simp [multiDelayStep, A, δ]
          · simp [multiDelayStep, A, δ, not_le.mpr hlt]
      rw [← Icc_union_Icc_eq_Icc (by linarith) hAB]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- **Global uniqueness for the multiple-delay equation**: any two global solutions from initial
histories agreeing on $[-\max(\tau_1, \tau_2), 0]$ coincide on $[-\max(\tau_1, \tau_2), \infty)$. -/
theorem eqOn_of_isGlobalRetardedSol_multiDelay {a b τ₁ τ₂ : ℝ} {φ₁ φ₂ x₁ x₂ : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hx₁ : ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS a b τ₁ τ₂) φ₁ x₁)
    (hx₂ : ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS a b τ₁ τ₂) φ₂ x₂)
    (hφ : EqOn φ₁ φ₂ (Icc (-(max τ₁ τ₂)) 0)) : EqOn x₁ x₂ (Ici (-(max τ₁ τ₂))) := by
  let δ := min τ₁ τ₂
  let τ := max τ₁ τ₂
  have hδ : 0 < δ := lt_min hτ₁ hτ₂
  have hτ0 : 0 ≤ τ := le_max_of_le_left hτ₁.le
  have hstep : ∀ n : ℕ, EqOn x₁ x₂ (Icc (-τ) ((n : ℝ) * δ)) := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact fun t ht ↦ (hx₁.eqOn ht).trans ((hφ ht).trans (hx₂.eqOn ht).symm)
    | succ n ih =>
        let A := (n : ℝ) * δ
        let B := ((n + 1 : ℕ) : ℝ) * δ
        have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hδ.le
        have hdiff_cont : ContinuousOn (fun u ↦ x₁ u - x₂ u) (Icc A B) :=
          (hx₁.continuousOn.fun_sub hx₂.continuousOn).mono fun u hu ↦ by
            simp only [mem_Ici]; linarith [hu.1, hA0, hτ0]
        have hdiff_deriv : ∀ u ∈ Ico A B,
            HasDerivWithinAt (fun v ↦ x₁ v - x₂ v) 0 (Icc A B) u := fun u hu ↦ by
          have hu0 : 0 ≤ u := le_trans hA0 hu.1
          have hsub : Icc A B ⊆ Ici (0 : ℝ) := fun s hs ↦ le_trans hA0 hs.1
          have hdel := sub_delay_mem_step_Icc hτ₁ hτ₂ ⟨hu.1, le_rfl⟩ hu.2.le
          have hrhs : multiDelayRHS a b τ₁ τ₂ (ODE.historySegment x₁ u) -
              multiDelayRHS a b τ₁ τ₂ (ODE.historySegment x₂ u) = 0 := by
            simp only [multiDelayRHS_apply, ODE.historySegment_apply, ← sub_eq_add_neg]
            rw [ih hdel.1, ih hdel.2, sub_self]
          exact hrhs ▸ ((hx₁.hasDerivWithinAt u hu0).mono hsub).fun_sub
            ((hx₂.hasDerivWithinAt u hu0).mono hsub)
        have hconst := eqOn_const_of_hasDerivWithinAt_Icc_zero hdiff_cont hdiff_deriv
        intro t ht
        by_cases htn : t ≤ A
        · exact ih ⟨ht.1, htn⟩
        · have h0_eq : x₁ A - x₂ A = 0 := sub_eq_zero.mpr (ih ⟨by linarith, le_rfl⟩)
          exact sub_eq_zero.mp ((hconst t ⟨(not_le.mp htn).le, ht.2⟩).trans h0_eq)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact hstep n ⟨ht, ((div_lt_iff₀ hδ).mp hn).le⟩

/-- **Step-method global existence and uniqueness for the multiple-delay equation**: for all
$a, b \in \mathbb{R}$, $\tau_1, \tau_2 > 0$, and continuous $\varphi$ on
$[-\max(\tau_1, \tau_2), 0]$, there exists a unique global solution on
$[-\max(\tau_1, \tau_2), \infty)$ constructed over step intervals of length
$\min(\tau_1, \tau_2)$. -/
theorem existsUnique_isGlobalRetardedSol_multiDelay (a b : ℝ) {τ₁ τ₂ : ℝ} {φ : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hφ : ContinuousOn φ (Icc (-(max τ₁ τ₂)) 0)) :
    ∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS a b τ₁ τ₂) φ x ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol (max τ₁ τ₂) (multiDelayRHS a b τ₁ τ₂) φ y →
        EqOn y x (Ici (-(max τ₁ τ₂))) := by
  let δ := min τ₁ τ₂
  let τ := max τ₁ τ₂
  have hδ : 0 < δ := lt_min hτ₁ hτ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁.le
  let step := multiDelayStep a b τ₁ τ₂ φ
  have hcont := multiDelayStep_cont (a := a) (b := b) hτ₁ hτ₂ hφ
  have hagree : ∀ n : ℕ, EqOn (step (n + 1)) (step n) (Icc (-τ) ((n : ℝ) * δ)) :=
    fun n t ht ↦ by simp [step, multiDelayStep, δ, ht.2]
  have hf_congr : ∀ {ψ₁ ψ₂ : ℝ → ℝ}, EqOn ψ₁ ψ₂ (Icc (-τ) 0) →
      multiDelayRHS a b τ₁ τ₂ ψ₁ = multiDelayRHS a b τ₁ τ₂ ψ₂ := fun h ↦ by
    have hm1 : -τ₁ ∈ Icc (-τ) 0 := ⟨neg_le_neg (le_max_left _ _), neg_nonpos.mpr hτ₁.le⟩
    have hm2 : -τ₂ ∈ Icc (-τ) 0 := ⟨neg_le_neg (le_max_right _ _), neg_nonpos.mpr hτ₂.le⟩
    simp only [multiDelayRHS_apply]; rw [h hm1, h hm2]
  have hderiv : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt (step (n + 1))
        (multiDelayRHS a b τ₁ τ₂ (ODE.historySegment (step (n + 1)) t))
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n t ht
    let A := (n : ℝ) * δ
    let B := ((n + 1 : ℕ) : ℝ) * δ
    have hsub_cont := multiDelayStep_rhs_cont (a := a) (b := b) hτ₁ hτ₂ (hcont n)
    let g : ℝ → ℝ := fun u ↦ step n A +
      ∫ s in A..u, multiDelayRHS a b τ₁ τ₂ (ODE.historySegment (step n) s)
    have hg_eq : EqOn (step (n + 1)) g (Icc A B) := fun u hu ↦ by
      rcases hu.1.eq_or_lt with rfl | hlt
      · simp [step, multiDelayStep, g, A, δ]
      · simp [step, multiDelayStep, g, A, δ, not_le.mpr hlt]
    have hg_d := (hasDerivWithinAt_const t (Icc A B) (step n A)).fun_add
      (hasDerivWithinAt_integral_Icc hsub_cont ht)
    simp only [zero_add] at hg_d
    have hdel := sub_delay_mem_step_Icc hτ₁ hτ₂ ⟨ht.1, le_rfl⟩ ht.2
    have hd_eq : multiDelayRHS a b τ₁ τ₂ (ODE.historySegment (step n) t) =
        multiDelayRHS a b τ₁ τ₂ (ODE.historySegment (step (n + 1)) t) := by
      simp only [multiDelayRHS_apply, ODE.historySegment_apply, ← sub_eq_add_neg]
      rw [hagree n hdel.1, hagree n hdel.2]
    rw [hd_eq] at hg_d
    exact hg_d.congr hg_eq (hg_eq ht)
  have hx := isGlobalRetardedSol_patchSteps hτ hδ hf_congr (eqOn_refl _ _) hcont hagree hderiv
  exact ⟨patchSteps δ φ step, hx, fun y hy ↦
    eqOn_of_isGlobalRetardedSol_multiDelay hτ₁ hτ₂ hy hx (eqOn_refl _ _)⟩

/-- Section 6.4 multiple-delay IVP ($a = -1.0, b = -0.5, \tau_1 = 1.0, \tau_2 = 0.5,
\varphi \equiv 1.2$): global existence and uniqueness on $[-1, \infty)$. -/
theorem existsUnique_isGlobalRetardedSol_multiDelay_sec6 :
    ∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (multiDelayRHS (-1) (-0.5) 1 0.5) (fun _ ↦ 1.2) x ∧
      ∀ y : ℝ → ℝ, ODE.IsGlobalRetardedSol 1 (multiDelayRHS (-1) (-0.5) 1 0.5) (fun _ ↦ 1.2) y →
        EqOn y x (Ici (-1)) := by
  have hmax : max (1 : ℝ) 0.5 = 1 := by norm_num
  simpa only [hmax] using existsUnique_isGlobalRetardedSol_multiDelay (-1) (-0.5)
    (τ₁ := 1) (τ₂ := 0.5) zero_lt_one (by norm_num) continuousOn_const

end MultipleDelays

/-! ### Section 6.2 Footnote 4: Trigonometric Collinearity Identity -/

section TrigonometricCollinearity

/-- Exact Chebyshev triple-angle identity $\cos(3t) = 4\cos^3 t - 3\cos t$. -/
theorem cos_three_mul_eq_chebyshev (t : ℝ) :
    Real.cos (3 * t) = 4 * (Real.cos t) ^ 3 - 3 * Real.cos t :=
  Real.cos_three_mul t

/-- Exact collinearity identity behind Footnote 4:
$\cos(3t) = -\frac{2}{3}\cos t + \frac{5}{3}\cos^3 t - \frac{7}{3}\cos t \sin^2 t$. -/
theorem cos_three_mul_eq_exact_collinear (t : ℝ) :
    Real.cos (3 * t) = (-2 / 3) * Real.cos t + (5 / 3) * (Real.cos t) ^ 3 -
      (7 / 3) * Real.cos t * (Real.sin t) ^ 2 := by
  rw [cos_three_mul_eq_chebyshev]
  have htrig : (Real.sin t) ^ 2 = 1 - (Real.cos t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  rw [htrig]
  ring

/-- Rounded Footnote 4 SINDy coefficients $(-0.667, 1.667, -2.333)$ approximate the exact
collinear rational coefficients $(-2/3, 5/3, -7/3)$ within $10^{-3}$. -/
theorem abs_sub_footnote4_coeffs_lt :
    |(-0.667 : ℝ) - (-2 / 3)| < (10 : ℝ) ^ (-3 : ℤ) ∧
      |(1.667 : ℝ) - 5 / 3| < (10 : ℝ) ^ (-3 : ℤ) ∧
      |(-2.333 : ℝ) - (-7 / 3)| < (10 : ℝ) ^ (-3 : ℤ) := by
  norm_num

end TrigonometricCollinearity

end Papers.arxiv_2407_19640

end
