module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05349.TemperedIntegral

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Caputo Tempered Fractional Derivatives

Formalizes the first-order tempered differential operator $D^{1, \rho}$ and the Caputo tempered
fractional derivative ${}^T D_a^{\alpha, \rho}$ from Section 2 (`\label{Sec:2}`, `\label{TCFD}`,
`\label{TFD}`) of Ilyasse Lamrani, Hanaa Zitane, and Delfim F. M. Torres, *Controllability and
observability of tempered fractional differential systems* (`arXiv:2412.05349`), together with
exponential-conjugation bridges and the Caputo–Volterra tempered right-inverse theorems.

## Main declarations

- `Papers.«arxiv-2412.05349».firstTemperedDeriv`,
  `Papers.«arxiv-2412.05349».caputoTemperedDeriv`: first-order and Caputo tempered fractional
  derivatives, exponential conjugation, and kernel annihilation.
- `Papers.«arxiv-2412.05349».temperedIntegral_caputoTemperedDeriv`,
  `Papers.«arxiv-2412.05349».temperedIntegral_caputoTemperedDeriv_of_integrableOn`:
  Caputo–Volterra tempered right-inverse identities on $[a, b]$.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{Sec:2}`):
  - `\label{TCFD}`, `\label{TFD}`: `firstTemperedDeriv`, `firstTemperedDeriv_def`,
    `caputoTemperedDeriv`, `caputoTemperedDeriv_def`, `caputoTemperedDeriv_eq_integral`,
    `caputoTemperedDeriv_zero_rho`.
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped ContDiff Topology

private lemma exp_mul_smul_exp_neg_mul_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ s : ℝ) (x : E) :
    Real.exp (ρ * s) • (Real.exp (-ρ * s) • x) = x := by
  rw [smul_smul, ← Real.exp_add, show ρ * s + -ρ * s = 0 by ring, Real.exp_zero, one_smul]

section CaputoTemperedDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order tempered differential operator $D^{1, \rho} v(t) = \rho v(t) + v'(t)$. -/
noncomputable def firstTemperedDeriv (ρ : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  ρ • v t + deriv v t

/-- Definitional unfolding of `firstTemperedDeriv`. -/
theorem firstTemperedDeriv_def (ρ : ℝ) (v : ℝ → E) (t : ℝ) :
    firstTemperedDeriv ρ v t = ρ • v t + deriv v t := by rfl

/-- Exponential conjugation identity for `firstTemperedDeriv`: whenever $v$ is differentiable
at $t$, $D^{1, \rho} v(t) = e^{-\rho t} \frac{\mathrm{d}}{\mathrm{d}t}(e^{\rho t} v(t))$. -/
theorem firstTemperedDeriv_eq_exp_neg_mul_deriv {ρ t : ℝ} {v : ℝ → E}
    (hv : DifferentiableAt ℝ v t) :
    firstTemperedDeriv ρ v t =
      Real.exp (-ρ * t) • deriv (fun s ↦ Real.exp (ρ * s) • v s) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (ρ * s)) (Real.exp (ρ * t) * ρ) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ρ).exp
  have hprod : HasDerivAt (fun s ↦ Real.exp (ρ * s) • v s)
      ((Real.exp (ρ * t) * ρ) • v t + Real.exp (ρ * t) • deriv v t) t :=
    (hexp.smul hv.hasDerivAt).congr_deriv (add_comm _ _)
  rw [hprod.deriv, smul_add, smul_smul, smul_smul,
    show Real.exp (-ρ * t) * (Real.exp (ρ * t) * ρ) =
      (Real.exp (-ρ * t) * Real.exp (ρ * t)) * ρ by ring,
    ← Real.exp_add, show -ρ * t + ρ * t = 0 by ring, Real.exp_zero, one_mul, one_smul,
    firstTemperedDeriv_def]

/-- Left-sided Caputo tempered fractional derivative of order $\alpha$ and tempering parameter
$\rho$ anchored at $a$:
$({}^T D_a^{\alpha, \rho} v)(t) = ({}^T I_a^{1 - \alpha, \rho} (D^{1, \rho} v))(t)$. -/
noncomputable def caputoTemperedDeriv (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  temperedIntegral (1 - α) ρ a (firstTemperedDeriv ρ v) t

/-- Definitional unfolding of `caputoTemperedDeriv`. -/
theorem caputoTemperedDeriv_def (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    caputoTemperedDeriv α ρ a v t =
      temperedIntegral (1 - α) ρ a (firstTemperedDeriv ρ v) t := by rfl

/-- Integral representation of `caputoTemperedDeriv` on $(a, t)$:
$({}^T D_a^{\alpha, \rho} v)(t) =
\Gamma(1 - \alpha)^{-1} \int_{(a, t)} e^{-\rho(t - s)} (t - s)^{-\alpha}
(\rho v(s) + v'(s))\,\mathrm{d}s$. -/
theorem caputoTemperedDeriv_eq_integral (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    caputoTemperedDeriv α ρ a v t =
      (Real.Gamma (1 - α))⁻¹ • ∫ s in Ioo a t,
        (Real.exp (-ρ * (t - s)) * (t - s) ^ (-α)) • (ρ • v s + deriv v s) := by
  rw [caputoTemperedDeriv_def, temperedIntegral_eq_integral,
    show (1 - α) - 1 = -α by ring]
  simp only [firstTemperedDeriv_def]

/-- Exponential-conjugation bridge between `caputoTemperedDeriv` and `MeasureTheory.caputoDeriv`:
whenever $v$ is differentiable on $(a, t)$,
$({}^T D_a^{\alpha, \rho} v)(t) =
e^{-\rho t} ({}^C D_{a^+}^\alpha (s \mapsto e^{\rho s} v(s)))(t)$. -/
theorem caputoTemperedDeriv_eq_exp_neg_mul_caputoDeriv {α ρ a t : ℝ} {v : ℝ → E}
    (hv : ∀ s ∈ Ioo a t, DifferentiableAt ℝ v s) :
    caputoTemperedDeriv α ρ a v t =
      Real.exp (-ρ * t) •
        MeasureTheory.caputoDeriv α a (fun s ↦ Real.exp (ρ * s) • v s) t := by
  rw [caputoTemperedDeriv_def, temperedIntegral_def, MeasureTheory.caputoDeriv_def]
  congr 1
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  rw [firstTemperedDeriv_eq_exp_neg_mul_deriv (hv s hs)]
  exact exp_mul_smul_exp_neg_mul_deriv ρ s _

/-- Whenever $t \le a$, `caputoTemperedDeriv α ρ a v t = 0`. -/
@[grind =]
theorem caputoTemperedDeriv_of_le {α ρ a t : ℝ} (h : t ≤ a) (v : ℝ → E) :
    caputoTemperedDeriv α ρ a v t = 0 :=
  temperedIntegral_of_le h _

/-- At the basepoint `t = a`, `caputoTemperedDeriv α ρ a v a = 0`. -/
@[simp, grind =]
theorem caputoTemperedDeriv_same (α ρ a : ℝ) (v : ℝ → E) :
    caputoTemperedDeriv α ρ a v a = 0 :=
  caputoTemperedDeriv_of_le le_rfl v

/-- `caputoTemperedDeriv` vanishes identically on the zero function. -/
@[simp, grind =]
theorem caputoTemperedDeriv_zero (α ρ a t : ℝ) :
    caputoTemperedDeriv α ρ a (0 : ℝ → E) t = 0 := by
  have hzero : firstTemperedDeriv ρ (0 : ℝ → E) = 0 := by
    ext s; simp [firstTemperedDeriv_def]
  rw [caputoTemperedDeriv_def, hzero, temperedIntegral_zero]

/-- `caputoTemperedDeriv` commutes with negation. -/
@[simp, grind =]
theorem caputoTemperedDeriv_neg (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    caputoTemperedDeriv α ρ a (-v) t = -caputoTemperedDeriv α ρ a v t := by
  have hneg : firstTemperedDeriv ρ (-v) = -firstTemperedDeriv ρ v := by
    ext s
    simp only [firstTemperedDeriv_def, Pi.neg_apply, deriv.neg, smul_neg, neg_add_rev]
    abel
  rw [caputoTemperedDeriv_def, hneg, temperedIntegral_neg, ← caputoTemperedDeriv_def]

/-- `caputoTemperedDeriv` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem caputoTemperedDeriv_smul (α ρ a c : ℝ) (v : ℝ → E) (t : ℝ) :
    caputoTemperedDeriv α ρ a (c • v) t = c • caputoTemperedDeriv α ρ a v t := by
  have hsmul : firstTemperedDeriv ρ (c • v) = c • firstTemperedDeriv ρ v := by
    ext s
    simp only [firstTemperedDeriv_def, Pi.smul_apply, deriv_const_smul_field, smul_add]
    rw [smul_comm]
  rw [caputoTemperedDeriv_def, hsmul, temperedIntegral_smul, ← caputoTemperedDeriv_def]

/-- `caputoTemperedDeriv α ρ a v t` depends only on the values of `v` on the open interval
`Set.Ioo a t`. -/
theorem caputoTemperedDeriv_congr {α ρ a t : ℝ} {v w : ℝ → E} (h : EqOn v w (Ioo a t)) :
    caputoTemperedDeriv α ρ a v t = caputoTemperedDeriv α ρ a w t := by
  rw [caputoTemperedDeriv_def, caputoTemperedDeriv_def]
  refine temperedIntegral_congr fun s hs ↦ ?_
  have hev : v =ᶠ[𝓝 s] w := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) h
  simp only [firstTemperedDeriv_def, hev.eq_of_nhds, hev.deriv_eq]

/-- At tempering parameter $\rho = 0$, `caputoTemperedDeriv` reduces to the classical Caputo
fractional derivative. -/
@[simp]
theorem caputoTemperedDeriv_zero_rho (α a : ℝ) (v : ℝ → E) (t : ℝ) :
    caputoTemperedDeriv α 0 a v t = MeasureTheory.caputoDeriv α a v t := by
  have hf : firstTemperedDeriv (0 : ℝ) v = deriv v := by
    ext s; simp [firstTemperedDeriv_def]
  rw [caputoTemperedDeriv_def, hf, temperedIntegral_zero_rho, MeasureTheory.caputoDeriv_def]

/-- Kernel annihilation: for every constant vector $c \in E$, the exponentially damped profile
$s \mapsto e^{-\rho s} c$ is annihilated by `caputoTemperedDeriv`. -/
theorem caputoTemperedDeriv_exp_neg_mul (α ρ a : ℝ) (c : E) (t : ℝ) :
    caputoTemperedDeriv α ρ a (fun s ↦ Real.exp (-ρ * s) • c) t = 0 := by
  have hzero : firstTemperedDeriv ρ (fun s ↦ Real.exp (-ρ * s) • c) = 0 := by
    ext s
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-ρ * u) • c)
        ((Real.exp (-ρ * s) * (-ρ)) • c) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-ρ * u))
          (Real.exp (-ρ * s) * (-ρ)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-ρ)).exp
      exact h1.smul_const c
    simp only [firstTemperedDeriv_def, Pi.zero_apply, hd.deriv, smul_smul, ← add_smul]
    rw [show ρ * Real.exp (-ρ * s) + Real.exp (-ρ * s) * -ρ = 0 by ring, zero_smul]
  rw [caputoTemperedDeriv_def, hzero, temperedIntegral_zero]

section CaputoVolterra

variable [CompleteSpace E]

/-- **Caputo–Volterra tempered right-inverse theorem (`C¹` case)**: on a real Banach space $E$,
for $0 < \alpha < 1$, $v \in C^1([a, b], E)$, and $t \in [a, b]$,
$({}^T I_a^{\alpha, \rho} ({}^T D_a^{\alpha, \rho} v))(t) = v(t) - e^{-\rho(t - a)} v(a)$. -/
theorem temperedIntegral_caputoTemperedDeriv {α ρ a b t : ℝ} {v : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (ht : t ∈ Icc a b) :
    temperedIntegral α ρ a (caputoTemperedDeriv α ρ a v) t =
      v t - Real.exp (-ρ * (t - a)) • v a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · let w : ℝ → E := fun s ↦ Real.exp (ρ * s) • v s
    have hv_diffOn : DifferentiableOn ℝ v (Icc a b) := hv.differentiableOn one_ne_zero
    have hw_diff_on : ∀ s ∈ Ioo a t, DifferentiableAt ℝ v s := fun s hs ↦
      (hv_diffOn s ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hw_contdiff : ContDiffOn ℝ 1 w (Icc a b) :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn).smul hv
    have hcongr : temperedIntegral α ρ a (caputoTemperedDeriv α ρ a v) t =
        Real.exp (-ρ * t) •
          MeasureTheory.riemannLiouvilleIntegral α a (MeasureTheory.caputoDeriv α a w) t := by
      rw [temperedIntegral_def]
      congr 1
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      rw [caputoTemperedDeriv_eq_exp_neg_mul_caputoDeriv
          (fun s hs ↦ hw_diff_on s ⟨hs.1, hs.2.trans hu.2⟩)]
      exact exp_mul_smul_exp_neg_mul_deriv ρ u _
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hw_contdiff ht,
      smul_sub]
    simp only [w, smul_smul, ← Real.exp_add]
    rw [show -ρ * t + ρ * t = 0 by ring, Real.exp_zero, one_smul,
      show -ρ * t + ρ * a = -ρ * (t - a) by ring]

private lemma riemannLiouvilleIntegral_comp_one_sub_of_integrableOn
    {α a t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ → E}
    (hg : IntegrableOn g (Ioo a t)) :
    MeasureTheory.riemannLiouvilleIntegral α a
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) a g) t =
      ∫ s in Ioo a t, g s := by
  let μ : Measure ℝ := volume.restrict (Ioo a t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let κ : ℝ × ℝ → ℝ := fun p ↦
    ((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (-α) / Real.Gamma (1 - α))
  let K : ℝ × ℝ → E := S.indicator fun p ↦ κ p • g p.2
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (-α) / Real.Gamma (1 - α) :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact (hm1.mul hm2).aestronglyMeasurable.smul hg.aestronglyMeasurable.comp_snd
  have hκ_int_slice : ∀ s ∈ Ioo a t, IntegrableOn (fun u ↦ κ (u, s)) (Ioo s t) := by
    intro s hs
    have hst : s < t := hs.2
    have habs : IntervalIntegrable (fun u : ℝ ↦ |u - s| ^ (-α) * |u - t| ^ (α - 1)) volume s t :=
      TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
    have hconst : IntegrableOn (fun u : ℝ ↦
        ((Real.Gamma α)⁻¹ * (Real.Gamma (1 - α))⁻¹) *
          (|u - s| ^ (-α) * |u - t| ^ (α - 1))) (Ioo s t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp habs).const_mul _
    refine hconst.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only
    have hus : 0 < u - s := sub_pos.mpr hu.1
    have hut : u - t < 0 := sub_neg.mpr hu.2
    rw [abs_of_pos hus, abs_of_neg hut, neg_sub]
    dsimp only [κ]
    ring
  have hκ_val_slice : ∀ s ∈ Ioo a t, (∫ u in Ioo s t, κ (u, s)) = 1 := by
    intro s hs
    have hpull : (∫ u in Ioo s t, κ (u, s)) =
        (Real.Gamma (1 - α))⁻¹ *
          MeasureTheory.riemannLiouvilleIntegral α s (fun u ↦ (u - s) ^ (-α)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      dsimp only [κ]
      rw [smul_eq_mul]
      ring
    rw [hpull, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) hs.2,
      show -α + 1 = 1 - α by ring, show α + (-α) + 1 = 1 by ring,
      show α + (-α) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      inv_mul_cancel₀ hG1α.ne']
  have hK_slice_s : ∀ s ∈ Ioo a t, ∀ u ∈ Ioo a t,
      K (u, s) = (Ioo s t).indicator (fun u ↦ κ (u, s) • g s) u := by
    intro s _ u hu
    by_cases hsu : s < u
    · simp [K, S, hsu, indicator_of_mem (show u ∈ Ioo s t from ⟨hsu, hu.2⟩)]
    · simp [K, S, hsu]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
      have hint : Integrable ((Ioo s t).indicator fun u ↦ κ (u, s) • g s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hκ_int_slice s hs).smul_const (g s)
      exact hint.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact (hK_slice_s s hs u hu).symm)
    · refine hg.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
      have heq_norm : (∫ u, ‖K (u, s)‖ ∂μ) = ∫ u in Ioo s t, κ (u, s) * ‖g s‖ := by
        calc (∫ u, ‖K (u, s)‖ ∂μ)
            = ∫ u, (Ioo s t).indicator (fun u ↦ κ (u, s) * ‖g s‖) u ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              rw [hK_slice_s s hs u hu, norm_indicator_eq_indicator_norm]
              by_cases hsu : u ∈ Ioo s t
              · have htu : 0 < t - u := sub_pos.mpr hsu.2
                have hus : 0 < u - s := sub_pos.mpr hsu.1
                have hκ_nn : 0 ≤ κ (u, s) := by dsimp only [κ]; positivity
                rw [indicator_of_mem hsu, indicator_of_mem hsu, norm_smul,
                  Real.norm_of_nonneg hκ_nn]
              · simp [indicator_of_notMem hsu]
          _ = ∫ u in Ioo s t, κ (u, s) * ‖g s‖ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      rw [heq_norm, integral_mul_const, hκ_val_slice s hs, one_mul]
  have hlhs : MeasureTheory.riemannLiouvilleIntegral α a
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) a g) t =
      ∫ u, ∫ s, K (u, s) ∂μ ∂μ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsub : Ioo a u ⊆ Ioo a t := Ioo_subset_Ioo_right hu.2.le
    have hslice : (∫ s, K (u, s) ∂μ) = ∫ s in Ioo a u,
        ((t - u) ^ (α - 1) / Real.Gamma α) • (((u - s) ^ (-α) / Real.Gamma (1 - α)) • g s) := by
      have hpt : (∫ s, K (u, s) ∂μ) = ∫ s in Ioo a t,
          (Ioo a u).indicator (fun s ↦ ((t - u) ^ (α - 1) / Real.Gamma α) •
            (((u - s) ^ (-α) / Real.Gamma (1 - α)) • g s)) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases hsu : s < u
        · simp [K, S, κ, hsu, indicator_of_mem (show s ∈ Ioo a u from ⟨hs.1, hsu⟩), smul_smul]
        · simp [K, S, hsu]
      rw [hpt, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rw [hslice, integral_smul, MeasureTheory.riemannLiouvilleIntegral_def, show (1 - α) - 1 = -α by
      ring]
  have hrhs : (∫ s, ∫ u, K (u, s) ∂μ ∂μ) = ∫ s in Ioo a t, g s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
    have hslice : (∫ u, K (u, s) ∂μ) = ∫ u in Ioo s t, κ (u, s) • g s := by
      have hpt : (∫ u, K (u, s) ∂μ) =
          ∫ u in Ioo a t, (Ioo s t).indicator (fun u ↦ κ (u, s) • g s) u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hK_slice_s s hs u hu
      rw [hpt, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rw [hslice, integral_smul_const, hκ_val_slice s hs, one_smul]
  rw [hlhs, integral_integral_swap (f := fun u s ↦ K (u, s)) hK_int, hrhs]

/-- **Caputo–Volterra tempered right-inverse theorem (integrable-derivative case)**: on a real
Banach space $E$, for $0 < \alpha < 1$, $v$ continuous on $[a, b]$ and differentiable on $(a, b)$
with $\mathrm{deriv}\,v$ integrable on $(a, b)$, and $t \in [a, b]$,
$({}^T I_a^{\alpha, \rho} ({}^T D_a^{\alpha, \rho} v))(t) = v(t) - e^{-\rho(t - a)} v(a)$. -/
theorem temperedIntegral_caputoTemperedDeriv_of_integrableOn {α ρ a b t : ℝ} {v : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hv_cont : ContinuousOn v (Icc a b))
    (hv_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ v s)
    (hv_int : IntegrableOn (deriv v) (Ioo a b)) (ht : t ∈ Icc a b) :
    temperedIntegral α ρ a (caputoTemperedDeriv α ρ a v) t =
      v t - Real.exp (-ρ * (t - a)) • v a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · let w : ℝ → E := fun s ↦ Real.exp (ρ * s) • v s
    have hw_cont : ContinuousOn w (Icc a t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (hv_cont.mono (Icc_subset_Icc_right ht.2))
    have hw_deriv : ∀ s ∈ Ioo a t,
        HasDerivAt w (Real.exp (ρ * s) • firstTemperedDeriv ρ v s) s := by
      intro s hs
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (ρ * u)) (Real.exp (ρ * s) * ρ) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul ρ).exp
      have hprod := (hexp.smul (hv_diff s hs_ab).hasDerivAt).congr_deriv (add_comm _ _)
      refine hprod.congr_deriv ?_
      rw [firstTemperedDeriv_def, smul_add, smul_smul, mul_comm]
    have hw_deriv_eq : ∀ s ∈ Ioo a t,
        deriv w s = Real.exp (ρ * s) • firstTemperedDeriv ρ v s :=
      fun s hs ↦ (hw_deriv s hs).deriv
    have hw'_int : IntegrableOn (deriv w) (Ioo a t) := by
      have hterm1 : IntegrableOn (fun s ↦ (ρ * Real.exp (ρ * s)) • v s) (Ioo a t) :=
        (((continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
            (hv_cont.mono (Icc_subset_Icc_right ht.2))).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn (s := Icc a b))
      have hv_int_at : IntegrableOn (deriv v) (Ioo a t) :=
        hv_int.mono_set (Ioo_subset_Ioo_right ht.2)
      have hterm2 : IntegrableOn (fun s ↦ Real.exp (ρ * s) • deriv v s) (Ioo a t) := by
        refine (hv_int_at.norm.const_mul C).mono' ?_ ?_
        · exact ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable
              measurableSet_Ioo).smul hv_int_at.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg _)
      refine (hterm1.add hterm2).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      rw [Pi.add_apply, hw_deriv_eq s hs, firstTemperedDeriv_def, smul_add, smul_smul, mul_comm]
    have hcongr : temperedIntegral α ρ a (caputoTemperedDeriv α ρ a v) t =
        Real.exp (-ρ * t) •
          MeasureTheory.riemannLiouvilleIntegral α a
            (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (deriv w)) t := by
      rw [temperedIntegral_def]
      congr 1
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      rw [caputoTemperedDeriv_def, temperedIntegral_def, exp_mul_smul_exp_neg_mul_deriv ρ u]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact (hw_deriv_eq s ⟨hs.1, hs.2.trans hu.2⟩).symm
    have hftc : (∫ s in Ioo a t, deriv w s) = w t - w a := by
      have hi : IntervalIntegrable (deriv w) volume a t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr hw'_int
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le hw_cont
        (fun s hs ↦ (hw_deriv s hs).congr_deriv (hw_deriv_eq s hs).symm) hi
    rw [hcongr, riemannLiouvilleIntegral_comp_one_sub_of_integrableOn hα0 hα1 hw'_int, hftc,
      smul_sub]
    simp only [w, smul_smul, ← Real.exp_add]
    rw [show -ρ * t + ρ * t = 0 by ring, Real.exp_zero, one_smul,
      show -ρ * t + ρ * a = -ρ * (t - a) by ring]

end CaputoVolterra

end CaputoTemperedDeriv

end Papers.arxiv_2412_05349
