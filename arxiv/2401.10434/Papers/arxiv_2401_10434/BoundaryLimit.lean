module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.PoissonKernel
public import Papers.arxiv_2401_10434.Representation

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Radial Kernel Estimates, $L^2$ Boundary Limits, and Poisson Integral Representation

This module establishes the radial boundary analysis and $L^2$ Poisson representation for
bounded and univalent self-maps in Section 2 of Boyong Long, *"Some coefficient estimates on
complex valued kernel $\alpha$-harmonic mappings"* (`arXiv:2401.10434`):

- `tendsto_kernelP_one`: boundary limit $\lim_{x \to 1^-} P_{\alpha,k}(x) = P_{\alpha,k}(1)$.
- `exists_const_mul_beta_ge_rpow_mul_kernelP`: uniform radial domination
  $r^k P_{\alpha,k}(r^2) \le C_\alpha P_{\alpha,k}(1)$ for $r \in [0, 1)$ and $k \ge 1$.
- `parseval_alphaSeries_tsum_le_one`: Parseval inequality (2.9) on $\mathbb{D}$ for bounded
  $\alpha$-harmonic mappings.
- `exists_boundaryFunc_of_hasAlphaSeries_norm_le_one`: $L^2$ boundary function $f$, strong
  $L^2$-convergence $u_r \to f$, Fourier coefficient formulas (2.7)--(2.8), and Poisson-type
  integral representation (2.6).
- `homeomorph_openUnitDisk_of_injOn_image_eq`, `forall_gt_one_sub_eps_of_injOn_image_eq`, and
  `poissonKernelAlpha_integral_eq_one`: invariance-of-domain homeomorphism on $\mathbb{D}$,
  uniform boundary norm convergence $|u(z)| \to 1$, and kernel normalization
  $(2\pi)^{-1} \int_0^{2\pi} \mathcal{P}_\alpha(z e^{-i\varphi})\,d\varphi = 1$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Radial Limit and Uniform Domination of $P_{\alpha,k}$ -/

private lemma integrableOn_one_sub_rpow_Ioo {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ α) (Set.Ioo 0 1) volume := by
  have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hsub := (hr.comp_sub_left 1).2
  rw [sub_self, sub_zero] at hsub
  exact hsub.mono_set Ioo_subset_Ioc_self

private lemma integrableOn_kernelP_one_Ioo {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (k - 1) * (1 - t) ^ α) (Set.Ioo 0 1) volume := by
  refine (integrableOn_one_sub_rpow_Ioo hα).mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop)).restrict
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hnn : 0 ≤ (1 - t) ^ α := Real.rpow_nonneg (sub_pos.mpr ht.2).le _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hnn)]
    exact mul_le_of_le_one_left hnn (pow_le_one₀ ht.1.le ht.2.le)

/-- Boundary limit $\lim_{x \to 1^-} P_{\alpha,k}(x) = P_{\alpha,k}(1)$ for $\alpha > -1$ and
$k \in \mathbb{N}$. -/
theorem tendsto_kernelP_one {α : ℝ} (hα : -1 < α) {k : ℕ} :
    Tendsto (kernelP α k) (𝓝[<] 1) (𝓝 (kernelP α k 1)) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let bound : ℝ → ℝ := fun t ↦ if α < 0 then (1 - t) ^ α else 1
  have hbound_int : Integrable bound μ := by
    by_cases hneg : α < 0
    · have hbd : bound = fun t ↦ (1 - t) ^ α :=
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hneg h
      rw [hbd]
      exact integrableOn_one_sub_rpow_Ioo hα
    · simp only [bound, hneg, ↓reduceIte]
      exact integrable_const 1
  have hF_meas : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (fun t : ℝ ↦ t ^ (k - 1) * (1 - t * x) ^ α) μ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x _
    exact (Measurable.aestronglyMeasurable (by fun_prop)).restrict
  have hF_bd : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂μ,
      ‖t ^ (k - 1) * (1 - t * x) ^ α‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
    have hle1 : 1 - t * x ≤ 1 := by nlinarith [ht.1, hx.1]
    have hge : 1 - t ≤ 1 - t * x := by nlinarith [ht.1, hx.2]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg hpos.le _))]
    have hpow1 : t ^ (k - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    by_cases hneg : α < 0
    · simp only [bound, hneg, ↓reduceIte]
      have hrpow : (1 - t * x) ^ α ≤ (1 - t) ^ α :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) hge hneg.le
      calc t ^ (k - 1) * (1 - t * x) ^ α ≤ 1 * (1 - t) ^ α :=
            mul_le_mul hpow1 hrpow (Real.rpow_nonneg hpos.le _) zero_le_one
        _ = (1 - t) ^ α := one_mul _
    · simp only [bound, hneg, ↓reduceIte]
      have hrpow : (1 - t * x) ^ α ≤ 1 := by
        simpa using Real.rpow_le_rpow hpos.le hle1 (le_of_not_gt hneg)
      calc t ^ (k - 1) * (1 - t * x) ^ α ≤ 1 * 1 :=
            mul_le_mul hpow1 hrpow (Real.rpow_nonneg hpos.le _) zero_le_one
        _ = 1 := one_mul _
  have hlim : ∀ᵐ t ∂μ,
      Tendsto (fun x : ℝ ↦ t ^ (k - 1) * (1 - t * x) ^ α) (𝓝[<] 1)
        (𝓝 (t ^ (k - 1) * (1 - t * 1) ^ α)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hpos : 0 < 1 - t * 1 := by linarith [ht.2]
    have hc : ContinuousAt (fun x : ℝ ↦ t ^ (k - 1) * (1 - t * x) ^ α) 1 :=
      continuousAt_const.mul
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl hpos.ne'))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd
    hbound_int hlim
  have hlim_eq : (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (k - 1) * (1 - t * 1) ^ α) = kernelP α k 1 := by
    rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hlim_eq] at hdct
  refine hdct.congr fun x ↦ ?_
  rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma rpow_mul_exp_neg_le {α : ℝ} (hα : 0 < α) {u : ℝ} (hu : 0 ≤ u) :
    u ^ α * Real.exp (-u) ≤ ((⌈α⌉₊).factorial : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ ((⌈α⌉₊).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have hfac : (0 : ℝ) < ((⌈α⌉₊).factorial : ℝ) := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  rcases le_total u 1 with hu1 | hu1
  · have hpow : u ^ α ≤ 1 := Real.rpow_le_one hu hu1 hα.le
    have hexp : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
    calc u ^ α ≤ 1 := hpow
      _ ≤ ((⌈α⌉₊).factorial : ℝ) * 1 := by nlinarith
      _ ≤ ((⌈α⌉₊).factorial : ℝ) * Real.exp u := by gcongr
  · have hle_ceil : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
    have hpow : u ^ α ≤ u ^ (⌈α⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hle_ceil
    rw [Real.rpow_natCast] at hpow
    have htay := Real.pow_div_factorial_le_exp u hu ⌈α⌉₊
    rw [div_le_iff₀ hfac] at htay
    calc u ^ α ≤ u ^ ⌈α⌉₊ := hpow
      _ ≤ Real.exp u * ((⌈α⌉₊).factorial : ℝ) := htay
      _ = ((⌈α⌉₊).factorial : ℝ) * Real.exp u := mul_comm _ _

private lemma gamma_add_div_gamma_le_const_mul_rpow {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      Real.Gamma ((k : ℝ) + α + 1) / Real.Gamma (k : ℝ) ≤ C * (k : ℝ) ^ (α + 1) := by
  let m : ℕ := ⌊α + 1⌋₊
  let s : ℝ := (α + 1) - m
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hs1 : s ≤ 1 := sub_le_iff_le_add.mpr (by linarith [Nat.lt_floor_add_one (α + 1)])
  refine ⟨((m + 2 : ℝ) ^ m), by positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hshift : ∀ j : ℕ,
      Real.Gamma ((k : ℝ) + s + j) =
        (∏ i ∈ Finset.range j, ((k : ℝ) + s + i)) * Real.Gamma ((k : ℝ) + s) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpos : (k : ℝ) + s + j ≠ 0 := by positivity
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos, ih, Finset.prod_range_succ]
      ring
  have hprod_le : ∏ i ∈ Finset.range m, ((k : ℝ) + s + i) ≤
      ∏ _i ∈ Finset.range m, ((m + 2 : ℝ) * k) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
    have hi_lt : (i : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hi
    nlinarith
  have hprod_le' : ∏ i ∈ Finset.range m, ((k : ℝ) + s + i) ≤ ((m + 2 : ℝ) * k) ^ m := by
    simpa [Finset.prod_const, Finset.card_range] using hprod_le
  have hwendel := Real.Gamma_add_div_Gamma_le_rpow hk_pos ⟨hs0, hs1⟩
  have hGks_nn : 0 ≤ Real.Gamma ((k : ℝ) + s) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  have hGk_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
  have heq_arg : (k : ℝ) + α + 1 = (k : ℝ) + s + m := by dsimp [s]; ring
  have heq_exp : ((m : ℝ) + s) = α + 1 := by dsimp [s]; ring
  rw [heq_arg, hshift m, mul_div_assoc]
  calc (∏ i ∈ Finset.range m, ((k : ℝ) + s + i)) * (Real.Gamma ((k : ℝ) + s) / Real.Gamma k)
      ≤ ((m + 2 : ℝ) * k) ^ m * (k : ℝ) ^ s := by
        refine mul_le_mul hprod_le' hwendel (div_nonneg hGks_nn hGk_pos.le) (by positivity)
    _ = (m + 2 : ℝ) ^ m * ((k : ℝ) ^ (m : ℝ) * (k : ℝ) ^ s) := by
        rw [mul_pow, Real.rpow_natCast]; ring
    _ = (m + 2 : ℝ) ^ m * (k : ℝ) ^ (α + 1) := by
        rw [← Real.rpow_add hk_pos, heq_exp]

/-- Uniform radial domination: for every $\alpha > -1$, there exists $C > 0$ such that
$r^k P_{\alpha,k}(r^2) \le C\,P_{\alpha,k}(1)$ for all $k \ge 1$ and $r \in [0, 1)$. -/
theorem exists_const_mul_beta_ge_rpow_mul_kernelP {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ico (0 : ℝ) 1,
      r ^ k * kernelP α k (r ^ 2) ≤ C * kernelP α k 1 := by
  by_cases hle : α ≤ 0
  · refine ⟨1, zero_lt_one, fun k hk r hr ↦ ?_⟩
    have hr2 : r ^ 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
    have hP_nn : 0 ≤ kernelP α k (r ^ 2) := by
      rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      have hpos : 0 < 1 - t * r ^ 2 := by nlinarith [ht.1, ht.2, hr2.1, hr2.2]
      exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg hpos.le _)
    have hP_le : kernelP α k (r ^ 2) ≤ kernelP α k 1 := by
      rw [kernelP_apply, kernelP_apply, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on ?_ (by simpa using integrableOn_kernelP_one_Ioo hα k)
        measurableSet_Ioo fun t ht ↦ ?_
      · refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul (by fun_prop) fun t ht ↦ ?_)
          |>.mono_set Set.Ioo_subset_Icc_self
        have hpos : 0 < 1 - t * r ^ 2 := by nlinarith [ht.1, ht.2, hr2.1, hr2.2]
        exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl hpos.ne')).continuousWithinAt
      · have hpos : 0 < 1 - t * 1 := by simp; linarith [ht.2]
        have hge : 1 - t * 1 ≤ 1 - t * r ^ 2 := by simp; nlinarith [ht.1, hr2.2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hge hle)
          (pow_nonneg ht.1.le _)
    calc r ^ k * kernelP α k (r ^ 2) ≤ 1 * kernelP α k (r ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1 hr.2.le) hP_nn
      _ ≤ 1 * kernelP α k 1 := mul_le_mul_of_nonneg_left hP_le zero_le_one
  · have hpos : 0 < α := lt_of_not_ge hle
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := gamma_add_div_gamma_le_const_mul_rpow hpos
    let C₁ : ℝ := 2 ^ α * ((⌈α⌉₊).factorial : ℝ)
    have hC₁_pos : 0 < C₁ := by positivity
    have hGα_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    refine ⟨2 ^ α + 2 ^ α * C₁ * C₂ / Real.Gamma (α + 1), by positivity, fun k hk r hr ↦ ?_⟩
    have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (k - 1) * (1 - t * r ^ 2) ^ α)
        (Set.Ioo 0 1) volume := by
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul (by fun_prop) fun t ht ↦ ?_)
        |>.mono_set Set.Ioo_subset_Icc_self
      have htp : 0 < 1 - t * r ^ 2 := by nlinarith [ht.1, ht.2, hr.1, hr2_lt]
      exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl htp.ne')).continuousWithinAt
    have hi_pow : IntegrableOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Ioo 0 1) volume :=
      ((continuous_pow (k - 1)).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ 2 ^ α * (t ^ (k - 1) * (1 - t) ^ α + (1 - r ^ 2) ^ α * t ^ (k - 1)))
        (Set.Ioo 0 1) volume :=
      ((integrableOn_kernelP_one_Ioo hα k).add (hi_pow.const_mul _)).const_mul _
    have hP_bd : kernelP α k (r ^ 2) ≤
        2 ^ α * (kernelP α k 1 + (1 - r ^ 2) ^ α * (k : ℝ)⁻¹) := by
      have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun t ht ↦ ?_
      · have hi_a := integrableOn_kernelP_one_Ioo hα k
        have hi_b : IntegrableOn (fun t : ℝ ↦ (1 - r ^ 2) ^ α * t ^ (k - 1))
            (Set.Ioo 0 1) volume :=
          hi_pow.const_mul _
        rw [integral_const_mul, integral_add hi_a hi_b, integral_const_mul] at hmono
        have hpk : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (k - 1) = (k : ℝ)⁻¹ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
            ← Nat.cast_add_one, Nat.sub_add_cancel hk, one_div]
        have hpk1 : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (k - 1) * (1 - t) ^ α = kernelP α k 1 := by
          rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp
        rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        rwa [hpk, hpk1] at hmono
      · have ha0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
        have hb0 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr2_lt.le
        have hbase : 1 - t * r ^ 2 ≤ 2 * max (1 - t) (1 - r ^ 2) := by
          have h1 : 1 - t * r ^ 2 ≤ (1 - t) + (1 - r ^ 2) := by
            nlinarith [ht.1, ht.2, sq_nonneg r, hr2_lt]
          linarith [le_max_left (1 - t) (1 - r ^ 2), le_max_right (1 - t) (1 - r ^ 2)]
        have hmax_pow : (max (1 - t) (1 - r ^ 2)) ^ α ≤ (1 - t) ^ α + (1 - r ^ 2) ^ α := by
          rcases le_total (1 - t) (1 - r ^ 2) with hle' | hle'
          · rw [max_eq_right hle']
            linarith [Real.rpow_nonneg ha0 α]
          · rw [max_eq_left hle']
            linarith [Real.rpow_nonneg hb0 α]
        have hrpow : (1 - t * r ^ 2) ^ α ≤ 2 ^ α * ((1 - t) ^ α + (1 - r ^ 2) ^ α) := by
          have hpos_t : 0 ≤ 1 - t * r ^ 2 := by nlinarith [ht.1, ht.2, hr.1, hr2_lt]
          calc (1 - t * r ^ 2) ^ α
              ≤ (2 * max (1 - t) (1 - r ^ 2)) ^ α :=
                Real.rpow_le_rpow hpos_t hbase hpos.le
            _ = 2 ^ α * (max (1 - t) (1 - r ^ 2)) ^ α :=
                Real.mul_rpow zero_le_two (le_trans ha0 (le_max_left _ _))
            _ ≤ 2 ^ α * ((1 - t) ^ α + (1 - r ^ 2) ^ α) :=
                mul_le_mul_of_nonneg_left hmax_pow (by positivity)
        calc t ^ (k - 1) * (1 - t * r ^ 2) ^ α
            ≤ t ^ (k - 1) * (2 ^ α * ((1 - t) ^ α + (1 - r ^ 2) ^ α)) :=
              mul_le_mul_of_nonneg_left hrpow (pow_nonneg ht.1.le _)
          _ = 2 ^ α * (t ^ (k - 1) * (1 - t) ^ α + (1 - r ^ 2) ^ α * t ^ (k - 1)) := by ring
    have hrk_bd : r ^ k * (1 - r ^ 2) ^ α ≤ C₁ * (k : ℝ) ^ (-α) := by
      have hy_nn : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr2_lt.le
      have hexp_r2 : r ^ 2 ≤ Real.exp (-(1 - r ^ 2)) := by
        linarith [Real.add_one_le_exp (-(1 - r ^ 2))]
      have hexp_rk : r ^ k ≤ Real.exp (-((k : ℝ) / 2 * (1 - r ^ 2))) := by
        have hpow : (r ^ 2) ^ ((k : ℝ) / 2) ≤ (Real.exp (-(1 - r ^ 2))) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (sq_nonneg r) hexp_r2 (by positivity)
        have hr_eq : (r ^ 2) ^ ((k : ℝ) / 2) = r ^ k := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1]
          have heq2 : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) := by norm_num; ring
          rw [heq2, Real.rpow_natCast]
        rw [hr_eq, ← Real.exp_mul] at hpow
        exact hpow.trans_eq (by ring_nf)
      let u : ℝ := (k : ℝ) / 2 * (1 - r ^ 2)
      have hu_nn : 0 ≤ u := by positivity
      have hu_pow : u ^ α = ((k : ℝ) / 2) ^ α * (1 - r ^ 2) ^ α :=
        Real.mul_rpow (by positivity) hy_nn
      have hmain := rpow_mul_exp_neg_le hpos hu_nn
      rw [hu_pow, mul_assoc] at hmain
      have hk2_pos : (0 : ℝ) < ((k : ℝ) / 2) ^ α := by positivity
      have hdiv : (1 - r ^ 2) ^ α * Real.exp (-u) ≤
          ((⌈α⌉₊).factorial : ℝ) / ((k : ℝ) / 2) ^ α :=
        (le_div_iff₀' hk2_pos).mpr hmain
      have hrhs : ((⌈α⌉₊).factorial : ℝ) / ((k : ℝ) / 2) ^ α = C₁ * (k : ℝ) ^ (-α) := by
        rw [Real.div_rpow hk_pos.le zero_le_two, div_div_eq_mul_div, div_eq_mul_inv,
          ← Real.rpow_neg hk_pos.le]
        dsimp [C₁]; ring
      calc r ^ k * (1 - r ^ 2) ^ α
          ≤ Real.exp (-u) * (1 - r ^ 2) ^ α :=
            mul_le_mul_of_nonneg_right hexp_rk (Real.rpow_nonneg hy_nn _)
        _ = (1 - r ^ 2) ^ α * Real.exp (-u) := mul_comm _ _
        _ ≤ C₁ * (k : ℝ) ^ (-α) := hrhs ▸ hdiv
    have hbeta_low : (k : ℝ) ^ (-(α + 1)) ≤ (C₂ / Real.Gamma (α + 1)) * kernelP α k 1 := by
      rw [kernelP_one_eq_beta hα hk]
      have hk_inv : (k : ℝ) ^ (-(α + 1)) = ((k : ℝ) ^ (α + 1))⁻¹ := Real.rpow_neg hk_pos.le _
      have hGk_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
      have hGka_pos : 0 < Real.Gamma ((k : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hdiv := hC₂ k hk
      have h3 : (k : ℝ) ^ (-(α + 1)) ≤
          C₂ * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) := by
        calc (k : ℝ) ^ (-(α + 1))
            = C₂ * ((k : ℝ) ^ (α + 1) * C₂)⁻¹ := by
              rw [mul_inv, hk_inv]; field_simp [hC₂_pos.ne']
          _ = C₂ * (Real.Gamma (k : ℝ) / (C₂ * (k : ℝ) ^ (α + 1) * Real.Gamma (k : ℝ))) := by
              field_simp [hC₂_pos.ne', hGk_pos.ne']
          _ ≤ C₂ * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
              refine div_le_div_of_nonneg_left hGk_pos.le hGka_pos ?_
              rwa [← div_le_iff₀ hGk_pos]
      calc (k : ℝ) ^ (-(α + 1))
          ≤ C₂ * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) := h3
        _ = (C₂ / Real.Gamma (α + 1)) *
              (Real.Gamma (α + 1) * Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) := by
            field_simp [hGα_pos.ne']
    have hcomb : r ^ k * (1 - r ^ 2) ^ α * (k : ℝ)⁻¹ ≤
        (C₁ * C₂ / Real.Gamma (α + 1)) * kernelP α k 1 := by
      have hk_pow_eq : (k : ℝ) ^ (-α) * (k : ℝ)⁻¹ = (k : ℝ) ^ (-(α + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; congr 1; ring
      calc r ^ k * (1 - r ^ 2) ^ α * (k : ℝ)⁻¹
          ≤ (C₁ * (k : ℝ) ^ (-α)) * (k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hrk_bd (inv_nonneg.mpr hk_pos.le)
        _ = C₁ * (k : ℝ) ^ (-(α + 1)) := by rw [mul_assoc, hk_pow_eq]
        _ ≤ C₁ * ((C₂ / Real.Gamma (α + 1)) * kernelP α k 1) :=
            mul_le_mul_of_nonneg_left hbeta_low hC₁_pos.le
        _ = (C₁ * C₂ / Real.Gamma (α + 1)) * kernelP α k 1 := by ring
    have hP1_nn : 0 ≤ kernelP α k 1 := by
      rw [kernelP_one_eq_beta hα hk]
      exact div_nonneg (mul_nonneg hGα_pos.le (Real.Gamma_pos_of_pos hk_pos).le)
        (Real.Gamma_pos_of_pos (by positivity)).le
    have hrk1 : r ^ k ≤ 1 := pow_le_one₀ hr.1 hr.2.le
    calc r ^ k * kernelP α k (r ^ 2)
        ≤ r ^ k * (2 ^ α * (kernelP α k 1 + (1 - r ^ 2) ^ α * (k : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hP_bd (pow_nonneg hr.1 k)
      _ = 2 ^ α * (r ^ k * kernelP α k 1) + 2 ^ α * (r ^ k * (1 - r ^ 2) ^ α * (k : ℝ)⁻¹) := by
          ring
      _ ≤ 2 ^ α * (1 * kernelP α k 1) +
            2 ^ α * ((C₁ * C₂ / Real.Gamma (α + 1)) * kernelP α k 1) := by
          gcongr
      _ = (2 ^ α + 2 ^ α * C₁ * C₂ / Real.Gamma (α + 1)) * kernelP α k 1 := by ring

/-! ### Parseval Inequality (2.9) and $L^2$ Boundary Function -/

private lemma fourier_one_coe_eq_unitCircleParam (φ : ℝ) :
    fourier (T := 2 * Real.pi) 1 (φ : AddCircle (2 * Real.pi)) = Complex.unitCircleParam φ := by
  rw [fourier_coe_apply, Complex.unitCircleParam_def]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private lemma fourier_nat_eq_pow (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) (k : ℤ) x = (fourier (T := 2 * Real.pi) 1 x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma fourier_neg_nat_eq_star_pow (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) (-(k : ℤ)) x = (star (fourier (T := 2 * Real.pi) 1 x)) ^ k := by
  rw [fourier_neg, fourier_nat_eq_pow]
  rw [map_pow]; rfl

private lemma split_int_hasSum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ContinuousAdd G] {f : ℤ → G} {s₁ s₂ : G}
    (h₁ : HasSum (fun k : ℕ ↦ f (k : ℤ)) s₁)
    (h₂ : HasSum (fun k : ℕ ↦ f (-(k + 1 : ℤ))) s₂) :
    HasSum f (s₁ + s₂) := by
  let g₁ : ℤ → G := fun i ↦ if 0 ≤ i then f i else 0
  let g₂ : ℤ → G := fun i ↦ if i < 0 then f i else 0
  have hg₁ : HasSum g₁ s₁ := by
    refine (Function.Injective.hasSum_iff (f := g₁) (g := fun k : ℕ ↦ (k : ℤ))
      (fun a b hab ↦ by simpa using hab) fun i hi ↦ ?_).mp ?_
    · have hlt : i < 0 := by
        by_contra hle; exact hi ⟨i.toNat, by dsimp; omega⟩
      simp [g₁, not_le.mpr hlt]
    · exact h₁.congr_fun fun k ↦ by simp [g₁]
  have hg₂ : HasSum g₂ s₂ := by
    refine (Function.Injective.hasSum_iff (f := g₂) (g := fun k : ℕ ↦ -(k + 1 : ℤ))
      (fun a b hab ↦ by dsimp at hab; omega) fun i hi ↦ ?_).mp ?_
    · have hge : 0 ≤ i := by
        by_contra hlt; exact hi ⟨(-i - 1).toNat, by dsimp; omega⟩
      simp [g₂, not_lt.mpr hge]
    · refine h₂.congr_fun fun k ↦ ?_
      have hlt : -(k + 1 : ℤ) < 0 := by omega
      dsimp only [Function.comp_apply, g₂]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
  have hadd := hg₁.add hg₂
  exact hadd.congr_fun fun i ↦ by
    by_cases hi : 0 ≤ i
    · simp [g₁, g₂, hi, not_lt.mpr hi]
    · simp [g₁, g₂, hi, lt_of_not_ge hi]

private lemma fourierCoeff_radial_alphaSeries {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    {T : ℝ} [Fact (0 < T)] (hT : T = 2 * Real.pi) (hu : HasAlphaSeries α u c)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let d : ℤ → ℂ := fun i ↦
      if 0 ≤ i then c i * (r : ℂ) ^ i.toNat
      else c i * (kernelP α i.natAbs (r ^ 2) : ℂ) * (r : ℂ) ^ i.natAbs
    fourierCoeff (T := T)
      (fun x : AddCircle T ↦ u ((r : ℂ) * fourier 1 x)) = d := by
  subst hT
  intro d
  refine fourierCoeff_eq_of_hasSum fun x ↦ ?_
  let z : ℂ := (r : ℂ) * fourier (T := 2 * Real.pi) 1 x
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, fourier_apply, Circle.norm_coe,
      mul_one]
  have hz_disk : z ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff, hz_norm] using hr1
  have hz_star : star z = (r : ℂ) * star (fourier (T := 2 * Real.pi) 1 x) := by
    change (starRingEnd ℂ) ((r : ℂ) * fourier (T := 2 * Real.pi) 1 x) = _
    rw [map_mul, Complex.conj_ofReal]; rfl
  obtain ⟨hs1, hs2, heq⟩ := (hasAlphaSeries_iff.mp hu).2 z hz_disk
  rw [heq]
  refine split_int_hasSum ?_ ?_
  · refine hs1.hasSum.congr_fun fun k ↦ ?_
    simp only [d, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, smul_eq_mul, z, mul_pow,
      fourier_nat_eq_pow]
    ring
  · refine hs2.hasSum.congr_fun fun k ↦ ?_
    rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, fourier_neg_nat_eq_star_pow]
    simp only [d, show ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte,
      show (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 by omega, smul_eq_mul, hz_norm, hz_star, mul_pow]
    ring

private lemma radial_norm_sq_parseval_data {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) (hbdd : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)) ∧
    Summable (fun k : ℕ ↦
      ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ)‖ ^ 2 * r ^ (2 * (k + 1))) ∧
    (∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)) +
      (∑' k : ℕ,
        ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * Real.pi) → ℂ := fun x ↦ u ((r : ℂ) * fourier 1 x)
  have hz_mem (x : AddCircle (2 * Real.pi)) : (r : ℂ) * fourier 1 x ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      fourier_apply, Circle.norm_coe, mul_one]
    exact hr1
  have hg_cont : Continuous g :=
    (contDiffOn_of_hasAlphaSeries hu).continuousOn.comp_continuous
      (continuous_const.mul (map_continuous _)) hz_mem
  have hg_mem : MemLp g 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hg_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ hbdd _ (hz_mem x))
  have hp := hasSum_sq_fourierCoeff (hg_mem.toLp g)
  have hcoe : fourierCoeff (hg_mem.toLp g : AddCircle (2 * Real.pi) → ℂ) =
      fun i : ℤ ↦ if 0 ≤ i then c i * (r : ℂ) ^ i.toNat
        else c i * (kernelP α i.natAbs (r ^ 2) : ℂ) * (r : ℂ) ^ i.natAbs :=
    (fourierCoeff_congr_ae hg_mem.coeFn_toLp).trans
      (fourierCoeff_radial_alphaSeries rfl hu hr0 hr1)
  rw [hcoe] at hp
  have hint_le : ∫ t : AddCircle (2 * Real.pi), ‖hg_mem.toLp g t‖ ^ 2 ∂AddCircle.haarAddCircle ≤
      1 := by
    have h_ae : (fun t ↦ ‖hg_mem.toLp g t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] fun t ↦ ‖g t‖ ^ 2 :=
      hg_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae h_ae]
    have hbd : ∀ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ≤ (1 : ℝ) := fun t ↦ by
      have h1 := hbdd _ (hz_mem t)
      nlinarith [norm_nonneg (g t)]
    have h_one : Integrable (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ)) AddCircle.haarAddCircle :=
      integrable_const 1
    have hint_mono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) h_one
      (ae_of_all _ hbd)
    simpa using hint_mono
  have hsum_int := hp.summable
  have hsum_pos : Summable fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k) := by
    have h1 := hsum_int.comp_injective (i := fun k : ℕ ↦ (k : ℤ))
      (fun a b hab ↦ by simpa using hab)
    refine h1.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm k 2]
  have hsum_neg : Summable fun k : ℕ ↦
      ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)) := by
    have h1 := hsum_int.comp_injective (i := fun k : ℕ ↦ -(k + 1 : ℤ))
      (fun a b hab ↦ by simp only [neg_inj, add_left_inj] at hab; exact_mod_cast hab)
    refine h1.congr fun k ↦ ?_
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    simp only [Function.comp_apply, hnot, ↓reduceIte, hnat, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm (k + 1) 2]
  have hsplit := split_int_hasSum
    (f := fun i : ℤ ↦
      ‖if 0 ≤ i then c i * (r : ℂ) ^ i.toNat
       else c i * (kernelP α i.natAbs (r ^ 2) : ℂ) * (r : ℂ) ^ i.natAbs‖ ^ 2)
    (hsum_pos.hasSum.congr_fun fun k ↦ by
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm k 2])
    (hsum_neg.hasSum.congr_fun fun k ↦ by
      have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
      have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
      simp only [hnot, ↓reduceIte, hnat, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm (k + 1) 2])
  have htot := hsplit.unique hp
  exact ⟨hsum_pos, hsum_neg, by linarith⟩

private lemma parseval_alphaSeries_summable {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) (hbdd : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2) ∧
    Summable (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) ∧
    (∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2) +
      (∑' k : ℕ, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) ≤ 1 := by
  have hfin : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2) +
        ∑ k ∈ Finset.range N, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2 ≤ 1 := by
    intro N
    have hlim_k (k : ℕ) :
        Tendsto (fun r : ℝ ↦ ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)) (𝓝[<] 1)
          (𝓝 (‖c (k : ℤ)‖ ^ 2)) := by
      have hc : Continuous (fun r : ℝ ↦ ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim_neg (k : ℕ) :
        Tendsto (fun r : ℝ ↦
            ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)))
          (𝓝[<] 1) (𝓝 (‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2)) := by
      have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((continuous_pow (M := ℝ) 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          exact show r ^ 2 < 1 by nlinarith [hr.1, hr.2]
      have hP := (tendsto_kernelP_one (k := k + 1) hα).comp hsq
      have hnorm : Tendsto (fun r : ℝ ↦ ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ)‖ ^ 2)
          (𝓝[<] 1) (𝓝 (‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2)) :=
        (((continuous_const.mul Complex.continuous_ofReal).norm.pow 2).tendsto _).comp hP
      simpa using hnorm.mul
        (((continuous_pow (M := ℝ) (2 * (k + 1))).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
    have hlim_pos_sum : ∀ M : ℕ, Tendsto
        (fun r : ℝ ↦ ∑ k ∈ Finset.range M, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range M, ‖c (k : ℤ)‖ ^ 2)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hlim_k M)
    have hlim_neg_sum : ∀ M : ℕ, Tendsto
        (fun r : ℝ ↦ ∑ k ∈ Finset.range M,
          ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (r ^ 2) : ℂ)‖ ^ 2 * r ^ (2 * (k + 1)))
        (𝓝[<] 1)
        (𝓝 (∑ k ∈ Finset.range M, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hlim_neg M)
    have hlim_sum := (hlim_pos_sum N).add (hlim_neg_sum N)
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    obtain ⟨hp1, hp2, hle⟩ := radial_norm_sq_parseval_data hu hbdd hr.1.le hr.2
    have hs1 := hp1.sum_le_tsum (Finset.range N)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
    have hs2 := hp2.sum_le_tsum (Finset.range N)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
    linarith
  have hsum_pos : Summable fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun N ↦
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hfin N)
  have hsum_neg : Summable fun k : ℕ ↦
      ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun N ↦
      le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hfin N)
  have htend : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, ‖c (k : ℤ)‖ ^ 2) +
        ∑ k ∈ Finset.range N, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2)
      atTop
      (𝓝 ((∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2) +
        ∑' k : ℕ, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2)) :=
    hsum_pos.hasSum.tendsto_sum_nat.add hsum_neg.hasSum.tendsto_sum_nat
  exact ⟨hsum_pos, hsum_neg, le_of_tendsto htend (Eventually.of_forall hfin)⟩

/-- Parseval inequality (2.9) for bounded $\alpha$-harmonic mappings on `Complex.openUnitDisk`:
if $\alpha > -1$, $u$ has series expansion `HasAlphaSeries α u c`, and $|u(z)| \le 1$ on
$\mathbb{D}$, then
$\sum_{k=0}^\infty |c_k|^2 + \sum_{k=1}^\infty |c_{-k} P_{\alpha,k}(1)|^2 \le 1$. -/
theorem parseval_alphaSeries_tsum_le_one {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) (hbdd : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1) :
    (∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2) +
      (∑' k : ℕ, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) ≤ 1 :=
  (parseval_alphaSeries_summable hα hu hbdd).2.2

private lemma kernelP_nonneg_of_mem_Icc {α : ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ kernelP α k x := by
  rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
  have hpos : 0 ≤ 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
  exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg hpos _)

private lemma kernelP_one_pos {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    0 < kernelP α k 1 := by
  rw [kernelP_one_eq_beta hα hk]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hk)))
    (Real.Gamma_pos_of_pos (by linarith : 0 < (k : ℝ) + α + 1))

private lemma kernelP_one_inv_le_const_mul_rpow {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → (kernelP α k 1)⁻¹ ≤ C * (k : ℝ) ^ (α + 1) := by
  by_cases hpos : 0 < α
  · obtain ⟨C₂, hC₂_pos, hC₂⟩ := gamma_add_div_gamma_le_const_mul_rpow hpos
    have hGα : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    refine ⟨C₂ / Real.Gamma (α + 1), div_pos hC₂_pos hGα, fun k hk ↦ ?_⟩
    rw [kernelP_one_eq_beta hα hk, inv_div]
    have hGk : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hk)
    calc Real.Gamma ((k : ℝ) + α + 1) / (Real.Gamma (α + 1) * Real.Gamma (k : ℝ))
        = (Real.Gamma ((k : ℝ) + α + 1) / Real.Gamma (k : ℝ)) / Real.Gamma (α + 1) := by
          rw [div_div, mul_comm]
      _ ≤ (C₂ * (k : ℝ) ^ (α + 1)) / Real.Gamma (α + 1) :=
          div_le_div_of_nonneg_right (hC₂ k hk) hGα.le
      _ = (C₂ / Real.Gamma (α + 1)) * (k : ℝ) ^ (α + 1) := by ring
  · have hα1 : 0 < α + 1 := by linarith
    have hGα : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
    refine ⟨(Real.Gamma (α + 1))⁻¹, inv_pos.mpr hGα, fun k hk ↦ ?_⟩
    rw [kernelP_one_eq_beta hα hk, inv_div]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hw := Real.Gamma_add_div_Gamma_le_rpow hk_pos ⟨hα1.le, by linarith [le_of_not_gt hpos]⟩
    calc Real.Gamma ((k : ℝ) + α + 1) / (Real.Gamma (α + 1) * Real.Gamma (k : ℝ))
        = (Real.Gamma (α + 1))⁻¹ * (Real.Gamma ((k : ℝ) + (α + 1)) / Real.Gamma (k : ℝ)) := by
          rw [add_assoc (k : ℝ) α 1]; ring
      _ ≤ (Real.Gamma (α + 1))⁻¹ * (k : ℝ) ^ (α + 1) :=
          mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hGα.le)

private lemma summable_nat_rpow_mul_pow {p r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p * r ^ (k + 1) := by
  let m : ℕ := ⌈max p 0⌉₊
  have hm : p ≤ (m : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hs : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * r ^ (k + 1) := by
    have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m hnorm
    exact (summable_nat_add_iff 1).mpr hgeom
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
  have hp_le : ((k + 1 : ℕ) : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hm
  exact mul_le_mul_of_nonneg_right hp_le (pow_nonneg hr0 _)

private lemma kernelP_norm_sq_le_max {α : ℝ} (k : ℕ) {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    kernelP α (k + 1) (‖z‖ ^ 2) ≤ max ((1 - ‖z‖ ^ 2) ^ α) 1 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hz2_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hz2_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr hz2_lt
  rw [kernelP_apply, Nat.add_sub_cancel, intervalIntegral.integral_of_le zero_le_one]
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ k * (1 - t * ‖z‖ ^ 2) ^ α) (Set.Ioc 0 1) volume := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul (by fun_prop) fun t ht ↦ ?_)
      |>.mono_set Set.Ioc_subset_Icc_self
    have hpos : 0 < 1 - t * ‖z‖ ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg ‖z‖, hz2_lt]
    exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
      (Or.inl hpos.ne')).continuousWithinAt
  have hint2 : IntegrableOn (fun _ : ℝ ↦ max ((1 - ‖z‖ ^ 2) ^ α) 1) (Set.Ioc 0 1) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hle : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ k * (1 - t * ‖z‖ ^ 2) ^ α ≤
      ∫ _t in Set.Ioc (0 : ℝ) 1, max ((1 - ‖z‖ ^ 2) ^ α) 1 := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
    have hpos : 0 < 1 - t * ‖z‖ ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg ‖z‖, hz2_lt]
    have hle1 : 1 - t * ‖z‖ ^ 2 ≤ 1 := by nlinarith [ht.1, sq_nonneg ‖z‖]
    have hge : 1 - ‖z‖ ^ 2 ≤ 1 - t * ‖z‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖z‖]
    have hrpow : (1 - t * ‖z‖ ^ 2) ^ α ≤ max ((1 - ‖z‖ ^ 2) ^ α) 1 := by
      rcases le_or_gt α 0 with hneg | hposα
      · exact (Real.rpow_le_rpow_of_nonpos hz2_pos hge hneg).trans (le_max_left _ _)
      · exact (Real.rpow_le_one hpos.le hle1 hposα.le).trans (le_max_right _ _)
    have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1.le ht.2
    calc t ^ k * (1 - t * ‖z‖ ^ 2) ^ α
        ≤ 1 * (1 - t * ‖z‖ ^ 2) ^ α :=
          mul_le_mul_of_nonneg_right htk (Real.rpow_nonneg hpos.le _)
      _ = (1 - t * ‖z‖ ^ 2) ^ α := one_mul _
      _ ≤ max ((1 - ‖z‖ ^ 2) ^ α) 1 := hrpow
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_mul]

/-- Existence of a $2\pi$-periodic $L^2$ boundary function $f$ for any bounded $\alpha$-harmonic
mapping $u$ on $\mathbb{D}$, satisfying $u_r \to f$ in $L^2$, the Fourier coefficient identities
(2.7)--(2.8), and the Poisson-type integral representation (2.6). -/
theorem exists_boundaryFunc_of_hasAlphaSeries_norm_le_one {α : ℝ} (hα : -1 < α)
    {u : ℂ → ℂ} {c : ℤ → ℂ} (hu : HasAlphaSeries α u c)
    (hbdd : ∀ z ∈ Complex.openUnitDisk, ‖u z‖ ≤ 1) :
    ∃ f : ℝ → ℂ, Function.Periodic f (2 * Real.pi) ∧
      MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ k : ℕ, c (k : ℤ) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) * f φ) ∧
      (∀ k : ℕ, 1 ≤ k → c (-(k : ℤ)) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ) * f φ) ∧
      Tendsto (fun r : ℝ ↦
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖u ((r : ℂ) * Complex.unitCircleParam φ) - f φ‖ ^ 2)
        (𝓝[<] 1) (𝓝 0) ∧
      (∀ z ∈ Complex.openUnitDisk, u z = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨hsum_pos, hsum_neg, _⟩ := parseval_alphaSeries_summable hα hu hbdd
  let b : ℤ → ℂ := fun i ↦ if 0 ≤ i then c i else c i * (kernelP α i.natAbs 1 : ℂ)
  have hsum_b : Summable fun i : ℤ ↦ ‖b i‖ ^ 2 := by
    refine (split_int_hasSum (f := fun i : ℤ ↦ ‖b i‖ ^ 2)
      (s₁ := ∑' k : ℕ, ‖c (k : ℤ)‖ ^ 2)
      (s₂ := ∑' k : ℕ, ‖c (-(k + 1 : ℤ)) * (kernelP α (k + 1) 1 : ℂ)‖ ^ 2) ?_ ?_).summable
    · exact hsum_pos.hasSum.congr_fun fun k ↦ by simp [b]
    · exact hsum_neg.hasSum.congr_fun fun k ↦ by
        have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
        have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
        dsimp only [b]
        simp only [hnot, ↓reduceIte, hnat]
  have hb_lp_mem : Memℓp b 2 := memℓp_gen (by simpa using hsum_b)
  let b_lp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨b, hb_lp_mem⟩
  let F_lp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := fourierBasis.repr.symm b_lp
  let f : ℝ → ℂ := fun φ ↦ F_lp (φ : AddCircle (2 * Real.pi))
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ ↦ by
    dsimp only [f]
    rw [AddCircle.coe_add_period]
  have hf_memLp : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    have h0 := (memLp_haarAddCircle_iff.mp (Lp.memLp F_lp)).comp_measurePreserving
      (AddCircle.measurePreserving_mk (2 * Real.pi) 0)
    rw [zero_add] at h0
    exact h0
  have hF_coeff (i : ℤ) : fourierCoeff (F_lp : AddCircle (2 * Real.pi) → ℂ) i = b i := by
    rw [← fourierBasis_repr F_lp i]
    change fourierBasis.repr (fourierBasis.repr.symm b_lp) i = b i
    rw [fourierBasis.repr.apply_symm_apply b_lp]
  have hint_coeff (i : ℤ) :
      b i = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (i : ℂ) * φ) * f φ := by
    rw [← hF_coeff i, fourierCoeff_eq_intervalIntegral _ i 0, zero_add, one_div,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply]
    congr 1; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hc_pos (k : ℕ) : c (k : ℤ) = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) * f φ := by
    simpa [b] using hint_coeff (k : ℤ)
  have hc_neg (k : ℕ) (hk : 1 ≤ k) : c (-(k : ℤ)) = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ) * f φ := by
    have h1 := hint_coeff (-(k : ℤ))
    have hnot : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
    have hnat : (-(k : ℤ)).natAbs = k := by omega
    have h1_arg : ∀ φ : ℝ,
        Complex.exp (-Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * φ) =
          Complex.exp (Complex.I * (k : ℂ) * φ) := fun φ ↦ by
      congr 1; push_cast; ring
    simp_rw [h1_arg] at h1
    dsimp only [b] at h1
    simp only [hnot, ↓reduceIte, hnat] at h1
    have hne : (kernelP α k 1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (kernelP_one_pos hα hk).ne'
    have hpull : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ) * f φ) =
        (kernelP α k 1 : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (k : ℂ) * φ) * f φ := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hpull]
    have h2 : c (-(k : ℤ)) = (kernelP α k 1 : ℂ)⁻¹ * (c (-(k : ℤ)) * (kernelP α k 1 : ℂ)) := by
      field_simp [hne]
    rw [h2, h1]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hL2 : Tendsto (fun r : ℝ ↦
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖u ((r : ℂ) * Complex.unitCircleParam φ) - f φ‖ ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    obtain ⟨C, hC_pos, hC⟩ := exists_const_mul_beta_ge_rpow_mul_kernelP hα
    let d : ℝ → ℤ → ℂ := fun r i ↦
      if 0 ≤ i then c i * (r : ℂ) ^ i.toNat
      else c i * (kernelP α i.natAbs (r ^ 2) : ℂ) * (r : ℂ) ^ i.natAbs
    let M : ℝ := max 4 ((C + 1) ^ 2)
    have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
    let bound : ℤ → ℝ := fun i ↦ M * ‖b i‖ ^ 2
    have hbound_sum : Summable bound := hsum_b.mul_left M
    have hlim_pt : ∀ i : ℤ, Tendsto (fun r : ℝ ↦ ‖d r i - b i‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
      intro i
      by_cases hi : 0 ≤ i
      · have h0 : Tendsto (fun r : ℝ ↦ c i * ((r : ℂ) ^ i.toNat - 1)) (𝓝[<] 1)
            (𝓝 (c i * ((1 : ℂ) ^ i.toNat - 1))) := by
          have hc : Continuous (fun r : ℝ ↦ c i * ((r : ℂ) ^ i.toNat - 1)) := by fun_prop
          exact hc.continuousWithinAt.tendsto
        rw [one_pow, sub_self, mul_zero] at h0
        have hn : Tendsto (fun r : ℝ ↦ ‖d r i - b i‖ ^ 2) (𝓝[<] 1) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
          (h0.norm.pow 2).congr' (Eventually.of_forall fun r ↦ by simp [d, b, hi, mul_sub])
        simpa using hn
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -i - 1)
        have hieq : i = -(k + 1 : ℤ) := by omega
        subst hieq
        have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
        have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
        have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨by
            simpa using ((continuous_pow (M := ℝ) 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds,
            ?_⟩
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          exact show r ^ 2 < 1 by nlinarith [hr.1, hr.2]
        have hP := (tendsto_kernelP_one (k := k + 1) hα).comp hsq
        have hpow_r : Tendsto (fun r : ℝ ↦ r ^ (k + 1)) (𝓝[<] 1) (𝓝 1) := by
          simpa using
            ((continuous_pow (M := ℝ) (k + 1)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        have hP_mul : Tendsto (fun r : ℝ ↦ kernelP α (k + 1) (r ^ 2) * r ^ (k + 1)) (𝓝[<] 1)
            (𝓝 (kernelP α (k + 1) 1 * 1)) := hP.mul hpow_r
        rw [mul_one] at hP_mul
        have hP_sub : Tendsto (fun r : ℝ ↦
            kernelP α (k + 1) (r ^ 2) * r ^ (k + 1) - kernelP α (k + 1) 1) (𝓝[<] 1) (𝓝 0) := by
          simpa using hP_mul.sub_const (kernelP α (k + 1) 1)
        have hdiff : Tendsto (fun r : ℝ ↦
            c (-(k + 1 : ℤ)) * (((kernelP α (k + 1) (r ^ 2) * r ^ (k + 1) -
              kernelP α (k + 1) 1 : ℝ) : ℂ)))
            (𝓝[<] 1) (𝓝 0) := by
          have hmul := (tendsto_const_nhds (x := c (-(k + 1 : ℤ)))).mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hP_sub)
          simpa using hmul
        have hn : Tendsto (fun r : ℝ ↦ ‖d r (-(k + 1 : ℤ)) - b (-(k + 1 : ℤ))‖ ^ 2)
            (𝓝[<] 1) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
          (hdiff.norm.pow 2).congr' (Eventually.of_forall fun r ↦ by
            simp only [d, b, hnot, ↓reduceIte, hnat, Complex.ofReal_sub, Complex.ofReal_mul,
              Complex.ofReal_pow]
            ring_nf)
        simpa using hn
    have hbd_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ i : ℤ, ‖‖d r i - b i‖ ^ 2‖ ≤ bound i := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr i
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hi : 0 ≤ i
      · have hd_le : ‖d r i‖ ≤ ‖b i‖ := by
          simp only [d, b, hi, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
        have htri : ‖d r i - b i‖ ≤ 2 * ‖b i‖ := by
          have hns : ‖d r i - b i‖ ≤ ‖d r i‖ + ‖b i‖ := norm_sub_le _ _
          linarith [hd_le]
        calc ‖d r i - b i‖ ^ 2 ≤ (2 * ‖b i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 * ‖b i‖ ^ 2 := by ring
          _ ≤ M * ‖b i‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · have hnat_ge : 1 ≤ i.natAbs := Int.natAbs_pos.mpr (by omega)
        have hr2_mem : r ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
        have hP_nn : 0 ≤ kernelP α i.natAbs (r ^ 2) := kernelP_nonneg_of_mem_Icc hr2_mem
        have hdom := hC i.natAbs hnat_ge r ⟨hr.1.le, hr.2⟩
        rw [mul_comm (r ^ i.natAbs) (kernelP α i.natAbs (r ^ 2))] at hdom
        have hd_le : ‖d r i‖ ≤ C * ‖b i‖ := by
          simp only [d, b, hi, ↓reduceIte]
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hP_nn, Real.norm_of_nonneg hr.1.le, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (kernelP_one_pos hα hnat_ge).le, mul_assoc]
          calc ‖c i‖ * (kernelP α i.natAbs (r ^ 2) * r ^ i.natAbs)
              ≤ ‖c i‖ * (C * kernelP α i.natAbs 1) :=
                mul_le_mul_of_nonneg_left hdom (norm_nonneg _)
            _ = C * (‖c i‖ * kernelP α i.natAbs 1) := by ring
        have htri : ‖d r i - b i‖ ≤ (C + 1) * ‖b i‖ := by
          have hns : ‖d r i - b i‖ ≤ ‖d r i‖ + ‖b i‖ := norm_sub_le _ _
          linarith [hd_le]
        calc ‖d r i - b i‖ ^ 2 ≤ ((C + 1) * ‖b i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = (C + 1) ^ 2 * ‖b i‖ ^ 2 := by ring
          _ ≤ M * ‖b i‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hdct := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ)) (f := fun r i ↦
      ‖d r i - b i‖ ^ 2) (g := fun _ ↦ (0 : ℝ)) hbound_sum hlim_pt hbd_ev
    simp only [tsum_zero] at hdct
    have heq_int : ∀ᶠ r : ℝ in 𝓝[<] 1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ‖u (Complex.ofReal r * Complex.unitCircleParam φ) - f φ‖ ^ 2 =
          2 * Real.pi * ∑' i : ℤ, ‖d r i - b i‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      let g : AddCircle (2 * Real.pi) → ℂ := fun x ↦ u (Complex.ofReal r * fourier 1 x)
      have hz_mem (x : AddCircle (2 * Real.pi)) :
          Complex.ofReal r * fourier 1 x ∈ Complex.openUnitDisk := by
        rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le, fourier_apply, Circle.norm_coe, mul_one]
        exact hr.2
      have hg_cont : Continuous g :=
        (contDiffOn_of_hasAlphaSeries hu).continuousOn.comp_continuous
          (continuous_const.mul (map_continuous _)) hz_mem
      have hg_mem : MemLp g 2 AddCircle.haarAddCircle :=
        MemLp.of_bound hg_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ hbdd _ (hz_mem x))
      let G_lp := hg_mem.toLp g
      have hG_int : Integrable (G_lp : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
        (Lp.memLp G_lp).integrable one_le_two
      have hF_int : Integrable (F_lp : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
        (Lp.memLp F_lp).integrable one_le_two
      have hcoe_sub (i : ℤ) : fourierCoeff (G_lp - F_lp : Lp ℂ 2 AddCircle.haarAddCircle) i =
          d r i - b i := by
        have hae : (↑(G_lp - F_lp) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun x ↦ G_lp x - F_lp x := Lp.coeFn_sub G_lp F_lp
        rw [fourierCoeff_congr_ae hae]
        have hadd := fourierCoeff.add hG_int hF_int.neg
        have hG_c : fourierCoeff (G_lp : AddCircle (2 * Real.pi) → ℂ) i = d r i := by
          rw [fourierCoeff_congr_ae hg_mem.coeFn_toLp]
          exact congrFun (fourierCoeff_radial_alphaSeries rfl hu hr.1.le hr.2) i
        have hneg_F : fourierCoeff (-(F_lp : AddCircle (2 * Real.pi) → ℂ)) i = -b i := by
          have h1 : (-(F_lp : AddCircle (2 * Real.pi) → ℂ)) =
              fun x ↦ (-1 : ℂ) * F_lp x := by ext x; simp
          rw [h1, fourierCoeff.const_mul, hF_coeff i]; ring
        have hsub_eq : (fun x ↦ G_lp x - F_lp x) =
            (G_lp : AddCircle (2 * Real.pi) → ℂ) + -(F_lp : AddCircle (2 * Real.pi) → ℂ) := by
          ext x
          rw [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
        rw [hsub_eq, hadd, Pi.add_apply, hG_c, hneg_F]; ring
      have hp_sub := (tsum_sq_fourierCoeff (G_lp - F_lp)).symm
      simp_rw [hcoe_sub] at hp_sub
      have h_ae_sq : (fun x : AddCircle (2 * Real.pi) ↦ ‖(G_lp - F_lp) x‖ ^ 2)
          =ᵐ[AddCircle.haarAddCircle] fun x ↦ ‖g x - F_lp x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub G_lp F_lp, hg_mem.coeFn_toLp] with x hx1 hx2
        have hx2' : (G_lp : AddCircle (2 * Real.pi) → ℂ) x = g x := hx2
        rw [hx1, Pi.sub_apply, hx2']
      have hint_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ‖u (Complex.ofReal r * Complex.unitCircleParam φ) - f φ‖ ^ 2) =
          2 * Real.pi *
            ∫ x : AddCircle (2 * Real.pi), ‖(G_lp - F_lp) x‖ ^ 2 ∂AddCircle.haarAddCircle := by
        have hf_eq :
            (fun φ : ℝ ↦ ‖u (Complex.ofReal r * Complex.unitCircleParam φ) - f φ‖ ^ 2) =
            fun φ : ℝ ↦
              ‖g (φ : AddCircle (2 * Real.pi)) - F_lp (φ : AddCircle (2 * Real.pi))‖ ^ 2 := by
          ext φ; simp only [g, f, fourier_one_coe_eq_unitCircleParam]
        have hint_pre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
          (fun x : AddCircle (2 * Real.pi) ↦ ‖g x - F_lp x‖ ^ 2)
        rw [zero_add] at hint_pre
        have hint_haar :
            ∫ x : AddCircle (2 * Real.pi), ‖(G_lp - F_lp) x‖ ^ 2 ∂AddCircle.haarAddCircle =
              (2 * Real.pi)⁻¹ *
                ∫ x : AddCircle (2 * Real.pi), ‖g x - F_lp x‖ ^ 2 := by
          rw [integral_congr_ae h_ae_sq, AddCircle.integral_haarAddCircle, smul_eq_mul]
        rw [hf_eq, hint_pre, hint_haar]
        field_simp [Real.two_pi_pos.ne']
      rw [hint_eq, hp_sub]
    exact (hdct.const_mul (2 * Real.pi)).congr'
      (heq_int.mono fun _ h ↦ h.symm) |>.trans (by rw [mul_zero])
  have hpoisson (z : ℂ) (hz : z ∈ Complex.openUnitDisk) :
      u z = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ := by
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hf_int : Integrable f μ := hf_memLp.integrable one_le_two
    let I_f : ℝ := ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f φ‖
    have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
    let Fpos : ℕ → ℝ → ℂ := fun k φ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k * f φ
    let Fneg : ℕ → ℝ → ℂ := fun k φ ↦
      (kernelP α (k + 1) 1 : ℂ)⁻¹ * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) * (star z) ^ (k + 1) * f φ
    have hFpos_norm (k : ℕ) (φ : ℝ) : ‖Fpos k φ‖ = ‖z‖ ^ k * ‖f φ‖ := by
      rw [norm_mul, norm_mul,
        show -Complex.I * (k : ℂ) * (φ : ℂ) =
          (((-(k : ℝ) * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
    have hFpos_int (k : ℕ) : Integrable (Fpos k) μ := by
      have hc : Continuous (fun φ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) := by
        fun_prop
      have hb : ∀ φ : ℝ, ‖Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k‖ ≤ ‖z‖ ^ k := fun φ ↦ by
        rw [norm_mul, show -Complex.I * (k : ℂ) * (φ : ℂ) =
          (((-(k : ℝ) * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
      exact hf_int.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)
    have hFpos_sum : Summable fun k : ℕ ↦ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Fpos k φ‖ := by
      refine (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right I_f |>.of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have heq : (fun φ : ℝ ↦ ‖Fpos k φ‖) = fun φ ↦ ‖z‖ ^ k * ‖f φ‖ := funext (hFpos_norm k)
      rw [heq, integral_const_mul]
    obtain ⟨C_p, hCp_pos, hCp⟩ := kernelP_one_inv_le_const_mul_rpow hα
    let M_z : ℝ := max ((1 - ‖z‖ ^ 2) ^ α) 1
    have hMz_nn : 0 ≤ M_z := le_trans zero_le_one (le_max_right _ _)
    have hFneg_int (k : ℕ) : Integrable (Fneg k) μ := by
      have hc : Continuous (fun φ : ℝ ↦
          (kernelP α (k + 1) 1 : ℂ)⁻¹ * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) * (star z) ^ (k + 1)) := by fun_prop
      have hb : ∀ φ : ℝ,
          ‖(kernelP α (k + 1) 1 : ℂ)⁻¹ * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) * (star z) ^ (k + 1)‖ ≤
            ‖(kernelP α (k + 1) 1 : ℂ)⁻¹ * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ)‖ *
              ‖z‖ ^ (k + 1) := fun φ ↦ by
        rw [norm_mul, norm_mul,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            ((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_star]
      exact hf_int.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)
    have hFneg_norm_le (k : ℕ) (φ : ℝ) :
        ‖Fneg k φ‖ ≤ (C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1))) * ‖f φ‖ := by
      have hP1_pos : 0 < kernelP α (k + 1) 1 := kernelP_one_pos hα (Nat.succ_pos k)
      have hPz_nn : 0 ≤ kernelP α (k + 1) (‖z‖ ^ 2) :=
        kernelP_nonneg_of_mem_Icc ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
      have hPz_le : kernelP α (k + 1) (‖z‖ ^ 2) ≤ M_z := kernelP_norm_sq_le_max k hz
      have hinv_le : (kernelP α (k + 1) 1)⁻¹ ≤ C_p * ((k + 1 : ℕ) : ℝ) ^ (α + 1) :=
        hCp (k + 1) (Nat.succ_pos k)
      have hnorm_eq : ‖Fneg k φ‖ =
          ((kernelP α (k + 1) 1)⁻¹ * kernelP α (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1)) * ‖f φ‖ := by
        simp only [Fneg, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hP1_pos.le, Real.norm_of_nonneg hPz_nn,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            ((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_star]
      rw [hnorm_eq]
      have hcoef_le : (kernelP α (k + 1) 1)⁻¹ * kernelP α (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1) ≤
          C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) := by
        calc (kernelP α (k + 1) 1)⁻¹ * kernelP α (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1)
            ≤ C_p * ((k + 1 : ℕ) : ℝ) ^ (α + 1) * M_z * ‖z‖ ^ (k + 1) := by gcongr
          _ = C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) := by ring
      exact mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
    have hs_coef : Summable fun k : ℕ ↦
        C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) :=
      (summable_nat_rpow_mul_pow (norm_nonneg z) hz1).mul_left (C_p * M_z)
    have hFneg_sum : Summable fun k : ℕ ↦ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Fneg k φ‖ := by
      refine (hs_coef.mul_right I_f).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hle := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hf_int.norm.const_mul _) (ae_of_all _ (hFneg_norm_le k))
      rwa [integral_const_mul] at hle
    have hFpos_pt (φ : ℝ) : Summable fun k : ℕ ↦ Fpos k φ :=
      Summable.of_norm (((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right
        ‖f φ‖).congr fun k ↦ (hFpos_norm k φ).symm)
    have hFneg_pt (φ : ℝ) : Summable fun k : ℕ ↦ Fneg k φ :=
      Summable.of_norm ((hs_coef.mul_right ‖f φ‖).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun k ↦ hFneg_norm_le k φ))
    have hsum_pos_int : Integrable (fun φ : ℝ ↦ ∑' k : ℕ, Fpos k φ) μ := by
      refine (hf_int.norm.const_mul (∑' k : ℕ, ‖z‖ ^ k)).mono' ?_ (ae_of_all _ fun φ ↦ ?_)
      · exact aestronglyMeasurable_of_tendsto_ae atTop
          (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
            (hFpos_int k).aestronglyMeasurable)
          (ae_of_all _ fun φ ↦ (hFpos_pt φ).hasSum.tendsto_sum_nat)
      · calc ‖∑' k : ℕ, Fpos k φ‖
            ≤ ∑' k : ℕ, ‖Fpos k φ‖ := norm_tsum_le_tsum_norm (hFpos_pt φ).norm
          _ = ∑' k : ℕ, ‖z‖ ^ k * ‖f φ‖ := tsum_congr fun k ↦ hFpos_norm k φ
          _ = (∑' k : ℕ, ‖z‖ ^ k) * ‖f φ‖ := tsum_mul_right
    have hsum_neg_int : Integrable (fun φ : ℝ ↦ ∑' k : ℕ, Fneg k φ) μ := by
      refine (hf_int.norm.const_mul
        (∑' k : ℕ, C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)))).mono' ?_
          (ae_of_all _ fun φ ↦ ?_)
      · exact aestronglyMeasurable_of_tendsto_ae atTop
          (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
            (hFneg_int k).aestronglyMeasurable)
          (ae_of_all _ fun φ ↦ (hFneg_pt φ).hasSum.tendsto_sum_nat)
      · calc ‖∑' k : ℕ, Fneg k φ‖
            ≤ ∑' k : ℕ, ‖Fneg k φ‖ := norm_tsum_le_tsum_norm (hFneg_pt φ).norm
          _ ≤ ∑' k : ℕ,
                (C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1))) * ‖f φ‖ :=
              (hFneg_pt φ).norm.tsum_le_tsum (fun k ↦ hFneg_norm_le k φ) (hs_coef.mul_right _)
          _ = (∑' k : ℕ, C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1))) *
                ‖f φ‖ := tsum_mul_right
    have hsplit_int : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ =
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, Fpos k φ) +
          ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, Fneg k φ := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ← integral_add hsum_pos_int hsum_neg_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
      obtain ⟨hs1, hs2, hpk⟩ := poissonKernelAlpha_hasSum hα hz φ
      rw [hpk, add_mul, ← hs1.tsum_mul_right, ← hs2.tsum_mul_right]
      congr 1
      refine tsum_congr fun k ↦ ?_
      dsimp only [Fneg]
      rw [kernelP_one_eq_beta hα (Nat.succ_pos k)]
      simp only [Nat.succ_eq_add_one, div_eq_mul_inv]
      ring
    rw [hsplit_int, ← MeasureTheory.integral_tsum_of_summable_integral_norm hFpos_int hFpos_sum,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hFneg_int hFneg_sum]
    have ht1 (k : ℕ) : (2 * Real.pi : ℂ)⁻¹ * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fpos k φ =
        c (k : ℤ) * z ^ k := by
      have heq : (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fpos k φ) =
          z ^ k * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (k : ℂ) * φ) * f φ := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
        dsimp only [Fpos]; ring
      rw [heq, hc_pos k]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have ht2 (k : ℕ) : (2 * Real.pi : ℂ)⁻¹ * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fneg k φ =
        c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
      have heq : (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fneg k φ) =
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), (kernelP α (k + 1) 1 : ℂ)⁻¹ *
              Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) * f φ := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
        dsimp only [Fneg]; ring
      have hc_k1 := hc_neg (k + 1) (Nat.succ_pos k)
      rw [show -((k + 1 : ℕ) : ℤ) = -(k + 1 : ℤ) by push_cast; ring] at hc_k1
      rw [heq, hc_k1]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hsum1 : Summable fun k : ℕ ↦ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fpos k φ :=
      Summable.of_norm_bounded hFpos_sum fun k ↦ norm_integral_le_integral_norm (Fpos k)
    have hsum2 : Summable fun k : ℕ ↦ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fneg k φ :=
      Summable.of_norm_bounded hFneg_sum fun k ↦ norm_integral_le_integral_norm (Fneg k)
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_add, ← hsum1.tsum_mul_left, ← hsum2.tsum_mul_left]
    simp_rw [ht1, ht2]
    exact ((hasAlphaSeries_iff.mp hu).2 z hz).2.2
  exact ⟨f, hf_per, hf_memLp, hc_pos, hc_neg, hL2, hpoisson⟩

/-! ### Invariance of Domain, Boundary Modulus, and Kernel Normalization -/

/-- A continuous injective self-map `u` of `Complex.openUnitDisk` with `u '' D = D` induces a
self-homeomorphism of `Complex.openUnitDisk`. -/
theorem homeomorph_openUnitDisk_of_injOn_image_eq {u : ℂ → ℂ}
    (hcont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk) :
    ∃ e : Complex.openUnitDisk ≃ₜ Complex.openUnitDisk,
      ∀ z : Complex.openUnitDisk, (e z : ℂ) = u z := by
  have hemb : IsOpenEmbedding (Complex.openUnitDisk.domRestrict u) :=
    Complex.isOpen_openUnitDisk.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      (E := ℂ) (F := ℂ) (M := ℂ) (N := ℂ) hcont hinj rfl
  let h1 : Complex.openUnitDisk ≃ₜ Set.range (Complex.openUnitDisk.domRestrict u) :=
    hemb.isEmbedding.toHomeomorph
  have hrng : Set.range (Complex.openUnitDisk.domRestrict u) = Complex.openUnitDisk := by
    rw [Set.range_domRestrict, himg]
  let h2 : Set.range (Complex.openUnitDisk.domRestrict u) ≃ₜ Complex.openUnitDisk :=
    Homeomorph.setCongr hrng
  refine ⟨h1.trans h2, fun z ↦ rfl⟩

/-- If $u$ is continuous on $\mathbb{D}$, injective on $\mathbb{D}$, and $u(\mathbb{D}) =
\mathbb{D}$, then $|u(z)| \to 1$ uniformly as $|z| \to 1^-$: for every $\varepsilon > 0$, there
exists $r_0 < 1$ such that $1 - \varepsilon < |u(z)|$ whenever $r_0 < |z| < 1$. -/
theorem forall_gt_one_sub_eps_of_injOn_image_eq {u : ℂ → ℂ}
    (hcont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧
      ∀ z ∈ Complex.openUnitDisk, r₀ < ‖z‖ → 1 - ε < ‖u z‖ := by
  obtain ⟨e, he⟩ := homeomorph_openUnitDisk_of_injOn_image_eq hcont hinj himg
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let ρ : ℝ := 1 - ε'
  have hρ0 : 0 < ρ := by
    have : ε' ≤ 1 / 2 := min_le_right _ _
    linarith
  have hρ1 : ρ < 1 := sub_lt_self 1 hε'
  let K : Set ℂ := Metric.closedBall 0 ρ
  have hK_comp : IsCompact K := isCompact_closedBall 0 ρ
  have hK_sub : K ⊆ Complex.openUnitDisk := fun w hw ↦
    Complex.mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hρ1)
  let K_sub : Set Complex.openUnitDisk := Subtype.val ⁻¹' K
  have hK_sub_eq : Subtype.val '' K_sub = K := by
    rw [Set.image_preimage_eq_iff]
    simpa [Subtype.range_val] using
      Set.Subset.trans hK_sub (fun _ hw ↦ Complex.mem_openUnitDisk_iff.mp hw)
  have hK_sub_comp : IsCompact K_sub :=
    IsInducing.subtypeVal.isCompact_iff.mpr (hK_sub_eq.symm ▸ hK_comp)
  let S : Set ℂ := Subtype.val '' (e.symm '' K_sub)
  have hS_comp : IsCompact S :=
    (hK_sub_comp.image e.symm.continuous).image continuous_subtype_val
  have hS_ne : S.Nonempty := by
    have h0_mem : (0 : ℂ) ∈ K := mem_closedBall_self hρ0.le
    refine ⟨(e.symm ⟨0, by simp⟩ : ℂ), e.symm ⟨0, by simp⟩,
      ⟨⟨0, by simp⟩, h0_mem, rfl⟩, rfl⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne continuous_norm.continuousOn
  have hz₀_disk : z₀ ∈ Complex.openUnitDisk := by
    obtain ⟨x, _, rfl⟩ := hz₀; exact x.2
  refine ⟨‖z₀‖, norm_nonneg _, Complex.mem_openUnitDisk_iff.mp hz₀_disk, fun z hz hgt ↦ ?_⟩
  by_contra! hle
  have huz_le : ‖u z‖ ≤ ρ := by linarith
  have huz_K : u z ∈ K := mem_closedBall_zero_iff.mpr huz_le
  have hz_S : z ∈ S := by
    refine ⟨e.symm ⟨u z, himg ▸ Set.mem_image_of_mem u hz⟩,
      ⟨⟨u z, himg ▸ Set.mem_image_of_mem u hz⟩, huz_K, rfl⟩, ?_⟩
    have h_eq : e ⟨z, hz⟩ = ⟨u z, himg ▸ Set.mem_image_of_mem u hz⟩ := Subtype.ext (he ⟨z, hz⟩)
    rw [← h_eq, e.symm_apply_apply]
  have hle_z0 : ‖z‖ ≤ ‖z₀‖ := hmax hz_S
  linarith

/-- Normalization of the Poisson-type kernel: for $\alpha > -1$ and $z \in \mathbb{D}$,
$(2\pi)^{-1} \int_0^{2\pi} \mathcal{P}_\alpha(z e^{-i\varphi})\,d\varphi = 1$. -/
theorem poissonKernelAlpha_integral_eq_one {α : ℝ} (hα : -1 < α) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) = 1 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let Fpos : ℕ → ℝ → ℂ := fun k φ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k
  let Fneg : ℕ → ℝ → ℂ := fun k φ ↦
    (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
      ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
      (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)
  have hFpos_norm (k : ℕ) (φ : ℝ) : ‖Fpos k φ‖ = ‖z‖ ^ k := by
    rw [norm_mul, show -Complex.I * (k : ℂ) * (φ : ℂ) =
      (((-(k : ℝ) * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
  have hFpos_int (k : ℕ) : Integrable (Fpos k) μ :=
    (Continuous.integrableOn_Ioc (by fun_prop))
  have hFpos_sum : Summable fun k : ℕ ↦ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Fpos k φ‖ := by
    refine ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left
      (2 * Real.pi)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have heq : (fun φ : ℝ ↦ ‖Fpos k φ‖) = fun _ ↦ ‖z‖ ^ k := funext (hFpos_norm k)
    rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  obtain ⟨C_p, hCp_pos, hCp⟩ := kernelP_one_inv_le_const_mul_rpow hα
  let M_z : ℝ := max ((1 - ‖z‖ ^ 2) ^ α) 1
  have hMz_nn : 0 ≤ M_z := le_trans zero_le_one (le_max_right _ _)
  have hFneg_int (k : ℕ) : Integrable (Fneg k) μ :=
    (Continuous.integrableOn_Ioc (by fun_prop))
  have hFneg_norm_le (k : ℕ) (φ : ℝ) :
      ‖Fneg k φ‖ ≤ C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) := by
    have hP1_pos : 0 < kernelP α (k + 1) 1 := kernelP_one_pos hα (Nat.succ_pos k)
    have hPz_nn : 0 ≤ kernelP α (k + 1) (‖z‖ ^ 2) :=
      kernelP_nonneg_of_mem_Icc ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
    have hPz_le : kernelP α (k + 1) (‖z‖ ^ 2) ≤ M_z := kernelP_norm_sq_le_max k hz
    have hinv_le : (kernelP α (k + 1) 1)⁻¹ ≤ C_p * ((k + 1 : ℕ) : ℝ) ^ (α + 1) :=
      hCp (k + 1) (Nat.succ_pos k)
    have hB_eq : (Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1)) = kernelP α (k + 1) 1 :=
      (kernelP_one_eq_beta hα (Nat.succ_pos k)).symm
    have heq : ‖Fneg k φ‖ =
        (kernelP α (k + 1) 1)⁻¹ * kernelP α (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1) := by
      simp only [Fneg, hB_eq, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hP1_pos.le, Real.norm_of_nonneg hPz_nn,
        show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
          ((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_div, norm_pow, norm_star]
    rw [heq]
    calc (kernelP α (k + 1) 1)⁻¹ * kernelP α (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1)
        ≤ C_p * ((k + 1 : ℕ) : ℝ) ^ (α + 1) * M_z * ‖z‖ ^ (k + 1) := by gcongr
      _ = C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) := by ring
  have hs_coef : Summable fun k : ℕ ↦
      C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) :=
    (summable_nat_rpow_mul_pow (norm_nonneg z) hz1).mul_left (C_p * M_z)
  have hFneg_sum : Summable fun k : ℕ ↦ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Fneg k φ‖ := by
    have hs_bd : Summable fun k : ℕ ↦
        (2 * Real.pi * C_p * M_z) * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) :=
      (summable_nat_rpow_mul_pow (norm_nonneg z) hz1).mul_left _
    refine hs_bd.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hint_c : IntegrableOn (fun _ : ℝ ↦
        C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)))
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on (hFneg_int k).norm hint_c measurableSet_Ioc
      fun φ _ ↦ hFneg_norm_le k φ
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le] at hle
    exact hle.trans_eq (by ring)
  have hFpos_pt (φ : ℝ) : Summable fun k : ℕ ↦ Fpos k φ :=
    Summable.of_norm ((summable_geometric_of_lt_one (norm_nonneg z) hz1).congr
      fun k ↦ (hFpos_norm k φ).symm)
  have hFneg_pt (φ : ℝ) : Summable fun k : ℕ ↦ Fneg k φ :=
    Summable.of_norm (hs_coef.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hFneg_norm_le k φ)
  have hsum_pos_int : Integrable (fun φ : ℝ ↦ ∑' k : ℕ, Fpos k φ) μ := by
    have hc_int : Integrable (fun _ : ℝ ↦ ∑' k : ℕ, ‖z‖ ^ k) μ :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hc_int.mono' ?_ (ae_of_all _ fun φ ↦ ?_)
    · exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (hFpos_int k).aestronglyMeasurable)
        (ae_of_all _ fun φ ↦ (hFpos_pt φ).hasSum.tendsto_sum_nat)
    · calc ‖∑' k : ℕ, Fpos k φ‖
          ≤ ∑' k : ℕ, ‖Fpos k φ‖ := norm_tsum_le_tsum_norm (hFpos_pt φ).norm
        _ = ∑' k : ℕ, ‖z‖ ^ k := tsum_congr fun k ↦ hFpos_norm k φ
  have hsum_neg_int : Integrable (fun φ : ℝ ↦ ∑' k : ℕ, Fneg k φ) μ := by
    have hc_int : Integrable (fun _ : ℝ ↦
        ∑' k : ℕ, C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1))) μ :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hc_int.mono' ?_ (ae_of_all _ fun φ ↦ ?_)
    · exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (hFneg_int k).aestronglyMeasurable)
        (ae_of_all _ fun φ ↦ (hFneg_pt φ).hasSum.tendsto_sum_nat)
    · calc ‖∑' k : ℕ, Fneg k φ‖
          ≤ ∑' k : ℕ, ‖Fneg k φ‖ := norm_tsum_le_tsum_norm (hFneg_pt φ).norm
        _ ≤ ∑' k : ℕ, C_p * M_z * (((k + 1 : ℕ) : ℝ) ^ (α + 1) * ‖z‖ ^ (k + 1)) :=
            (hFneg_pt φ).norm.tsum_le_tsum (fun k ↦ hFneg_norm_le k φ) hs_coef
  have hsplit : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) =
      (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, Fpos k φ) +
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, Fneg k φ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← integral_add hsum_pos_int hsum_neg_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
    exact (poissonKernelAlpha_hasSum hα hz φ).2.2
  rw [hsplit, ← MeasureTheory.integral_tsum_of_summable_integral_norm hFpos_int hFpos_sum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hFneg_int hFneg_sum]
  have hint_exp (n : ℤ) (hn : n ≠ 0) :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * φ) = 0 := by
    have ha : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * x) / (Complex.I * (n : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * φ)) φ := fun φ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (n : ℂ) * (x : ℂ))
          (Complex.I * (n : ℂ)) φ := by
        simpa [mul_assoc] using ((hasDerivAt_id φ).ofReal_comp.const_mul (Complex.I * (n : ℂ)))
      have h2 := (h1.cexp).div_const (Complex.I * (n : ℂ))
      refine h2.congr_deriv ?_
      simp [mul_div_cancel_right₀ _ ha]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h2pi : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h2pi, Complex.exp_int_mul_two_pi_mul_I,
      sub_self]
  have hpos_term (k : ℕ) : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fpos k φ =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Fpos, Complex.ofReal_mul, Complex.ofReal_ofNat]
    · have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Fpos k φ =
          z ^ k * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * φ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        dsimp only [Fpos]; push_cast; ring_nf
      rw [h1, hint_exp (-(k : ℤ)) (by omega), mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
  have hneg_term (k : ℕ) : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Fneg k φ = 0 := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Fneg k φ =
        (((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * φ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      dsimp only [Fneg]; push_cast; ring
    rw [h1, hint_exp (k + 1 : ℤ) (by omega), mul_zero]
  dsimp only [μ]
  simp_rw [hpos_term, hneg_term, tsum_zero, add_zero, tsum_ite_eq]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]

end Papers.arxiv_2401_10434
