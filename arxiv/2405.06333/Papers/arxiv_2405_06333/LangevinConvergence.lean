module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.DielectricRBE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Section 2.4: Underdamped Langevin MD Strong Convergence

This module formalizes Section 2.4 (`\label{sec::convergence}`, `new.tex:439--468`) and the
dielectric RBE2D convergence discussion (`new.tex:763--764`):
1. Continuous integral Grönwall inequality (`integral_gronwall_le`), Bochner interval-integral
   Cauchy--Schwarz (`norm_intervalIntegral_sq_le`), and step-independence orthogonality
   (`integral_inner_eq_zero_of_indepFun`);
2. Underdamped Langevin equations of motion (`IsLangevinSolution`, Eq. 2.23 `\label{Langevin}`) and
   synchronously coupled RBE2D Langevin dynamics (`IsRBELangevinSolution`);
3. **Theorem 2.4 (`thm_langevin_rbe_convergence`, Eq. `\eqref{eq::Convergence}`,
   `new.tex:455--460`)**: finite-horizon strong $L^2$ convergence at rate
   $C(t_{\mathrm{MD}}) \sqrt{\Lambda \Delta t}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

/-! ### 1. Analytical and probabilistic Grönwall preliminaries -/

private lemma continuousOn_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hj_i := hf j (Finset.mem_insert_self j s)
      have hs_i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert hj] using hj_i.add hs_i

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
      have hs_int : IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b :=
        intervalIntegrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hj]
      rw [intervalIntegral.integral_add hj_int hs_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Continuous integral Grönwall inequality on a compact interval `[a, b]`: if `f` is continuous on
`Icc a b` and satisfies `f t ≤ A + B * ∫ u in a..t, f u` with `0 ≤ B`, then
`f t ≤ A * exp (B * (t - a))` for all `t ∈ Icc a b`. -/
theorem integral_gronwall_le {f : ℝ → ℝ} {a b A B : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hB : 0 ≤ B)
    (hf_ineq : ∀ t ∈ Icc a b, f t ≤ A + B * ∫ u in a..t, f u) :
    ∀ t ∈ Icc a b, f t ≤ A * Real.exp (B * (t - a)) := by
  let clamp : ℝ → ℝ := fun u ↦ max a (min b u)
  have hclamp_mem : ∀ u, clamp u ∈ Icc a b := fun u ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Icc a b, clamp u = u := fun u hu ↦ by
    dsimp [clamp]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  let f_ext : ℝ → ℝ := fun u ↦ f (clamp u)
  have hf_ext_cont : Continuous f_ext :=
    hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hf_ext_eq : ∀ u ∈ Icc a b, f_ext u = f u := fun u hu ↦ congrArg f (hclamp_eq u hu)
  let G : ℝ → ℝ := fun t ↦ ∫ u in a..t, f_ext u
  have hG_deriv : ∀ t, HasDerivAt G (f_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_ext_cont.intervalIntegrable a t)
      (hf_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_ext_cont.continuousAt
  have hG_eq : ∀ t ∈ Icc a b, G t = ∫ u in a..t, f u := fun t ht ↦
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le ht.1] at hu
      exact hf_ext_eq u ⟨hu.1, hu.2.trans ht.2⟩
  let H : ℝ → ℝ := fun t ↦ (A + B * G t) * Real.exp (-B * (t - a))
  have hH_deriv : ∀ t,
      HasDerivAt H (B * (f_ext t - (A + B * G t)) * Real.exp (-B * (t - a))) t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ A + B * G u) (0 + B * f_ext t) t :=
      (hasDerivAt_const t A).add ((hG_deriv t).const_mul B)
    have h2 : HasDerivAt (fun u ↦ -B * (u - a)) (-B * (1 - 0)) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (-B)
    have h3 : HasDerivAt (fun u ↦ Real.exp (-B * (u - a)))
        (Real.exp (-B * (t - a)) * (-B * (1 - 0))) t := h2.exp
    exact (h1.mul h3).congr_deriv (by ring)
  have hH_anti : AntitoneOn H (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hH_deriv t).differentiableAt.differentiableWithinAt) fun t ht_int ↦ ?_
    have ht : t ∈ Icc a b := interior_subset ht_int
    rw [(hH_deriv t).deriv, hf_ext_eq t ht, hG_eq t ht]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr (hf_ineq t ht)))
      (Real.exp_pos _).le
  intro t ht
  have hle_Ha : H t ≤ H a := hH_anti (left_mem_Icc.mpr hab) ht ht.1
  have hHa : H a = A := by
    dsimp [H, G]
    rw [intervalIntegral.integral_same, mul_zero, add_zero, sub_self, mul_zero, Real.exp_zero,
      mul_one]
  rw [hHa] at hle_Ha
  have hmul := mul_le_mul_of_nonneg_right hle_Ha (Real.exp_pos (B * (t - a))).le
  have hcancel : H t * Real.exp (B * (t - a)) = A + B * G t := by
    dsimp [H]
    rw [mul_assoc, ← Real.exp_add]
    have h0 : -B * (t - a) + B * (t - a) = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  rw [hcancel, hG_eq t ht] at hmul
  exact (hf_ineq t ht).trans hmul

/-- Young-type squared norm inequality `‖u + v‖^2 ≤ (1 + η) ‖u‖^2 + (1 + 1 / η) ‖v‖^2` for `η > 0`.
-/
theorem norm_add_sq_le_one_add (u v : EuclideanSpace ℝ (Fin 3)) {η : ℝ} (hη : 0 < η) :
    ‖u + v‖ ^ 2 ≤ (1 + η) * ‖u‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 := by
  have hcs : 2 * ⟪u, v⟫ ≤ 2 * (‖u‖ * ‖v‖) := by
    linarith [real_inner_le_norm u v]
  have hyoung : 2 * (‖u‖ * ‖v‖) ≤ η * ‖u‖ ^ 2 + (1 / η) * ‖v‖ ^ 2 := by
    have hs : 0 < √η := Real.sqrt_pos.mpr hη
    have hsq : 0 ≤ (√η * ‖u‖ - (1 / √η) * ‖v‖) ^ 2 := sq_nonneg _
    have hexp : (√η * ‖u‖ - (1 / √η) * ‖v‖) ^ 2 =
        η * ‖u‖ ^ 2 - 2 * (‖u‖ * ‖v‖) + (1 / η) * ‖v‖ ^ 2 := by
      have hs2 : √η ^ 2 = η := Real.sq_sqrt hη.le
      field_simp [hs.ne', hη.ne']
      rw [hs2]
      ring
    linarith
  rw [norm_add_sq_real]
  linarith

/-- Cauchy--Schwarz bound on the squared norm of a Bochner interval integral: for continuous `g`
on `[a, b]` (`a ≤ b`), `‖∫ u in a..b, g u‖ ^ 2 ≤ (b - a) * ∫ u in a..b, ‖g u‖ ^ 2`. -/
theorem norm_intervalIntegral_sq_le {g : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ‖∫ u in a..b, g u‖ ^ 2 ≤ (b - a) * ∫ u in a..b, ‖g u‖ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    have hnorm_cont : ContinuousOn (fun u ↦ ‖g u‖) (Icc a b) := continuous_norm.comp_continuousOn hg
    have hsq_cont : ContinuousOn (fun u ↦ ‖g u‖ ^ 2) (Icc a b) :=
      (continuous_pow 2).comp_continuousOn hnorm_cont
    have hi1 : IntervalIntegrable (fun u ↦ ‖g u‖) volume a b :=
      hnorm_cont.intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun u ↦ ‖g u‖ ^ 2) volume a b :=
      hsq_cont.intervalIntegrable_of_Icc hab
    let I1 : ℝ := ∫ u in a..b, ‖g u‖
    let μ_bar : ℝ := I1 / (b - a)
    have hquad_nn : 0 ≤ ∫ u in a..b, (‖g u‖ - μ_bar) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun u _ ↦ sq_nonneg _
    have hquad_eq : (∫ u in a..b, (‖g u‖ - μ_bar) ^ 2) =
        (∫ u in a..b, ‖g u‖ ^ 2) - I1 ^ 2 / (b - a) := by
      have hexp : (fun u ↦ (‖g u‖ - μ_bar) ^ 2) =
          fun u ↦ (‖g u‖ ^ 2 - (2 * μ_bar) * ‖g u‖) + μ_bar ^ 2 := by
        ext u; ring
      have hidiff : IntervalIntegrable (fun u ↦ ‖g u‖ ^ 2 - (2 * μ_bar) * ‖g u‖) volume a b :=
        hi2.sub (hi1.const_mul (2 * μ_bar))
      rw [hexp, intervalIntegral.integral_add hidiff intervalIntegrable_const,
        intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μ_bar)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      change (∫ u in a..b, ‖g u‖ ^ 2) - 2 * μ_bar * I1 + (b - a) * μ_bar ^ 2 = _
      dsimp [μ_bar]
      field_simp [hlen.ne']
      ring
    have hI1_sq : I1 ^ 2 ≤ (b - a) * ∫ u in a..b, ‖g u‖ ^ 2 := by
      have hdiv : 0 ≤ (∫ u in a..b, ‖g u‖ ^ 2) - I1 ^ 2 / (b - a) := hquad_eq ▸ hquad_nn
      have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiv) hlen.le
      rwa [mul_div_cancel₀ _ hlen.ne'] at hm
    have hle_I1 : ‖∫ u in a..b, g u‖ ≤ I1 := intervalIntegral.norm_integral_le_integral_norm hab
    exact (pow_le_pow_left₀ (norm_nonneg _) hle_I1 2).trans hI1_sq

/-- If `U` and `V` are independent random vectors in `EuclideanSpace ℝ (Fin 3)` with `U, V`
integrable and `𝔼[V] = 0`, then `⟪U, V⟫` is integrable and `𝔼[⟪U, V⟫] = 0`. -/
theorem integral_inner_eq_zero_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {U V : Ω → EuclideanSpace ℝ (Fin 3)}
    (hUV : IndepFun U V μ) (hU : Integrable U μ) (hV : Integrable V μ)
    (hV0 : ∫ ω, V ω ∂μ = 0) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫) μ ∧ (∫ ω, ⟪U ω, V ω⟫ ∂μ) = 0 := by
  let proj : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun c ↦
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single c (1 : ℝ))
  have hin_eq : ∀ ω, ⟪U ω, V ω⟫ = ∑ c : Fin 3, proj c (U ω) * proj c (V ω) := fun ω ↦ by
    rw [inner_eq_coord, Fin.sum_univ_three]
    simp only [proj, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      one_mul, RCLike.conj_to_real, coordX_def, coordY_def, coordZ_def]
  have hcoord : ∀ c : Fin 3,
      Integrable (fun ω ↦ proj c (U ω) * proj c (V ω)) μ ∧
        (∫ ω, proj c (U ω) * proj c (V ω) ∂μ) = 0 := fun c ↦ by
    have hind : IndepFun (fun ω ↦ proj c (U ω)) (fun ω ↦ proj c (V ω)) μ :=
      hUV.comp (proj c).measurable (proj c).measurable
    have hcU : Integrable (fun ω ↦ proj c (U ω)) μ := (proj c).integrable_comp hU
    have hcV : Integrable (fun ω ↦ proj c (V ω)) μ := (proj c).integrable_comp hV
    have hmV : ∫ ω, proj c (V ω) ∂μ = 0 := by
      have hm := (proj c).integral_comp_comm hV
      rw [hm, hV0, map_zero]
    refine ⟨hind.integrable_mul hcU hcV, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hcU.aestronglyMeasurable hcV.aestronglyMeasurable,
      hmV, mul_zero]
  simp_rw [hin_eq]
  refine ⟨integrable_finsetSum _ fun c _ ↦ (hcoord c).1, ?_⟩
  rw [integral_finsetSum _ fun c _ ↦ (hcoord c).1]
  exact Finset.sum_eq_zero fun c _ ↦ (hcoord c).2

private lemma discrete_continuous_gronwall_step {E : ℝ → ℝ} {tMD Δt B_rate c_noise Λ : ℝ}
    {k : ℕ} (htMD : 0 < tMD) (hdt_pos : 0 < Δt) (hdt_le : Δt ≤ tMD)
    (hB : 0 ≤ B_rate) (hc : 0 ≤ c_noise) (hΛ : 0 ≤ Λ)
    (hk_dt : (k : ℝ) * Δt ≤ tMD) (hk1_dt : ((k + 1 : ℕ) : ℝ) * Δt ≤ tMD)
    (hEk_nn : 0 ≤ E ((k : ℝ) * Δt))
    (hEk : E ((k : ℝ) * Δt) ≤
      (k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
        Real.exp ((1 + B_rate) * (k : ℝ) * Δt))
    (hstep : ∀ t ∈ Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt),
      E t ≤ ((1 + Δt) * E ((k : ℝ) * Δt) + c_noise * Λ * Δt ^ 2) *
        Real.exp (B_rate * (t - (k : ℝ) * Δt))) :
    E (((k + 1 : ℕ) : ℝ) * Δt) ≤
      ((k + 1 : ℕ) : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
        Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) ∧
    ∀ t ∈ Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt),
      E t ≤ (c_noise * tMD * Real.exp (2 * B_rate * tMD) *
        (1 + Real.exp ((1 + B_rate) * tMD))) * (Λ * Δt) := by
  have htk_le : (k : ℝ) * Δt ≤ ((k + 1 : ℕ) : ℝ) * Δt := by push_cast; linarith [hdt_pos]
  have h1dt_exp : 1 + Δt ≤ Real.exp Δt := by linarith [Real.add_one_le_exp Δt]
  have hexp_B_le : Real.exp (B_rate * Δt) ≤ Real.exp (B_rate * tMD) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt_le hB)
  refine ⟨?_, ?_⟩
  · have h1 := hstep (((k + 1 : ℕ) : ℝ) * Δt) ⟨htk_le, le_rfl⟩
    have hdiff_tk : ((k + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt = Δt := by push_cast; ring
    rw [hdiff_tk] at h1
    have hterm1 : (1 + Δt) * E ((k : ℝ) * Δt) * Real.exp (B_rate * Δt) ≤
        (k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
          Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) := by
      calc
        (1 + Δt) * E ((k : ℝ) * Δt) * Real.exp (B_rate * Δt)
            ≤ Real.exp Δt * E ((k : ℝ) * Δt) * Real.exp (B_rate * Δt) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1dt_exp hEk_nn)
                (Real.exp_pos _).le
        _ ≤ Real.exp Δt * ((k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
              Real.exp ((1 + B_rate) * (k : ℝ) * Δt)) * Real.exp (B_rate * Δt) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEk (Real.exp_pos _).le)
                (Real.exp_pos _).le
        _ = (k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
              (Real.exp Δt * Real.exp ((1 + B_rate) * (k : ℝ) * Δt) *
                Real.exp (B_rate * Δt)) := by ring
        _ = (k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
              Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring
    have hterm2 : c_noise * Λ * Δt ^ 2 * Real.exp (B_rate * Δt) ≤
        1 * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
          Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) := by
      have hexp_ge1 : 1 ≤ Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) :=
        Real.one_le_exp (by positivity)
      calc
        c_noise * Λ * Δt ^ 2 * Real.exp (B_rate * Δt)
            ≤ (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) * 1 := by
              linarith [mul_le_mul_of_nonneg_left hexp_B_le
                (by positivity : 0 ≤ c_noise * Λ * Δt ^ 2)]
        _ ≤ _ := by
              simpa [mul_one, one_mul] using mul_le_mul_of_nonneg_left hexp_ge1
                (by positivity : 0 ≤ c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2)
    have hadd_k : ((k + 1 : ℕ) : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
        Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) =
        (k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
          Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) +
        1 * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
          Real.exp ((1 + B_rate) * ((k + 1 : ℕ) : ℝ) * Δt) := by
      push_cast; ring
    linarith [h1,
      show ((1 + Δt) * E ((k : ℝ) * Δt) + c_noise * Λ * Δt ^ 2) * Real.exp (B_rate * Δt) =
        (1 + Δt) * E ((k : ℝ) * Δt) * Real.exp (B_rate * Δt) +
          c_noise * Λ * Δt ^ 2 * Real.exp (B_rate * Δt) by ring,
      hterm1, hterm2, hadd_k]
  · intro t ht
    have ht_len : t - (k : ℝ) * Δt ≤ Δt := by
      linarith [ht.2, show ((k + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt = Δt by push_cast; ring]
    have hexp_t_le : Real.exp (B_rate * (t - (k : ℝ) * Δt)) ≤ Real.exp (B_rate * tMD) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht_len.trans hdt_le) hB)
    have hexp_k1_le : Real.exp Δt * Real.exp ((1 + B_rate) * (k : ℝ) * Δt) ≤
        Real.exp ((1 + B_rate) * tMD) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : Δt + (1 + B_rate) * (k : ℝ) * Δt ≤
          (1 + B_rate) * (((k + 1 : ℕ) : ℝ) * Δt) := by
        push_cast; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hk1_dt (by positivity))
    have hb1 : (1 + Δt) * E ((k : ℝ) * Δt) * Real.exp (B_rate * (t - (k : ℝ) * Δt)) ≤
        c_noise * tMD * Real.exp (2 * B_rate * tMD) *
          Real.exp ((1 + B_rate) * tMD) * (Λ * Δt) := by
      have h2B : Real.exp (B_rate * tMD) * Real.exp (B_rate * tMD) =
          Real.exp (2 * B_rate * tMD) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (1 + Δt) * E ((k : ℝ) * Δt) * Real.exp (B_rate * (t - (k : ℝ) * Δt))
            ≤ Real.exp Δt * ((k : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
                Real.exp ((1 + B_rate) * (k : ℝ) * Δt)) * Real.exp (B_rate * tMD) := by
              have hm1 := mul_le_mul h1dt_exp hEk hEk_nn (Real.exp_pos _).le
              exact mul_le_mul hm1 hexp_t_le (Real.exp_pos _).le (by positivity)
        _ = (c_noise * (((k : ℝ) * Δt) * (Real.exp Δt *
              Real.exp ((1 + B_rate) * (k : ℝ) * Δt)))) *
              (Real.exp (B_rate * tMD) * Real.exp (B_rate * tMD)) * (Λ * Δt) := by ring
        _ ≤ (c_noise * (tMD * Real.exp ((1 + B_rate) * tMD))) *
              Real.exp (2 * B_rate * tMD) * (Λ * Δt) := by
              rw [h2B]
              have hm_in : ((k : ℝ) * Δt) * (Real.exp Δt *
                  Real.exp ((1 + B_rate) * (k : ℝ) * Δt)) ≤
                  tMD * Real.exp ((1 + B_rate) * tMD) :=
                mul_le_mul hk_dt hexp_k1_le (by positivity) htMD.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_in hc)
                  (Real.exp_pos _).le) (by positivity)
        _ = _ := by ring
    have hb2 : c_noise * Λ * Δt ^ 2 * Real.exp (B_rate * (t - (k : ℝ) * Δt)) ≤
        c_noise * tMD * Real.exp (2 * B_rate * tMD) * (Λ * Δt) := by
      have hexp_2B : Real.exp (B_rate * (t - (k : ℝ) * Δt)) ≤ Real.exp (2 * B_rate * tMD) :=
        hexp_t_le.trans (Real.exp_le_exp.mpr (by nlinarith [htMD, hB]))
      calc
        c_noise * Λ * Δt ^ 2 * Real.exp (B_rate * (t - (k : ℝ) * Δt))
            = c_noise * (Δt * Real.exp (B_rate * (t - (k : ℝ) * Δt))) * (Λ * Δt) := by ring
        _ ≤ c_noise * (tMD * Real.exp (2 * B_rate * tMD)) * (Λ * Δt) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hdt_le hexp_2B (Real.exp_pos _).le htMD.le) hc)
                (by positivity)
        _ = _ := by ring
    have hg_t := hstep t ht
    linarith [hg_t, show ((1 + Δt) * E ((k : ℝ) * Δt) + c_noise * Λ * Δt ^ 2) *
        Real.exp (B_rate * (t - (k : ℝ) * Δt)) =
      (1 + Δt) * E ((k : ℝ) * Δt) * Real.exp (B_rate * (t - (k : ℝ) * Δt)) +
        c_noise * Λ * Δt ^ 2 * Real.exp (B_rate * (t - (k : ℝ) * Δt)) by ring,
      show (c_noise * tMD * Real.exp (2 * B_rate * tMD) *
        (1 + Real.exp ((1 + B_rate) * tMD))) * (Λ * Δt) =
        c_noise * tMD * Real.exp (2 * B_rate * tMD) * (Λ * Δt) +
        c_noise * tMD * Real.exp (2 * B_rate * tMD) *
          Real.exp ((1 + B_rate) * tMD) * (Λ * Δt) by ring,
      hb1, hb2]

/-! ### 2. Underdamped Langevin SDE and RBE2D dynamics (Section 2.4, `new.tex:444--460`) -/

/-- Exact integral-form solution `(r, v)` on `[0, tMD]` of the underdamped Langevin equations of
motion Eq. (2.23) (`\label{Langevin}`, `new.tex:444--450`):
$d\bm{r}_i = \bm{v}_i\,dt$, $m_i\,d\bm{v}_i = (\bm{F}_i(\bm{r}) - \gamma \bm{v}_i)\,dt +
\sqrt{2 \gamma k_{\mathrm{B}} T}\,d\bm{W}_i$. -/
def IsLangevinSolution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (tMD : ℝ) (m : Fin N → ℝ)
    (γ kB T : ℝ) (F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3))
    (W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3))
    (r v : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, Measurable (fun p : ℝ × Ω ↦ r p.1 p.2 i) ∧ Measurable (fun p : ℝ × Ω ↦ v p.1 p.2 i)) ∧
  (∀ i ω, ContinuousOn (fun t ↦ r t ω i) (Icc 0 tMD) ∧
    ContinuousOn (fun t ↦ v t ω i) (Icc 0 tMD)) ∧
  (∀ ⦃s t : ℝ⦄, s ∈ Icc 0 tMD → t ∈ Icc 0 tMD → s ≤ t → ∀ i ω,
    r t ω i - r s ω i = (∫ u in s..t, v u ω i) ∧
    (m i) • (v t ω i - v s ω i) =
      (∫ u in s..t, (F i (r u ω) - γ • v u ω i)) +
        √(2 * γ * kB * T) • (W i t ω - W i s ω))

theorem isLangevinSolution_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (tMD : ℝ) (m : Fin N → ℝ)
    (γ kB T : ℝ) (F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3))
    (W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3))
    (r v : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsLangevinSolution tMD m γ kB T F W r v ↔
      (∀ i, Measurable (fun p : ℝ × Ω ↦ r p.1 p.2 i) ∧
        Measurable (fun p : ℝ × Ω ↦ v p.1 p.2 i)) ∧
      (∀ i ω, ContinuousOn (fun t ↦ r t ω i) (Icc 0 tMD) ∧
        ContinuousOn (fun t ↦ v t ω i) (Icc 0 tMD)) ∧
      (∀ ⦃s t : ℝ⦄, s ∈ Icc 0 tMD → t ∈ Icc 0 tMD → s ≤ t → ∀ i ω,
        r t ω i - r s ω i = (∫ u in s..t, v u ω i) ∧
        (m i) • (v t ω i - v s ω i) =
          (∫ u in s..t, (F i (r u ω) - γ • v u ω i)) +
            √(2 * γ * kB * T) • (W i t ω - W i s ω)) := Iff.rfl

/-- Synchronously coupled RBE2D Langevin trajectories `(r_tilde, v_tilde)` on `[0, tMD]` over `K`
time steps of size `Δt = tMD / K` (`new.tex:451--453`), sharing initial state `(r 0, v 0)` and
thermal noise `W`, with random batch force fluctuation `Ξ k i` held over step
`[k * Δt, (k + 1) * Δt]`. -/
def IsRBELangevinSolution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (tMD : ℝ) (K : ℕ)
    (m : Fin N → ℝ) (γ kB T : ℝ)
    (F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3))
    (W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3))
    (Ξ : Fin K → Fin N → Ω → EuclideanSpace ℝ (Fin 3))
    (r v r_tilde v_tilde : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  let Δt := tMD / (K : ℝ)
  (∀ i, Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2 i) ∧
    Measurable (fun p : ℝ × Ω ↦ v_tilde p.1 p.2 i)) ∧
  (∀ i ω, ContinuousOn (fun t ↦ r_tilde t ω i) (Icc 0 tMD) ∧
    ContinuousOn (fun t ↦ v_tilde t ω i) (Icc 0 tMD)) ∧
  (∀ ω i, r_tilde 0 ω i = r 0 ω i ∧ v_tilde 0 ω i = v 0 ω i) ∧
  (∀ (k : Fin K) ⦃s t : ℝ⦄,
    s ∈ Icc ((k : ℝ) * Δt) (((k : ℕ) + 1 : ℝ) * Δt) →
    t ∈ Icc ((k : ℝ) * Δt) (((k : ℕ) + 1 : ℝ) * Δt) → s ≤ t → ∀ i ω,
    r_tilde t ω i - r_tilde s ω i = (∫ u in s..t, v_tilde u ω i) ∧
    (m i) • (v_tilde t ω i - v_tilde s ω i) =
      (∫ u in s..t, (F i (r_tilde u ω) + Ξ k i ω - γ • v_tilde u ω i)) +
        √(2 * γ * kB * T) • (W i t ω - W i s ω))

theorem isRBELangevinSolution_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (tMD : ℝ) (K : ℕ)
    (m : Fin N → ℝ) (γ kB T : ℝ)
    (F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3))
    (W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3))
    (Ξ : Fin K → Fin N → Ω → EuclideanSpace ℝ (Fin 3))
    (r v r_tilde v_tilde : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsRBELangevinSolution tMD K m γ kB T F W Ξ r v r_tilde v_tilde ↔
      let Δt := tMD / (K : ℝ)
      (∀ i, Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2 i) ∧
        Measurable (fun p : ℝ × Ω ↦ v_tilde p.1 p.2 i)) ∧
      (∀ i ω, ContinuousOn (fun t ↦ r_tilde t ω i) (Icc 0 tMD) ∧
        ContinuousOn (fun t ↦ v_tilde t ω i) (Icc 0 tMD)) ∧
      (∀ ω i, r_tilde 0 ω i = r 0 ω i ∧ v_tilde 0 ω i = v 0 ω i) ∧
      (∀ (k : Fin K) ⦃s t : ℝ⦄,
        s ∈ Icc ((k : ℝ) * Δt) (((k : ℕ) + 1 : ℝ) * Δt) →
        t ∈ Icc ((k : ℝ) * Δt) (((k : ℕ) + 1 : ℝ) * Δt) → s ≤ t → ∀ i ω,
        r_tilde t ω i - r_tilde s ω i = (∫ u in s..t, v_tilde u ω i) ∧
        (m i) • (v_tilde t ω i - v_tilde s ω i) =
          (∫ u in s..t, (F i (r_tilde u ω) + Ξ k i ω - γ • v_tilde u ω i)) +
            √(2 * γ * kB * T) • (W i t ω - W i s ω)) := Iff.rfl

private lemma continuous_of_lipschitz_force {N : ℕ} (hN : 0 < N)
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)} {L_F : ℝ}
    (hF_lip : ∀ x y, ∑ i, ‖F i x - F i y‖ ^ 2 ≤ L_F ^ 2 * ∑ i, ‖x i - y i‖ ^ 2) :
    ∀ i, Continuous (F i) := fun i ↦ by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Metric.continuous_iff]
  intro x ε hε
  let L1 := |L_F| * √(N : ℝ) + 1
  have hL1 : 0 < L1 := by dsimp [L1]; positivity
  refine ⟨ε / L1, div_pos hε hL1, fun y hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have h1 : ‖F i y - F i x‖ ^ 2 ≤ ∑ j, ‖F j y - F j x‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖F j y - F j x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have h2 : ∑ j, ‖y j - x j‖ ^ 2 ≤ (N : ℝ) * ‖y - x‖ ^ 2 := by
    calc
      ∑ j, ‖y j - x j‖ ^ 2 ≤ ∑ _j : Fin N, ‖y - x‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (y - x) j) 2
      _ = (N : ℝ) * ‖y - x‖ ^ 2 := by simp
  have h3 : ‖F i y - F i x‖ ^ 2 ≤ (|L_F| * √(N : ℝ)) ^ 2 * ‖y - x‖ ^ 2 :=
    calc
      ‖F i y - F i x‖ ^ 2 ≤ ∑ j, ‖F j y - F j x‖ ^ 2 := h1
      _ ≤ L_F ^ 2 * ∑ j, ‖y j - x j‖ ^ 2 := hF_lip y x
      _ ≤ L_F ^ 2 * ((N : ℝ) * ‖y - x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L_F)
      _ = (|L_F| * √(N : ℝ)) ^ 2 * ‖y - x‖ ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hN_pos.le, mul_assoc]
  have h4 : ‖F i y - F i x‖ ≤ (|L_F| * √(N : ℝ)) * ‖y - x‖ := by
    have hs := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (norm_nonneg _), ← mul_pow, Real.sqrt_sq (by positivity)] at hs
  calc
    ‖F i y - F i x‖ ≤ L1 * ‖y - x‖ := by dsimp [L1]; nlinarith [norm_nonneg (y - x)]
    _ < L1 * (ε / L1) := mul_lt_mul_of_pos_left hxy hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

private lemma langevin_rbe_step_ode {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {tMD : ℝ}
    (htMD : 0 < tMD) {K : ℕ} (hK : 1 ≤ K) {m : Fin N → ℝ} {m_min : ℝ} (hm_pos : 0 < m_min)
    (hm_le : ∀ i, m_min ≤ m i) {γ kB T : ℝ}
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hF_cont : ∀ i, Continuous (F i))
    {W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3)}
    {Ξ : Fin K → Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    {r v r_tilde v_tilde : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hSol : IsLangevinSolution tMD m γ kB T F W r v)
    (hRBE : IsRBELangevinSolution tMD K m γ kB T F W Ξ r v r_tilde v_tilde)
    (k : Fin K) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) * (tMD / (K : ℝ))) (((k : ℕ) + 1 : ℝ) * (tMD / (K : ℝ))))
    (i : Fin N) (ω : Ω) :
    let tk0 := (k : ℝ) * (tMD / (K : ℝ))
    (r t ω i - r_tilde t ω i) =
      (r tk0 ω i - r_tilde tk0 ω i) + ∫ u in tk0..t, (v u ω i - v_tilde u ω i) ∧
    (v t ω i - v_tilde t ω i) =
      ((v tk0 ω i - v_tilde tk0 ω i) - ((t - tk0) / m i) • Ξ k i ω) +
        (1 / m i) • ∫ u in tk0..t,
          (F i (r u ω) - F i (r_tilde u ω) - γ • (v u ω i - v_tilde u ω i)) := by
  let Δt := tMD / (K : ℝ)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hK).bot_lt
  have hdt_pos : 0 < Δt := div_pos htMD hK_pos
  let tk : ℕ → ℝ := fun n ↦ (n : ℝ) * Δt
  have htk_mem : ∀ n ≤ K, tk n ∈ Icc 0 tMD := fun n hn ↦ by
    refine ⟨by dsimp [tk]; positivity, ?_⟩
    dsimp [tk, Δt]
    calc
      (n : ℝ) * (tMD / (K : ℝ)) ≤ (K : ℝ) * (tMD / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt_pos.le
      _ = tMD := mul_div_cancel₀ tMD hK_pos.ne'
  have ht' : t ∈ Icc (tk k) (tk (k + 1)) := by simpa [tk, Δt, Nat.cast_add, Nat.cast_one] using ht
  have htk_le : tk k ≤ tk (k + 1) := by dsimp [tk]; push_cast; linarith [hdt_pos]
  have hsub_Icc : Icc (tk k) (tk (k + 1)) ⊆ Icc 0 tMD :=
    Icc_subset_Icc (htk_mem k (Nat.le_of_lt k.2)).1 (htk_mem (k + 1) k.2).2
  have htk0 : tk k ∈ Icc 0 tMD := hsub_Icc ⟨le_rfl, htk_le⟩
  have ht0 : t ∈ Icc 0 tMD := hsub_Icc ht'
  have htk_step : tk k ∈ Icc ((k : ℝ) * Δt) (((k : ℕ) + 1 : ℝ) * Δt) := by
    dsimp [tk]; exact ⟨le_rfl, by linarith [hdt_pos]⟩
  have hs1 := hSol.2.2 htk0 ht0 ht'.1 i ω
  have hs2 := hRBE.2.2.2 k htk_step ht ht'.1 i ω
  have hmi_pos : 0 < m i := hm_pos.trans_le (hm_le i)
  let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ v u ω i - v_tilde u ω i
  have her_eq : r t ω i - r_tilde t ω i = (r (tk k) ω i - r_tilde (tk k) ω i) +
      ∫ u in tk k..t, ev u := by
    have hi1 : IntervalIntegrable (fun u ↦ v u ω i) volume (tk k) (tk (k + 1)) :=
      ((hSol.2.1 i ω).2.mono hsub_Icc).intervalIntegrable_of_Icc htk_le
    have hi2 : IntervalIntegrable (fun u ↦ v_tilde u ω i) volume (tk k) (tk (k + 1)) :=
      ((hRBE.2.1 i ω).2.mono hsub_Icc).intervalIntegrable_of_Icc htk_le
    have hsub_u : Set.uIcc (tk k) t ⊆ Set.uIcc (tk k) (tk (k + 1)) := by
      rw [Set.uIcc_of_le ht'.1, Set.uIcc_of_le htk_le]; exact Icc_subset_Icc_right ht'.2
    have hint_sub := intervalIntegral.integral_sub (hi1.mono_set hsub_u) (hi2.mono_set hsub_u)
    dsimp [ev]
    rw [hint_sub, ← hs1.1, ← hs2.1]
    abel
  have hev_eq : ev t = (ev (tk k) - ((t - tk k) / m i) • Ξ k i ω) +
      (1 / m i) • ∫ u in tk k..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u) := by
    have hr_cont : ContinuousOn (fun u ↦ r u ω) (Icc 0 tMD) :=
      continuousOn_pi.mpr fun j ↦ (hSol.2.1 j ω).1
    have hrt_cont : ContinuousOn (fun u ↦ r_tilde u ω) (Icc 0 tMD) :=
      continuousOn_pi.mpr fun j ↦ (hRBE.2.1 j ω).1
    have h_ex_c : ContinuousOn (fun u ↦ F i (r u ω) - γ • v u ω i) (Icc 0 tMD) :=
      ((hF_cont i).comp_continuousOn hr_cont).sub
        ((continuousOn_const : ContinuousOn (fun _ ↦ γ) _).smul (hSol.2.1 i ω).2)
    have hi_ex : IntervalIntegrable (fun u ↦ F i (r u ω) - γ • v u ω i) volume (tk k) t :=
      (h_ex_c.mono ((Icc_subset_Icc_right ht'.2).trans hsub_Icc)).intervalIntegrable_of_Icc ht'.1
    have h_rbe_c : ContinuousOn (fun u ↦ F i (r_tilde u ω) - γ • v_tilde u ω i) (Icc 0 tMD) :=
      ((hF_cont i).comp_continuousOn hrt_cont).sub
        ((continuousOn_const : ContinuousOn (fun _ ↦ γ) _).smul (hRBE.2.1 i ω).2)
    have hi_rbe0 : IntervalIntegrable (fun u ↦ F i (r_tilde u ω) - γ • v_tilde u ω i)
        volume (tk k) t :=
      (h_rbe_c.mono ((Icc_subset_Icc_right ht'.2).trans hsub_Icc)).intervalIntegrable_of_Icc ht'.1
    have hsplit_ξ : (∫ u in tk k..t, (F i (r_tilde u ω) + Ξ k i ω - γ • v_tilde u ω i)) =
        (∫ u in tk k..t, (F i (r_tilde u ω) - γ • v_tilde u ω i)) + (t - tk k) • Ξ k i ω := by
      have hrew : (fun u ↦ F i (r_tilde u ω) + Ξ k i ω - γ • v_tilde u ω i) =
          fun u ↦ (F i (r_tilde u ω) - γ • v_tilde u ω i) + Ξ k i ω := by
        funext u; abel
      rw [hrew, intervalIntegral.integral_add hi_rbe0 intervalIntegrable_const,
        intervalIntegral.integral_const]
    have hdiff_m : (m i) • (ev t - ev (tk k)) =
        (∫ u in tk k..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u)) -
          (t - tk k) • Ξ k i ω := by
      have h1 : (m i) • (ev t - ev (tk k)) =
          (m i) • (v t ω i - v (tk k) ω i) - (m i) • (v_tilde t ω i - v_tilde (tk k) ω i) := by
        dsimp [ev]; rw [← smul_sub]; congr 1; abel
      have halg : (∫ u in tk k..t, (F i (r u ω) - γ • v u ω i)) +
          √(2 * γ * kB * T) • (W i t ω - W i (tk k) ω) -
          (((∫ u in tk k..t, (F i (r_tilde u ω) - γ • v_tilde u ω i)) +
            (t - tk k) • Ξ k i ω) +
            √(2 * γ * kB * T) • (W i t ω - W i (tk k) ω)) =
          ((∫ u in tk k..t, (F i (r u ω) - γ • v u ω i)) -
            ∫ u in tk k..t, (F i (r_tilde u ω) - γ • v_tilde u ω i)) -
            (t - tk k) • Ξ k i ω := by abel
      rw [h1, hs1.2, hs2.2, hsplit_ξ, halg, ← intervalIntegral.integral_sub hi_ex hi_rbe0]
      have h2 : (fun u ↦ (F i (r u ω) - γ • v u ω i) -
          (F i (r_tilde u ω) - γ • v_tilde u ω i)) =
          fun u ↦ F i (r u ω) - F i (r_tilde u ω) - γ • ev u := by
        funext u; dsimp [ev]; rw [smul_sub]; abel
      rw [h2]
    have hdiv_m := congrArg ((1 / m i) • ·) hdiff_m
    rw [smul_smul, one_div_mul_cancel hmi_pos.ne', one_smul, smul_sub, smul_smul] at hdiv_m
    have hmul_dt : (1 / m i) * (t - tk k) = (t - tk k) / m i := one_div_mul_eq_div (m i) _
    rw [hmul_dt] at hdiv_m
    calc
      ev t = ev (tk k) + (ev t - ev (tk k)) := by abel
      _ = _ := by rw [hdiv_m]; abel
  exact ⟨her_eq, hev_eq⟩

private lemma langevin_rbe_step_envelopes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {tMD t0 t1 Δt m_min γ M_F : ℝ} {m : Fin N → ℝ}
    (hm_pos : 0 < m_min) (hm_le : ∀ i, m_min ≤ m i) (hγ : 0 ≤ γ)
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hF_cont : ∀ i, Continuous (F i)) (hF_bdd : ∀ i x, ‖F i x‖ ≤ M_F)
    (hdt_pos : 0 < Δt) (ht_eq : t1 - t0 = Δt) (hsub_Icc : Icc t0 t1 ⊆ Icc 0 tMD)
    {r r_tilde er ev : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)}
    {Ξk : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    (her_t_meas : ∀ t i, Measurable (fun ω ↦ er t ω i))
    (hev_meas : ∀ i, Measurable (fun p : ℝ × Ω ↦ ev p.1 p.2 i))
    (her_cont : ∀ i ω, ContinuousOn (fun t ↦ er t ω i) (Icc 0 tMD))
    (hev_cont : ∀ i ω, ContinuousOn (fun t ↦ ev t ω i) (Icc 0 tMD))
    (hr_meas : ∀ j, Measurable (fun p : ℝ × Ω ↦ r p.1 p.2 j))
    (hrt_meas : ∀ j, Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2 j))
    (hr_cont : ∀ j ω, ContinuousOn (fun t ↦ r t ω j) (Icc 0 tMD))
    (hrt_cont : ∀ j ω, ContinuousOn (fun t ↦ r_tilde t ω j) (Icc 0 tMD))
    (hode : ∀ ⦃t : ℝ⦄, t ∈ Icc t0 t1 → ∀ i ω,
      er t ω i = er t0 ω i + (∫ u in t0..t, ev u ω i) ∧
      ev t ω i = (ev t0 ω i - ((t - t0) / m i) • Ξk i ω) +
        (1 / m i) • ∫ u in t0..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i))
    (hint_t0 : ∀ i, Integrable (fun ω ↦ ‖er t0 ω i‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖ev t0 ω i‖ ^ 2) μ)
    (hΞk_meas : ∀ i, AEStronglyMeasurable (Ξk i) μ)
    (hΞk_sq : ∀ i, Integrable (fun ω ↦ ‖Ξk i ω‖ ^ 2) μ) :
    ∃ env_v : Fin N → Ω → ℝ,
      (∀ u ∈ Icc t0 t1, ∀ i ω, ‖ev u ω i‖ ≤ env_v i ω) ∧
      (∀ i, Integrable (fun ω ↦ (env_v i ω) ^ 2) μ) ∧
      (∀ t ∈ Icc t0 t1, ∀ i,
        Integrable (fun ω ↦ ‖er t ω i‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖ev t ω i‖ ^ 2) μ) ∧
      (∀ i, ContinuousOn (fun u ↦ ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) (Icc t0 t1)) ∧
      (∀ i, ContinuousOn (fun u ↦ ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) (Icc t0 t1)) ∧
      (∀ i, ContinuousOn
        (fun u ↦ ∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ)
        (Icc t0 t1)) := by
  have ht01 : t0 ≤ t1 := by linarith [ht_eq, hdt_pos]
  have hev_t_meas : ∀ t i, Measurable (fun ω ↦ ev t ω i) := fun t i ↦
    (hev_meas i).comp (measurable_const.prodMk measurable_id)
  let env_v : Fin N → Ω → ℝ := fun i ω ↦
    (‖ev t0 ω i‖ + (Δt / m_min) * (2 * M_F + ‖Ξk i ω‖)) * Real.exp ((γ / m_min) * Δt)
  let env_r : Fin N → Ω → ℝ := fun i ω ↦ ‖er t0 ω i‖ + Δt * env_v i ω
  have hpath_env : ∀ t ∈ Icc t0 t1, ∀ i ω, ‖ev t ω i‖ ≤ env_v i ω ∧ ‖er t ω i‖ ≤ env_r i ω := by
    intro t ht i ω
    have hMF_nn : 0 ≤ M_F := (norm_nonneg _).trans (hF_bdd i 0)
    have hmi_pos : 0 < m i := hm_pos.trans_le (hm_le i)
    have hinv_m : 1 / m i ≤ 1 / m_min := one_div_le_one_div_of_le hm_pos (hm_le i)
    let A_ω : ℝ := ‖ev t0 ω i‖ + (Δt / m_min) * (2 * M_F + ‖Ξk i ω‖)
    have hA_nn : 0 ≤ A_ω := by dsimp [A_ω]; positivity
    have hv_gron : ∀ s ∈ Icc t0 t1, ‖ev s ω i‖ ≤ A_ω + (γ / m_min) * ∫ u in t0..s, ‖ev u ω i‖ := by
      intro s hs
      have hs_ode := (hode hs i ω).2
      have hs_len : s - t0 ≤ Δt := by linarith [hs.2, ht_eq]
      have hs_nn : 0 ≤ s - t0 := sub_nonneg.mpr hs.1
      have h1 : ‖ev t0 ω i - ((s - t0) / m i) • Ξk i ω‖ ≤
          ‖ev t0 ω i‖ + (Δt / m_min) * ‖Ξk i ω‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs_nn hmi_pos.le)]
        exact mul_le_mul_of_nonneg_right (div_le_div₀ hdt_pos.le hs_len hm_pos (hm_le i))
          (norm_nonneg _)
      have hr_c : ContinuousOn (fun u ↦ r u ω) (Icc t0 t1) :=
        (continuousOn_pi.mpr fun j ↦ hr_cont j ω).mono hsub_Icc
      have hrt_c : ContinuousOn (fun u ↦ r_tilde u ω) (Icc t0 t1) :=
        (continuousOn_pi.mpr fun j ↦ hrt_cont j ω).mono hsub_Icc
      have hg_c : ContinuousOn (fun u ↦ F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i)
          (Icc t0 t1) :=
        (((hF_cont i).comp_continuousOn hr_c).sub ((hF_cont i).comp_continuousOn hrt_c)).sub
          ((continuousOn_const : ContinuousOn (fun _ ↦ γ) _).smul ((hev_cont i ω).mono hsub_Icc))
      have hnorm_ev_int : IntervalIntegrable (fun u ↦ ‖ev u ω i‖) volume t0 s :=
        (continuous_norm.comp_continuousOn ((hev_cont i ω).mono
          ((Icc_subset_Icc_right hs.2).trans hsub_Icc))).intervalIntegrable_of_Icc hs.1
      have hg_norm_int : IntervalIntegrable
          (fun u ↦ ‖F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i‖) volume t0 s :=
        (continuous_norm.comp_continuousOn
          (hg_c.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
      have hint_le : (∫ u in t0..s, ‖F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i‖) ≤
          (s - t0) * (2 * M_F) + γ * ∫ u in t0..s, ‖ev u ω i‖ := by
        have hpt : ∀ u ∈ Icc t0 s,
            ‖F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i‖ ≤ 2 * M_F + γ * ‖ev u ω i‖ :=
          fun u _ ↦ by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hγ]
            linarith [(norm_sub_le (F i (r u ω)) (F i (r_tilde u ω))).trans
              (add_le_add (hF_bdd i (r u ω)) (hF_bdd i (r_tilde u ω)))]
        calc
          _ ≤ ∫ u in t0..s, (2 * M_F + γ * ‖ev u ω i‖) :=
              intervalIntegral.integral_mono_on hs.1 hg_norm_int
                ((intervalIntegrable_const (c := 2 * M_F)).add (hnorm_ev_int.const_mul γ)) hpt
          _ = (s - t0) * (2 * M_F) + γ * ∫ u in t0..s, ‖ev u ω i‖ := by
              rw [intervalIntegral.integral_add (intervalIntegrable_const (c := 2 * M_F))
                (hnorm_ev_int.const_mul γ), intervalIntegral.integral_const,
                intervalIntegral.integral_const_mul, smul_eq_mul]
      have h2 : ‖(1 / m i) • ∫ u in t0..s, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i)‖ ≤
          (Δt / m_min) * (2 * M_F) + (γ / m_min) * ∫ u in t0..s, ‖ev u ω i‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hn_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun u ↦ F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i) hs.1
        calc
          (1 / m i) * ‖∫ u in t0..s, _‖
              ≤ (1 / m_min) * ((s - t0) * (2 * M_F) + γ * ∫ u in t0..s, ‖ev u ω i‖) :=
                mul_le_mul hinv_m (hn_int.trans hint_le) (norm_nonneg _) (by positivity)
          _ ≤ (1 / m_min) * (Δt * (2 * M_F) + γ * ∫ u in t0..s, ‖ev u ω i‖) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add (mul_le_mul_of_nonneg_right hs_len (by positivity)) le_rfl)
                  (by positivity)
          _ = _ := by ring
      rw [hs_ode]; refine (norm_add_le _ _).trans ?_; dsimp [A_ω]; linarith [h1, h2]
    have hv_all := integral_gronwall_le ht01
      (continuous_norm.comp_continuousOn ((hev_cont i ω).mono hsub_Icc)) (by positivity) hv_gron
    have hv_t : ‖ev t ω i‖ ≤ env_v i ω := by
      have hv_u : ‖ev t ω i‖ ≤ A_ω * Real.exp ((γ / m_min) * (t - t0)) := hv_all t ht
      have hs_len : t - t0 ≤ Δt := by linarith [ht.2, ht_eq]
      exact hv_u.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_len (by positivity))) hA_nn)
    have hr_t : ‖er t ω i‖ ≤ env_r i ω := by
      rw [(hode ht i ω).1]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      have hn_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun u ↦ ev u ω i) ht.1
      have hnorm_ev_int : IntervalIntegrable (fun u ↦ ‖ev u ω i‖) volume t0 t :=
        (continuous_norm.comp_continuousOn ((hev_cont i ω).mono
          ((Icc_subset_Icc_right ht.2).trans hsub_Icc))).intervalIntegrable_of_Icc ht.1
      have hmono : (∫ u in t0..t, ‖ev u ω i‖) ≤ ∫ _u in t0..t, env_v i ω :=
        intervalIntegral.integral_mono_on ht.1 hnorm_ev_int
          (intervalIntegrable_const (c := env_v i ω)) fun u hu ↦ by
            have hu_step : u ∈ Icc t0 t1 := ⟨hu.1, hu.2.trans ht.2⟩
            have hu_len : u - t0 ≤ Δt := by linarith [hu_step.2, ht_eq]
            have hv_u : ‖ev u ω i‖ ≤ A_ω * Real.exp ((γ / m_min) * (u - t0)) :=
              hv_all u hu_step
            exact hv_u.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_len (by positivity))) hA_nn)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have ht_len : t - t0 ≤ Δt := by linarith [ht.2, ht_eq]
      exact (hn_int.trans hmono).trans
        (mul_le_mul_of_nonneg_right ht_len (by dsimp [env_v]; positivity))
    exact ⟨hv_t, hr_t⟩
  have henv_sq_int : ∀ i,
      Integrable (fun ω ↦ (env_v i ω) ^ 2) μ ∧ Integrable (fun ω ↦ (env_r i ω) ^ 2) μ := by
    intro i
    let c_e := Real.exp ((γ / m_min) * Δt)
    let c_d := Δt / m_min
    have hv_ub : ∀ ω, (env_v i ω) ^ 2 ≤
        3 * c_e ^ 2 * (‖ev t0 ω i‖ ^ 2 + c_d ^ 2 * (2 * M_F) ^ 2 +
          c_d ^ 2 * ‖Ξk i ω‖ ^ 2) := fun ω ↦ by
      dsimp [env_v, c_e, c_d]
      have h3sq : ∀ a b c : ℝ, (a + c_d * (b + c)) ^ 2 ≤
          3 * (a ^ 2 + c_d ^ 2 * b ^ 2 + c_d ^ 2 * c ^ 2) := fun a b c ↦ by
        nlinarith [sq_nonneg (a - c_d * b), sq_nonneg (a - c_d * c),
          sq_nonneg (c_d * b - c_d * c)]
      calc
        ((‖ev t0 ω i‖ + c_d * (2 * M_F + ‖Ξk i ω‖)) * c_e) ^ 2
            = c_e ^ 2 * (‖ev t0 ω i‖ + c_d * (2 * M_F + ‖Ξk i ω‖)) ^ 2 := by ring
        _ ≤ c_e ^ 2 * (3 * (‖ev t0 ω i‖ ^ 2 + c_d ^ 2 * (2 * M_F) ^ 2 +
              c_d ^ 2 * ‖Ξk i ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h3sq _ _ _) (sq_nonneg _)
        _ = _ := by ring
    have hv_dom_int : Integrable (fun ω ↦ 3 * c_e ^ 2 *
        (‖ev t0 ω i‖ ^ 2 + c_d ^ 2 * (2 * M_F) ^ 2 + c_d ^ 2 * ‖Ξk i ω‖ ^ 2)) μ :=
      (((hint_t0 i).2.add (integrable_const _)).add
        ((hΞk_sq i).const_mul (c_d ^ 2))).const_mul (3 * c_e ^ 2)
    have hm_env_v : AEStronglyMeasurable (env_v i) μ :=
      (((hev_t_meas t0 i).norm.aestronglyMeasurable).add
        (((hΞk_meas i).norm.const_add (2 * M_F)).const_mul c_d)).mul_const c_e
    have hv_int : Integrable (fun ω ↦ (env_v i ω) ^ 2) μ :=
      hv_dom_int.mono' (hm_env_v.pow 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hv_ub ω)
    have hr_ub : ∀ ω, (env_r i ω) ^ 2 ≤ 2 * ‖er t0 ω i‖ ^ 2 + 2 * Δt ^ 2 * (env_v i ω) ^ 2 :=
      fun ω ↦ by dsimp [env_r]; nlinarith [sq_nonneg (‖er t0 ω i‖ - Δt * env_v i ω)]
    have hr_dom_int : Integrable (fun ω ↦ 2 * ‖er t0 ω i‖ ^ 2 + 2 * Δt ^ 2 * (env_v i ω) ^ 2) μ :=
      ((hint_t0 i).1.const_mul 2).add (hv_int.const_mul (2 * Δt ^ 2))
    have hr_aem : AEStronglyMeasurable (fun ω ↦ (env_r i ω) ^ 2) μ :=
      (((her_t_meas t0 i).norm.aestronglyMeasurable).add (hm_env_v.const_mul Δt)).pow 2
    have hr_int : Integrable (fun ω ↦ (env_r i ω) ^ 2) μ := hr_dom_int.mono' hr_aem
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hr_ub ω)
    exact ⟨hv_int, hr_int⟩
  have ht_sq_int : ∀ t ∈ Icc t0 t1, ∀ i,
      Integrable (fun ω ↦ ‖er t ω i‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖ev t ω i‖ ^ 2) μ :=
    fun t ht i ↦
      ⟨(henv_sq_int i).2.mono' ((her_t_meas t i).norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hpath_env t ht i ω).2 2),
      (henv_sq_int i).1.mono' ((hev_t_meas t i).norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hpath_env t ht i ω).1 2)⟩
  have hcont_er_u : ∀ i, ContinuousOn (fun u ↦ ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) (Icc t0 t1) := fun i ↦
    MeasureTheory.continuousOn_of_dominated (bound := fun ω ↦ (env_r i ω) ^ 2)
      (fun u _ ↦ ((her_t_meas u i).norm.pow_const 2).aestronglyMeasurable)
      (fun u hu ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpath_env u hu i ω).2 2) (henv_sq_int i).2
      (Eventually.of_forall fun ω ↦ (((continuous_pow 2).comp continuous_norm).comp_continuousOn
        ((her_cont i ω).mono hsub_Icc)))
  have hcont_ev_u : ∀ i, ContinuousOn (fun u ↦ ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) (Icc t0 t1) := fun i ↦
    MeasureTheory.continuousOn_of_dominated (bound := fun ω ↦ (env_v i ω) ^ 2)
      (fun u _ ↦ ((hev_t_meas u i).norm.pow_const 2).aestronglyMeasurable)
      (fun u hu ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpath_env u hu i ω).1 2) (henv_sq_int i).1
      (Eventually.of_forall fun ω ↦ (((continuous_pow 2).comp continuous_norm).comp_continuousOn
        ((hev_cont i ω).mono hsub_Icc)))
  have hcont_g_u : ∀ i, ContinuousOn
      (fun u ↦ ∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ)
      (Icc t0 t1) := fun i ↦ by
    have hrm : Measurable (fun p : ℝ × Ω ↦ r p.1 p.2) := Measurable.of_eval hr_meas
    have hrtm : Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2) := Measurable.of_eval hrt_meas
    have hgm : Measurable (fun p : ℝ × Ω ↦
        ‖F i (r p.1 p.2) - F i (r_tilde p.1 p.2)‖ ^ 2 + γ ^ 2 * ‖ev p.1 p.2 i‖ ^ 2) :=
      ((((hF_cont i).measurable.comp hrm).sub
        ((hF_cont i).measurable.comp hrtm)).norm.pow_const 2).add
        (measurable_const.mul ((hev_meas i).norm.pow_const 2))
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun ω ↦ (2 * M_F) ^ 2 + γ ^ 2 * (env_v i ω) ^ 2)
      (fun u _ ↦ (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (fun u hu ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hf_le : ‖F i (r u ω) - F i (r_tilde u ω)‖ ≤ 2 * M_F := by
          linarith [(norm_sub_le (F i (r u ω)) (F i (r_tilde u ω))).trans
            (add_le_add (hF_bdd i (r u ω)) (hF_bdd i (r_tilde u ω)))]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf_le 2)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hpath_env u hu i ω).1 2) (sq_nonneg γ)))
      ((integrable_const _).add ((henv_sq_int i).1.const_mul (γ ^ 2)))
      (Eventually.of_forall fun ω ↦ by
        have hrc : ContinuousOn (fun u ↦ r u ω) (Icc t0 t1) :=
          (continuousOn_pi.mpr fun j ↦ hr_cont j ω).mono hsub_Icc
        have hrtc : ContinuousOn (fun u ↦ r_tilde u ω) (Icc t0 t1) :=
          (continuousOn_pi.mpr fun j ↦ hrt_cont j ω).mono hsub_Icc
        exact (((continuous_pow 2).comp continuous_norm).comp_continuousOn
          (((hF_cont i).comp_continuousOn hrc).sub
            ((hF_cont i).comp_continuousOn hrtc))).add
          ((continuousOn_const : ContinuousOn (fun _ ↦ γ ^ 2) _).mul
            (((continuous_pow 2).comp continuous_norm).comp_continuousOn
              ((hev_cont i ω).mono hsub_Icc))))
  exact ⟨env_v, fun u hu i ω ↦ (hpath_env u hu i ω).1, fun i ↦ (henv_sq_int i).1,
    ht_sq_int, hcont_er_u, hcont_ev_u, hcont_g_u⟩

private lemma langevin_rbe_step_component_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {tMD t0 t1 Δt m_min γ M_F Λ : ℝ} {m : Fin N → ℝ}
    (hm_pos : 0 < m_min) (hm_le : ∀ i, m_min ≤ m i) (hγ : 0 ≤ γ)
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hF_cont : ∀ i, Continuous (F i)) (hF_bdd : ∀ i x, ‖F i x‖ ≤ M_F)
    (hdt_pos : 0 < Δt) (hdt_le : Δt ≤ tMD) (ht_eq : t1 - t0 = Δt)
    (hsub_Icc : Icc t0 t1 ⊆ Icc 0 tMD)
    {r r_tilde er ev : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)}
    {Ξk : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    (hev_meas : ∀ i, Measurable (fun p : ℝ × Ω ↦ ev p.1 p.2 i))
    (hev_cont : ∀ i ω, ContinuousOn (fun t ↦ ev t ω i) (Icc 0 tMD))
    (hr_meas : ∀ j, Measurable (fun p : ℝ × Ω ↦ r p.1 p.2 j))
    (hrt_meas : ∀ j, Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2 j))
    (hr_cont : ∀ j ω, ContinuousOn (fun t ↦ r t ω j) (Icc 0 tMD))
    (hrt_cont : ∀ j ω, ContinuousOn (fun t ↦ r_tilde t ω j) (Icc 0 tMD))
    (hode : ∀ ⦃t : ℝ⦄, t ∈ Icc t0 t1 → ∀ i ω,
      er t ω i = er t0 ω i + (∫ u in t0..t, ev u ω i) ∧
      ev t ω i = (ev t0 ω i - ((t - t0) / m i) • Ξk i ω) +
        (1 / m i) • ∫ u in t0..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i))
    (hint_t0 : ∀ i, Integrable (fun ω ↦ ‖er t0 ω i‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖ev t0 ω i‖ ^ 2) μ)
    (hΞk : ∀ i, AEStronglyMeasurable (Ξk i) μ ∧
      Integrable (fun ω ↦ ‖Ξk i ω‖ ^ 2) μ ∧ (∫ ω, ‖Ξk i ω‖ ^ 2 ∂μ) ≤ Λ)
    (hOrth_k : ∀ i, (∫ ω, ⟪ev t0 ω i, Ξk i ω⟫ ∂μ) = 0)
    (env_v : Fin N → Ω → ℝ)
    (hpath_v : ∀ u ∈ Icc t0 t1, ∀ i ω, ‖ev u ω i‖ ≤ env_v i ω)
    (henv_v_int : ∀ i, Integrable (fun ω ↦ (env_v i ω) ^ 2) μ)
    (ht_sq_int : ∀ u ∈ Icc t0 t1, ∀ i,
      Integrable (fun ω ↦ ‖er u ω i‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖ev u ω i‖ ^ 2) μ)
    {t : ℝ} (ht : t ∈ Icc t0 t1) (i : Fin N) :
    ((∫ ω, ‖er t ω i‖ ^ 2 ∂μ) ≤
      (1 + Δt) * (∫ ω, ‖er t0 ω i‖ ^ 2 ∂μ) +
        (1 + tMD) * ∫ u in t0..t, (∫ ω, ‖ev u ω i‖ ^ 2 ∂μ)) ∧
    ((∫ ω, ‖ev t ω i‖ ^ 2 ∂μ) ≤
      (1 + Δt) * (∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) + ((1 + tMD) / m_min ^ 2) * Λ * Δt ^ 2 +
        ((1 + tMD) * (2 / m_min ^ 2)) *
          ∫ u in t0..t, (∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 +
            γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ)) := by
  have htMD : 0 < tMD := hdt_pos.trans_le hdt_le
  have ht_len : t - t0 ≤ Δt := by linarith [ht.2, ht_eq]
  have ht_nn : 0 ≤ t - t0 := sub_nonneg.mpr ht.1
  have _ : IsFiniteMeasure (volume.restrict (Set.uIoc t0 t)) :=
    isFiniteMeasure_restrict.mpr (by rw [Set.uIoc_of_le ht.1]; exact measure_Ioc_lt_top.ne)
  have hev_t0_meas : Measurable (fun ω ↦ ev t0 ω i) :=
    (hev_meas i).comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, ?_⟩
  · have hpt : ∀ ω, ‖er t ω i‖ ^ 2 ≤
        (1 + Δt) * ‖er t0 ω i‖ ^ 2 + (1 + Δt) * ∫ u in t0..t, ‖ev u ω i‖ ^ 2 := fun ω ↦ by
      rw [(hode ht i ω).1]
      have hy := norm_add_sq_le_one_add (er t0 ω i) (∫ u in t0..t, ev u ω i) hdt_pos
      have hcs := norm_intervalIntegral_sq_le ht.1
        ((hev_cont i ω).mono ((Icc_subset_Icc_right ht.2).trans hsub_Icc))
      have h_int_nn : 0 ≤ ∫ u in t0..t, ‖ev u ω i‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
      have hc : (1 + 1 / Δt) * (t - t0) ≤ 1 + Δt := by
        calc
          (1 + 1 / Δt) * (t - t0) ≤ (1 + 1 / Δt) * Δt :=
            mul_le_mul_of_nonneg_left ht_len (by positivity)
          _ = Δt + 1 := by field_simp [hdt_pos.ne']
          _ = 1 + Δt := add_comm _ _
      have hm1 : (1 + 1 / Δt) * ((t - t0) * ∫ u in t0..t, ‖ev u ω i‖ ^ 2) ≤
          (1 + Δt) * ∫ u in t0..t, ‖ev u ω i‖ ^ 2 :=
        calc
          (1 + 1 / Δt) * ((t - t0) * _) = ((1 + 1 / Δt) * (t - t0)) * _ := (mul_assoc _ _ _).symm
          _ ≤ (1 + Δt) * _ := mul_le_mul_of_nonneg_right hc h_int_nn
      exact hy.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans hm1))
    have hprod_int : Integrable (Function.uncurry fun u ω ↦ ‖ev u ω i‖ ^ 2)
        ((volume.restrict (Set.uIoc t0 t)).prod μ) := by
      have hm_p : Measurable (Function.uncurry fun u ω ↦ ‖ev u ω i‖ ^ 2) :=
        (hev_meas i).norm.pow_const 2
      rw [MeasureTheory.integrable_prod_iff hm_p.aestronglyMeasurable]
      have hae_u : ∀ᵐ u ∂volume.restrict (Set.uIoc t0 t), u ∈ Icc t0 t1 :=
        (ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ by
          rw [Set.uIoc_of_le ht.1] at hu; exact ⟨hu.1.le, hu.2.trans ht.2⟩
      refine ⟨hae_u.mono fun u hu ↦ (ht_sq_int u hu i).2, ?_⟩
      refine (integrable_const (∫ ω, (env_v i ω) ^ 2 ∂μ)).mono'
        (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hm_p.norm.aestronglyMeasurable)
        (hae_u.mono fun u hu ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (henv_v_int i) (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpath_v u hu i ω) 2
    have hswap := MeasureTheory.intervalIntegral_integral_swap hprod_int
    have hint_rhs : Integrable (fun ω ↦ ∫ u in t0..t, ‖ev u ω i‖ ^ 2) μ := by
      simpa only [intervalIntegral.integral_of_le ht.1, Set.uIoc_of_le ht.1,
        Function.uncurry_apply_pair] using hprod_int.integral_prod_right
    have h1c : Integrable (fun ω ↦ (1 + Δt) * ‖er t0 ω i‖ ^ 2) μ := (hint_t0 i).1.const_mul (1 + Δt)
    have h2c : Integrable (fun ω ↦ (1 + Δt) * ∫ u in t0..t, ‖ev u ω i‖ ^ 2) μ :=
      hint_rhs.const_mul (1 + Δt)
    have hmono := integral_mono (ht_sq_int t ht i).1
      (by simpa only [Pi.add_def] using h1c.add h2c) hpt
    rw [integral_add h1c h2c, integral_const_mul, integral_const_mul, ← hswap] at hmono
    have h_nonneg : 0 ≤ ∫ u in t0..t, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    exact hmono.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith [hdt_le]) h_nonneg))
  · have hmi_pos : 0 < m i := hm_pos.trans_le (hm_le i)
    have hinv_m2 : 1 / (m i) ^ 2 ≤ 1 / m_min ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le (hm_le i) 2)
    let A_fn : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦ ev t0 ω i - ((t - t0) / m i) • Ξk i ω
    let g_fn : ℝ → Ω → ℝ :=
      fun u ω ↦ ‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2
    have hpt : ∀ ω, ‖ev t ω i‖ ^ 2 ≤
        (1 + Δt) * ‖A_fn ω‖ ^ 2 +
          ((1 + Δt) * (2 / m_min ^ 2)) * ∫ u in t0..t, g_fn u ω := fun ω ↦ by
      rw [(hode ht i ω).2]
      change ‖A_fn ω + (1 / m i) •
        ∫ u in t0..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i)‖ ^ 2 ≤ _
      have hy := norm_add_sq_le_one_add (A_fn ω)
        ((1 / m i) • ∫ u in t0..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i)) hdt_pos
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hy
      have hr_c : ContinuousOn (fun u ↦ r u ω) (Icc t0 t) :=
        (continuousOn_pi.mpr fun j ↦ hr_cont j ω).mono
          ((Icc_subset_Icc_right ht.2).trans hsub_Icc)
      have hrt_c : ContinuousOn (fun u ↦ r_tilde u ω) (Icc t0 t) :=
        (continuousOn_pi.mpr fun j ↦ hrt_cont j ω).mono
          ((Icc_subset_Icc_right ht.2).trans hsub_Icc)
      have hdr_c : ContinuousOn
          (fun u ↦ F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i) (Icc t0 t) :=
        (((hF_cont i).comp_continuousOn hr_c).sub
          ((hF_cont i).comp_continuousOn hrt_c)).sub
          ((continuousOn_const : ContinuousOn (fun _ ↦ γ) _).smul
            ((hev_cont i ω).mono ((Icc_subset_Icc_right ht.2).trans hsub_Icc)))
      have hg_c : ContinuousOn (fun u ↦ g_fn u ω) (Icc t0 t) := by
        dsimp [g_fn]
        exact (((continuous_pow 2).comp continuous_norm).comp_continuousOn
          (((hF_cont i).comp_continuousOn hr_c).sub
            ((hF_cont i).comp_continuousOn hrt_c))).add
          ((continuousOn_const : ContinuousOn (fun _ ↦ γ ^ 2) _).mul
            (((continuous_pow 2).comp continuous_norm).comp_continuousOn
              ((hev_cont i ω).mono ((Icc_subset_Icc_right ht.2).trans hsub_Icc))))
      have hcs := norm_intervalIntegral_sq_le ht.1 hdr_c
      have hdr_le_2g : ∀ u ∈ Icc t0 t,
          ‖F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i‖ ^ 2 ≤ 2 * g_fn u ω := fun u _ ↦ by
        dsimp [g_fn]
        have h1 : ‖F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i‖ ≤
            ‖F i (r u ω) - F i (r_tilde u ω)‖ + γ * ‖ev u ω i‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hγ] using
            norm_sub_le (F i (r u ω) - F i (r_tilde u ω)) (γ • ev u ω i)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖F i (r u ω) - F i (r_tilde u ω)‖ - γ * ‖ev u ω i‖)]
      have hint_2g : (∫ u in t0..t, ‖F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i‖ ^ 2) ≤
          ∫ u in t0..t, 2 * g_fn u ω :=
        intervalIntegral.integral_mono_on ht.1
          ((((continuous_pow 2).comp continuous_norm).comp_continuousOn
            hdr_c).intervalIntegrable_of_Icc ht.1)
          ((hg_c.intervalIntegrable_of_Icc ht.1).const_mul 2) hdr_le_2g
      rw [intervalIntegral.integral_const_mul] at hint_2g
      have hc_m : (1 + 1 / Δt) * ((1 / m i) ^ 2 * ((t - t0) * (2 * ∫ u in t0..t, g_fn u ω))) ≤
          ((1 + Δt) * (2 / m_min ^ 2)) * ∫ u in t0..t, g_fn u ω := by
        have h_g_nn : 0 ≤ ∫ u in t0..t, g_fn u ω :=
          intervalIntegral.integral_nonneg ht.1 fun u _ ↦ by dsimp [g_fn]; positivity
        have hc1 : (1 + 1 / Δt) * (t - t0) ≤ 1 + Δt := by
          calc
            (1 + 1 / Δt) * (t - t0) ≤ (1 + 1 / Δt) * Δt :=
              mul_le_mul_of_nonneg_left ht_len (by positivity)
            _ = Δt + 1 := by field_simp [hdt_pos.ne']
            _ = 1 + Δt := add_comm _ _
        have hc2 : (1 / m i) ^ 2 ≤ 1 / m_min ^ 2 := by simpa only [div_pow, one_pow] using hinv_m2
        have hprod_c : ((1 + 1 / Δt) * (t - t0)) * (1 / m i) ^ 2 ≤ (1 + Δt) * (1 / m_min ^ 2) :=
          mul_le_mul hc1 hc2 (sq_nonneg _) (by positivity)
        calc
          (1 + 1 / Δt) * ((1 / m i) ^ 2 * ((t - t0) * (2 * ∫ u in t0..t, g_fn u ω)))
              = (((1 + 1 / Δt) * (t - t0)) * (1 / m i) ^ 2) *
                  (2 * ∫ u in t0..t, g_fn u ω) := by ring
          _ ≤ ((1 + Δt) * (1 / m_min ^ 2)) * (2 * ∫ u in t0..t, g_fn u ω) :=
                mul_le_mul_of_nonneg_right hprod_c (mul_nonneg zero_le_two h_g_nn)
          _ = _ := by ring
      have hcomb : (1 + 1 / Δt) * ((1 / m i) ^ 2 *
          ‖∫ u in t0..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i)‖ ^ 2) ≤
          ((1 + Δt) * (2 / m_min ^ 2)) * ∫ u in t0..t, g_fn u ω :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul_of_nonneg_left hint_2g ht_nn)) (sq_nonneg _))
          (by positivity)).trans hc_m
      exact hy.trans (add_le_add le_rfl hcomb)
    have hA_sq_eq : ∀ ω, ‖A_fn ω‖ ^ 2 = ‖ev t0 ω i‖ ^ 2 -
        2 * ((t - t0) / m i) * ⟪ev t0 ω i, Ξk i ω⟫ + ((t - t0) / m i) ^ 2 * ‖Ξk i ω‖ ^ 2 :=
      fun ω ↦ by
        dsimp [A_fn]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hin_int : Integrable (fun ω ↦ ⟪ev t0 ω i, Ξk i ω⟫) μ :=
      ((hint_t0 i).2.add (hΞk i).2.1).mono' (hev_t0_meas.aestronglyMeasurable.inner (hΞk i).1)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
          nlinarith [abs_real_inner_le_norm (ev t0 ω i) (Ξk i ω),
            sq_nonneg (‖ev t0 ω i‖ - ‖Ξk i ω‖)])
    have hA_int : Integrable (fun ω ↦ ‖A_fn ω‖ ^ 2) μ :=
      (((hint_t0 i).2.sub (hin_int.const_mul _)).add ((hΞk i).2.1.const_mul _)).congr
        (Eventually.of_forall fun ω ↦ (hA_sq_eq ω).symm)
    have hA_exp : (∫ ω, ‖A_fn ω‖ ^ 2 ∂μ) ≤
        (∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) + (Δt ^ 2 / m_min ^ 2) * Λ := by
      simp_rw [hA_sq_eq]
      have h1 : Integrable
          (fun ω ↦ ‖ev t0 ω i‖ ^ 2 - 2 * ((t - t0) / m i) * ⟪ev t0 ω i, Ξk i ω⟫) μ :=
        (hint_t0 i).2.sub (hin_int.const_mul _)
      have h2 : Integrable (fun ω ↦ ((t - t0) / m i) ^ 2 * ‖Ξk i ω‖ ^ 2) μ :=
        (hΞk i).2.1.const_mul _
      rw [integral_add h1 h2, integral_sub (hint_t0 i).2 (hin_int.const_mul _),
        integral_const_mul, integral_const_mul, hOrth_k i, mul_zero, sub_zero]
      have hcoef : ((t - t0) / m i) ^ 2 ≤ Δt ^ 2 / m_min ^ 2 := by
        simpa only [div_pow] using pow_le_pow_left₀ (div_nonneg ht_nn hmi_pos.le)
          (div_le_div₀ hdt_pos.le ht_len hm_pos (hm_le i)) 2
      exact add_le_add le_rfl (mul_le_mul hcoef (hΞk i).2.2
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    have hg_meas : Measurable (Function.uncurry g_fn) := by
      have hrm : Measurable (fun p : ℝ × Ω ↦ r p.1 p.2) := Measurable.of_eval hr_meas
      have hrtm : Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2) := Measurable.of_eval hrt_meas
      exact ((((hF_cont i).measurable.comp hrm).sub
        ((hF_cont i).measurable.comp hrtm)).norm.pow_const 2).add
        (measurable_const.mul ((hev_meas i).norm.pow_const 2))
    have hg_prod_int : Integrable (Function.uncurry g_fn)
        ((volume.restrict (Set.uIoc t0 t)).prod μ) := by
      rw [MeasureTheory.integrable_prod_iff hg_meas.aestronglyMeasurable]
      have hae_u : ∀ᵐ u ∂volume.restrict (Set.uIoc t0 t), u ∈ Icc t0 t1 :=
        (ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ by
          rw [Set.uIoc_of_le ht.1] at hu; exact ⟨hu.1.le, hu.2.trans ht.2⟩
      have hg_dom : Integrable (fun ω ↦ (2 * M_F) ^ 2 + γ ^ 2 * (env_v i ω) ^ 2) μ :=
        (integrable_const _).add ((henv_v_int i).const_mul (γ ^ 2))
      have hg_ub : ∀ u ∈ Icc t0 t1, ∀ ω,
          g_fn u ω ≤ (2 * M_F) ^ 2 + γ ^ 2 * (env_v i ω) ^ 2 := fun u hu ω ↦ by
        dsimp [g_fn]
        have hf_le : ‖F i (r u ω) - F i (r_tilde u ω)‖ ≤ 2 * M_F := by
          linarith [(norm_sub_le (F i (r u ω)) (F i (r_tilde u ω))).trans
            (add_le_add (hF_bdd i (r u ω)) (hF_bdd i (r_tilde u ω)))]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf_le 2)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hpath_v u hu i ω) 2) (sq_nonneg γ))
      refine ⟨hae_u.mono fun u hu ↦ hg_dom.mono'
        (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by dsimp [g_fn]; positivity)]
          exact hg_ub u hu ω), ?_⟩
      refine (integrable_const (∫ ω, ((2 * M_F) ^ 2 + γ ^ 2 * (env_v i ω) ^ 2) ∂μ)).mono'
        (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hg_meas.norm.aestronglyMeasurable)
        (hae_u.mono fun u hu ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hg_dom
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (by dsimp [g_fn]; positivity)]
          exact hg_ub u hu ω)
    have hswap_g := MeasureTheory.intervalIntegral_integral_swap hg_prod_int
    have hint_g_rhs : Integrable (fun ω ↦ ∫ u in t0..t, g_fn u ω) μ := by
      simpa only [intervalIntegral.integral_of_le ht.1, Set.uIoc_of_le ht.1,
        Function.uncurry_apply_pair] using hg_prod_int.integral_prod_right
    have hcA : Integrable (fun ω ↦ (1 + Δt) * ‖A_fn ω‖ ^ 2) μ := hA_int.const_mul _
    have hcg : Integrable (fun ω ↦ ((1 + Δt) * (2 / m_min ^ 2)) * ∫ u in t0..t, g_fn u ω) μ :=
      hint_g_rhs.const_mul _
    have hmono := integral_mono (ht_sq_int t ht i).2
      (by simpa only [Pi.add_def] using hcA.add hcg) hpt
    rw [integral_add hcA hcg, integral_const_mul, integral_const_mul, ← hswap_g] at hmono
    have hg_int_nn : 0 ≤ ∫ u in t0..t, ∫ ω, g_fn u ω ∂μ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ integral_nonneg fun _ ↦
        by dsimp [g_fn]; positivity
    have hΛ_nn : 0 ≤ Λ :=
      (integral_nonneg fun _ ↦ sq_nonneg _).trans (hΞk i).2.2
    have hc_noise_le : (1 + Δt) * ((Δt ^ 2 / m_min ^ 2) * Λ) ≤
        ((1 + tMD) / m_min ^ 2) * Λ * Δt ^ 2 := by
      have h1 : 1 + Δt ≤ 1 + tMD := by linarith [hdt_le]
      calc
        (1 + Δt) * ((Δt ^ 2 / m_min ^ 2) * Λ)
            = (1 + Δt) * ((1 / m_min ^ 2) * Λ * Δt ^ 2) := by ring
        _ ≤ (1 + tMD) * ((1 / m_min ^ 2) * Λ * Δt ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have hA_part : (1 + Δt) * (∫ ω, ‖A_fn ω‖ ^ 2 ∂μ) ≤
        (1 + Δt) * (∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) + ((1 + tMD) / m_min ^ 2) * Λ * Δt ^ 2 := by
      calc
        (1 + Δt) * (∫ ω, ‖A_fn ω‖ ^ 2 ∂μ)
            ≤ (1 + Δt) * ((∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) + (Δt ^ 2 / m_min ^ 2) * Λ) :=
              mul_le_mul_of_nonneg_left hA_exp (by positivity)
        _ = (1 + Δt) * (∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) +
              (1 + Δt) * ((Δt ^ 2 / m_min ^ 2) * Λ) := mul_add _ _ _
        _ ≤ (1 + Δt) * (∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) + ((1 + tMD) / m_min ^ 2) * Λ * Δt ^ 2 :=
              add_le_add le_rfl hc_noise_le
    have hg_part : ((1 + Δt) * (2 / m_min ^ 2)) * (∫ u in t0..t, ∫ ω, g_fn u ω ∂μ) ≤
        ((1 + tMD) * (2 / m_min ^ 2)) * ∫ u in t0..t, ∫ ω, g_fn u ω ∂μ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hdt_le]) (by positivity)) hg_int_nn
    simpa only [add_assoc] using hmono.trans (add_le_add hA_part hg_part)

private lemma langevin_rbe_step_energy_gronwall {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {tMD t0 t1 Δt m_min γ M_F L_F Λ : ℝ}
    (htMD : 0 < tMD) (hm_pos : 0 < m_min)
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hF_cont : ∀ i, Continuous (F i)) (hF_bdd : ∀ i x, ‖F i x‖ ≤ M_F)
    (hF_lip : ∀ x y, ∑ i, ‖F i x - F i y‖ ^ 2 ≤ L_F ^ 2 * ∑ i, ‖x i - y i‖ ^ 2)
    {r r_tilde er ev : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr_meas : ∀ j, Measurable (fun p : ℝ × Ω ↦ r p.1 p.2 j))
    (hrt_meas : ∀ j, Measurable (fun p : ℝ × Ω ↦ r_tilde p.1 p.2 j))
    (hint_t0 : ∀ i, Integrable (fun ω ↦ ‖er t0 ω i‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖ev t0 ω i‖ ^ 2) μ)
    (ht_sq_int : ∀ u ∈ Icc t0 t1, ∀ i,
      Integrable (fun ω ↦ ‖er u ω i‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖ev u ω i‖ ^ 2) μ)
    (hcont_er_u : ∀ i, ContinuousOn (fun u ↦ ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) (Icc t0 t1))
    (hcont_ev_u : ∀ i, ContinuousOn (fun u ↦ ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) (Icc t0 t1))
    (hcont_g_u : ∀ i, ContinuousOn
      (fun u ↦ ∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ)
      (Icc t0 t1))
    (her_er_eq : ∀ u ω i, er u ω i = r u ω i - r_tilde u ω i) {t : ℝ} (ht : t ∈ Icc t0 t1)
    (h_er_t : ∀ i, (∫ ω, ‖er t ω i‖ ^ 2 ∂μ) ≤ (1 + Δt) * (∫ ω, ‖er t0 ω i‖ ^ 2 ∂μ) +
      (1 + tMD) * ∫ u in t0..t, (∫ ω, ‖ev u ω i‖ ^ 2 ∂μ))
    (h_ev_t : ∀ i, (∫ ω, ‖ev t ω i‖ ^ 2 ∂μ) ≤
      (1 + Δt) * (∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) + ((1 + tMD) / m_min ^ 2) * Λ * Δt ^ 2 +
        ((1 + tMD) * (2 / m_min ^ 2)) * ∫ u in t0..t,
          (∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ)) :
    let E := fun u ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ
    let B_rate := (1 + tMD) * (1 + 2 * (L_F ^ 2 + γ ^ 2) / m_min ^ 2)
    let c_noise := (1 + tMD) / m_min ^ 2
    E t ≤ ((1 + Δt) * E t0 + c_noise * Λ * Δt ^ 2) + B_rate * ∫ u in t0..t, E u := by
  intro E B_rate c_noise
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_le : ∑ i : Fin N, ∫ ω, (‖er t ω i‖ ^ 2 + ‖ev t ω i‖ ^ 2) ∂μ ≤
      (1 + Δt) * (∑ i : Fin N, ∫ ω, (‖er t0 ω i‖ ^ 2 + ‖ev t0 ω i‖ ^ 2) ∂μ) +
        (N : ℝ) * (c_noise * Λ * Δt ^ 2) +
        B_rate * ∫ u in t0..t,
          (∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ) := by
    have hsplit_t : (∑ i : Fin N, ∫ ω, (‖er t ω i‖ ^ 2 + ‖ev t ω i‖ ^ 2) ∂μ) =
        (∑ i : Fin N, ∫ ω, ‖er t ω i‖ ^ 2 ∂μ) + ∑ i : Fin N, ∫ ω, ‖ev t ω i‖ ^ 2 ∂μ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ integral_add (ht_sq_int t ht i).1 (ht_sq_int t ht i).2
    have hsplit_t0 : (∑ i : Fin N, ∫ ω, (‖er t0 ω i‖ ^ 2 + ‖ev t0 ω i‖ ^ 2) ∂μ) =
        (∑ i : Fin N, ∫ ω, ‖er t0 ω i‖ ^ 2 ∂μ) + ∑ i : Fin N, ∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ integral_add (hint_t0 i).1 (hint_t0 i).2
    have hsum_er := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_er_t i
    have hsum_ev := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_ev_t i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_er
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ev
    rw [← intervalIntegral_sum _ fun i _ ↦
      ((hcont_ev_u i).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1] at hsum_er
    rw [← intervalIntegral_sum _ fun i _ ↦
      ((hcont_g_u i).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1] at hsum_ev
    have hpt_u : ∀ u ∈ Icc t0 t,
        (1 + tMD) * (∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) +
          ((1 + tMD) * (2 / m_min ^ 2)) *
            (∑ i : Fin N, ∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 +
              γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ) ≤
          B_rate * ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ := by
      intro u hu
      have hu_step : u ∈ Icc t0 t1 := ⟨hu.1, hu.2.trans ht.2⟩
      have hf_int_u : ∀ i, Integrable (fun ω ↦ ‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2) μ :=
        fun i ↦ by
          have hrm : Measurable (fun ω ↦ r u ω) :=
            Measurable.of_eval fun j ↦ (hr_meas j).comp (measurable_const.prodMk measurable_id)
          have hrtm : Measurable (fun ω ↦ r_tilde u ω) :=
            Measurable.of_eval fun j ↦ (hrt_meas j).comp (measurable_const.prodMk measurable_id)
          refine (integrable_const ((2 * M_F) ^ 2)).mono'
            ((((hF_cont i).measurable.comp hrm).sub
              ((hF_cont i).measurable.comp hrtm)).norm.pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have h1 : ‖F i (r u ω) - F i (r_tilde u ω)‖ ≤ 2 * M_F := by
                linarith [(norm_sub_le (F i (r u ω)) (F i (r_tilde u ω))).trans
                  (add_le_add (hF_bdd i (r u ω)) (hF_bdd i (r_tilde u ω)))]
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      have hlip_exp : (∑ i : Fin N, ∫ ω, ‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 ∂μ) ≤
          L_F ^ 2 * ∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hf_int_u i,
          ← integral_finsetSum _ fun i _ ↦ (ht_sq_int u hu_step i).1,
          ← integral_const_mul]
        refine integral_mono (integrable_finsetSum _ fun i _ ↦ hf_int_u i)
          ((integrable_finsetSum _ fun i _ ↦ (ht_sq_int u hu_step i).1).const_mul (L_F ^ 2))
          fun ω ↦ ?_
        simp_rw [her_er_eq u ω]
        exact hF_lip (r u ω) (r_tilde u ω)
      have hsplit_g_u : (∑ i : Fin N, ∫ ω, (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 +
          γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ) =
          (∑ i : Fin N, ∫ ω, ‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 ∂μ) +
            γ ^ 2 * ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_add (hf_int_u i) (((ht_sq_int u hu_step i).2).const_mul (γ ^ 2)),
          integral_const_mul]
      have hsplit_tot_u : (∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ) =
          (∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) + ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          integral_add (ht_sq_int u hu_step i).1 (ht_sq_int u hu_step i).2
      have hser_nn : 0 ≤ ∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hsev_nn : 0 ≤ ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      rw [hsplit_g_u, hsplit_tot_u]
      have h_extra : 0 ≤ ((1 + tMD) * (1 + 2 * γ ^ 2 / m_min ^ 2)) *
          (∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) +
          ((1 + tMD) * (2 * L_F ^ 2 / m_min ^ 2)) *
            (∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) :=
        add_nonneg (mul_nonneg (by positivity) hser_nn) (mul_nonneg (by positivity) hsev_nn)
      calc
        (1 + tMD) * (∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) +
            ((1 + tMD) * (2 / m_min ^ 2)) *
              ((∑ i : Fin N, ∫ ω, ‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 ∂μ) +
                γ ^ 2 * ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ)
            ≤ (1 + tMD) * (∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) +
                ((1 + tMD) * (2 / m_min ^ 2)) *
                  (L_F ^ 2 * (∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) +
                    γ ^ 2 * ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_left (add_le_add hlip_exp le_rfl) (by positivity))
        _ ≤ ((1 + tMD) * (∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) +
                ((1 + tMD) * (2 / m_min ^ 2)) *
                  (L_F ^ 2 * (∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) +
                    γ ^ 2 * ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ)) +
              (((1 + tMD) * (1 + 2 * γ ^ 2 / m_min ^ 2)) *
                  (∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) +
                ((1 + tMD) * (2 * L_F ^ 2 / m_min ^ 2)) *
                  (∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ)) :=
              le_add_of_nonneg_right h_extra
        _ = B_rate * ((∑ i : Fin N, ∫ ω, ‖er u ω i‖ ^ 2 ∂μ) +
              ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) := by
              dsimp [B_rate]; field_simp [hm_pos.ne']; ring
    have hi_lhs1 := (((continuousOn_sum (Finset.univ : Finset (Fin N)) fun i _ ↦ hcont_ev_u i).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1).const_mul (1 + tMD)
    have hi_lhs2 := (((continuousOn_sum (Finset.univ : Finset (Fin N)) fun i _ ↦ hcont_g_u i).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1).const_mul
        ((1 + tMD) * (2 / m_min ^ 2))
    have hcont_tot : ContinuousOn
        (fun u ↦ ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ) (Icc t0 t1) :=
      (continuousOn_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
        (hcont_er_u i).add (hcont_ev_u i)).congr fun u hu ↦
        Finset.sum_congr rfl fun i _ ↦ integral_add (ht_sq_int u hu i).1 (ht_sq_int u hu i).2
    have hi_rhs := ((hcont_tot.mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1).const_mul B_rate
    have hint_comb := intervalIntegral.integral_mono_on ht.1 (hi_lhs1.add hi_lhs2) hi_rhs hpt_u
    rw [intervalIntegral.integral_add hi_lhs1 hi_lhs2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_comb
    calc
      ∑ i : Fin N, ∫ ω, (‖er t ω i‖ ^ 2 + ‖ev t ω i‖ ^ 2) ∂μ
          = (∑ i : Fin N, ∫ ω, ‖er t ω i‖ ^ 2 ∂μ) +
              ∑ i : Fin N, ∫ ω, ‖ev t ω i‖ ^ 2 ∂μ := hsplit_t
      _ ≤ ((1 + Δt) * (∑ i : Fin N, ∫ ω, ‖er t0 ω i‖ ^ 2 ∂μ) +
            (1 + tMD) * ∫ u in t0..t, ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) +
          (((1 + Δt) * (∑ i : Fin N, ∫ ω, ‖ev t0 ω i‖ ^ 2 ∂μ) +
              (N : ℝ) * (c_noise * Λ * Δt ^ 2)) +
            ((1 + tMD) * (2 / m_min ^ 2)) * ∫ u in t0..t, ∑ i : Fin N, ∫ ω,
              (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ) :=
            add_le_add hsum_er hsum_ev
      _ = (1 + Δt) * (∑ i : Fin N, ∫ ω, (‖er t0 ω i‖ ^ 2 + ‖ev t0 ω i‖ ^ 2) ∂μ) +
          (N : ℝ) * (c_noise * Λ * Δt ^ 2) +
          ((1 + tMD) * (∫ u in t0..t, ∑ i : Fin N, ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ) +
            ((1 + tMD) * (2 / m_min ^ 2)) * ∫ u in t0..t, ∑ i : Fin N, ∫ ω,
              (‖F i (r u ω) - F i (r_tilde u ω)‖ ^ 2 + γ ^ 2 * ‖ev u ω i‖ ^ 2) ∂μ) := by
            rw [hsplit_t0]; ring
      _ ≤ (1 + Δt) * (∑ i : Fin N, ∫ ω, (‖er t0 ω i‖ ^ 2 + ‖ev t0 ω i‖ ^ 2) ∂μ) +
          (N : ℝ) * (c_noise * Λ * Δt ^ 2) +
          B_rate * ∫ u in t0..t, ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ :=
            add_le_add le_rfl hint_comb
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (N : ℝ))
  have hE_int : (1 / (N : ℝ)) * (∫ u in t0..t,
      ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ) = ∫ u in t0..t, E u := by
    rw [← intervalIntegral.integral_const_mul]
  have hN_cancel : (1 / (N : ℝ)) * ((N : ℝ) * (c_noise * Λ * Δt ^ 2)) = c_noise * Λ * Δt ^ 2 := by
    field_simp [hN_pos.ne']
  calc
    E t = (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, (‖er t ω i‖ ^ 2 + ‖ev t ω i‖ ^ 2) ∂μ := rfl
    _ ≤ (1 / (N : ℝ)) *
          ((1 + Δt) * (∑ i : Fin N, ∫ ω, (‖er t0 ω i‖ ^ 2 + ‖ev t0 ω i‖ ^ 2) ∂μ) +
            (N : ℝ) * (c_noise * Λ * Δt ^ 2) +
            B_rate * ∫ u in t0..t,
              ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ) := hmul
    _ = (1 + Δt) * E t0 +
          (1 / (N : ℝ)) * ((N : ℝ) * (c_noise * Λ * Δt ^ 2)) +
          B_rate * ((1 / (N : ℝ)) * ∫ u in t0..t,
            ∑ i : Fin N, ∫ ω, (‖er u ω i‖ ^ 2 + ‖ev u ω i‖ ^ 2) ∂μ) := by
          dsimp only [E]; ring
    _ = ((1 + Δt) * E t0 + c_noise * Λ * Δt ^ 2) + B_rate * ∫ u in t0..t, E u := by
          rw [hN_cancel, hE_int]

/-- **Theorem 2.4 (`\label{thm::2}`, Eq. `\eqref{eq::Convergence}`, `new.tex:455--460`)**:
If the forces $\bm{F}_i$ are bounded ($\|\bm{F}_i(\bm{x})\| \le M_F$) and Lipschitz
($\sum_{i=1}^N \|\bm{F}_i(\bm{x}) - \bm{F}_i(\bm{y})\|^2 \le L_F^2 \sum_{i=1}^N \|\bm{x}_i -
\bm{y}_i\|^2$), and on each time step $\Delta t = t_{\mathrm{MD}} / K$ the random batch force
fluctuation satisfies $\mathbb{E}[\bm{\Xi}_{k, i}] = \bm{0}$,
$\mathbb{E}[\|\bm{\Xi}_{k, i}\|^2] \le \Lambda$, and step-initial uncorrelation
$\mathbb{E}[\langle \bm{v}_i(t_k) - \widetilde{\bm{v}}_i(t_k), \bm{\Xi}_{k, i} \rangle] = 0$,
then there exists $C(t_{\mathrm{MD}}) > 0$ (depending only on $t_{\mathrm{MD}}, m_{\min}, \gamma,
L_F$, independent of $K, \Delta t, \Lambda, N, T$) such that
$\sup_{t \in [0, t_{\mathrm{MD}}]} \sqrt{\frac{1}{N} \sum_{i=1}^N \mathbb{E}[\|\bm{r}_i(t) -
\widetilde{\bm{r}}_i(t)\|^2 + \|\bm{v}_i(t) - \widetilde{\bm{v}}_i(t)\|^2]} \le
C(t_{\mathrm{MD}}) \sqrt{\Lambda \Delta t}$. -/
theorem thm_langevin_rbe_convergence {N : ℕ} (hN : 0 < N) {tMD : ℝ} (htMD : 0 < tMD)
    {m : Fin N → ℝ} {m_min : ℝ} (hm_pos : 0 < m_min) (hm_le : ∀ i, m_min ≤ m i)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    {M_F L_F : ℝ} (hF_bdd : ∀ i x, ‖F i x‖ ≤ M_F)
    (hF_lip : ∀ x y, ∑ i, ‖F i x - F i y‖ ^ 2 ≤ L_F ^ 2 * ∑ i, ‖x i - y i‖ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {kB T : ℝ} {K : ℕ} (_ : 1 ≤ K) {Λ : ℝ}
      {W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3)}
      {Ξ : Fin K → Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
      {r v r_tilde v_tilde : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)},
      let Δt := tMD / (K : ℝ)
      IsLangevinSolution tMD m γ kB T F W r v →
      IsRBELangevinSolution tMD K m γ kB T F W Ξ r v r_tilde v_tilde →
      (∀ k i, Integrable (Ξ k i) μ ∧ Integrable (fun ω ↦ ‖Ξ k i ω‖ ^ 2) μ ∧
        (∫ ω, Ξ k i ω ∂μ) = 0 ∧ (∫ ω, ‖Ξ k i ω‖ ^ 2 ∂μ) ≤ Λ) →
      (∀ (k : Fin K) (i : Fin N),
        (∫ ω, ⟪v ((k : ℝ) * Δt) ω i - v_tilde ((k : ℝ) * Δt) ω i, Ξ k i ω⟫ ∂μ) = 0) →
      (∀ t ∈ Icc 0 tMD,
        √((1 / (N : ℝ)) * ∑ i : Fin N,
          ∫ ω, (‖r t ω i - r_tilde t ω i‖ ^ 2 + ‖v t ω i - v_tilde t ω i‖ ^ 2) ∂μ) ≤
          C * √(Λ * Δt)) ∧
      sSup ((fun t ↦ √((1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, (‖r t ω i - r_tilde t ω i‖ ^ 2 + ‖v t ω i - v_tilde t ω i‖ ^ 2) ∂μ)) ''
          Icc 0 tMD) ≤ C * √(Λ * Δt) := by
  let B_rate : ℝ := (1 + tMD) * (1 + 2 * (L_F ^ 2 + γ ^ 2) / m_min ^ 2)
  let c_noise : ℝ := (1 + tMD) / m_min ^ 2
  let C_sq : ℝ :=
    c_noise * tMD * Real.exp (2 * B_rate * tMD) * (1 + Real.exp ((1 + B_rate) * tMD))
  have hC_sq_pos : 0 < C_sq := by dsimp [C_sq, c_noise, B_rate]; positivity
  have hF_cont : ∀ i, Continuous (F i) := continuous_of_lipschitz_force hN hF_lip
  refine ⟨√C_sq, Real.sqrt_pos.mpr hC_sq_pos, ?_⟩
  intro Ω mΩ μ hprob kB T K hK Λ W Ξ r v r_tilde v_tilde Δt hSol hRBE hΞ hOrth
  have hK_lt : 0 < K := (Nat.one_le_iff_ne_zero.mp hK).bot_lt
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_lt
  have hdt_pos : 0 < Δt := div_pos htMD hK_pos
  have hdt_le : Δt ≤ tMD := div_le_self htMD.le (by exact_mod_cast hK)
  have hΛ : 0 ≤ Λ :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hΞ ⟨0, hK_lt⟩ ⟨0, hN⟩).2.2.2
  let er : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3) := fun t ω i ↦ r t ω i - r_tilde t ω i
  let ev : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3) := fun t ω i ↦ v t ω i - v_tilde t ω i
  have her_meas : ∀ i, Measurable (fun p : ℝ × Ω ↦ er p.1 p.2 i) := fun i ↦
    (hSol.1 i).1.sub (hRBE.1 i).1
  have hev_meas : ∀ i, Measurable (fun p : ℝ × Ω ↦ ev p.1 p.2 i) := fun i ↦
    (hSol.1 i).2.sub (hRBE.1 i).2
  have her_t_meas : ∀ t i, Measurable (fun ω ↦ er t ω i) := fun t i ↦
    (her_meas i).comp (measurable_const.prodMk measurable_id)
  have her_cont : ∀ i ω, ContinuousOn (fun t ↦ er t ω i) (Icc 0 tMD) := fun i ω ↦
    (hSol.2.1 i ω).1.sub (hRBE.2.1 i ω).1
  have hev_cont : ∀ i ω, ContinuousOn (fun t ↦ ev t ω i) (Icc 0 tMD) := fun i ω ↦
    (hSol.2.1 i ω).2.sub (hRBE.2.1 i ω).2
  let tk : ℕ → ℝ := fun n ↦ (n : ℝ) * Δt
  have htk_mem : ∀ n ≤ K, tk n ∈ Icc 0 tMD := fun n hn ↦ by
    refine ⟨by dsimp [tk]; positivity, ?_⟩
    dsimp [tk, Δt]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt_pos.le).trans_eq
      (mul_div_cancel₀ tMD hK_pos.ne')
  let E : ℝ → ℝ := fun t ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, (‖er t ω i‖ ^ 2 + ‖ev t ω i‖ ^ 2) ∂μ
  have hgrid_ind : ∀ n ≤ K,
      (∀ i, Integrable (fun ω ↦ ‖er (tk n) ω i‖ ^ 2) μ ∧
        Integrable (fun ω ↦ ‖ev (tk n) ω i‖ ^ 2) μ) ∧
      E (tk n) ≤ (n : ℝ) * (c_noise * Real.exp (B_rate * tMD) * Λ * Δt ^ 2) *
        Real.exp ((1 + B_rate) * (n : ℝ) * Δt) ∧
      (∀ j < n, ∀ t ∈ Icc (tk j) (tk (j + 1)), E t ≤ C_sq * (Λ * Δt)) := by
    intro n hn
    induction n with
    | zero =>
        have h0 : ∀ ω i, er (tk 0) ω i = 0 ∧ ev (tk 0) ω i = 0 := fun ω i ↦ by
          dsimp [tk, er, ev]
          rw [Nat.cast_zero, zero_mul, (hRBE.2.2.1 ω i).1, (hRBE.2.2.1 ω i).2, sub_self, sub_self]
          exact ⟨rfl, rfl⟩
        have h0_er : ∀ i ω, er (tk 0) ω i = 0 := fun i ω ↦ (h0 ω i).1
        have h0_ev : ∀ i ω, ev (tk 0) ω i = 0 := fun i ω ↦ (h0 ω i).2
        refine ⟨fun i ↦ ?_, ?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
        · simp_rw [h0_er i, h0_ev i, norm_zero, zero_pow two_ne_zero]
          exact ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩
        · dsimp [E]
          simp_rw [h0_er, h0_ev, norm_zero, zero_pow two_ne_zero, add_zero, integral_zero,
            Finset.sum_const_zero, mul_zero, Nat.cast_zero, zero_mul]
          exact le_rfl
    | succ k ih =>
        have hk_lt : k < K := Nat.lt_of_succ_le hn
        let k_fin : Fin K := ⟨k, hk_lt⟩
        obtain ⟨hint_k, hEk, hprev⟩ := ih (Nat.le_of_lt hk_lt)
        have htk_eq : tk (k + 1) - tk k = Δt := by dsimp [tk]; push_cast; ring
        have htk_le : tk k ≤ tk (k + 1) := by linarith [htk_eq, hdt_pos]
        have hsub_Icc : Icc (tk k) (tk (k + 1)) ⊆ Icc 0 tMD :=
          Icc_subset_Icc (htk_mem k (Nat.le_of_lt hk_lt)).1 (htk_mem (k + 1) hk_lt).2
        have hode_k : ∀ ⦃t : ℝ⦄, t ∈ Icc (tk k) (tk (k + 1)) → ∀ i ω,
            er t ω i = er (tk k) ω i + (∫ u in tk k..t, ev u ω i) ∧
            ev t ω i = (ev (tk k) ω i - ((t - tk k) / m i) • Ξ k_fin i ω) +
              (1 / m i) • ∫ u in tk k..t, (F i (r u ω) - F i (r_tilde u ω) - γ • ev u ω i) := by
          intro t ht i ω
          have ht_step : t ∈ Icc ((k_fin : ℝ) * (tMD / (K : ℝ)))
              (((k_fin : ℕ) + 1 : ℝ) * (tMD / (K : ℝ))) := by
            simpa [k_fin, tk, Δt, Nat.cast_add, Nat.cast_one] using ht
          exact langevin_rbe_step_ode htMD hK hm_pos hm_le hF_cont hSol hRBE k_fin ht_step i ω
        obtain ⟨env_v, hpath_v, henv_v_int, ht_sq_int, hcont_er_u, hcont_ev_u, hcont_g_u⟩ :=
          langevin_rbe_step_envelopes hm_pos hm_le hγ hF_cont hF_bdd hdt_pos htk_eq hsub_Icc
            her_t_meas hev_meas her_cont hev_cont (fun j ↦ (hSol.1 j).1) (fun j ↦ (hRBE.1 j).1)
            (fun j ω ↦ (hSol.2.1 j ω).1) (fun j ω ↦ (hRBE.2.1 j ω).1) hode_k hint_k
            (fun i ↦ (hΞ k_fin i).1.aestronglyMeasurable) (fun i ↦ (hΞ k_fin i).2.1)
        have hE_cont_step : ContinuousOn E (Icc (tk k) (tk (k + 1))) := by
          have hcongr : EqOn E (fun u ↦ (1 / (N : ℝ)) *
              ∑ i : Fin N, ((∫ ω, ‖er u ω i‖ ^ 2 ∂μ) + ∫ ω, ‖ev u ω i‖ ^ 2 ∂μ))
              (Icc (tk k) (tk (k + 1))) := fun u hu ↦ by
            dsimp only [E]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦
              integral_add (ht_sq_int u hu i).1 (ht_sq_int u hu i).2
          exact ((continuousOn_const : ContinuousOn (fun _ ↦ 1 / (N : ℝ)) _).mul
            (continuousOn_sum _ fun i _ ↦ (hcont_er_u i).add (hcont_ev_u i))).congr hcongr
        have hE_step_gron : ∀ t ∈ Icc (tk k) (tk (k + 1)),
            E t ≤ ((1 + Δt) * E (tk k) + c_noise * Λ * Δt ^ 2) +
              B_rate * ∫ u in tk k..t, E u := by
          intro t ht
          have hcomp := fun i ↦ langevin_rbe_step_component_bounds hm_pos hm_le hγ hF_cont hF_bdd
            hdt_pos hdt_le htk_eq hsub_Icc hev_meas hev_cont (fun j ↦ (hSol.1 j).1)
            (fun j ↦ (hRBE.1 j).1) (fun j ω ↦ (hSol.2.1 j ω).1) (fun j ω ↦ (hRBE.2.1 j ω).1)
            hode_k hint_k (fun j ↦ ⟨(hΞ k_fin j).1.aestronglyMeasurable, (hΞ k_fin j).2.1,
              (hΞ k_fin j).2.2.2⟩) (fun j ↦ hOrth k_fin j) env_v hpath_v henv_v_int ht_sq_int ht i
          exact langevin_rbe_step_energy_gronwall hN htMD hm_pos hF_cont hF_bdd hF_lip
            (fun j ↦ (hSol.1 j).1) (fun j ↦ (hRBE.1 j).1) hint_k ht_sq_int hcont_er_u hcont_ev_u
            hcont_g_u (fun _ _ _ ↦ rfl) ht (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2)
        have hEk_nn : 0 ≤ E (tk k) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
            by positivity)
        have hB_nn : 0 ≤ B_rate := by dsimp [B_rate]; positivity
        have hc_nn : 0 ≤ c_noise := by dsimp [c_noise]; positivity
        have hE_gron := integral_gronwall_le htk_le hE_cont_step hB_nn hE_step_gron
        have hstep_res := discrete_continuous_gronwall_step htMD hdt_pos hdt_le hB_nn hc_nn hΛ
          (htk_mem k (Nat.le_of_lt hk_lt)).2 (htk_mem (k + 1) hn).2 hEk_nn hEk hE_gron
        refine ⟨fun i ↦ ht_sq_int (tk (k + 1)) ⟨htk_le, le_rfl⟩ i, hstep_res.1, ?_⟩
        intro j hj t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hprev j hlt t ht
        · exact hstep_res.2 t ht
  have hall_steps := (hgrid_ind K le_rfl).2.2
  have hpointwise : ∀ t ∈ Icc 0 tMD, √(E t) ≤ √C_sq * √(Λ * Δt) := by
    intro t ht
    obtain ⟨k, ht_k⟩ : ∃ k : Fin K, t ∈ Icc (tk k) (tk (k + 1)) := by
      by_cases ht_end : t = tMD
      · refine ⟨⟨K - 1, Nat.sub_lt hK_lt Nat.one_pos⟩, ?_⟩
        rw [ht_end]
        have hk1 : K - 1 + 1 = K := Nat.sub_add_cancel hK
        have htkK : tk K = tMD := by dsimp [tk, Δt]; exact mul_div_cancel₀ tMD hK_pos.ne'
        refine ⟨?_, by simp only [hk1, htkK, le_rfl]⟩
        have hle : ((K - 1 : ℕ) : ℝ) * Δt ≤ (K : ℝ) * Δt :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1)) hdt_pos.le
        simpa [tk, htkK] using hle
      · have ht_lt : t < tMD := lt_of_le_of_ne ht.2 ht_end
        let k0 : ℕ := ⌊t / Δt⌋₊
        have hk0_lt : k0 < K := by
          rw [Nat.floor_lt (div_nonneg ht.1 hdt_pos.le)]
          dsimp [Δt]
          rw [div_div_eq_mul_div, div_lt_iff₀ htMD]
          exact (mul_lt_mul_of_pos_right ht_lt hK_pos).trans_eq (mul_comm tMD (K : ℝ))
        refine ⟨⟨k0, hk0_lt⟩, ?_⟩
        dsimp [tk, k0]
        push_cast
        exact ⟨(le_div_iff₀ hdt_pos).mp (Nat.floor_le (div_nonneg ht.1 hdt_pos.le)),
          ((div_lt_iff₀ hdt_pos).mp (Nat.lt_floor_add_one (t / Δt))).le⟩
    have hEt : E t ≤ C_sq * (Λ * Δt) := hall_steps k.1 k.2 t ht_k
    rw [← Real.sqrt_mul hC_sq_pos.le]
    exact Real.sqrt_le_sqrt hEt
  exact ⟨hpointwise, csSup_le ((nonempty_Icc.mpr htMD.le).image _)
    (by rintro _ ⟨t, ht, rfl⟩; exact hpointwise t ht)⟩

end Papers.arxiv_2405_06333

end

end
