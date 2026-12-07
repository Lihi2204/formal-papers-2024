module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v2),
   https://arxiv.org/abs/2407.12225v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12225.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Incremental Contraction, Global ODE Well-Posedness, and Separation Strategy (`arXiv:2407.12225v2`)

Proves incremental contraction of deterministic Carathéodory trajectories under uniform Jacobian
matrix-measure bounds, global existence and uniqueness of `IsDetTrajectory` under piecewise-
continuous admissible inputs, and the Minkowski-sum separation strategy for `\delta`-probabilistic
reachable sets in Section III-B of Jafarpour, Liu, and Chen, *Probabilistic Reachability Analysis
of Stochastic Control Systems*, `arXiv:2407.12225v2`.

## Main declarations

* `Papers.arxiv_2407_12225.norm_sub_isDetTrajectory_le`: incremental contraction estimate
  `‖x₁ t - x₂ t‖ ≤ ‖x₁₀ - x₂₀‖ * exp (rateIntegral c t)`.
* `Papers.arxiv_2407_12225.existsUnique_isDetTrajectory_of_lipschitz`: global Carathéodory ODE
  well-posedness under local-in-time global spatial Lipschitz bounds.
* `Papers.arxiv_2407_12225.existsUnique_isDetTrajectory_of_matrixMeasure_le`: global Carathéodory
  ODE well-posedness under joint continuity of `f` and `D_x f` and an integrable Jacobian
  matrix-measure bound `\mu(D_x f(x, v, t)) \le c_t` (no global spatial Lipschitz hypothesis).
* `Papers.arxiv_2407_12225.existsUnique_isDetTrajectory_of_hasBoundedSystemRates`: specialization
  under `HasBoundedSystemRates`.
* `Papers.arxiv_2407_12225.prop_separation`: Minkowski-sum separation strategy producing a
  `\delta`-probabilistic reachable set
  `\overline{\mathcal{R}}_t \oplus \mathcal{B}^n(r_{\delta,t}, 0)` from any deterministic
  reachable-set over-approximation and stochastic deviation bound.

## Source correspondence

* `main.tex` (`arXiv:2407.12225v2`, Sections II–III):
  * `\eqref{eq:deterministic}`, `\eqref{eq:associate-deterministic}`,
    `\label{lemma: matrix measure}`:
    `norm_sub_isDetTrajectory_le`, `existsUnique_isDetTrajectory_of_lipschitz`,
    `existsUnique_isDetTrajectory_of_matrixMeasure_le`,
    `existsUnique_isDetTrajectory_of_hasBoundedSystemRates`.
  * `\label{prop: separation}`, `\eqref{eq:rdt}`: `prop_separation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

/-- Global Carathéodory ODE well-posedness under a local-in-time global spatial Lipschitz
condition and piecewise-continuous admissible inputs. -/
theorem existsUnique_isDetTrajectory_of_lipschitz {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hlip : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ t ≤ T, ∀ v ∈ 𝒰, LipschitzWith L (fun x ↦ f x v t))
    (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hu_pc : IsPiecewiseContinuous u) (hu_mem : ∀ τ, u τ ∈ 𝒰) :
    ∃! x, IsDetTrajectory f u x₀ x := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun r z ↦ f z (u r.toNNReal) r.toNNReal
  have hcar : ∀ N : ℕ, ∃ L : ℝ≥0, ODE.IsCaratheodoryLipschitzOn F 0 (N : ℝ) (fun _ ↦ (L : ℝ)) := by
    intro N
    obtain ⟨L, hL⟩ := hlip (N : ℝ≥0)
    refine ⟨L, Nat.cast_nonneg N, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ L.coe_nonneg, fun z ↦ ?_, ?_, ?_⟩
    · have hpair : AEStronglyMeasurable (fun r : ℝ ↦ (u r.toNNReal, r.toNNReal))
          (volume.restrict (Set.Icc 0 (N : ℝ))) :=
        (hu_pc.aestronglyMeasurable_real_Icc (N : ℝ≥0)).prodMk
          continuous_real_toNNReal.aestronglyMeasurable
      have hc : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦ f z q.1 q.2) :=
        hf_cont.comp (continuous_const.prodMk continuous_id)
      exact hc.comp_aestronglyMeasurable hpair
    · obtain ⟨M_u, hM_u⟩ := (isPiecewiseContinuous_iff.mp hu_pc (N : ℝ≥0)).2
      let K_u : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall 0 (max M_u 0)
      have hK_cpt : IsCompact (K_u ×ˢ Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (max M_u 0)).prod isCompact_Icc
      have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦ f 0 q.1 q.2) :=
        hf_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hc0.continuousOn
      have hmeas0 : AEStronglyMeasurable (fun r : ℝ ↦ F r 0)
          (volume.restrict (Set.Icc 0 (N : ℝ))) := by
        have hpair : AEStronglyMeasurable (fun r : ℝ ↦ (u r.toNNReal, r.toNNReal))
            (volume.restrict (Set.Icc 0 (N : ℝ))) :=
          (hu_pc.aestronglyMeasurable_real_Icc (N : ℝ≥0)).prodMk
            continuous_real_toNNReal.aestronglyMeasurable
        exact hc0.comp_aestronglyMeasurable hpair
      refine (integrableOn_const (C := max M₀ 0) (hs := measure_Icc_lt_top.ne)).mono' hmeas0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hu_mem_K : u r.toNNReal ∈ K_u := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hM_u ⟨r.toNNReal, ⟨zero_le, hrN⟩, rfl⟩).trans (le_max_left M_u 0)
      exact (hM₀ (u r.toNNReal, r.toNNReal) ⟨hu_mem_K, zero_le, hrN⟩).trans (le_max_left M₀ 0)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr x y
      have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hr.2
      simpa only [F, dist_eq_norm] using
        (hL r.toNNReal hrN (u r.toNNReal) (hu_mem r.toNNReal)).dist_le_mul x y
  choose L hLcar using hcar
  let xN : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun N ↦ (hLcar N).forwardSol x₀
  have hagree : ∀ {M N : ℕ}, M ≤ N → ∀ r ∈ Set.Icc (0 : ℝ) (M : ℝ), xN N r = xN M r := by
    intro M N hMN r hr
    have hsub : Set.Icc (0 : ℝ) (M : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast hMN)
    exact (hLcar M).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hLcar N).continuousOn_forwardSol x₀ |>.mono hsub)
      (fun τ hτ ↦ (hLcar N).forwardSol_eq_add_intervalIntegral x₀ τ (hsub hτ)) hr
  let x : ℝ≥0 → EuclideanSpace ℝ (Fin n) := fun t ↦ xN (⌈(t : ℝ)⌉₊ + 1) (t : ℝ)
  have hx_eq : ∀ N : ℕ, ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) → x t = xN N (t : ℝ) := by
    intro N t ht
    let M : ℕ := ⌈(t : ℝ)⌉₊ + 1
    have htM : (t : ℝ) ≤ (M : ℝ) := (Nat.le_ceil (t : ℝ)).trans (by norm_cast; omega)
    have htN : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht
    rcases le_total M N with hMN | hNM
    · exact (hagree hMN (t : ℝ) ⟨t.coe_nonneg, htM⟩).symm
    · exact hagree hNM (t : ℝ) ⟨t.coe_nonneg, htN⟩
  have hx_det : IsDetTrajectory f u x₀ x := by
    have hx0 : x 0 = x₀ := by
      rw [hx_eq 0 0 zero_le]
      exact (hLcar 0).forwardSol_initial x₀
    have hx_cont : Continuous x := by
      rw [continuous_iff_continuousAt]
      intro t
      let N : ℕ := ⌈(t : ℝ)⌉₊ + 1
      have ht_lt : t < (N : ℝ≥0) := by
        have h1 : (t : ℝ) < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil (t : ℝ)) (by norm_cast; omega)
        exact_mod_cast h1
      have hsub : Set.Iio (N : ℝ≥0) ⊆ Set.Iic (N : ℝ≥0) := fun _ hs ↦ le_of_lt hs
      have hcont_N : ContinuousOn (fun s : ℝ≥0 ↦ xN N (s : ℝ)) (Set.Iic (N : ℝ≥0)) :=
        ((hLcar N).continuousOn_forwardSol x₀).comp NNReal.continuous_coe.continuousOn
          fun s hs ↦ ⟨s.coe_nonneg, by exact_mod_cast hs⟩
      have hev : x =ᶠ[𝓝 t] fun s : ℝ≥0 ↦ xN N (s : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds ht_lt) fun s (hs : s < (N : ℝ≥0)) ↦
          hx_eq N s (le_of_lt hs)
      exact ((hcont_N.mono hsub).continuousAt (Iio_mem_nhds ht_lt)).congr hev.symm
    have hx_int : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume := by
      intro T
      obtain ⟨N, hTN⟩ := exists_nat_ge T
      rw [integrableOn_Iic_nnvolume_iff_Icc_volume T]
      have hTN_r : (T : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTN
      have hcomp := (hLcar N).integrableOn_comp ((hLcar N).continuousOn_forwardSol x₀)
      refine (hcomp.mono_set (Set.Icc_subset_Icc_right hTN_r)).congr_fun (fun r hr ↦ ?_)
        measurableSet_Icc
      have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hTN_r)
      dsimp only [F]
      rw [hx_eq N r.toNNReal hrN, Real.coe_toNNReal r hr.1]
    rw [isDetTrajectory_iff]
    refine ⟨hx0, hx_cont, hx_int, fun t ↦ ?_⟩
    obtain ⟨N, htN⟩ := exists_nat_ge t
    have htN_r : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
    rw [setIntegral_Iic_nnvolume_eq_intervalIntegral, hx_eq N t htN]
    dsimp only [xN]
    rw [(hLcar N).forwardSol_eq_add_intervalIntegral x₀ (t : ℝ) ⟨t.coe_nonneg, htN_r⟩]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le t.coe_nonneg] at hr
    have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans htN_r)
    simp only [F, hx_eq N r.toNNReal hrN, Real.coe_toNNReal r hr.1.le, xN]
  refine ⟨x, hx_det, fun y hy ↦ funext fun t ↦ ?_⟩
  obtain ⟨N, htN⟩ := exists_nat_ge t
  have htN_r : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
  have hy_cont : ContinuousOn (fun r : ℝ ↦ y r.toNNReal) (Set.Icc 0 (N : ℝ)) :=
    (hy.continuous.comp continuous_real_toNNReal).continuousOn
  have hy_eq : ∀ r ∈ Set.Icc (0 : ℝ) (N : ℝ),
      y r.toNNReal = x₀ + ∫ s in (0 : ℝ)..r, F s (y s.toNNReal) := fun r hr ↦ by
    simpa only [F, Real.coe_toNNReal r hr.1] using hy.eq_add_intervalIntegral r.toNNReal
  have heq := (hLcar N).eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont hy_eq
    ⟨t.coe_nonneg, htN_r⟩
  simpa only [Real.toNNReal_coe, hx_eq N t htN, xN] using heq

private lemma mul_exp_le_of_ae_deriv_le_Icc {v q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv_ac : AbsolutelyContinuousOnInterval v a b) (hq : IntervalIntegrable q volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ v s → deriv v s + q s * v s ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : v t * Real.exp (∫ s in a..t, q s) ≤ v a := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, q τ
  let Φ : ℝ → ℝ := fun r ↦ v r * Real.exp (K r)
  have hv_t : AbsolutelyContinuousOnInterval v a t := hv_ac.mono hsub
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t := hv_t.mul
    (((hq.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mono hsub)
  have hd_np : ∀ᵐ s ∂volume.restrict (Set.Icc a t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd, hv_t.ae_differentiableAt,
      hq.ae_hasDerivAt_integral] with s hsd hsv hsK hst
    have hsb : s ∈ Set.Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hsv_d : DifferentiableAt ℝ v s := hsv (uIcc_of_le ht.1 ▸ hst)
    have hdΦ : HasDerivAt Φ ((deriv v s + q s * v s) * Real.exp (K s)) s :=
      (hsv_d.hasDerivAt.mul (hsK (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).exp).congr_deriv (by ring)
    rw [hdΦ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hsd hsb hsv_d) (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_np
  linarith [show Φ a = v a by simp [Φ, K]]

private lemma norm_sq_le_mul_exp_of_ac_ae_inner_le {n : ℕ} {Δ Δ' : ℝ → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 b)
    (hΔ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 b), HasDerivAt Δ (Δ' s) s)
    (hq : IntegrableOn q (Set.Icc 0 b) volume)
    (hinner : ∀ᵐ s ∂volume.restrict (Set.Icc 0 b), ⟪Δ s, Δ' s⟫_ℝ ≤ q s * ‖Δ s‖ ^ 2) :
    ∀ t ∈ Set.Icc 0 b, ‖Δ t‖ ^ 2 ≤ ‖Δ 0‖ ^ 2 * Real.exp (2 * ∫ s in (0 : ℝ)..t, q s) := by
  intro t ht
  have hv_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ ‖Δ r‖ ^ 2) 0 b := by
    have h1 := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hΔ_ac
    exact (h1.mul h1).congr fun r _ ↦ (sq ‖Δ r‖).symm
  have hq_iv : IntervalIntegrable (fun s ↦ -(2 * q s)) volume 0 b :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hq).const_mul 2 |>.neg
  have hle := mul_exp_le_of_ae_deriv_le_Icc hb hv_ac hq_iv (by
    filter_upwards [hΔ_deriv, hinner] with s hs_d hs_in _
    have hnorm_sq_d : HasDerivAt (fun r : ℝ ↦ ‖Δ r‖ ^ 2) (2 * ⟪Δ s, Δ' s⟫_ℝ) s := by
      have h1 := hs_d.inner ℝ hs_d
      have h2 : (fun r : ℝ ↦ ⟪Δ r, Δ r⟫_ℝ) = fun r : ℝ ↦ ‖Δ r‖ ^ 2 := by
        ext r; exact real_inner_self_eq_norm_sq (Δ r)
      have hderiv_eq : ⟪Δ s, Δ' s⟫_ℝ + ⟪Δ' s, Δ s⟫_ℝ = 2 * ⟪Δ s, Δ' s⟫_ℝ := by
        rw [real_inner_comm (Δ s) (Δ' s), two_mul]
      rw [h2] at h1
      exact h1.congr_deriv hderiv_eq
    rw [hnorm_sq_d.deriv]
    linarith) ht
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (2 * ∫ s in (0 : ℝ)..t, q s))
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- Incremental deterministic contraction bound: under a uniform Jacobian matrix-measure bound
`\mu(D_x f(x, v, t)) \le c_t` on `𝒰`, any two deterministic trajectories `x₁, x₂` driven by the
same admissible input `u : ℝ≥0 → 𝒰` satisfy
`‖x₁ t - x₂ t‖ ≤ ‖x₁₀ - x₂₀‖ * exp (rateIntegral c t)`. -/
theorem norm_sub_isDetTrajectory_le {n p : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c : ℝ≥0 → ℝ}
    (hf_diff : ∀ x, ∀ v ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z v t) x)
    (hc_int : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hmu : ∀ t : ℝ≥0, ∀ v ∈ 𝒰, ∀ x, matrixMeasure (jacobianMatrix (fun z ↦ f z v t) x) ≤ c t)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)} {x₁ x₂ : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsDetTrajectory f u x₁₀ x₁) (hx₂ : IsDetTrajectory f u x₂₀ x₂) (t : ℝ≥0) :
    ‖x₁ t - x₂ t‖ ≤ ‖x₁₀ - x₂₀‖ * Real.exp (rateIntegral c t) := by
  obtain ⟨h1_ac, h1_d⟩ := hx₁.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  obtain ⟨h2_ac, h2_d⟩ := hx₂.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  have hΔ_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ x₁ r.toNNReal - x₂ r.toNNReal)
      0 (t : ℝ) := h1_ac.sub h2_ac
  have hΔ_d : ∀ᵐ r ∂volume.restrict (Set.Icc 0 (t : ℝ)),
      HasDerivAt (fun s : ℝ ↦ x₁ s.toNNReal - x₂ s.toNNReal)
        (f (x₁ r.toNNReal) (u r.toNNReal) r.toNNReal -
          f (x₂ r.toNNReal) (u r.toNNReal) r.toNNReal) r := by
    filter_upwards [h1_d, h2_d] with r hr1 hr2
    exact hr1.sub hr2
  have hc_real : IntegrableOn (fun r : ℝ ↦ c r.toNNReal) (Set.Icc 0 (t : ℝ)) volume :=
    (integrableOn_Iic_nnvolume_iff_Icc_volume t).mp (hc_int t)
  have hinner : ∀ᵐ r ∂volume.restrict (Set.Icc 0 (t : ℝ)),
      ⟪x₁ r.toNNReal - x₂ r.toNNReal,
        f (x₁ r.toNNReal) (u r.toNNReal) r.toNNReal -
          f (x₂ r.toNNReal) (u r.toNNReal) r.toNNReal⟫_ℝ ≤
        c r.toNNReal * ‖x₁ r.toNNReal - x₂ r.toNNReal‖ ^ 2 := by
    refine Eventually.of_forall fun r ↦ ?_
    exact (lemma_matrix_measure (fun z v hv ↦ hf_diff z v hv r.toNNReal)).mp
      (fun z v hv ↦ hmu r.toNNReal v hv z)
      (x₁ r.toNNReal) (x₂ r.toNNReal) (u r.toNNReal) (hu_mem r.toNNReal)
  have hsq := norm_sq_le_mul_exp_of_ac_ae_inner_le t.coe_nonneg hΔ_ac hΔ_d hc_real hinner
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, hx₁.init_eq, hx₂.init_eq] at hsq
  have hrate : (∫ r in (0 : ℝ)..(t : ℝ), c r.toNNReal) = rateIntegral c t := by
    rw [rateIntegral_def, setIntegral_Iic_nnvolume_eq_intervalIntegral]
  rw [hrate, show Real.exp (2 * rateIntegral c t) = (Real.exp (rateIntegral c t)) ^ 2 by
    rw [← Real.exp_nat_mul]; simp] at hsq
  rw [← mul_pow] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at hsqrt

/-- Global Carathéodory ODE well-posedness under joint continuity of `f` and `D_x f` and an
integrable uniform Jacobian matrix-measure bound `\mu(D_x f(x, v, t)) \le c_t`. -/
theorem existsUnique_isDetTrajectory_of_matrixMeasure_le {n p : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c : ℝ≥0 → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_diff : ∀ x, ∀ v ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z v t) x)
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hc_int : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hmu : ∀ t : ℝ≥0, ∀ v ∈ 𝒰, ∀ x, matrixMeasure (jacobianMatrix (fun z ↦ f z v t) x) ≤ c t)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hu_pc : IsPiecewiseContinuous u) (hu_mem : ∀ τ, u τ ∈ 𝒰) :
    ∃! x, IsDetTrajectory f u x₀ x := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun r z ↦ f z (u r.toNNReal) r.toNNReal
  have hlocal : ∀ N : ℕ, ∃ y : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn y (Set.Icc 0 (N : ℝ)) ∧
        IntegrableOn (fun s ↦ F s (y s)) (Set.Icc 0 (N : ℝ)) volume ∧
        ∀ r ∈ Set.Icc (0 : ℝ) (N : ℝ), y r = x₀ + ∫ s in (0 : ℝ)..r, F s (y s) := by
    intro N
    obtain ⟨M_u, hM_u⟩ := (isPiecewiseContinuous_iff.mp hu_pc (N : ℝ≥0)).2
    let K_u : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall 0 (max M_u 0)
    have hK_u_cpt : IsCompact (K_u ×ˢ Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (max M_u 0)).prod isCompact_Icc
    have hc_x₀ : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦ f x₀ q.1 q.2) :=
      hf_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M₀, hM₀⟩ := hK_u_cpt.exists_bound_of_continuousOn hc_x₀.continuousOn
    let B₀ : ℝ := max M₀ 0
    have hc_real : IntegrableOn (fun r : ℝ ↦ c r.toNNReal) (Set.Icc 0 (N : ℝ)) volume :=
      (integrableOn_Iic_nnvolume_iff_Icc_volume (N : ℝ≥0)).mp (hc_int (N : ℝ≥0))
    let q : ℝ → ℝ := fun r ↦ 2 * |c r.toNNReal| + 1
    have hq_int : IntegrableOn q (Set.Icc 0 (N : ℝ)) volume :=
      (hc_real.norm.const_mul 2).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    let C_N : ℝ := (N : ℝ) * B₀ ^ 2
    let R : ℝ := Real.sqrt (C_N * Real.exp (∫ s in (0 : ℝ)..(N : ℝ), q s)) + 1
    have hR_pos : 0 < R := by positivity
    let ret : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      TauCeti.centeredRadialRetraction x₀ R
    let F_ret : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun r z ↦ f (ret z) (u r.toNNReal) r.toNNReal
    have hK_all_cpt : IsCompact (Metric.closedBall x₀ R ×ˢ K_u ×ˢ Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :=
      (isCompact_closedBall x₀ R).prod hK_u_cpt
    obtain ⟨L_raw, hL_raw⟩ := hK_all_cpt.exists_bound_of_continuousOn hf_fderiv_cont.continuousOn
    let L₀ : ℝ≥0 := (max L_raw 0).toNNReal
    have hL₀_ge : ∀ z ∈ Metric.closedBall x₀ R, ∀ v ∈ K_u, ∀ s ∈ Set.Icc (0 : ℝ≥0) (N : ℝ≥0),
        ‖fderiv ℝ (fun w ↦ f w v s) z‖ ≤ (L₀ : ℝ) := fun z hz v hv s hs ↦ by
      have h1 := hL_raw (z, v, s) ⟨hz, hv, hs⟩
      rw [Real.coe_toNNReal _ (le_max_right L_raw 0)]
      exact h1.trans (le_max_left L_raw 0)
    have hF_ret_car :
        ODE.IsCaratheodoryLipschitzOn F_ret 0 (N : ℝ) (fun _ ↦ ((L₀ * 2 : ℝ≥0) : ℝ)) := by
      refine ⟨Nat.cast_nonneg N, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _, fun z ↦ ?_, ?_, ?_⟩
      · have hpair : AEStronglyMeasurable (fun r : ℝ ↦ (u r.toNNReal, r.toNNReal))
            (volume.restrict (Set.Icc 0 (N : ℝ))) :=
          (hu_pc.aestronglyMeasurable_real_Icc (N : ℝ≥0)).prodMk
            continuous_real_toNNReal.aestronglyMeasurable
        have hc : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦ f (ret z) q.1 q.2) :=
          hf_cont.comp (continuous_const.prodMk continuous_id)
        exact hc.comp_aestronglyMeasurable hpair
      · have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦ f (ret 0) q.1 q.2) :=
          hf_cont.comp (continuous_const.prodMk continuous_id)
        obtain ⟨M_ret0, hM_ret0⟩ := hK_u_cpt.exists_bound_of_continuousOn hc0.continuousOn
        have hmeas0 : AEStronglyMeasurable (fun r : ℝ ↦ F_ret r 0)
            (volume.restrict (Set.Icc 0 (N : ℝ))) := by
          have hpair : AEStronglyMeasurable (fun r : ℝ ↦ (u r.toNNReal, r.toNNReal))
              (volume.restrict (Set.Icc 0 (N : ℝ))) :=
            (hu_pc.aestronglyMeasurable_real_Icc (N : ℝ≥0)).prodMk
              continuous_real_toNNReal.aestronglyMeasurable
          exact hc0.comp_aestronglyMeasurable hpair
        refine (integrableOn_const (C := max M_ret0 0) (hs := measure_Icc_lt_top.ne)).mono'
          hmeas0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hu_K : u r.toNNReal ∈ K_u := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hM_u ⟨r.toNNReal, ⟨zero_le, hrN⟩, rfl⟩).trans (le_max_left M_u 0)
        exact (hM_ret0 (u r.toNNReal, r.toNNReal) ⟨hu_K, zero_le, hrN⟩).trans
          (le_max_left M_ret0 0)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr x y
        have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hu_K : u r.toNNReal ∈ K_u := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hM_u ⟨r.toNNReal, ⟨zero_le, hrN⟩, rfl⟩).trans (le_max_left M_u 0)
        have hlip_ball : LipschitzOnWith L₀ (fun z ↦ f z (u r.toNNReal) r.toNNReal)
            (Metric.closedBall x₀ R) :=
          (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
            (fun z _ ↦ hf_diff z (u r.toNNReal) (hu_mem r.toNNReal) r.toNNReal)
            (fun z hz ↦ by
              exact_mod_cast hL₀_ge z hz (u r.toNNReal) hu_K r.toNNReal ⟨zero_le, hrN⟩)
        have hlip_ret := hlip_ball.comp_centeredRadialRetraction hR_pos.le
        simpa only [F_ret, Function.comp_apply, dist_eq_norm] using hlip_ret.dist_le_mul x y
    let y : ℝ → EuclideanSpace ℝ (Fin n) := hF_ret_car.forwardSol x₀
    have hy_cont : ContinuousOn y (Set.Icc 0 (N : ℝ)) := hF_ret_car.continuousOn_forwardSol x₀
    have hy_ac : AbsolutelyContinuousOnInterval y 0 (N : ℝ) :=
      hF_ret_car.absolutelyContinuousOnInterval_forwardSol x₀
    have hy_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (N : ℝ)),
        HasDerivAt y (F_ret s (y s)) s := hF_ret_car.ae_hasDerivAt_forwardSol x₀
    have hy_init : y 0 = x₀ := hF_ret_car.forwardSol_initial x₀
    have hinner_ret : ∀ (r : ℝ), r ∈ Set.Icc (0 : ℝ) (N : ℝ) →
        ∀ z : EuclideanSpace ℝ (Fin n),
        ⟪z - x₀, F_ret r z - f x₀ (u r.toNNReal) r.toNNReal⟫_ℝ ≤
          |c r.toNNReal| * ‖z - x₀‖ ^ 2 := by
      intro r _ z
      have hquad := (lemma_matrix_measure (fun w v hv ↦ hf_diff w v hv r.toNNReal)).mp
        (fun w v hv ↦ hmu r.toNNReal v hv w) (ret z) x₀ (u r.toNNReal) (hu_mem r.toNNReal)
      by_cases hz : z ∈ Metric.closedBall x₀ R
      · have hret_eq : ret z = z := TauCeti.centeredRadialRetraction_of_mem_closedBall hz
        rw [hret_eq] at hquad
        change ⟪z - x₀, f (ret z) (u r.toNNReal) r.toNNReal - f x₀ (u r.toNNReal) r.toNNReal⟫_ℝ ≤ _
        rw [hret_eq]
        exact hquad.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      · have hdist_gt : R < dist z x₀ := not_le.mp hz
        have hdist_pos : 0 < ‖z - x₀‖ := by rw [← dist_eq_norm]; exact hR_pos.trans hdist_gt
        let α : ℝ := R / ‖z - x₀‖
        have hα_pos : 0 < α := div_pos hR_pos hdist_pos
        have hα_le : α ≤ 1 := (div_le_one hdist_pos).mpr
          (by rw [← dist_eq_norm]; exact hdist_gt.le)
        have hret_sub : ret z - x₀ = α • (z - x₀) := by
          have h1 := TauCeti.centeredRadialRetraction_of_le_dist (x₀ := x₀) (r := R) (x := z)
            hdist_gt.le
          rw [dist_eq_norm] at h1
          change ret z - x₀ = α • (z - x₀)
          rw [show ret z = x₀ + α • (z - x₀) from h1]
          abel
        have hscale : z - x₀ = α⁻¹ • (ret z - x₀) := by
          rw [hret_sub, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
        have hnorm_ret : ‖ret z - x₀‖ ^ 2 = α ^ 2 * ‖z - x₀‖ ^ 2 := by
          rw [hret_sub, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
        calc ⟪z - x₀, F_ret r z - f x₀ (u r.toNNReal) r.toNNReal⟫_ℝ
          _ = α⁻¹ * ⟪ret z - x₀,
                f (ret z) (u r.toNNReal) r.toNNReal - f x₀ (u r.toNNReal) r.toNNReal⟫_ℝ := by
              change ⟪z - x₀,
                f (ret z) (u r.toNNReal) r.toNNReal - f x₀ (u r.toNNReal) r.toNNReal⟫_ℝ = _
              rw [hscale, real_inner_smul_left]
          _ ≤ α⁻¹ * (c r.toNNReal * ‖ret z - x₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr hα_pos.le)
          _ = α⁻¹ * (c r.toNNReal * (α ^ 2 * ‖z - x₀‖ ^ 2)) := by rw [hnorm_ret]
          _ = α * c r.toNNReal * ‖z - x₀‖ ^ 2 := by field_simp [hα_pos.ne']
          _ ≤ α * |c r.toNNReal| * ‖z - x₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_abs_self _) hα_pos.le) (sq_nonneg _)
          _ ≤ 1 * |c r.toNNReal| * ‖z - x₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)) (sq_nonneg _)
          _ = |c r.toNNReal| * ‖z - x₀‖ ^ 2 := by rw [one_mul]
    have hδ_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ ‖y r - x₀‖ ^ 2) 0 (N : ℝ) := by
      have hcst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x₀) 0 (N : ℝ) :=
        (LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval
      have h1 := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hy_ac.sub hcst)
      exact (h1.mul h1).congr fun r _ ↦ (sq ‖y r - x₀‖).symm
    have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (N : ℝ),
        ‖y r - x₀‖ ^ 2 ≤ C_N + ∫ s in (0 : ℝ)..r, q s * ‖y s - x₀‖ ^ 2 := by
      intro r hr
      have hsub : uIcc (0 : ℝ) r ⊆ uIcc (0 : ℝ) (N : ℝ) := by
        rw [uIcc_of_le hr.1, uIcc_of_le (Nat.cast_nonneg N)]; exact Set.Icc_subset_Icc_right hr.2
      have hδ_r : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ ‖y s - x₀‖ ^ 2) 0 r :=
        hδ_ac.mono hsub
      have hqδ_int :
          IntegrableOn (fun s ↦ q s * ‖y s - x₀‖ ^ 2 + B₀ ^ 2) (Set.Icc 0 (N : ℝ)) volume := by
        have hcont_sq : ContinuousOn (fun s ↦ ‖y s - x₀‖ ^ 2) (Set.Icc 0 (N : ℝ)) :=
          ((hy_cont.sub continuousOn_const).norm).pow 2
        obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sq
        have hqmul : IntegrableOn (fun s ↦ q s * ‖y s - x₀‖ ^ 2) (Set.Icc 0 (N : ℝ)) volume := by
          refine (hq_int.norm.mul_const (max M_y 0)).mono'
            (hq_int.aestronglyMeasurable.mul
              (hcont_sq.aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hM_y s hs).trans (le_max_left M_y 0)) (norm_nonneg _)
        exact hqmul.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hd_le : ∀ᵐ s ∂volume.restrict (Set.Icc 0 r),
          deriv (fun τ ↦ ‖y τ - x₀‖ ^ 2) s ≤ q s * ‖y s - x₀‖ ^ 2 + B₀ ^ 2 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_deriv] with s hsd hsr
        have hsN : s ∈ Set.Icc (0 : ℝ) (N : ℝ) := ⟨hsr.1, hsr.2.trans hr.2⟩
        have hs_deriv :
            HasDerivAt (fun τ ↦ ‖y τ - x₀‖ ^ 2) (2 * ⟪y s - x₀, F_ret s (y s)⟫_ℝ) s := by
          have hsub_d : HasDerivAt (fun τ ↦ y τ - x₀) (F_ret s (y s)) s :=
            (hsd hsN).sub_const x₀
          have h1 := hsub_d.inner ℝ hsub_d
          have h2 : (fun τ ↦ ⟪y τ - x₀, y τ - x₀⟫_ℝ) = fun τ ↦ ‖y τ - x₀‖ ^ 2 := by
            ext τ; exact real_inner_self_eq_norm_sq (y τ - x₀)
          have hderiv_eq :
              ⟪y s - x₀, F_ret s (y s)⟫_ℝ + ⟪F_ret s (y s), y s - x₀⟫_ℝ =
                2 * ⟪y s - x₀, F_ret s (y s)⟫_ℝ := by
            rw [real_inner_comm (y s - x₀) (F_ret s (y s)), two_mul]
          rw [h2] at h1
          exact h1.congr_deriv hderiv_eq
        rw [hs_deriv.deriv]
        have hsN_nn : s.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hsN.2
        have hu_K : u s.toNNReal ∈ K_u := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hM_u ⟨s.toNNReal, ⟨zero_le, hsN_nn⟩, rfl⟩).trans (le_max_left M_u 0)
        have hfx₀ : ‖f x₀ (u s.toNNReal) s.toNNReal‖ ≤ B₀ :=
          (hM₀ (u s.toNNReal, s.toNNReal) ⟨hu_K, zero_le, hsN_nn⟩).trans (le_max_left M₀ 0)
        have hsplit : F_ret s (y s) =
            (F_ret s (y s) - f x₀ (u s.toNNReal) s.toNNReal) +
              f x₀ (u s.toNNReal) s.toNNReal := by abel
        rw [hsplit, inner_add_right]
        have h1 := hinner_ret s hsN (y s)
        have h2 : 2 * ⟪y s - x₀, f x₀ (u s.toNNReal) s.toNNReal⟫_ℝ ≤
            ‖y s - x₀‖ ^ 2 + B₀ ^ 2 := by
          have hcs : ⟪y s - x₀, f x₀ (u s.toNNReal) s.toNNReal⟫_ℝ ≤
              ‖y s - x₀‖ * ‖f x₀ (u s.toNNReal) s.toNNReal‖ := real_inner_le_norm _ _
          have hmul : ‖y s - x₀‖ * ‖f x₀ (u s.toNNReal) s.toNNReal‖ ≤ ‖y s - x₀‖ * B₀ :=
            mul_le_mul_of_nonneg_left hfx₀ (norm_nonneg _)
          nlinarith [sq_nonneg (‖y s - x₀‖ - B₀)]
        dsimp only [q]
        linarith
      have hsub_eq : ‖y r - x₀‖ ^ 2 = ∫ s in (0 : ℝ)..r, deriv (fun τ ↦ ‖y τ - x₀‖ ^ 2) s := by
        rw [hδ_r.integral_deriv_eq_sub, hy_init, sub_self, norm_zero, zero_pow two_ne_zero,
          sub_zero]
      have hqδ_iv : IntervalIntegrable (fun s ↦ q s * ‖y s - x₀‖ ^ 2 + B₀ ^ 2) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hqδ_int.mono_set (Set.Icc_subset_Icc_right hr.2))
      have hq_only_iv : IntervalIntegrable (fun s ↦ q s * ‖y s - x₀‖ ^ 2) volume 0 r := by
        have h1 := hqδ_iv.sub (intervalIntegrable_const (c := B₀ ^ 2))
        simpa only [add_sub_cancel_right] using h1
      calc ‖y r - x₀‖ ^ 2
        _ = ∫ s in (0 : ℝ)..r, deriv (fun τ ↦ ‖y τ - x₀‖ ^ 2) s := hsub_eq
        _ ≤ ∫ s in (0 : ℝ)..r, (q s * ‖y s - x₀‖ ^ 2 + B₀ ^ 2) :=
            intervalIntegral.integral_mono_ae_restrict hr.1 hδ_r.intervalIntegrable_deriv
              hqδ_iv hd_le
        _ = (∫ s in (0 : ℝ)..r, q s * ‖y s - x₀‖ ^ 2) + ∫ _ in (0 : ℝ)..r, B₀ ^ 2 :=
            intervalIntegral.integral_add hq_only_iv intervalIntegrable_const
        _ = (∫ s in (0 : ℝ)..r, q s * ‖y s - x₀‖ ^ 2) + r * B₀ ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ C_N + ∫ s in (0 : ℝ)..r, q s * ‖y s - x₀‖ ^ 2 := by
            have : r * B₀ ^ 2 ≤ C_N := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg B₀)
            linarith
    have hy_bound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (((hy_cont.sub continuousOn_const).norm).pow 2) hq_int
      (Eventually.of_forall fun s ↦ by dsimp only [q]; positivity) hgron
    have hy_in_ball : ∀ r ∈ Set.Icc (0 : ℝ) (N : ℝ), y r ∈ Metric.closedBall x₀ R := by
      intro r hr
      have hr_le := hy_bound r hr
      have hint_mono : (∫ s in (0 : ℝ)..r, q s) ≤ ∫ s in (0 : ℝ)..(N : ℝ), q s :=
        intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
          (Eventually.of_forall fun s ↦ by dsimp only [q]; positivity)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg N)).mpr hq_int)
      have hsq_le : ‖y r - x₀‖ ^ 2 ≤ C_N * Real.exp (∫ s in (0 : ℝ)..(N : ℝ), q s) :=
        hr_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_mono)
          (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg B₀)))
      have hnorm_le : ‖y r - x₀‖ ≤ Real.sqrt (C_N * Real.exp (∫ s in (0 : ℝ)..(N : ℝ), q s)) := by
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [R]
      linarith
    have hF_eq : ∀ s ∈ Set.Icc (0 : ℝ) (N : ℝ), F s (y s) = F_ret s (y s) := fun s hs ↦ by
      simp only [F, F_ret, ret,
        TauCeti.centeredRadialRetraction_of_mem_closedBall (hy_in_ball s hs)]
    refine ⟨y, hy_cont, ?_, fun r hr ↦ ?_⟩
    · exact (hF_ret_car.integrableOn_comp hy_cont).congr_fun
        (fun s hs ↦ (hF_eq s hs).symm) measurableSet_Icc
    · dsimp only [y]
      rw [hF_ret_car.forwardSol_eq_add_intervalIntegral x₀ r hr]
      congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hr.1] at hs
      exact (hF_eq s ⟨hs.1.le, hs.2.trans hr.2⟩).symm
  choose yN hyN_cont hyN_int hyN_eq using hlocal
  have huniq_local : ∀ {M N : ℕ}, M ≤ N → ∀ r ∈ Set.Icc (0 : ℝ) (M : ℝ), yN N r = yN M r := by
    intro M N hMN r hr
    have hsub : Set.Icc (0 : ℝ) (M : ℝ) ⊆ Set.Icc (0 : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast hMN)
    have hN_ac_d :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := yN N) (Nat.cast_nonneg M) ((hyN_int N).mono_set hsub)).mpr fun s hs ↦ by
        have h0 : yN N 0 = x₀ := by simpa using hyN_eq N 0 ⟨le_rfl, Nat.cast_nonneg N⟩
        rw [h0]; exact hyN_eq N s (hsub hs)
    have hM_ac_d :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := yN M) (Nat.cast_nonneg M) (hyN_int M)).mpr fun s hs ↦ by
        have h0 : yN M 0 = x₀ := by simpa using hyN_eq M 0 ⟨le_rfl, Nat.cast_nonneg M⟩
        rw [h0]; exact hyN_eq M s hs
    have hΔ_ac := hN_ac_d.1.sub hM_ac_d.1
    have hΔ_d : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (M : ℝ)),
        HasDerivAt (fun τ ↦ yN N τ - yN M τ) (F s (yN N s) - F s (yN M s)) s := by
      filter_upwards [hN_ac_d.2, hM_ac_d.2] with s hs1 hs2
      exact hs1.sub hs2
    have hc_real : IntegrableOn (fun s : ℝ ↦ c s.toNNReal) (Set.Icc 0 (M : ℝ)) volume :=
      (integrableOn_Iic_nnvolume_iff_Icc_volume (M : ℝ≥0)).mp (hc_int (M : ℝ≥0))
    have hinner : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (M : ℝ)),
        ⟪yN N s - yN M s, F s (yN N s) - F s (yN M s)⟫_ℝ ≤
          c s.toNNReal * ‖yN N s - yN M s‖ ^ 2 := Eventually.of_forall fun s ↦
      (lemma_matrix_measure (fun z v hv ↦ hf_diff z v hv s.toNNReal)).mp
        (fun z v hv ↦ hmu s.toNNReal v hv z) (yN N s) (yN M s) (u s.toNNReal) (hu_mem s.toNNReal)
    have hsq := norm_sq_le_mul_exp_of_ac_ae_inner_le (Nat.cast_nonneg M) hΔ_ac hΔ_d hc_real hinner
      r hr
    have h0N : yN N 0 = x₀ := by simpa using hyN_eq N 0 ⟨le_rfl, Nat.cast_nonneg N⟩
    have h0M : yN M 0 = x₀ := by simpa using hyN_eq M 0 ⟨le_rfl, Nat.cast_nonneg M⟩
    simp only [Pi.sub_apply, h0N, h0M, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] at hsq
    have hzero : ‖yN N r - yN M r‖ = 0 := by
      nlinarith [sq_nonneg ‖yN N r - yN M r‖, norm_nonneg (yN N r - yN M r)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  let x : ℝ≥0 → EuclideanSpace ℝ (Fin n) := fun t ↦ yN (⌈(t : ℝ)⌉₊ + 1) (t : ℝ)
  have hx_eq : ∀ N : ℕ, ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) → x t = yN N (t : ℝ) := by
    intro N t ht
    let M : ℕ := ⌈(t : ℝ)⌉₊ + 1
    have htM : (t : ℝ) ≤ (M : ℝ) := (Nat.le_ceil (t : ℝ)).trans (by norm_cast; omega)
    have htN : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht
    rcases le_total M N with hMN | hNM
    · exact (huniq_local hMN (t : ℝ) ⟨t.coe_nonneg, htM⟩).symm
    · exact huniq_local hNM (t : ℝ) ⟨t.coe_nonneg, htN⟩
  have hx_det : IsDetTrajectory f u x₀ x := by
    have hx0 : x 0 = x₀ := by
      rw [hx_eq 0 0 zero_le]
      simpa using hyN_eq 0 0 ⟨le_rfl, Nat.cast_nonneg 0⟩
    have hx_cont : Continuous x := by
      rw [continuous_iff_continuousAt]
      intro t
      let N : ℕ := ⌈(t : ℝ)⌉₊ + 1
      have ht_lt : t < (N : ℝ≥0) := by
        have h1 : (t : ℝ) < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil (t : ℝ)) (by norm_cast; omega)
        exact_mod_cast h1
      have hsub : Set.Iio (N : ℝ≥0) ⊆ Set.Iic (N : ℝ≥0) := fun _ hs ↦ le_of_lt hs
      have hcont_N : ContinuousOn (fun s : ℝ≥0 ↦ yN N (s : ℝ)) (Set.Iic (N : ℝ≥0)) :=
        (hyN_cont N).comp NNReal.continuous_coe.continuousOn
          fun s hs ↦ ⟨s.coe_nonneg, by exact_mod_cast hs⟩
      have hev : x =ᶠ[𝓝 t] fun s : ℝ≥0 ↦ yN N (s : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds ht_lt) fun s (hs : s < (N : ℝ≥0)) ↦
          hx_eq N s (le_of_lt hs)
      exact ((hcont_N.mono hsub).continuousAt (Iio_mem_nhds ht_lt)).congr hev.symm
    have hx_int : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume := by
      intro T
      obtain ⟨N, hTN⟩ := exists_nat_ge T
      rw [integrableOn_Iic_nnvolume_iff_Icc_volume T]
      have hTN_r : (T : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTN
      refine ((hyN_int N).mono_set (Set.Icc_subset_Icc_right hTN_r)).congr_fun (fun r hr ↦ ?_)
        measurableSet_Icc
      have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hTN_r)
      simp only [F, hx_eq N r.toNNReal hrN, Real.coe_toNNReal r hr.1]
    rw [isDetTrajectory_iff]
    refine ⟨hx0, hx_cont, hx_int, fun t ↦ ?_⟩
    obtain ⟨N, htN⟩ := exists_nat_ge t
    have htN_r : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
    rw [setIntegral_Iic_nnvolume_eq_intervalIntegral, hx_eq N t htN,
      hyN_eq N (t : ℝ) ⟨t.coe_nonneg, htN_r⟩]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le t.coe_nonneg] at hr
    have hrN : r.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans htN_r)
    simp only [F, hx_eq N r.toNNReal hrN, Real.coe_toNNReal r hr.1.le]
  refine ⟨x, hx_det, fun z hz ↦ funext fun t ↦ ?_⟩
  have hdist := norm_sub_isDetTrajectory_le hf_diff hc_int hmu hu_mem hz hx_det t
  rw [sub_self, norm_zero, zero_mul] at hdist
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)))

/-- Global Carathéodory ODE well-posedness under `HasBoundedSystemRates` and joint continuity of
`f` and `D_x f`. -/
theorem existsUnique_isDetTrajectory_of_hasBoundedSystemRates {n p m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hu_pc : IsPiecewiseContinuous u) (hu_mem : ∀ τ, u τ ∈ 𝒰) :
    ∃! x, IsDetTrajectory f u x₀ x :=
  existsUnique_isDetTrajectory_of_matrixMeasure_le hf_cont hA.diff_x hf_fderiv_cont
    hA.integrable_c hA.matrixMeasure_le x₀ hu_pc hu_mem

/-- Separation strategy: if `R_bar` over-approximates `detReachableSet f 𝒳₀ 𝒰 t`, deterministic
trajectories exist for piecewise-continuous admissible inputs, and the stochastic deviation
`‖X t - x t‖ ≤ r` holds with probability at least `1 - δ`, then `R_bar + Metric.closedBall 0 r` is
a `\delta`-probabilistic reachable set. -/
theorem prop_separation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {δ r : ℝ} {t : ℝ≥0} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hδ : δ ∈ Set.Ioc 0 1)
    (hR_bar : detReachableSet f 𝒳₀ 𝒰 t ⊆ R_bar)
    (hex_det : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) → ∃ x, IsDetTrajectory f u x₀ x)
    (hdev : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) →
      ∀ x, IsDetTrajectory f u x₀ x →
      ∀ X, IsStochTrajectory hW f g u x₀ X →
      P.real {ω | ‖X t ω - x t‖ ≤ r} ≥ 1 - δ) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t (R_bar + Metric.closedBall 0 r) := by
  have := hW.isProbabilityMeasure
  rw [isProbReachableSet_iff]
  refine ⟨hδ, fun x₀ hx₀ u hu_pc hu_mem X hX ↦ ?_⟩
  obtain ⟨x, hx⟩ := hex_det x₀ hx₀ u hu_pc hu_mem
  have hxt_mem : x t ∈ R_bar := hR_bar (mem_detReachableSet_of_isDetTrajectory hx₀ hu_mem hx t)
  have hprob := hdev x₀ hx₀ u hu_pc hu_mem x hx X hX
  refine hprob.trans (measureReal_mono (fun ω (hω : ‖X t ω - x t‖ ≤ r) ↦ ?_) (measure_ne_top P _))
  refine Set.mem_add.mpr ⟨x t, hxt_mem, X t ω - x t, ?_, add_sub_cancel _ _⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hω

end Papers.arxiv_2407_12225
end
