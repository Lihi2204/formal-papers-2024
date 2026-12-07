module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.RightFront

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Priori Right-Front Uniqueness, Interface Kink Deduction, and Density Jumps

A priori necessity and uniqueness of the right-front pressure profile, interface pressures,
interface positions, pressure kinks, and interface density jump ratios under standard Lean axioms
for any segregated classical and weak travelling-wave solution.

## Main declarations

- `deriv_eq_neg_div_on_seg`: distributional test-function proof that `p'(ζ) = -c / μ_i` on every
  non-proliferating segment `(z_{i-1}, z_i)`.
- `eq_interfacePressure_and_interfacePos`: uniqueness of `p(z_i)`, `z_i`, and `p` on `[0, ∞)`.
- `leftDeriv_zero_eq_neg_div`, `hasPressureKinks_of_weakTW`: Rankine–Hugoniot derivation of
  `-μ_{i+1} p'(z_i⁺) = -μ_i p'(z_i⁻) = c` across all interior interfaces.
- `interface_density_ratio`: interface cell-density limits and weight-ratio comparison.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3: Steps 1–7 of `\label{th:theo1}`
  (`\label{e.Pon0rFB22a}`, `\label{eq:revrev1}`–`\label{eq:revrev3}`)
  and Remark 3.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2412_08535

private lemma hasDerivAt_affine_branch (p_b c μi b ζ : ℝ) :
    HasDerivAt (fun y ↦ p_b + (c / μi) * (b - y)) (-c / μi) ζ := by
  have h1 : HasDerivAt (fun y ↦ b - y) (0 - 1) ζ := (hasDerivAt_const ζ b).sub (hasDerivAt_id' ζ)
  exact ((hasDerivAt_const ζ p_b).add (h1.const_mul (c / μi))).congr_deriv (by ring)

private lemma integral_affine_branch (a b p_b s : ℝ) :
    ∫ ζ in a..b, (p_b + s * (b - ζ)) = p_b * (b - a) + s * ((b - a) ^ 2 / 2) := by
  have hderiv : ∀ ζ ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ p_b * y - s * ((b - y) * (b - y) / 2)) (p_b + s * (b - ζ)) ζ :=
    fun ζ _ ↦ by
      have hsub : HasDerivAt (fun y ↦ b - y) (0 - 1) ζ :=
        (hasDerivAt_const ζ b).sub (hasDerivAt_id' ζ)
      exact (((hasDerivAt_id' ζ).const_mul p_b).sub
        (((hsub.mul hsub).div_const 2).const_mul s)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun ζ ↦ p_b + s * (b - ζ)).intervalIntegrable a b)]; ring

/-! ### A priori necessity, uniqueness on `[0, ∞)`, and interface relations -/

private lemma eq_of_hasDerivAt_zero_on_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt
      (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)) fun u hu ↦
      (hderiv u (Set.Ioo_subset_Ioo hx.1 hy.2 hu)).differentiableAt.differentiableWithinAt
    rw [(hderiv ξ (Set.Ioo_subset_Ioo hx.1 hy.2 hξ)).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- A priori slope determination on each non-proliferating segment
`(z_{i-1}, z_i)` (`0 < i.val`). -/
theorem deriv_eq_neg_div_on_seg {I : ℕ} (hI : 2 ≤ I) {c : ℝ} {μ : Fin I → ℝ} {G₁ : ℝ → ℝ}
    {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hz : StrictMono z) (hn : IsSegregatedDensity z n)
    (hclass : IsClassicalTWOnOpen hI c μ G₁ z n p) (hweak : IsWeakTWSolution hI c μ G₁ n p)
    {i : Fin I} (hi : 0 < i.val) (hμi : μ i ≠ 0)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (z ⟨i.val - 1, by omega⟩) (z i)) : deriv p ζ = -c / μ i := by
  set a := z ⟨i.val - 1, by omega⟩; set b := z i
  have hab : a < b := hz (by change i.val - 1 < i.val; omega)
  let F : ℝ → ℝ := fun y ↦ c * n i y + μ i * n i y * deriv p y
  have hF_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt F 0 y := fun y hy ↦ by
    obtain ⟨hdn, _, hdnp, hode⟩ := hclass.2 i hi y (by rw [segOpenInterval_pos z hi]; exact hy)
    rw [show F = fun t ↦ c * n i t + μ i * (n i t * deriv p t) by ext t; simp [F, mul_assoc]]
    exact ((hdn.hasDerivAt.const_mul c).add (hdnp.hasDerivAt.const_mul (μ i))).congr_deriv
      (by linarith)
  let K := F ζ
  have hF_const : ∀ y ∈ Set.Ioo a b, F y = K := fun y hy ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hF_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hF_deriv u hu).deriv) hy hζ
  let φ : ContDiffBump b := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  have hφ_c1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff
  have hφ_b : φ b = 1 :=
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [φ]; linarith))
  have hφ_lt : ∀ t < b - (b - a) / 2, (φ : ℝ → ℝ) t = 0 := fun t ht ↦ φ.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_neg (by linarith : t - b < 0)]; dsimp [φ]; linarith)
  have hφ_a : φ a = 0 := hφ_lt a (by linarith)
  have hderiv_a : deriv (φ : ℝ → ℝ) a = 0 := by
    have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 a] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith : a < b - (b - a) / 2)) hφ_lt
    rw [hev.deriv_eq, deriv_const]
  have hderiv_b : deriv (φ : ℝ → ℝ) b = 0 := by
    have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 b] fun _ ↦ (1 : ℝ) := φ.eventuallyEq_one
    rw [hev.deriv_eq, deriv_const]
  have hpt : (fun y ↦ F y * deriv (φ : ℝ → ℝ) y) =
      Set.indicator (Set.Ioo a b) (fun y ↦ K * deriv (φ : ℝ → ℝ) y) := by
    ext y; by_cases hy : y ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hy, hF_const y hy]
    · rw [Set.indicator_of_notMem hy]
      by_cases hya : y = a
      · rw [hya, hderiv_a, mul_zero]
      · by_cases hyb : y = b
        · rw [hyb, hderiv_b, mul_zero]
        · have hnotcl : y ∉ closure (segOpenInterval z i) := by
            rw [closure_segOpenInterval hz, dite_eq_left hi]; intro hcl
            exact hy ⟨lt_of_le_of_ne hcl.1 (Ne.symm hya), lt_of_le_of_ne hcl.2 hyb⟩
          simp [F, hn.2.1 i y hnotcl]
  have hzero_int := ((hweak φ hφ_c1 φ.hasCompactSupport).2 i hi).2
  have hcalc : ∫ y, F y * deriv (φ : ℝ → ℝ) y = K := by
    rw [hpt, MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub
        (fun y _ ↦ (hφ_c1.differentiable (by simp)).differentiableAt)
        ((hφ_c1.continuous_deriv (by simp)).intervalIntegrable a b), hφ_b, hφ_a]; ring
  have hFζ : c * n i ζ + μ i * n i ζ * deriv p ζ = 0 := by dsimp [F, K] at hcalc; linarith
  have hnζ : 0 < n i ζ := hn.1 i ζ (by rw [segOpenInterval_pos z hi]; exact hζ)
  have hlin : c + μ i * deriv p ζ = 0 :=
    (mul_eq_zero.mp (by linarith : n i ζ * (c + μ i * deriv p ζ) = 0)).resolve_left hnζ.ne'
  field_simp [hμi]; linarith

/-- A priori uniqueness of interface pressures, interface positions, and the right-front pressure
profile on `[0, ∞)` for any segregated classical and weak travelling-wave solution. -/
theorem eq_interfacePressure_and_interfacePos {I : ℕ} (hI : 2 ≤ I)
    {ω μ M : Fin I → ℝ} {c : ℝ} {G₁ : ℝ → ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (hω : ∀ i : Fin I, 0 < i.val → 0 < ω i) (hμ : ∀ i : Fin I, 0 < i.val → 0 < μ i)
    (hz0 : z ⟨0, by omega⟩ = 0) (hz : StrictMono z)
    (hp_cont : Continuous p) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ i : Fin I, ω i * n i ζ)
    (hn : IsSegregatedDensity z n)
    (hmass : ∀ (i : Fin I) (hi : 0 < i.val), ∫ ζ in z ⟨i.val - 1, by omega⟩..z i, n i ζ = M i)
    (hclass : IsClassicalTWOnOpen hI c μ G₁ z n p) (hweak : IsWeakTWSolution hI c μ G₁ n p) :
    (∀ i : Fin I, p (z i) = interfacePressure ω μ M c i ∧ z i = interfacePos ω μ M c i) ∧
    (∀ ζ : ℝ, 0 ≤ ζ → p ζ = rightPressure hI ω μ M c ζ) := by
  have hp_affine : ∀ (i : Fin I) (hi : 0 < i.val) (ζ : ℝ),
      ζ ∈ Set.Icc (z ⟨i.val - 1, by omega⟩) (z i) →
      p ζ = p (z i) + (c / μ i) * (z i - ζ) := fun i hi ζ hζ ↦ by
    let g : ℝ → ℝ := fun y ↦ p y - (p (z i) + (c / μ i) * (z i - y))
    have hg_deriv : ∀ y ∈ Set.Ioo (z ⟨i.val - 1, by omega⟩) (z i), HasDerivAt g 0 y :=
      fun y hy ↦ by
        have hdp := (hclass.2 i hi y (segOpenInterval_pos z hi ▸ hy)).2.1.hasDerivAt
        rw [deriv_eq_neg_div_on_seg hI hz hn hclass hweak hi (hμ i hi).ne' hy] at hdp
        exact (hdp.sub (hasDerivAt_affine_branch (p (z i)) c (μ i) (z i) y)).congr_deriv
          (sub_self _)
    have heq := eq_of_hasDerivAt_zero_on_Ioo (by dsimp only [g]; fun_prop) hg_deriv hζ
      ⟨(hz (by change i.val - 1 < i.val; omega)).le, le_rfl⟩
    simp only [g, sub_self, mul_zero, add_zero] at heq; linarith
  have hp_gt_last : ∀ ζ : ℝ, z ⟨I - 1, by omega⟩ < ζ → p ζ = 0 := fun ζ hζ ↦ by
    rw [hp_eq ζ]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hn.eq_zero_of_gt_last (by omega : 0 < I) hz hζ i, mul_zero]
  have hp_last : p (z ⟨I - 1, by omega⟩) = 0 := by
    have ht1 : Tendsto p (𝓝[>] (z ⟨I - 1, by omega⟩)) (𝓝 (p (z ⟨I - 1, by omega⟩))) :=
      hp_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto p (𝓝[>] (z ⟨I - 1, by omega⟩)) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
        (hp_gt_last y hy).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hp_step_sq : ∀ (i : Fin I) (hi : 0 < i.val),
      p (z ⟨i.val - 1, by omega⟩) ^ 2 - p (z i) ^ 2 = 2 * c * ((ω i / μ i) * M i) := by
    intro i hi; set a := z ⟨i.val - 1, by omega⟩; set b := z i
    have hab : a < b := hz (by change i.val - 1 < i.val; omega)
    have hpa : p a = p b + (c / μ i) * (b - a) := hp_affine i hi a ⟨le_rfl, hab.le⟩
    have hμi : μ i ≠ 0 := (hμ i hi).ne'
    have hmass_eq : ∫ ζ in a..b, (p b + (c / μ i) * (b - ζ)) = ω i * M i := by
      have hae : ∀ᵐ ζ ∂volume, ζ ∈ Set.uIoc a b → ω i * n i ζ = p b + (c / μ i) * (b - ζ) := by
        have hsing : ({b} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton b
        filter_upwards [hsing] with ζ hζb hζmem
        rw [Set.uIoc_of_le hab.le] at hζmem
        have hζoo : ζ ∈ Set.Ioo a b := ⟨hζmem.1, lt_of_le_of_ne hζmem.2 hζb⟩
        rw [← hn.pressure_eq_mul_on_segOpenInterval hz hp_eq (segOpenInterval_pos z hi ▸ hζoo)]
        exact hp_affine i hi ζ (Set.Ioo_subset_Icc_self hζoo)
      rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul, hmass i hi]
    rw [integral_affine_branch,
      show b - a = (μ i / c) * (p a - p b) by field_simp [hc.ne', hμi] at hpa ⊢; linarith]
      at hmass_eq
    have halg : p b * ((μ i / c) * (p a - p b)) +
        c / μ i * (((μ i / c) * (p a - p b)) ^ 2 / 2) =
        (μ i / (2 * c)) * (p a ^ 2 - p b ^ 2) := by field_simp [hc.ne', hμi]; ring
    rw [halg] at hmass_eq; field_simp [hc.ne', hμi] at hmass_eq ⊢; linarith
  have hp_nonneg_and_M : ∀ k : ℕ, (hk : k < I) →
      0 ≤ p (z ⟨I - 1 - k, by omega⟩) ∧
      p (z ⟨I - 1 - k, by omega⟩) ^ 2 = 2 * c * tailMassSum ω μ M ⟨I - 1 - k, by omega⟩ := by
    intro k; induction k with
    | zero =>
      intro _; have hidx : (⟨I - 1 - 0, by omega⟩ : Fin I) = ⟨I - 1, by omega⟩ := by ext; simp
      rw [hidx, hp_last, tailMassSum_last (by omega : 0 < I)]; exact ⟨le_rfl, by ring⟩
    | succ m ih =>
      intro hm; obtain ⟨hnonneg, hsq_prev⟩ := ih (by omega)
      set j : Fin I := ⟨I - 1 - m, by omega⟩; set jprev : Fin I := ⟨I - 1 - (m + 1), by omega⟩
      have hj_pos : 0 < j.val := by simp [j]; omega
      have hjprev_eq : (⟨j.val - 1, by omega⟩ : Fin I) = jprev := by ext; simp [j, jprev]; omega
      have hlt : z jprev < z j := hz (by change I - 1 - (m + 1) < I - 1 - m; omega)
      have haff := hp_affine j hj_pos (z jprev) ⟨by rw [hjprev_eq], hlt.le⟩
      have hnonneg' : 0 ≤ p (z jprev) := by
        rw [haff]; linarith [mul_pos (div_pos hc (hμ j hj_pos)) (sub_pos.mpr hlt)]
      have hdiff := hjprev_eq ▸ hp_step_sq j hj_pos
      have htail := tailMassSum_step ω μ M jprev (by simp [jprev]; omega)
      rw [show (⟨jprev.val + 1, by simp [jprev]; omega⟩ : Fin I) = j by ext; simp [j, jprev]; omega]
        at htail
      exact ⟨hnonneg', by rw [htail]; linarith⟩
  have hp_zi : ∀ i : Fin I, p (z i) = interfacePressure ω μ M c i := fun i ↦ by
    obtain ⟨hnn, hsq⟩ := hp_nonneg_and_M (I - 1 - i.val) (by omega)
    have hidx : (⟨I - 1 - (I - 1 - i.val), by omega⟩ : Fin I) = i := by ext; simp; omega
    rw [hidx] at hnn hsq; rw [interfacePressure_def, ← hsq, Real.sqrt_sq hnn]
  have hM_pos : ∀ j : Fin I, 0 < j.val → 0 < M j := fun j hj ↦ by
    have hlt : z ⟨j.val - 1, by omega⟩ < z j := hz (by change j.val - 1 < j.val; omega)
    have haff := hp_affine j hj (z ⟨j.val - 1, by omega⟩) ⟨le_rfl, hlt.le⟩
    have hnn_j : 0 ≤ p (z j) := by rw [hp_zi j, interfacePressure_def]; exact Real.sqrt_nonneg _
    have hgt_p : p (z j) < p (z ⟨j.val - 1, by omega⟩) := by
      rw [haff]; linarith [mul_pos (div_pos hc (hμ j hj)) (sub_pos.mpr hlt)]
    have hsq_pos : 0 < p (z ⟨j.val - 1, by omega⟩) ^ 2 - p (z j) ^ 2 := by nlinarith
    rw [hp_step_sq j hj] at hsq_pos
    exact (mul_pos_iff_of_pos_left (mul_pos (by positivity) (div_pos (hω j hj) (hμ j hj)))).mp
      (by linarith)
  have hz_eq : ∀ k : ℕ, (hk : k < I) → z ⟨k, hk⟩ = interfacePos ω μ M c ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro hk; rw [interfacePos_zero (by omega : 0 < I)]; exact hz0
    | succ m ih =>
      intro hm; have hm' : m < I := by omega
      set j : Fin I := ⟨m + 1, hm⟩; have hj_pos : 0 < j.val := by simp [j]
      have haff := hp_affine j hj_pos (z ⟨m, hm'⟩)
        ⟨by simp [j], (hz (by change m < m + 1; omega)).le⟩
      have hμj : μ j ≠ 0 := (hμ j hj_pos).ne'
      have hgap : z j - z ⟨m, hm'⟩ = interfaceGap ω μ M c j := by
        rw [interfaceGap_pos_eq ω μ M c hj_pos,
          show (⟨j.val - 1, by omega⟩ : Fin I) = ⟨m, hm'⟩ by ext; simp [j],
          ← hp_zi ⟨m, hm'⟩, ← hp_zi j]
        field_simp [hc.ne', hμj] at haff ⊢; linarith
      rw [interfacePos_succ ω μ M c ⟨m, hm'⟩ hm, ← ih hm']; linarith
  have hboth : ∀ i : Fin I, p (z i) = interfacePressure ω μ M c i ∧
      z i = interfacePos ω μ M c i := fun i ↦ ⟨hp_zi i, hz_eq i.val i.isLt⟩
  refine ⟨hboth, fun ζ hζ ↦ ?_⟩
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · rw [rightPressure_of_le_zero hI ω μ M c le_rfl, ← hz0, hp_zi ⟨0, by omega⟩]
  · rcases le_or_gt ζ (z ⟨I - 1, by omega⟩) with hle_last | hgt_last
    · obtain ⟨i, hi_pos, hi_mem⟩ := exists_mem_Ioc_of_pos_le hI hz0 hz hζ_pos hle_last
      have hIcc_pos : ζ ∈ Set.Icc (interfacePos ω μ M c ⟨i.val - 1, by omega⟩)
          (interfacePos ω μ M c i) := by
        rw [← (hboth ⟨i.val - 1, by omega⟩).2, ← (hboth i).2]
        exact Set.Ioc_subset_Icc_self hi_mem
      rw [hp_affine i hi_pos ζ (Set.Ioc_subset_Icc_self hi_mem),
        rightPressure_on_Icc hI hc hω hμ hM_pos hi_pos hIcc_pos, (hboth i).1, (hboth i).2]
    · rw [hp_gt_last ζ hgt_last, rightPressure_eq_zero_of_ge hI hc hω hμ hM_pos
        (by rw [← (hboth ⟨I - 1, by omega⟩).2]; exact hgt_last.le)]

private lemma integral_eq_setIntegral_Ioo_neg_zero {f : ℝ → ℝ} {δ : ℝ}
    (hlt : ∀ ζ < -δ, f ζ = 0) (hgt : ∀ ζ > (0 : ℝ), f ζ = 0) :
    ∫ ζ, f ζ = ∫ ζ in Set.Ioo (-δ) 0, f ζ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  have hae : ({-δ, (0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (Set.toFinite ({-δ, (0 : ℝ)} : Set ℝ)).measure_zero volume
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hae] with ζ hζ
  by_cases hmem : ζ ∈ Set.Ioo (-δ) 0
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    have hne1 : ζ ≠ -δ := fun h ↦ hζ (Set.mem_insert_iff.mpr (Or.inl h))
    have hne2 : ζ ≠ 0 := fun h ↦ hζ (Set.mem_insert_iff.mpr (Or.inr h))
    rcases lt_or_gt_of_ne hne1 with h | h
    · exact hlt ζ h
    · exact hgt ζ (lt_of_le_of_ne (not_lt.mp fun h0 ↦ hmem ⟨h, h0⟩) (Ne.symm hne2))

/-- Left-hand kink derivative at the origin `0⁻`: if `G₁ ∘ p` is bounded on `[-1, 0]` and
`deriv p` approaches `L` as `ζ → 0⁻`, then `L = -c / μ 0`. -/
theorem leftDeriv_zero_eq_neg_div {I : ℕ} (hI : 2 ≤ I) {c : ℝ} {ω μ : Fin I → ℝ} {G₁ : ℝ → ℝ}
    {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ} {L : ℝ}
    (hω0 : 0 < ω ⟨0, by omega⟩) (hμ0 : μ ⟨0, by omega⟩ ≠ 0)
    (hz0 : z ⟨0, by omega⟩ = 0) (hz : StrictMono z)
    (hp_cont : Continuous p) (hp0 : 0 < p 0) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ i : Fin I, ω i * n i ζ)
    (hn : IsSegregatedDensity z n) (hweak : IsWeakTWSolution hI c μ G₁ n p)
    (hG_bdd : ∃ B : ℝ, ∀ ζ ∈ Set.Icc (-1 : ℝ) 0, |G₁ (p ζ)| ≤ B)
    (hL : Tendsto (deriv p) (𝓝[<] 0) (𝓝 L)) : L = -c / μ ⟨0, by omega⟩ := by
  set i0 : Fin I := ⟨0, by omega⟩
  set C₀ : ℝ := (p 0 / ω i0) * (c + μ i0 * L)
  let F₀ : ℝ → ℝ := fun ζ ↦ c * n i0 ζ + μ i0 * n i0 ζ * deriv p ζ
  have hn0_eq : ∀ ζ < (0 : ℝ), n i0 ζ = p ζ / ω i0 := fun ζ hζ ↦ by
    rw [hn.pressure_eq_mul_on_segOpenInterval hz hp_eq
      (i := i0) (by rw [segOpenInterval_zero (by omega : 0 < I), hz0]; exact hζ),
      mul_div_cancel_left₀ _ hω0.ne']
  have hF₀_tendsto : Tendsto F₀ (𝓝[<] 0) (𝓝 C₀) := by
    have hn0_lim : Tendsto (n i0) (𝓝[<] 0) (𝓝 (p 0 / ω i0)) :=
      ((hp_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_const (ω i0)).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ζ hζ ↦ (hn0_eq ζ hζ).symm)
    exact (hn0_lim.mul (tendsto_const_nhds.add (hL.const_mul (μ i0)))).congr
      fun ζ ↦ by dsimp only [F₀]; ring
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hψ_c1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff
  obtain ⟨K, hK_bound⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (hψ_c1.continuous_deriv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := hG_bdd
  obtain ⟨P, hP_bound⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hp_cont.continuousOn
  let K' := max K 0; let B' := max B 0; let P' := max P 0
  have hK'_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 0, |deriv (ψ : ℝ → ℝ) u| ≤ K' := fun u hu ↦
    (Real.norm_eq_abs _ ▸ hK_bound u hu).trans (le_max_left K 0)
  have hB'_bound : ∀ ζ ∈ Set.Icc (-1 : ℝ) 0, |G₁ (p ζ)| ≤ B' := fun ζ hζ ↦
    (hB ζ hζ).trans (le_max_left B 0)
  have hP'_bound : ∀ ζ ∈ Set.Icc (-1 : ℝ) 0, |p ζ| ≤ P' := fun ζ hζ ↦
    (Real.norm_eq_abs _ ▸ hP_bound ζ hζ).trans (le_max_left P 0)
  have hC₀_zero : C₀ = 0 := by
    by_contra hne
    have habs_pos : 0 < |C₀| := abs_pos.mpr hne
    have hK'_nn : 0 ≤ K' := le_max_right K 0; have hB'_nn : 0 ≤ B' := le_max_right B 0
    have hP'_nn : 0 ≤ P' := le_max_right P 0
    let ε : ℝ := |C₀| / (2 * (K' + 1)); have hε : 0 < ε := div_pos habs_pos (by positivity)
    obtain ⟨a, ha_neg, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (by simpa [Metric.tendsto_nhds, Real.dist_eq] using
        hF₀_tendsto.eventually (Metric.ball_mem_nhds C₀ hε) : ∀ᶠ ζ in 𝓝[<] 0, |F₀ ζ - C₀| < ε)
    let R := B' * (P' / ω i0); have hR_nn : 0 ≤ R := mul_nonneg hB'_nn (div_nonneg hP'_nn hω0.le)
    let δ : ℝ := min (min (-a) 1) (|C₀| / (4 * (R + 1)))
    have hδ_pos : 0 < δ := lt_min (lt_min (neg_pos.mpr ha_neg) zero_lt_one)
      (div_pos habs_pos (by positivity))
    have hδ_le_a : δ ≤ -a := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_R : δ ≤ |C₀| / (4 * (R + 1)) := min_le_right _ _
    let φ : ℝ → ℝ := fun ζ ↦ ψ (ζ / δ)
    have hφ_c1 : ContDiff ℝ 1 φ := hψ_c1.comp (contDiff_id.div_const δ)
    have hφ_out : ∀ ζ : ℝ, δ ≤ |ζ| → φ ζ = 0 := fun ζ hle ↦ ψ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ_pos]; dsimp [ψ]
      rwa [one_le_div hδ_pos])
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ))
        fun ζ hζ ↦ by by_contra hnot; exact hζ (hφ_out ζ (lt_of_not_ge (hnot ∘ abs_le.mp)).le)
    have hφ_deriv : ∀ ζ : ℝ, deriv φ ζ = deriv (ψ : ℝ → ℝ) (ζ / δ) / δ := fun ζ ↦ by
      have hc := (((hψ_c1.differentiable (by simp)).differentiableAt (x := ζ / δ)).hasDerivAt.comp ζ
        ((hasDerivAt_id' ζ).div_const δ)).deriv
      change deriv φ ζ = deriv (ψ : ℝ → ℝ) (ζ / δ) * (1 / δ) at hc; rw [hc, mul_one_div]
    have hφ_0 : φ 0 = 1 := by
      simpa [φ] using ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [ψ]; norm_num))
    have hφ_lt : ∀ ζ < -δ, φ ζ = 0 := fun ζ hζ ↦
      hφ_out ζ (by rw [abs_of_neg (by linarith)]; linarith)
    have hφ_negδ : φ (-δ) = 0 := hφ_out (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
    have hφ_deriv_lt : ∀ ζ < -δ, deriv φ ζ = 0 := fun ζ hζ ↦ by
      have hev : φ =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hζ) hφ_lt
      rw [hev.deriv_eq, deriv_const]
    have hn0_pos : ∀ ζ > (0 : ℝ), n i0 ζ = 0 := fun ζ hζ ↦ hn.2.1 i0 ζ (by
      rw [closure_segOpenInterval hz, dite_eq_right (by simp [i0]), hz0, Set.mem_Iic]; linarith)
    obtain ⟨hInt1, _, hEq⟩ := (hweak φ hφ_c1 hφ_cs).1
    have hLHS_eq : ∫ ζ, F₀ ζ * deriv φ ζ = ∫ ζ in Set.Ioo (-δ) 0, F₀ ζ * deriv φ ζ :=
      integral_eq_setIntegral_Ioo_neg_zero (fun ζ hζ ↦ by rw [hφ_deriv_lt ζ hζ, mul_zero])
        (fun ζ hζ ↦ by simp [F₀, hn0_pos ζ hζ])
    have hRHS_eq : ∫ ζ, G₁ (p ζ) * n i0 ζ * φ ζ =
        ∫ ζ in Set.Ioo (-δ) 0, G₁ (p ζ) * n i0 ζ * φ ζ :=
      integral_eq_setIntegral_Ioo_neg_zero (fun ζ hζ ↦ by rw [hφ_lt ζ hζ, mul_zero])
        (fun ζ hζ ↦ by simp [hn0_pos ζ hζ])
    have hC₀_int : ∫ ζ in Set.Ioo (-δ) 0, C₀ * deriv φ ζ = C₀ := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -δ ≤ 0),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
          (fun y _ ↦ (hφ_c1.differentiable (by simp)).differentiableAt)
          ((hφ_c1.continuous_deriv (by simp)).intervalIntegrable (-δ) 0), hφ_0, hφ_negδ]; ring
    have hInt_C₀ : IntegrableOn (fun ζ ↦ C₀ * deriv φ ζ) (Set.Ioo (-δ) 0) volume :=
      (((hφ_c1.continuous_deriv (by simp)).const_mul C₀).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hsub_int : (∫ ζ in Set.Ioo (-δ) 0, F₀ ζ * deriv φ ζ) - C₀ =
        ∫ ζ in Set.Ioo (-δ) 0, (F₀ ζ - C₀) * deriv φ ζ := by
      conv_lhs => rw [← hC₀_int]
      rw [← MeasureTheory.integral_sub hInt1.integrableOn hInt_C₀]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ by ring
    have hvol : volume (Set.Ioo (-δ) 0) = ENNReal.ofReal δ := by rw [Real.volume_Ioo]; ring_nf
    have hvol_lt : volume (Set.Ioo (-δ) 0) < ⊤ := hvol ▸ ENNReal.ofReal_lt_top
    have hvol_real : volume.real (Set.Ioo (-δ) 0) = δ := by
      rw [Measure.real_def, hvol, ENNReal.toReal_ofReal hδ_pos.le]
    have hbound_LHS : |∫ ζ in Set.Ioo (-δ) 0, (F₀ ζ - C₀) * deriv φ ζ| ≤ ε * K' := by
      have hpt_LHS : ∀ ζ ∈ Set.Ioo (-δ) 0,
          ‖(F₀ ζ - C₀) * deriv φ ζ‖ ≤ ε * (K' / δ) := fun ζ hζ ↦ by
        rw [Real.norm_eq_abs, abs_mul, hφ_deriv ζ, abs_div, abs_of_pos hδ_pos]
        exact mul_le_mul (ha_sub ⟨by linarith [hζ.1], hζ.2⟩).le
          (div_le_div_of_nonneg_right (hK'_bound _ ⟨(le_div_iff₀ hδ_pos).mpr (by linarith [hζ.1]),
            div_nonpos_of_nonpos_of_nonneg hζ.2.le hδ_pos.le⟩) hδ_pos.le)
          (div_nonneg (abs_nonneg _) hδ_pos.le) hε.le
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt_LHS
      rw [Real.norm_eq_abs, hvol_real] at hnorm
      linarith [show ε * (K' / δ) * δ = ε * K' by field_simp [hδ_pos.ne']]
    have hbound_RHS : |∫ ζ in Set.Ioo (-δ) 0, G₁ (p ζ) * n i0 ζ * φ ζ| ≤ R * δ := by
      have hpt_RHS : ∀ ζ ∈ Set.Ioo (-δ) 0, ‖G₁ (p ζ) * n i0 ζ * φ ζ‖ ≤ R := fun ζ hζ ↦ by
        have hζ1 : ζ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hζ.1], hζ.2.le⟩
        have hφ_le : |φ ζ| ≤ 1 := by rw [abs_of_nonneg ψ.nonneg]; exact ψ.le_one
        have hn_le : |n i0 ζ| ≤ P' / ω i0 := by
          rw [hn0_eq ζ hζ.2, abs_div, abs_of_pos hω0]
          exact div_le_div_of_nonneg_right (hP'_bound ζ hζ1) hω0.le
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |G₁ (p ζ)| * |n i0 ζ| * |φ ζ|
            ≤ B' * (P' / ω i0) * 1 :=
              mul_le_mul (mul_le_mul (hB'_bound ζ hζ1) hn_le (abs_nonneg _) hB'_nn)
                hφ_le (abs_nonneg _) (mul_nonneg hB'_nn (div_nonneg hP'_nn hω0.le))
          _ = R := by ring
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt_RHS
      rwa [Real.norm_eq_abs, hvol_real] at hnorm
    have hC₀_est : |C₀| ≤ ε * K' + R * δ := by
      have hident : C₀ = (∫ ζ in Set.Ioo (-δ) 0, G₁ (p ζ) * n i0 ζ * φ ζ) -
          (∫ ζ in Set.Ioo (-δ) 0, (F₀ ζ - C₀) * deriv φ ζ) := by
        linarith [hsub_int, hLHS_eq ▸ hRHS_eq ▸ hEq]
      have htri := abs_sub (∫ ζ in Set.Ioo (-δ) 0, G₁ (p ζ) * n i0 ζ * φ ζ)
        (∫ ζ in Set.Ioo (-δ) 0, (F₀ ζ - C₀) * deriv φ ζ)
      rw [← hident] at htri; linarith [htri, hbound_RHS, hbound_LHS]
    have hterm1 : ε * K' ≤ |C₀| / 2 := calc
      ε * K' ≤ ε * (K' + 1) := by linarith [hε]
      _ = |C₀| / 2 := by dsimp only [ε]; field_simp [(by positivity : K' + 1 ≠ 0)]
    have hR1 : 0 < R + 1 := by positivity
    have hterm2 : R * δ ≤ |C₀| / 4 := by
      have h1 : (R + 1) * (|C₀| / (4 * (R + 1))) = |C₀| / 4 := by field_simp [hR1.ne']
      linarith [hδ_pos, h1, mul_le_mul_of_nonneg_left hδ_le_R hR1.le]
    linarith
  have hlin : c + μ i0 * L = 0 := (mul_eq_zero.mp hC₀_zero).resolve_left (div_pos hp0 hω0).ne'
  field_simp [hμ0]; linarith

private lemma exists_tendsto_deriv_left_zero {I : ℕ} (hI : 2 ≤ I) {c : ℝ} {ω μ : Fin I → ℝ}
    {G₁ : ℝ → ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hω0 : 0 < ω ⟨0, by omega⟩) (hμ0 : μ ⟨0, by omega⟩ ≠ 0)
    (hz0 : z ⟨0, by omega⟩ = 0) (hz : StrictMono z)
    (hp_cont : Continuous p) (hp0 : 0 < p 0) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ i : Fin I, ω i * n i ζ)
    (hn : IsSegregatedDensity z n) (hclass : IsClassicalTWOnOpen hI c μ G₁ z n p)
    (hG_bdd : ∃ B : ℝ, ∀ ζ ∈ Set.Icc (-1 : ℝ) 0, |G₁ (p ζ)| ≤ B) :
    ∃ L : ℝ, Tendsto (deriv p) (𝓝[<] 0) (𝓝 L) := by
  set i0 : Fin I := ⟨0, by omega⟩
  let F₀ : ℝ → ℝ := fun ζ ↦ c * n i0 ζ + μ i0 * (n i0 ζ * deriv p ζ)
  have hn0_eq : ∀ ζ < (0 : ℝ), n i0 ζ = p ζ / ω i0 := fun ζ hζ ↦ by
    rw [hn.pressure_eq_mul_on_segOpenInterval hz hp_eq
      (i := i0) (by rw [segOpenInterval_zero (by omega : 0 < I), hz0]; exact hζ),
      mul_div_cancel_left₀ _ hω0.ne']
  have hF₀_deriv : ∀ ζ < (0 : ℝ), HasDerivAt F₀ (-(G₁ (p ζ) * n i0 ζ)) ζ := fun ζ hζ ↦ by
    obtain ⟨hdn, _, hdnp, hode⟩ := hclass.1 ζ (hz0.symm ▸ hζ)
    exact ((hdn.hasDerivAt.const_mul c).add (hdnp.hasDerivAt.const_mul (μ i0))).congr_deriv
      (by linarith)
  obtain ⟨B, hB⟩ := hG_bdd
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hp_cont.continuousOn
  let R : ℝ := max B 0 * (max P 0 / ω i0)
  have hR_nn : 0 ≤ R := mul_nonneg (le_max_right B 0) (div_nonneg (le_max_right P 0) hω0.le)
  have hF₀_dbound : ∀ ζ ∈ Set.Ioo (-1 : ℝ) 0, |deriv F₀ ζ| ≤ R := fun ζ hζ ↦ by
    have hIcc : ζ ∈ Set.Icc (-1 : ℝ) 0 := Set.Ioo_subset_Icc_self hζ
    rw [(hF₀_deriv ζ hζ.2).deriv, abs_neg, abs_mul, hn0_eq ζ hζ.2, abs_div, abs_of_pos hω0]
    exact mul_le_mul ((hB ζ hIcc).trans (le_max_left B 0))
      (div_le_div_of_nonneg_right ((Real.norm_eq_abs _ ▸ hP ζ hIcc).trans (le_max_left P 0))
        hω0.le) (div_nonneg (abs_nonneg _) hω0.le) (le_max_right B 0)
  have hF₀_lip : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, ∀ y ∈ Set.Ioo (-1 : ℝ) 0,
      |F₀ x - F₀ y| ≤ R * |x - y| := by
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub : Set.Icc x y ⊆ Set.Ioo (-1 : ℝ) 0 := fun u hu ↦
        ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope F₀ hlt
        (fun u hu ↦ (hF₀_deriv u (hsub hu).2).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hF₀_deriv u
          (hsub (Set.Ioo_subset_Icc_self hu)).2).differentiableAt.differentiableWithinAt)
      have heq : F₀ y - F₀ x = deriv F₀ ξ * (y - x) :=
        ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
      rw [abs_sub_comm, heq, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right
        (hF₀_dbound ξ (hsub (Set.Ioo_subset_Icc_self hξ))) (abs_nonneg _)
  have hF₀_cauchy : Cauchy (Filter.map F₀ (𝓝[<] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]; refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ : ℝ := min 1 (ε / (2 * (R + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨F₀ '' Set.Ioo (-δ) 0,
      Filter.image_mem_map (Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ_pos)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy_lt : |x - y| ≤ δ := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have h1 := (hF₀_lip x ⟨by linarith [hx.1, min_le_left 1 (ε / (2 * (R + 1)))], hx.2⟩
      y ⟨by linarith [hy.1, min_le_left 1 (ε / (2 * (R + 1)))], hy.2⟩).trans
      (mul_le_mul_of_nonneg_left hxy_lt hR_nn)
    have hR1 : 0 < R + 1 := by positivity
    have h3 : (R + 1) * (ε / (2 * (R + 1))) = ε / 2 := by field_simp [hR1.ne']
    rw [Real.dist_eq]; linarith [hδ_pos, mul_le_mul_of_nonneg_left
      (min_le_right 1 (ε / (2 * (R + 1))) : δ ≤ ε / (2 * (R + 1))) hR1.le]
  obtain ⟨C₀, hC₀⟩ := cauchy_map_iff_exists_tendsto.mp hF₀_cauchy
  have hn0_lim : Tendsto (n i0) (𝓝[<] 0) (𝓝 (p 0 / ω i0)) :=
    ((hp_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_const (ω i0)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ζ hζ ↦ (hn0_eq ζ hζ).symm)
  refine ⟨(C₀ / (p 0 / ω i0) - c) / μ i0,
    (((hC₀.div hn0_lim (div_pos hp0 hω0).ne').sub_const c).div_const (μ i0)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hn0_pos : 0 < n i0 ζ :=
    hn.1 i0 ζ (by rw [segOpenInterval_zero (by omega : 0 < I), hz0]; exact hζ)
  dsimp [F₀]; field_simp [hn0_pos.ne', hμ0]; ring

/-- Any segregated classical and weak travelling-wave solution with `G₁ ∘ p` bounded on `[-1, 0]`
satisfies `HasPressureKinks`. -/
theorem hasPressureKinks_of_weakTW {I : ℕ} (hI : 2 ≤ I)
    {ω μ M : Fin I → ℝ} {c : ℝ} {G₁ : ℝ → ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hz0 : z ⟨0, by omega⟩ = 0) (hz : StrictMono z)
    (hp_cont : Continuous p) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ i : Fin I, ω i * n i ζ)
    (hn : IsSegregatedDensity z n)
    (hmass : ∀ (i : Fin I) (hi : 0 < i.val), ∫ ζ in z ⟨i.val - 1, by omega⟩..z i, n i ζ = M i)
    (hclass : IsClassicalTWOnOpen hI c μ G₁ z n p) (hweak : IsWeakTWSolution hI c μ G₁ n p)
    (hG_bdd : ∃ B : ℝ, ∀ ζ ∈ Set.Icc (-1 : ℝ) 0, |G₁ (p ζ)| ≤ B) :
    HasPressureKinks c μ z p := by
  have hω' : ∀ k : Fin I, 0 < k.val → 0 < ω k := fun k _ ↦ hω k
  have hμ' : ∀ k : Fin I, 0 < k.val → 0 < μ k := fun k _ ↦ hμ k
  obtain ⟨hboth, hright⟩ := eq_interfacePressure_and_interfacePos hI hc hω' hμ' hz0 hz hp_cont
    hp_eq hn hmass hclass hweak
  have hM_pos : ∀ j : Fin I, 0 < j.val → 0 < M j := fun j hj ↦ by
    have hgap : 0 < interfaceGap ω μ M c j := by
      rw [← interfacePos_sub_prev ω μ M c hj, ← (hboth ⟨j.val - 1, by omega⟩).2, ← (hboth j).2]
      exact sub_pos.mpr (hz (by change j.val - 1 < j.val; omega))
    rw [interfaceGap_pos_eq ω μ M c hj] at hgap
    have hdiff := (mul_pos_iff_of_pos_left (div_pos (hμ j) hc)).mp hgap
    rw [interfacePressure_def, interfacePressure_def, sub_pos] at hdiff
    have harg : 2 * c * tailMassSum ω μ M j < 2 * c * tailMassSum ω μ M ⟨j.val - 1, by omega⟩ :=
      lt_of_not_ge fun hle ↦ not_le_of_gt hdiff (Real.sqrt_le_sqrt hle)
    have hlt_prev : (⟨j.val - 1, by omega⟩ : Fin I).val + 1 < I := by dsimp; omega
    have hstep := tailMassSum_step ω μ M ⟨j.val - 1, by omega⟩ hlt_prev
    rw [show (⟨(⟨j.val - 1, by omega⟩ : Fin I).val + 1, hlt_prev⟩ : Fin I) = j by
      ext; dsimp; omega] at hstep
    exact (mul_pos_iff_of_pos_left (div_pos (hω j) (hμ j))).mp
      (by linarith [(mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * c)).mp harg])
  have hp0_pos : 0 < p 0 := by
    nth_rw 2 [← hz0]; rw [(hboth ⟨0, by omega⟩).1]
    exact interfacePressure_pos hc hω' hμ' hM_pos
      (show (⟨0, by omega⟩ : Fin I).val + 1 < I by dsimp; omega)
  obtain ⟨L, hL⟩ := exists_tendsto_deriv_left_zero hI (hω ⟨0, by omega⟩) (hμ ⟨0, by omega⟩).ne'
    hz0 hz hp_cont hp0_pos hp_eq hn hclass hG_bdd
  have hL_eq : L = -c / μ ⟨0, by omega⟩ := leftDeriv_zero_eq_neg_div hI (hω ⟨0, by omega⟩)
    (hμ ⟨0, by omega⟩).ne' hz0 hz hp_cont hp0_pos hp_eq hn hweak hG_bdd hL
  intro i hi
  set i' : Fin I := ⟨i.val + 1, hi⟩
  have hzi_eq := (hboth i).2
  have hzi_nonneg : 0 ≤ z i := by
    have : z ⟨0, by omega⟩ ≤ z i := hz.monotone (by change 0 ≤ i.val; omega); linarith
  have hR_deriv : HasDerivWithinAt p (-c / μ i') (Set.Ici (z i)) (z i) :=
    (hzi_eq ▸ hasDerivWithinAt_rightPressure_right hI hc hω' hμ' hM_pos hi).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hright _ (hzi_nonneg.trans hy))
      (hright (z i) hzi_nonneg)
  have hR_lim : Tendsto (deriv p) (𝓝[>] (z i)) (𝓝 (-c / μ i')) :=
    (hzi_eq ▸ tendsto_deriv_rightPressure_right hI hc hω' hμ' hM_pos hi).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioi_mem_nhds (lt_of_le_of_lt hzi_nonneg hy)) fun _ ht ↦
          (hright _ ht.le).symm))
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := by ext; exact hi0
    have hzi0 : z i = 0 := by rw [hi_eq, hz0]
    have hlim0 : Tendsto (deriv p) (𝓝[<] (z i)) (𝓝 (-c / μ i)) := by
      rw [hzi0, hi_eq]; exact hL_eq ▸ hL
    have hL_deriv : HasDerivWithinAt p (-c / μ i) (Set.Iic (z i)) (z i) :=
      hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun y hy ↦ (hclass.1 y (by rw [hz0]; exact hzi0 ▸ hy)).2.1.differentiableWithinAt)
        hp_cont.continuousAt.continuousWithinAt self_mem_nhdsWithin hlim0
    exact ⟨hL_deriv, hR_deriv, hlim0, hR_lim⟩
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hzi_pos : 0 < z i := by rw [← hz0]; exact hz (by change 0 < i.val; exact hi_pos)
    have hL_deriv : HasDerivWithinAt p (-c / μ i) (Set.Iic (z i)) (z i) :=
      (hzi_eq ▸ hasDerivWithinAt_rightPressure_left hI hc hω' hμ' hM_pos
        hi_pos).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsLE hzi_pos) fun _ hy ↦ hright _ hy.1)
        (hright (z i) hzi_pos.le)
    have hL_lim : Tendsto (deriv p) (𝓝[<] (z i)) (𝓝 (-c / μ i)) :=
      (hzi_eq ▸ tendsto_deriv_rightPressure_left hI hc hω' hμ' hM_pos hi_pos).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hzi_pos) fun _ hy ↦ Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Ioi_mem_nhds hy.1) fun _ ht ↦ (hright _ ht.le).symm))
    exact ⟨hL_deriv, hR_deriv, hL_lim, hR_lim⟩

/-- Interface density limits, ratio identity, and weight-ordering comparison across every interior
interface `z i` (`i.val + 1 < I`) where the pressure is continuous and positive. -/
theorem interface_density_ratio {I : ℕ} {ω : Fin I → ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ}
    {p : ℝ → ℝ} (hz : StrictMono z) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ j : Fin I, ω j * n j ζ)
    (hn : IsSegregatedDensity z n) {i : Fin I} (hi : i.val + 1 < I)
    (hωi : 0 < ω i) (hωi' : 0 < ω ⟨i.val + 1, hi⟩)
    (hp_cont : ContinuousAt p (z i)) (hp_pos : 0 < p (z i)) :
    let i' : Fin I := ⟨i.val + 1, hi⟩
    Tendsto (n i) (𝓝[<] (z i)) (𝓝 (p (z i) / ω i)) ∧
    Tendsto (n i') (𝓝[>] (z i)) (𝓝 (p (z i) / ω i')) ∧
    p (z i) / ω i' = (ω i / ω i') * (p (z i) / ω i) ∧
    (ω i < ω i' → p (z i) / ω i' < p (z i) / ω i) ∧
    (ω i' ≤ ω i → p (z i) / ω i ≤ p (z i) / ω i') := by
  intro i'
  have hseg_left : segOpenInterval z i ∈ 𝓝[<] (z i) := by
    rw [segOpenInterval_def]; split_ifs with hpos
    · exact Ioo_mem_nhdsLT (hz (by change i.val - 1 < i.val; omega))
    · exact self_mem_nhdsWithin
  have hseg_right : segOpenInterval z i' ∈ 𝓝[>] (z i) := by
    rw [segOpenInterval_pos z (by simp [i']),
      show (⟨i'.val - 1, by omega⟩ : Fin I) = i by ext; simp [i']]
    exact Ioo_mem_nhdsGT (hz (by change i.val < i.val + 1; omega))
  have hlim_left : Tendsto (n i) (𝓝[<] (z i)) (𝓝 (p (z i) / ω i)) :=
    ((hp_cont.tendsto.mono_left nhdsWithin_le_nhds).div_const (ω i)).congr'
      (Filter.eventually_of_mem hseg_left fun ζ hζ ↦ by
        rw [hn.pressure_eq_mul_on_segOpenInterval hz hp_eq hζ, mul_div_cancel_left₀ _ hωi.ne'])
  have hlim_right : Tendsto (n i') (𝓝[>] (z i)) (𝓝 (p (z i) / ω i')) :=
    ((hp_cont.tendsto.mono_left nhdsWithin_le_nhds).div_const (ω i')).congr'
      (Filter.eventually_of_mem hseg_right fun ζ hζ ↦ by
        rw [hn.pressure_eq_mul_on_segOpenInterval hz hp_eq hζ, mul_div_cancel_left₀ _ hωi'.ne'])
  exact ⟨hlim_left, hlim_right, by field_simp [hωi.ne', hωi'.ne'],
    fun hlt ↦ div_lt_div_of_pos_left hp_pos hωi hlt,
    fun hle ↦ div_le_div_of_nonneg_left hp_pos.le hωi' hle⟩


end Papers.arxiv_2412_08535
