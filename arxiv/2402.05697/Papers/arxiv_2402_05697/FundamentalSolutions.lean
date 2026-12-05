module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.JumpBVP
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fundamental Solutions, Characteristic Function, and Weyl Function

This module constructs the canonical fundamental systems of solutions $\varphi(x, \lambda)$,
$S(x, \lambda)$, and $\psi(x, \lambda)$ of the discontinuous complex-weight Sturm–Liouville
problem (1.1)–(1.3), proves their uniqueness and entire dependence on $\lambda \in \mathbb{C}$,
and establishes the Wronskian, characteristic-function, Weyl-solution, and Green-kernel identities
(Eqs. (2.1)–(2.3)) of V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for
Differential Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `intervalODESol_unique_forward` and `intervalODESol_unique_backward`: uniqueness of
  Carathéodory solutions on $[c, d]$ prescribed at $c$ or $d$.
* `exists_intervalODESol_forward` and `exists_intervalODESol_backward`: global existence and
  entire holomorphicity in $\lambda \in \mathbb{C}$ of solutions via Picard iteration.
* `JumpSturmLiouville.phiLeft`, `JumpSturmLiouville.phiRight`, `JumpSturmLiouville.solSLeft`,
  `JumpSturmLiouville.solSRight`, `JumpSturmLiouville.psiLeft`, `JumpSturmLiouville.psiRight`:
  the canonical fundamental solutions $\varphi(x, \lambda)$, $S(x, \lambda)$, and $\psi(x, \lambda)$
  with their derivatives and entireness in $\lambda$.
* `JumpSturmLiouville.charDelta`, `JumpSturmLiouville.charDelta_eq_neg_boundaryV`,
  `JumpSturmLiouville.charDelta_eq_boundaryU`,
  `JumpSturmLiouville.eigenvalue_iff_charDelta_eq_zero`: characteristic function
  $\Delta(\lambda)$ (Eq. (2.1)) and characterization of eigenvalues as zeros of $\Delta(\lambda)$.
* `JumpSturmLiouville.charDeltaZero`, `JumpSturmLiouville.weylM`,
  `JumpSturmLiouville.weylPhiLeft`, `JumpSturmLiouville.weylPhiRight`,
  `JumpSturmLiouville.wronskian_phi_weylPhi_left`,
  `JumpSturmLiouville.wronskian_phi_weylPhi_right`: Weyl function
  $M(\lambda) = \Delta_0(\lambda)/\Delta(\lambda)$, Weyl solution $\Phi(x, \lambda)$, and
  $\langle \varphi(x, \lambda), \Phi(x, \lambda) \rangle \equiv 1$ (Eqs. (2.2)–(2.3)).
* `JumpSturmLiouville.greenKernelDLeft`, `JumpSturmLiouville.greenKernelDRight`,
  `JumpSturmLiouville.greenKernelDLeft_eq_integral`,
  `JumpSturmLiouville.greenKernelDRight_eq_integral`: integral representations of
  $D(x, \lambda, \mu) = (\lambda - \mu)^{-1} \langle \varphi(x, \lambda), \varphi(x, \mu) \rangle$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 107–133
  (Eqs. (2.1)–(2.3)): solutions $\varphi(x, \lambda), S(x, \lambda), \psi(x, \lambda),
  \Phi(x, \lambda)$, characteristic function $\Delta(\lambda)$, eigenvalue characterization
  $\Lambda = \{\lambda : \Delta(\lambda) = 0\}$, Weyl function
  $M(\lambda) = \Delta_0(\lambda)/\Delta(\lambda)$, identity
  $\langle \varphi, \Phi \rangle \equiv 1$, and kernel $D(x, \lambda, \mu)$.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Forward and Backward Uniqueness of Carathéodory Interval Solutions -/

private lemma intervalIntegral_norm_bound {c x : ℝ} (hcx : c ≤ x)
    {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : IntervalIntegrable f volume c x)
    (hg : IntervalIntegrable g volume c x)
    (hfg : ∀ t ∈ Icc c x, ‖f t‖ ≤ g t) :
    ‖∫ t in c..x, f t‖ ≤ ∫ t in c..x, g t := by
  calc
    ‖∫ t in c..x, f t‖ ≤ ∫ t in c..x, ‖f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hcx
    _ ≤ ∫ t in c..x, g t :=
      intervalIntegral.integral_mono_on hcx hf.norm hg hfg

/-- Forward uniqueness on `[c, d]`: two solutions of $-y'' + q(x) y = \lambda a^2 y$ with equal
initial values `(y c, y' c)` coincide everywhere on `[c, d]`. -/
theorem intervalODESol_unique_forward {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    {y y' z z' : ℝ → ℂ} (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d)
    (hy : IsIntervalODESol q a lam c d y y')
    (hz : IsIntervalODESol q a lam c d z z')
    (hyc : y c = z c) (hy'c : y' c = z' c) :
    ∀ x ∈ Icc c d, y x = z x ∧ y' x = z' x := by
  obtain ⟨hy_cont, hy'_cont, hy_deriv, hy_int⟩ := hy
  obtain ⟨hz_cont, hz'_cont, hz_deriv, hz_int⟩ := hz
  let w : ℝ → ℂ := fun x ↦ y x - z x
  let w' : ℝ → ℂ := fun x ↦ y' x - z' x
  have hw_cont : ContinuousOn w (Icc c d) := hy_cont.sub hz_cont
  have hw'_cont : ContinuousOn w' (Icc c d) := hy'_cont.sub hz'_cont
  have hw_deriv : ∀ x ∈ Icc c d, HasDerivWithinAt w (w' x) (Icc c d) x :=
    fun x hx ↦ (hy_deriv x hx).sub (hz_deriv x hx)
  have hw_int : ∀ a₁ b₁ : ℝ, c ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ d →
      w b₁ - w a₁ = ∫ t in a₁..b₁, w' t := by
    intro a₁ b₁ hca hab hbd
    have hsub : Icc a₁ b₁ ⊆ Icc c d := Icc_subset_Icc hca hbd
    have hw'_int : IntervalIntegrable w' volume a₁ b₁ := by
      have hc : ContinuousOn w' (uIcc a₁ b₁) := by
        rw [uIcc_of_le hab]; exact hw'_cont.mono hsub
      exact hc.intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hw_cont.mono hsub)
      (fun s hs ↦ ((hw_deriv s (hsub ⟨hs.1.le, hs.2.le⟩)).mono hsub).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc hs.1.le le_rfl)))
      hw'_int).symm
  have hw'_int_eq : ∀ a₁ b₁ : ℝ, c ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ d →
      w' b₁ - w' a₁ = ∫ t in a₁..b₁, (q t - lam * a ^ 2) * w t := by
    intro a₁ b₁ hca hab hbd
    have ha₁ : a₁ ∈ Icc c d := ⟨hca, hab.trans hbd⟩
    have hb₁ : b₁ ∈ Icc c d := ⟨hca.trans hab, hbd⟩
    have hy_u : ContinuousOn y (uIcc c d) := by rwa [uIcc_of_le hcd]
    have hz_u : ContinuousOn z (uIcc c d) := by rwa [uIcc_of_le hcd]
    have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c d :=
      (hq.sub intervalIntegrable_const).mul_continuousOn hy_u
    have hg_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * z t) volume c d :=
      (hq.sub intervalIntegrable_const).mul_continuousOn hz_u
    have h_diff : w' b₁ - w' a₁ = (y' b₁ - y' c) - (z' b₁ - z' c) -
        ((y' a₁ - y' c) - (z' a₁ - z' c)) := by
      simp only [w']; ring
    have hf_b1 := hf_int.mono_set (by
      rw [uIcc_of_le (hca.trans hab), uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hbd)
    have hg_b1 := hg_int.mono_set (by
      rw [uIcc_of_le (hca.trans hab), uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hbd)
    have hf_a1 := hf_int.mono_set (by
      rw [uIcc_of_le hca, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl (hab.trans hbd))
    have hg_a1 := hg_int.mono_set (by
      rw [uIcc_of_le hca, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl (hab.trans hbd))
    rw [h_diff, hy_int b₁ hb₁, hz_int b₁ hb₁, hy_int a₁ ha₁, hz_int a₁ ha₁,
      ← intervalIntegral.integral_sub hf_b1 hg_b1,
      ← intervalIntegral.integral_sub hf_a1 hg_a1]
    exact (intervalIntegral.integral_interval_sub_left (hf_b1.sub hg_b1) (hf_a1.sub hg_a1)).trans
      (intervalIntegral.integral_congr fun t _ ↦ by simp only [w]; ring)
  let g : ℝ → ℝ := fun t ↦ 1 + ‖q t - lam * a ^ 2‖
  have hg_int : IntervalIntegrable g volume c d :=
    intervalIntegrable_const.add (hq.sub intervalIntegrable_const).norm
  let E : Set ℝ := {x ∈ Icc c d | w x = 0 ∧ w' x = 0}
  have hE_closed : IsClosed E := by
    have h1 : IsClosed {x ∈ Icc c d | w x = 0} :=
      hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h2 : IsClosed {x ∈ Icc c d | w' x = 0} :=
      hw'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    convert h1.inter h2 using 1
    ext x; simp [E, and_assoc]
  have hE_sub : Icc c d ⊆ E := by
    refine (hE_closed.inter isClosed_Icc).Icc_subset_of_forall_exists_gt
      ⟨left_mem_Icc.mpr hcd, sub_eq_zero.mpr hyc, sub_eq_zero.mpr hy'c⟩
      fun x₀ hx₀ v hx₀_lt_v ↦ ?_
    obtain ⟨hx₀_mem, hwx₀, hw'x₀⟩ := hx₀.1
    have hx₀_lt_d : x₀ < d := hx₀.2.2
    have hprim_cont : ContinuousOn (fun x ↦ ∫ t in c..x, g t) (Icc c d) := by
      have := intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
      rwa [uIcc_of_le hcd] at this
    have h_tend : Tendsto (fun x ↦ (∫ t in c..x, g t) - ∫ t in c..x₀, g t)
        (𝓝[Icc c d] x₀) (𝓝 0) := by
      have := Filter.Tendsto.sub (hprim_cont.continuousWithinAt hx₀_mem)
        (tendsto_const_nhds (x := ∫ t in c..x₀, g t))
      simpa using this
    have h_small : ∀ᶠ x in 𝓝[>] x₀, (∫ t in c..x, g t) - (∫ t in c..x₀, g t) < 1 / 2 := by
      have h_sub : Ioo x₀ d ⊆ Icc c d := fun t ht ↦ ⟨hx₀_mem.1.trans ht.1.le, ht.2.le⟩
      have h_nhds : 𝓝[>] x₀ ≤ 𝓝[Icc c d] x₀ :=
        nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT hx₀_lt_d) h_sub)
      exact (h_tend.mono_left h_nhds).eventually (gt_mem_nhds (by norm_num))
    have h_ev := Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hx₀_lt_v hx₀_lt_d)) h_small
    obtain ⟨x₁, hx₁_Ioo, hx₁_int⟩ := h_ev.exists
    have hx₁_gt : x₀ < x₁ := hx₁_Ioo.1
    have hx₁_le : x₁ ≤ d := hx₁_Ioo.2.le.trans (min_le_right _ _)
    have hx₁_lt_v : x₁ < v := lt_of_lt_of_le hx₁_Ioo.2 (min_le_left _ _)
    have hsub1 : Icc x₀ x₁ ⊆ Icc c d := Icc_subset_Icc hx₀_mem.1 hx₁_le
    have hg_sub : IntervalIntegrable g volume x₀ x₁ :=
      hg_int.mono_set (by rw [uIcc_of_le hx₁_gt.le, uIcc_of_le hcd]; exact hsub1)
    have hx₁_int' : (∫ t in x₀..x₁, g t) < 1 / 2 := by
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (by
          rw [uIcc_of_le hx₀_mem.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx₀_mem.2))
        hg_sub
      linarith
    obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hx₁_gt.le) ((hw_cont.mono hsub1).norm.add (hw'_cont.mono hsub1).norm)
    set M := ‖w xm‖ + ‖w' xm‖
    have hM_le : M ≤ (1 / 2) * M := by
      have hxm_cd : xm ∈ Icc c d := hsub1 hxm_mem
      have hsubm : Icc x₀ xm ⊆ Icc c d := Icc_subset_Icc hx₀_mem.1 hxm_cd.2
      have hwm_eq : w xm = ∫ t in x₀..xm, w' t := by
        have := hw_int x₀ xm hx₀_mem.1 hxm_mem.1 hxm_cd.2
        rwa [hwx₀, sub_zero] at this
      have hw'm_eq : w' xm = ∫ t in x₀..xm, (q t - lam * a ^ 2) * w t := by
        have := hw'_int_eq x₀ xm hx₀_mem.1 hxm_mem.1 hxm_cd.2
        rwa [hw'x₀, sub_zero] at this
      have hg_subm : IntervalIntegrable g volume x₀ xm :=
        hg_int.mono_set (by rw [uIcc_of_le hxm_mem.1, uIcc_of_le hcd]; exact hsubm)
      have hw'_sub : IntervalIntegrable w' volume x₀ xm := by
        have hc : ContinuousOn w' (uIcc x₀ xm) := by
          rw [uIcc_of_le hxm_mem.1]; exact hw'_cont.mono hsubm
        exact hc.intervalIntegrable
      have hqw_sub : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * w t) volume x₀ xm :=
        ((hq.mono_set (by rw [uIcc_of_le hxm_mem.1, uIcc_of_le hcd]; exact hsubm)).sub
          intervalIntegrable_const).mul_continuousOn (by
            rw [uIcc_of_le hxm_mem.1]; exact hw_cont.mono hsubm)
      have h1 : ‖w xm‖ ≤ ∫ t in x₀..xm, M := by
        rw [hwm_eq]
        refine intervalIntegral_norm_bound hxm_mem.1 hw'_sub intervalIntegrable_const fun t ht ↦ ?_
        have hle_t : ‖w t‖ + ‖w' t‖ ≤ M := hxm_max ⟨ht.1, ht.2.trans hxm_mem.2⟩
        linarith [norm_nonneg (w t)]
      have h2 : ‖w' xm‖ ≤ ∫ t in x₀..xm, ‖q t - lam * a ^ 2‖ * M := by
        rw [hw'm_eq]
        refine intervalIntegral_norm_bound hxm_mem.1 hqw_sub
          (((hq.mono_set (by rw [uIcc_of_le hxm_mem.1, uIcc_of_le hcd]; exact hsubm)).sub
            intervalIntegrable_const).norm.mul_const M) fun t ht ↦ ?_
        have hle_t : ‖w t‖ + ‖w' t‖ ≤ M := hxm_max ⟨ht.1, ht.2.trans hxm_mem.2⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (w' t)]) (norm_nonneg _)
      calc
        M = ‖w xm‖ + ‖w' xm‖ := rfl
        _ ≤ (∫ t in x₀..xm, M) + ∫ t in x₀..xm, ‖q t - lam * a ^ 2‖ * M := add_le_add h1 h2
        _ = (∫ t in x₀..xm, g t) * M := by
          rw [← intervalIntegral.integral_add intervalIntegrable_const
            (((hq.mono_set (by rw [uIcc_of_le hxm_mem.1, uIcc_of_le hcd]; exact hsubm)).sub
              intervalIntegrable_const).norm.mul_const M), ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [g]; ring
        _ ≤ (∫ t in x₀..x₁, g t) * M := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h_split := intervalIntegral.integral_add_adjacent_intervals hg_subm
            (hg_sub.mono_set (by
              rw [uIcc_of_le hxm_mem.2, uIcc_of_le hx₁_gt.le]
              exact Icc_subset_Icc hxm_mem.1 le_rfl))
          have h_nonneg : 0 ≤ ∫ t in xm..x₁, g t :=
            intervalIntegral.integral_nonneg hxm_mem.2 fun t _ ↦ by simp only [g]; positivity
          linarith
        _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hx₁_int'.le (by positivity)
    have hM_zero : M = 0 := by linarith [show 0 ≤ M by positivity]
    have hx₁_le_M : ‖w x₁‖ + ‖w' x₁‖ ≤ M := hxm_max (right_mem_Icc.mpr hx₁_gt.le)
    rw [hM_zero] at hx₁_le_M
    refine ⟨x₁, ⟨⟨⟨hx₀_mem.1.trans hx₁_gt.le, hx₁_le⟩,
      norm_le_zero_iff.mp (by linarith [norm_nonneg (w x₁), norm_nonneg (w' x₁)]),
      norm_le_zero_iff.mp (by linarith [norm_nonneg (w x₁), norm_nonneg (w' x₁)])⟩,
      hx₁_gt, hx₁_lt_v.le⟩⟩
  intro x hx
  obtain ⟨_, hwx, hw'x⟩ := hE_sub hx
  exact ⟨sub_eq_zero.mp hwx, sub_eq_zero.mp hw'x⟩

private lemma isIntervalODESol_rev {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    (hq : IntervalIntegrable q volume c d) {y y' : ℝ → ℂ}
    (hy : IsIntervalODESol q a lam c d y y') :
    IsIntervalODESol (fun u ↦ q (c + d - u)) a lam c d
      (fun u ↦ y (c + d - u)) (fun u ↦ -y' (c + d - u)) := by
  obtain ⟨hy_cont, hy'_cont, hy_deriv, hy_int⟩ := hy
  have hmap : MapsTo (fun u ↦ c + d - u) (Icc c d) (Icc c d) := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨hy_cont.comp (continuous_const.sub continuous_id).continuousOn hmap,
    (hy'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).neg,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub_deriv : HasDerivWithinAt (fun u : ℝ ↦ c + d - u) (-1) (Icc c d) x := by
      simpa using (hasDerivWithinAt_id x (Icc c d)).const_sub (c + d)
    have hcomp := (hy_deriv (c + d - x) (hmap hx)).scomp x hsub_deriv hmap
    simpa [Function.comp_def] using hcomp
  · have h_rev := hy_int (c + d - x) (hmap hx)
    have h_end := hy_int d (right_mem_Icc.mpr (hx.1.trans hx.2))
    have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c d := by
      have hy_u : ContinuousOn y (uIcc c d) := by
        rwa [uIcc_of_le (hx.1.trans hx.2)]
      exact (hq.sub intervalIntegrable_const).mul_continuousOn hy_u
    have h_comp : (∫ t in c..x, (q (c + d - t) - lam * a ^ 2) * y (c + d - t)) =
        ∫ u in (c + d - x)..d, (q u - lam * a ^ 2) * y u := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun u ↦ (q u - lam * a ^ 2) * y u) (c + d) (a := c) (b := x)
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by
        rw [uIcc_of_le (hmap hx).1, uIcc_of_le (hx.1.trans hx.2)]
        exact Icc_subset_Icc le_rfl (hmap hx).2))
      (hf_int.mono_set (by
        rw [uIcc_of_le (hmap hx).2, uIcc_of_le (hx.1.trans hx.2)]
        exact Icc_subset_Icc (hmap hx).1 le_rfl))
    rw [h_comp]
    simp only [add_sub_cancel_left]
    linear_combination h_end - h_rev - h_adj

/-- Backward uniqueness on `[c, d]`: two solutions of $-y'' + q(x) y = \lambda a^2 y$ with equal
terminal values `(y d, y' d)` coincide everywhere on `[c, d]`. -/
theorem intervalODESol_unique_backward {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    {y y' z z' : ℝ → ℂ} (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d)
    (hy : IsIntervalODESol q a lam c d y y')
    (hz : IsIntervalODESol q a lam c d z z')
    (hyd : y d = z d) (hy'd : y' d = z' d) :
    ∀ x ∈ Icc c d, y x = z x ∧ y' x = z' x := by
  have hq_rev : IntervalIntegrable (fun u ↦ q (c + d - u)) volume c d := by
    simpa [add_sub_cancel_left, add_sub_cancel_right] using (hq.comp_sub_left (c + d)).symm
  have h_fwd := intervalODESol_unique_forward hcd hq_rev
    (isIntervalODESol_rev hq hy) (isIntervalODESol_rev hq hz)
    (by simpa using hyd) (by simpa using hy'd)
  intro x hx
  have hmap : c + d - x ∈ Icc c d := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨h1, h2⟩ := h_fwd (c + d - x) hmap
  simp only [sub_sub_cancel] at h1 h2
  exact ⟨h1, neg_inj.mp h2⟩

private lemma intervalIntegral_mul_primitive_pow {c d : ℝ} (hcd : c ≤ d)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume c d) :
    ∀ (n : ℕ) {x : ℝ} (_hx : x ∈ Icc c d),
      (∫ t in c..x, g t * (∫ s in c..t, g s) ^ n) =
        (∫ s in c..x, g s) ^ (n + 1) / ((n : ℝ) + 1)
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    have ih := @intervalIntegral_mul_primitive_pow c d hcd g hg n
    set F : ℝ → ℝ := fun t ↦ ∫ s in c..t, g s
    have hF_cont : ContinuousOn F (Icc c d) := by
      have := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
      rwa [uIcc_of_le hcd] at this
    have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hg_cx : IntervalIntegrable g volume c x :=
      hg.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub)
    have hFn_cont : ContinuousOn (fun t ↦ (F t) ^ n) (uIcc c x) := by
      rw [uIcc_of_le hx.1]; exact (hF_cont.mono hsub).pow n
    have hFn1_cont : ContinuousOn (fun t ↦ (F t) ^ (n + 1)) (uIcc c x) := by
      rw [uIcc_of_le hx.1]; exact (hF_cont.mono hsub).pow (n + 1)
    have h1 : (∫ t in c..x, g t * (∫ s in c..t, g s * (F s) ^ n)) =
        (∫ t in c..x, g t * (F t) ^ (n + 1)) / ((n : ℝ) + 1) := by
      have hcongr : EqOn (fun t ↦ g t * (∫ s in c..t, g s * (F s) ^ n))
          (fun t ↦ (g t * (F t) ^ (n + 1)) / ((n : ℝ) + 1)) (uIcc c x) := by
        intro t ht
        rw [uIcc_of_le hx.1] at ht
        dsimp only [F]
        rw [ih (hsub ht), mul_div_assoc]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
    have h2 : (∫ t in c..x, g t * (∫ s in c..t, g s * (F s) ^ n)) =
        F x * ((F x) ^ (n + 1) / ((n : ℝ) + 1)) - ∫ t in c..x, g t * (F t) ^ (n + 1) := by
      have hg_Ioc : IntegrableOn g (Ioc c x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp hg_cx
      have hgn_Ioc : IntegrableOn (fun s ↦ g s * (F s) ^ n) (Ioc c x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp (hg_cx.mul_continuousOn hFn_cont)
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
      have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
      let h : ℝ → ℝ → ℝ := fun t s ↦
        S.indicator (fun p : ℝ × ℝ ↦ g p.1 * (g p.2 * (F p.2) ^ n)) (t, s)
      have hh_int : Integrable (Function.uncurry h)
          ((volume.restrict (Ioc c x)).prod (volume.restrict (Ioc c x))) :=
        (hg_Ioc.mul_prod hgn_Ioc).indicator hS_meas
      have h_lhs : (∫ t in c..x, g t * (∫ s in c..t, g s * (F s) ^ n)) =
          ∫ t in Ioc c x, ∫ s in Ioc c x, h t s := by
        rw [intervalIntegral.integral_of_le hx.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [intervalIntegral.integral_of_le ht.1.le, ← integral_const_mul]
        have hind : (∫ s in Ioc c t, g t * (g s * (F s) ^ n)) =
            ∫ s in Ioc c x, (Ioc c t).indicator (fun s ↦ g t * (g s * (F s) ^ n)) s := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
        rw [hind]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        by_cases hst : s ≤ t
        · simp [h, S, hst, hs.1]
        · simp [h, S, hst]
      have h_rhs : (∫ s in Ioc c x, ∫ t in Ioc c x, h t s) =
          ∫ s in Ioc c x, (g s * (F s) ^ n) * (F x - F s) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hinner : (∫ t in Ioc c x, h t s) =
            ∫ t in Ioc c x, (Icc s x).indicator (fun t ↦ (g s * (F s) ^ n) * g t) t := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          by_cases hst : s ≤ t
          · simp [h, S, hst, ht.2, mul_comm]
          · simp [h, S, hst]
        rw [hinner, integral_indicator measurableSet_Icc,
          Measure.restrict_restrict measurableSet_Icc,
          inter_eq_left.mpr (show Icc s x ⊆ Ioc c x from fun _ ht ↦ ⟨hs.1.trans_le ht.1, ht.2⟩),
          integral_Icc_eq_integral_Ioc, integral_const_mul]
        congr 1
        rw [← intervalIntegral.integral_of_le hs.2]
        have h_adj := intervalIntegral.integral_add_adjacent_intervals
          (hg_cx.mono_set (by
            rw [uIcc_of_le hs.1.le, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hs.2))
          (hg_cx.mono_set (by
            rw [uIcc_of_le hs.2, uIcc_of_le hx.1]; exact Icc_subset_Icc hs.1.le le_rfl))
        change F s + ∫ t in s..x, g t = F x at h_adj
        linarith
      rw [h_lhs, MeasureTheory.integral_integral_swap hh_int, h_rhs,
        ← intervalIntegral.integral_of_le hx.1]
      have hsub_fn : (fun s ↦ (g s * (F s) ^ n) * (F x - F s)) =
          fun s ↦ F x * (g s * (F s) ^ n) - g s * (F s) ^ (n + 1) := by
        ext s; ring
      rw [hsub_fn, intervalIntegral.integral_sub
          ((hg_cx.mul_continuousOn hFn_cont).const_mul (F x))
          (hg_cx.mul_continuousOn hFn1_cont),
        intervalIntegral.integral_const_mul]
      dsimp only [F]
      rw [ih hx]
    have h_eq : (∫ t in c..x, g t * (F t) ^ (n + 1)) / ((n : ℝ) + 1) =
        F x * ((F x) ^ (n + 1) / ((n : ℝ) + 1)) - ∫ t in c..x, g t * (F t) ^ (n + 1) :=
      h1.symm.trans h2
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (∫ t in c..x, g t * (∫ s in c..t, g s) ^ (n + 1)) * (((n + 1 : ℕ) : ℝ) + 1) =
        (∫ s in c..x, g s) ^ (n + 1 + 1) := by
      dsimp only [F] at h_eq
      field_simp at h_eq
      push_cast
      linarith [show (∫ s in c..x, g s) ^ (n + 2) =
        (∫ s in c..x, g s) * (∫ s in c..x, g s) ^ (n + 1) by ring]
    exact eq_div_of_mul_eq hn2 hmul

mutual
private def picardY (q : ℝ → ℂ) (a : ℂ) (c : ℝ) (y₀ y₁ : ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0, _, _ => y₀
  | n + 1, lam, x => ∫ t in c..x, picardY' q a c y₀ y₁ n lam t

private def picardY' (q : ℝ → ℂ) (a : ℂ) (c : ℝ) (y₀ y₁ : ℂ) : ℕ → ℂ → ℝ → ℂ
  | 0, _, _ => y₁
  | n + 1, lam, x => ∫ t in c..x, (q t - lam * a ^ 2) * picardY q a c y₀ y₁ n lam t
end

private lemma picard_continuousOn {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) (lam : ℂ) :
    ∀ n : ℕ, ContinuousOn (picardY q a c y₀ y₁ n lam) (Icc c d) ∧
      ContinuousOn (picardY' q a c y₀ y₁ n lam) (Icc c d)
  | 0 => ⟨continuousOn_const, continuousOn_const⟩
  | n + 1 => by
    obtain ⟨hy_cont, hy'_cont⟩ := picard_continuousOn a hcd hq y₀ y₁ lam n
    have hy'_u : ContinuousOn (picardY' q a c y₀ y₁ n lam) (uIcc c d) := by rwa [uIcc_of_le hcd]
    have hy_u : ContinuousOn (picardY q a c y₀ y₁ n lam) (uIcc c d) := by rwa [uIcc_of_le hcd]
    have hq_lam : IntervalIntegrable (fun t ↦ q t - lam * a ^ 2) volume c d :=
      hq.sub (intervalIntegrable_const (c := lam * a ^ 2) (μ := volume) (a := c) (b := d))
    refine ⟨?_, ?_⟩
    · have := intervalIntegral.continuousOn_primitive_interval'
        (μ := volume) hy'_u.intervalIntegrable left_mem_uIcc
      rwa [uIcc_of_le hcd] at this
    · have := intervalIntegral.continuousOn_primitive_interval'
        (μ := volume) (hq_lam.mul_continuousOn hy_u) left_mem_uIcc
      rwa [uIcc_of_le hcd] at this

private lemma picard_norm_bound {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    let gR : ℝ → ℝ := fun t ↦ 1 + ‖q t‖ + R * ‖a‖ ^ 2
    let FR : ℝ → ℝ := fun x ↦ ∫ t in c..x, gR t
    let M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
    ∀ (n : ℕ) {lam : ℂ} (_hlam : lam ∈ closedBall (0 : ℂ) R) {x : ℝ} (_hx : x ∈ Icc c d),
      ‖picardY q a c y₀ y₁ n lam x‖ ≤ M₀ * (FR x) ^ n / (n.factorial : ℝ) ∧
      ‖picardY' q a c y₀ y₁ n lam x‖ ≤ M₀ * (FR x) ^ n / (n.factorial : ℝ)
  | 0, _, _, _, _ => by
    dsimp only
    simp only [picardY, picardY', pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    have h0 : 0 ≤ ‖y₁‖ * (d - c) := mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hcd)
    exact ⟨by linarith [norm_nonneg y₁], by linarith [norm_nonneg y₀]⟩
  | n + 1, lam, hlam, x, hx => by
    dsimp only
    have ih := @picard_norm_bound q a c d hcd hq y₀ y₁ R hR n lam hlam
    set gR : ℝ → ℝ := fun t ↦ 1 + ‖q t‖ + R * ‖a‖ ^ 2
    set FR : ℝ → ℝ := fun t ↦ ∫ s in c..t, gR s
    set M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
    have hgR_int : IntervalIntegrable gR volume c d :=
      (intervalIntegrable_const.add hq.norm).add intervalIntegrable_const
    have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hgR_cx : IntervalIntegrable gR volume c x :=
      hgR_int.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub)
    have hF_cont : ContinuousOn FR (Icc c d) := by
      have := intervalIntegral.continuousOn_primitive_interval' hgR_int left_mem_uIcc
      rwa [uIcc_of_le hcd] at this
    have hFn_cont : ContinuousOn (fun t ↦ (FR t) ^ n) (uIcc c x) := by
      rw [uIcc_of_le hx.1]; exact (hF_cont.mono hsub).pow n
    have hM₀_nonneg : 0 ≤ M₀ := by
      dsimp only [M₀]; have := sub_nonneg.mpr hcd; positivity
    have hFR_nonneg : ∀ t ∈ Icc c d, 0 ≤ FR t := fun t ht ↦
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ by dsimp only [gR]; positivity
    have h_step (f : ℝ → ℂ) (hf_int : IntervalIntegrable f volume c x)
        (hf_le : ∀ t ∈ Icc c x, ‖f t‖ ≤ gR t * (M₀ * (FR t) ^ n / (n.factorial : ℝ))) :
        ‖∫ t in c..x, f t‖ ≤ M₀ * (FR x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hfac : (((n + 1).factorial : ℝ)) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        ‖∫ t in c..x, f t‖ ≤ ∫ t in c..x, ‖f t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ t in c..x, (gR t * (FR t) ^ n) * (M₀ / (n.factorial : ℝ)) :=
          intervalIntegral.integral_mono_on hx.1 hf_int.norm
            ((hgR_cx.mul_continuousOn hFn_cont).mul_const (M₀ / (n.factorial : ℝ)))
            fun t ht ↦ (hf_le t ht).trans (by ring_nf; exact le_rfl)
        _ = (∫ t in c..x, gR t * (FR t) ^ n) * (M₀ / (n.factorial : ℝ)) :=
          intervalIntegral.integral_mul_const _ _
        _ = ((FR x) ^ (n + 1) / ((n : ℝ) + 1)) * (M₀ / (n.factorial : ℝ)) := by
          rw [intervalIntegral_mul_primitive_pow hcd hgR_int n hx]
        _ = M₀ * (FR x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [hfac, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
    obtain ⟨hy_cont, hy'_cont⟩ := picard_continuousOn a hcd hq y₀ y₁ lam n
    have hy'_cx : IntervalIntegrable (picardY' q a c y₀ y₁ n lam) volume c x := by
      have hc : ContinuousOn (picardY' q a c y₀ y₁ n lam) (uIcc c x) := by
        rw [uIcc_of_le hx.1]; exact hy'_cont.mono hsub
      exact hc.intervalIntegrable
    have hqy_cx : IntervalIntegrable
        (fun t ↦ (q t - lam * a ^ 2) * picardY q a c y₀ y₁ n lam t) volume c x := by
      have hq_cx : IntervalIntegrable q volume c x :=
        hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub)
      have hc : ContinuousOn (picardY q a c y₀ y₁ n lam) (uIcc c x) := by
        rw [uIcc_of_le hx.1]; exact hy_cont.mono hsub
      exact (hq_cx.sub intervalIntegrable_const).mul_continuousOn hc
    have hlam_norm : ‖lam‖ ≤ R := by simpa using hlam
    refine ⟨?_, ?_⟩
    · simp only [picardY]
      refine h_step _ hy'_cx fun t ht ↦ ?_
      have h1 : ‖picardY' q a c y₀ y₁ n lam t‖ ≤ M₀ * (FR t) ^ n / (n.factorial : ℝ) :=
        (ih (hsub ht)).2
      have hg1 : 1 ≤ gR t := by
        dsimp only [gR]; have := norm_nonneg (q t); have := norm_nonneg a; nlinarith
      have hnonneg : 0 ≤ M₀ * (FR t) ^ n / (n.factorial : ℝ) := by
        have := hFR_nonneg t (hsub ht); positivity
      nlinarith
    · simp only [picardY']
      refine h_step _ hqy_cx fun t ht ↦ ?_
      rw [norm_mul]
      have h1 : ‖picardY q a c y₀ y₁ n lam t‖ ≤ M₀ * (FR t) ^ n / (n.factorial : ℝ) :=
        (ih (hsub ht)).1
      have hq_le : ‖q t - lam * a ^ 2‖ ≤ gR t := by
        calc
          ‖q t - lam * a ^ 2‖ ≤ ‖q t‖ + ‖lam * a ^ 2‖ := norm_sub_le _ _
          _ = ‖q t‖ + ‖lam‖ * ‖a‖ ^ 2 := by rw [norm_mul, norm_pow]
          _ ≤ 1 + ‖q t‖ + R * ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have hnonneg : 0 ≤ M₀ * (FR t) ^ n / (n.factorial : ℝ) := by
        have := hFR_nonneg t (hsub ht); positivity
      exact mul_le_mul hq_le h1 (norm_nonneg _) (by positivity)

private lemma picard_uniform_bound {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {lam : ℂ} (_hlam : lam ∈ closedBall (0 : ℂ) R)
      {x : ℝ} (_hx : x ∈ Icc c d),
      ‖picardY q a c y₀ y₁ n lam x‖ ≤
        (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ) ∧
      ‖picardY' q a c y₀ y₁ n lam x‖ ≤
        (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ) := by
  let gR : ℝ → ℝ := fun t ↦ 1 + ‖q t‖ + R * ‖a‖ ^ 2
  let FR : ℝ → ℝ := fun x ↦ ∫ t in c..x, gR t
  let M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
  have hgR_int : IntervalIntegrable gR volume c d :=
    (intervalIntegrable_const.add hq.norm).add intervalIntegrable_const
  have hFRd_nonneg : 0 ≤ FR d :=
    intervalIntegral.integral_nonneg hcd fun t _ ↦ by dsimp only [gR]; positivity
  refine ⟨FR d, hFRd_nonneg, fun n lam hlam x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := picard_norm_bound a hcd hq y₀ y₁ hR n hlam hx
  have hFRx_nonneg : 0 ≤ FR x :=
    intervalIntegral.integral_nonneg hx.1 fun t _ ↦ by dsimp only [gR]; positivity
  have hFRx_le : FR x ≤ FR d := by
    have h_adj : FR x + ∫ t in x..d, gR t = FR d :=
      intervalIntegral.integral_add_adjacent_intervals
        (hgR_int.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2))
        (hgR_int.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
    have h_rem : 0 ≤ ∫ t in x..d, gR t :=
      intervalIntegral.integral_nonneg hx.2 fun t _ ↦ by dsimp only [gR]; positivity
    linarith
  have hM₀_nonneg : 0 ≤ M₀ := by dsimp only [M₀]; have := sub_nonneg.mpr hcd; positivity
  have hpow : (FR x) ^ n ≤ (FR d) ^ n := pow_le_pow_left₀ hFRx_nonneg hFRx_le n
  have hmono : M₀ * (FR x) ^ n / (n.factorial : ℝ) ≤
      M₀ * (FR d) ^ n / (n.factorial : ℝ) := by
    gcongr
  exact ⟨h1.trans hmono, h2.trans hmono⟩

private lemma picard_differentiable {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) :
    ∀ (n : ℕ) {x : ℝ} (_hx : x ∈ Icc c d),
      Differentiable ℂ (fun lam ↦ picardY q a c y₀ y₁ n lam x) ∧
      Differentiable ℂ (fun lam ↦ picardY' q a c y₀ y₁ n lam x)
  | 0, _, _ => ⟨differentiable_const _, differentiable_const _⟩
  | n + 1, x, hx => by
    have ih := @picard_differentiable q a c d hcd hq y₀ y₁ n
    have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hq_cx : IntervalIntegrable q volume c x :=
      hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub)
    have hinv_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine hreal.congr fun k ↦ ?_
      rw [norm_inv]; congr 1; norm_cast
    have hinv_ne : ∀ᶠ k : ℕ in atTop, ((k : ℂ) + 1)⁻¹ ≠ 0 :=
      Eventually.of_forall fun k ↦ inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
    refine ⟨fun lam₀ ↦ ?_, fun lam₀ ↦ ?_⟩
    · set R : ℝ := ‖lam₀‖ + 2
      have hR : 0 ≤ R := by positivity
      obtain ⟨K, _, hK⟩ := picard_uniform_bound a hcd hq y₀ y₁ hR
      let B : ℝ := (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ)
      have h_int_at (lam : ℂ) : IntervalIntegrable (picardY' q a c y₀ y₁ n lam) volume c x := by
        have hc : ContinuousOn (picardY' q a c y₀ y₁ n lam) (uIcc c x) := by
          rw [uIcc_of_le hx.1]; exact (picard_continuousOn a hcd hq y₀ y₁ lam n).2.mono hsub
        exact hc.intervalIntegrable
      have h_dom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (bound := fun _ ↦ B)
        (F := fun lam t ↦ picardY' q a c y₀ y₁ n lam t)
        (F' := fun lam t ↦ deriv (fun z ↦ picardY' q a c y₀ y₁ n z t) lam)
        (x₀ := lam₀) (s := ball lam₀ 1) (ball_mem_nhds lam₀ zero_lt_one)
        (Eventually.of_forall fun lam ↦ (intervalIntegrable_iff.mp (h_int_at lam)).1)
        (h_int_at lam₀)
        (by
          refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
            (f := fun k : ℕ ↦ fun t ↦
              ((k : ℂ) + 1) *
                (picardY' q a c y₀ y₁ n (lam₀ + ((k : ℂ) + 1)⁻¹) t -
                  picardY' q a c y₀ y₁ n lam₀ t))
            (fun k ↦ ((intervalIntegrable_iff.mp (h_int_at _)).1.sub
              (intervalIntegrable_iff.mp (h_int_at _)).1).const_mul _)
            (ae_restrict_of_forall_mem (measurableSet_uIoc (a := c) (b := x)) fun t ht ↦ by
              rw [uIoc_of_le hx.1] at ht
              have hsl := ((ih (hsub ⟨ht.1.le, ht.2⟩)).2 lam₀).hasDerivAt.tendsto_slope_zero.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tendsto hinv_ne)
              simp only [Function.comp_def, smul_eq_mul, inv_inv] at hsl
              exact hsl))
        (Eventually.of_forall fun t ht lam hlam ↦ ?_)
        intervalIntegrable_const
        (Eventually.of_forall fun t ht lam _ ↦ ?_)
      · exact h_dom.2.differentiableAt
      · rw [uIoc_of_le hx.1] at ht
        have ht_cd : t ∈ Icc c d := hsub ⟨ht.1.le, ht.2⟩
        have h_sph : ∀ z ∈ sphere lam 1, ‖picardY' q a c y₀ y₁ n z t‖ ≤ B := by
          intro z hz
          rw [mem_sphere_iff_norm] at hz
          rw [mem_ball, dist_eq_norm] at hlam
          have hzR : z ∈ closedBall (0 : ℂ) R := by
            rw [mem_closedBall, dist_zero_right]
            have h1 := norm_sub_norm_le z lam
            have h2 := norm_sub_norm_le lam lam₀
            have hR_eq : R = ‖lam₀‖ + 2 := rfl
            linarith
          exact (hK n hzR ht_cd).2
        have hd_le := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
          zero_lt_one ((ih ht_cd).2.diffContOnCl) h_sph
        simpa using hd_le
      · rw [uIoc_of_le hx.1] at ht
        exact ((ih (hsub ⟨ht.1.le, ht.2⟩)).2 lam).hasDerivAt
    · set R : ℝ := ‖lam₀‖ + 2
      have hR : 0 ≤ R := by positivity
      obtain ⟨K, _, hK⟩ := picard_uniform_bound a hcd hq y₀ y₁ hR
      let B : ℝ := (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ)
      let F : ℂ → ℝ → ℂ := fun lam t ↦ (q t - lam * a ^ 2) * picardY q a c y₀ y₁ n lam t
      let F' : ℂ → ℝ → ℂ := fun lam t ↦
        -(a ^ 2) * picardY q a c y₀ y₁ n lam t +
          (q t - lam * a ^ 2) * deriv (fun z ↦ picardY q a c y₀ y₁ n z t) lam
      have h_int_y (lam : ℂ) : IntervalIntegrable (picardY q a c y₀ y₁ n lam) volume c x := by
        have hc : ContinuousOn (picardY q a c y₀ y₁ n lam) (uIcc c x) := by
          rw [uIcc_of_le hx.1]; exact (picard_continuousOn a hcd hq y₀ y₁ lam n).1.mono hsub
        exact hc.intervalIntegrable
      have h_int_at (lam : ℂ) : IntervalIntegrable (F lam) volume c x := by
        have hc : ContinuousOn (picardY q a c y₀ y₁ n lam) (uIcc c x) := by
          rw [uIcc_of_le hx.1]; exact (picard_continuousOn a hcd hq y₀ y₁ lam n).1.mono hsub
        exact (hq_cx.sub intervalIntegrable_const).mul_continuousOn hc
      have h_deriv_meas : AEStronglyMeasurable
          (fun t ↦ deriv (fun z ↦ picardY q a c y₀ y₁ n z t) lam₀)
          (volume.restrict (uIoc c x)) := by
        refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
          (f := fun k : ℕ ↦ fun t ↦
            ((k : ℂ) + 1) *
              (picardY q a c y₀ y₁ n (lam₀ + ((k : ℂ) + 1)⁻¹) t -
                picardY q a c y₀ y₁ n lam₀ t))
          (fun k ↦ ((intervalIntegrable_iff.mp (h_int_y _)).1.sub
            (intervalIntegrable_iff.mp (h_int_y _)).1).const_mul _)
          (ae_restrict_of_forall_mem (measurableSet_uIoc (a := c) (b := x)) fun t ht ↦ by
            rw [uIoc_of_le hx.1] at ht
            have hsl := ((ih (hsub ⟨ht.1.le, ht.2⟩)).1 lam₀).hasDerivAt.tendsto_slope_zero.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tendsto hinv_ne)
            simp only [Function.comp_def, smul_eq_mul, inv_inv] at hsl
            exact hsl)
      have hF'_meas : AEStronglyMeasurable (F' lam₀) (volume.restrict (uIoc c x)) := by
        have h1 : AEStronglyMeasurable
            (fun t ↦ -(a ^ 2) * picardY q a c y₀ y₁ n lam₀ t) (volume.restrict (uIoc c x)) :=
          (intervalIntegrable_iff.mp (h_int_y lam₀)).1.const_mul _
        have h2 : AEStronglyMeasurable
            (fun t ↦ (q t - lam₀ * a ^ 2) * deriv (fun z ↦ picardY q a c y₀ y₁ n z t) lam₀)
            (volume.restrict (uIoc c x)) :=
          (intervalIntegrable_iff.mp (hq_cx.sub intervalIntegrable_const)).1.mul h_deriv_meas
        exact h1.add h2
      have h_dom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (bound := fun t ↦ ‖a‖ ^ 2 * B + (‖q t‖ + (‖lam₀‖ + 1) * ‖a‖ ^ 2) * B)
        (F := F) (F' := F') (x₀ := lam₀) (s := ball lam₀ 1) (ball_mem_nhds lam₀ zero_lt_one)
        (Eventually.of_forall fun lam ↦ (intervalIntegrable_iff.mp (h_int_at lam)).1)
        (h_int_at lam₀) hF'_meas
        (Eventually.of_forall fun t ht lam hlam ↦ ?_)
        (((intervalIntegrable_const (c := ‖a‖ ^ 2 * B)).add
          ((hq_cx.norm.add intervalIntegrable_const).mul_const B)))
        (Eventually.of_forall fun t ht lam _ ↦ ?_)
      · exact h_dom.2.differentiableAt
      · rw [uIoc_of_le hx.1] at ht
        have ht_cd : t ∈ Icc c d := hsub ⟨ht.1.le, ht.2⟩
        rw [mem_ball, dist_eq_norm] at hlam
        have hlamR : lam ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall, dist_zero_right]
          calc
            ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
            _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖lam₀‖ := by linarith
            _ ≤ R := by dsimp only [R]; linarith
        have h_sph : ∀ z ∈ sphere lam 1, ‖picardY q a c y₀ y₁ n z t‖ ≤ B := by
          intro z hz
          rw [mem_sphere_iff_norm] at hz
          have hzR : z ∈ closedBall (0 : ℂ) R := by
            rw [mem_closedBall, dist_zero_right]
            have h1 := norm_sub_norm_le z lam
            have h2 := norm_sub_norm_le lam lam₀
            have hR_eq : R = ‖lam₀‖ + 2 := rfl
            linarith
          exact (hK n hzR ht_cd).1
        have hd_le : ‖deriv (fun z ↦ picardY q a c y₀ y₁ n z t) lam‖ ≤ B := by
          simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
            zero_lt_one ((ih ht_cd).1.diffContOnCl) h_sph
        have hy_le : ‖picardY q a c y₀ y₁ n lam t‖ ≤ B := (hK n hlamR ht_cd).1
        have hB_nonneg : 0 ≤ B := by
          dsimp only [B]; have := sub_nonneg.mpr hcd; positivity
        calc
          ‖F' lam t‖ ≤ ‖-(a ^ 2) * picardY q a c y₀ y₁ n lam t‖ +
              ‖(q t - lam * a ^ 2) * deriv (fun z ↦ picardY q a c y₀ y₁ n z t) lam‖ :=
            norm_add_le _ _
          _ = ‖a‖ ^ 2 * ‖picardY q a c y₀ y₁ n lam t‖ +
              ‖q t - lam * a ^ 2‖ * ‖deriv (fun z ↦ picardY q a c y₀ y₁ n z t) lam‖ := by
            rw [norm_mul, norm_mul, norm_neg, norm_pow]
          _ ≤ ‖a‖ ^ 2 * B + (‖q t‖ + (‖lam₀‖ + 1) * ‖a‖ ^ 2) * B := by
            have hq_le : ‖q t - lam * a ^ 2‖ ≤ ‖q t‖ + (‖lam₀‖ + 1) * ‖a‖ ^ 2 := by
              calc
                ‖q t - lam * a ^ 2‖ ≤ ‖q t‖ + ‖lam * a ^ 2‖ := norm_sub_le _ _
                _ = ‖q t‖ + ‖lam‖ * ‖a‖ ^ 2 := by rw [norm_mul, norm_pow]
                _ ≤ ‖q t‖ + (‖lam₀‖ + 1) * ‖a‖ ^ 2 := by
                  have : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
                    calc
                      ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
                      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
                      _ ≤ 1 + ‖lam₀‖ := by linarith
                      _ = ‖lam₀‖ + 1 := add_comm _ _
                  nlinarith [norm_nonneg a]
            exact add_le_add (mul_le_mul_of_nonneg_left hy_le (by positivity))
              (mul_le_mul hq_le hd_le (norm_nonneg _) (by positivity))
      · rw [uIoc_of_le hx.1] at ht
        have hd1 : HasDerivAt (fun z ↦ q t - z * a ^ 2) (-(a ^ 2)) lam := by
          simpa using ((hasDerivAt_id lam).mul_const (a ^ 2)).const_sub (q t)
        have hd2 := ((ih (hsub ⟨ht.1.le, ht.2⟩)).1 lam).hasDerivAt
        exact hd1.mul hd2

private noncomputable def picardSumY (q : ℝ → ℂ) (a : ℂ) (c : ℝ) (y₀ y₁ : ℂ)
    (lam : ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, picardY q a c y₀ y₁ n lam x

private noncomputable def picardSumY' (q : ℝ → ℂ) (a : ℂ) (c : ℝ) (y₀ y₁ : ℂ)
    (lam : ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, picardY' q a c y₀ y₁ n lam x

private lemma continuousOn_range_sum {f : ℕ → ℝ → ℂ} {s : Set ℝ}
    (hf : ∀ n : ℕ, ContinuousOn (f n) s) :
    ∀ N : ℕ, ContinuousOn (fun x ↦ ∑ n ∈ Finset.range N, f n x) s
  | 0 => by simp [continuousOn_const]
  | N + 1 => by
    simp only [Finset.sum_range_succ]
    exact (continuousOn_range_sum hf N).add (hf N)

private lemma picardSum_bound_setup {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) (lam : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧
      Summable (fun n : ℕ ↦
        (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ)) ∧
      ∀ (n : ℕ) {x : ℝ}, x ∈ Icc c d →
        ‖picardY q a c y₀ y₁ n lam x‖ ≤
          (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ) ∧
        ‖picardY' q a c y₀ y₁ n lam x‖ ≤
          (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ) := by
  have hlam_mem : lam ∈ closedBall (0 : ℂ) ‖lam‖ := by simp
  obtain ⟨K, hK0, hK⟩ := picard_uniform_bound a hcd hq y₀ y₁ (norm_nonneg lam)
  set M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
  have hsum : Summable (fun n : ℕ ↦ M₀ * K ^ n / (n.factorial : ℝ)) :=
    ((Real.summable_pow_div_factorial K).mul_left M₀).congr fun n ↦ by ring
  exact ⟨K, hK0, hsum, fun n _ hx ↦ hK n hlam_mem hx⟩

private lemma picardSum_continuousOn {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) (lam : ℂ) :
    ContinuousOn (picardSumY q a c y₀ y₁ lam) (Icc c d) ∧
      ContinuousOn (picardSumY' q a c y₀ y₁ lam) (Icc c d) := by
  obtain ⟨K, _, hsum, hK⟩ := picardSum_bound_setup a hcd hq y₀ y₁ lam
  refine ⟨?_, ?_⟩
  · exact (tendstoUniformlyOn_tsum_nat hsum fun n x hx ↦ (hK n hx).1).continuousOn
      (Eventually.of_forall (continuousOn_range_sum fun n ↦
        (picard_continuousOn a hcd hq y₀ y₁ lam n).1)).frequently
  · exact (tendstoUniformlyOn_tsum_nat hsum fun n x hx ↦ (hK n hx).2).continuousOn
      (Eventually.of_forall (continuousOn_range_sum fun n ↦
        (picard_continuousOn a hcd hq y₀ y₁ lam n).2)).frequently

private lemma hasDerivWithinAt_Icc_of_continuousOn {c d : ℝ} (hcd : c ≤ d)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc c d)) {x : ℝ} (hx : x ∈ Icc c d) :
    HasDerivWithinAt (fun u ↦ ∫ t in c..u, f t) (f x) (Icc c d) x := by
  let clamp : ℝ → ℝ := fun t ↦ max c (min d t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc c d := fun t ↦
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc c d, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let g : ℝ → ℂ := fun t ↦ f (clamp t)
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have h_eq : EqOn (fun u ↦ ∫ t in c..u, f t) (fun u ↦ ∫ t in c..u, g t) (Icc c d) := by
    intro u hu
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hu.1] at ht
    exact (congr_arg f (hclamp_eq t ⟨ht.1, ht.2.trans hu.2⟩)).symm
  have h1 : HasDerivWithinAt (fun u ↦ ∫ t in c..u, g t) (g x) (Icc c d) x :=
    (hg_cont.integral_hasStrictDerivAt c x).hasDerivAt.hasDerivWithinAt
  have h2 := h1.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn h_eq) (h_eq hx)
  simpa [g, hclamp_eq x hx] using h2

private lemma picardSum_at_c (q : ℝ → ℂ) (a : ℂ) (c : ℝ) (y₀ y₁ lam : ℂ) :
    picardSumY q a c y₀ y₁ lam c = y₀ ∧ picardSumY' q a c y₀ y₁ lam c = y₁ := by
  have h_at_c (n : ℕ) :
      picardY q a c y₀ y₁ n lam c = (if n = 0 then y₀ else 0) ∧
      picardY' q a c y₀ y₁ n lam c = (if n = 0 then y₁ else 0) := by
    cases n <;> simp [picardY, picardY']
  refine ⟨?_, ?_⟩
  · simp only [picardSumY]
    rw [tsum_congr (fun n ↦ (h_at_c n).1)]
    exact tsum_ite_eq 0 (fun _ : ℕ ↦ y₀)
  · simp only [picardSumY']
    rw [tsum_congr (fun n ↦ (h_at_c n).2)]
    exact tsum_ite_eq 0 (fun _ : ℕ ↦ y₁)

private lemma picardSum_hasDerivWithinAt {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) (lam : ℂ) :
    ∀ x ∈ Icc c d,
      HasDerivWithinAt (picardSumY q a c y₀ y₁ lam)
        (picardSumY' q a c y₀ y₁ lam x) (Icc c d) x := by
  obtain ⟨_, hy'_cont⟩ := picardSum_continuousOn a hcd hq y₀ y₁ lam
  obtain ⟨K, _, hsum, hK⟩ := picardSum_bound_setup a hcd hq y₀ y₁ lam
  have h_eq_int : EqOn (picardSumY q a c y₀ y₁ lam)
      (fun u ↦ y₀ + ∫ t in c..u, picardSumY' q a c y₀ y₁ lam t) (Icc c d) := by
    intro u hu
    have hsub_u : Icc c u ⊆ Icc c d := Icc_subset_Icc le_rfl hu.2
    have h_int_n (n : ℕ) : IntervalIntegrable (picardY' q a c y₀ y₁ n lam) volume c u := by
      have hc : ContinuousOn (picardY' q a c y₀ y₁ n lam) (uIcc c u) := by
        rw [uIcc_of_le hu.1]
        exact (picard_continuousOn a hcd hq y₀ y₁ lam n).2.mono hsub_u
      exact hc.intervalIntegrable
    have h_dom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := c) (b := u)
      (fun n _ ↦ (‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖) * K ^ n / (n.factorial : ℝ))
      (fun n ↦ (intervalIntegrable_iff.mp (h_int_n n)).1)
      (fun n ↦ Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le hu.1] at ht
        exact (hK n (hsub_u ⟨ht.1.le, ht.2⟩)).2)
      (Eventually.of_forall fun _ _ ↦ hsum)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le hu.1] at ht
        exact (Summable.of_norm_bounded hsum fun n ↦
          (hK n (hsub_u ⟨ht.1.le, ht.2⟩)).2).hasSum)
    have h_tail : (∑' n : ℕ, ∫ t in c..u, picardY' q a c y₀ y₁ n lam t) =
        picardSumY q a c y₀ y₁ lam u - y₀ := by
      have h_all : HasSum (fun n : ℕ ↦ picardY q a c y₀ y₁ n lam u)
          (picardSumY q a c y₀ y₁ lam u) :=
        (Summable.of_norm_bounded hsum fun n ↦ (hK n hu).1).hasSum
      have h1 := (hasSum_nat_add_iff' 1).mpr h_all
      have h1' := h1.tsum_eq
      simp only [Finset.sum_range_one, picardY] at h1'
      exact h1'
    dsimp only [picardSumY']
    rw [← h_dom.tsum_eq, h_tail]
    ring
  intro x hx
  have h2 : HasDerivWithinAt (fun u ↦ y₀ + ∫ t in c..u, picardSumY' q a c y₀ y₁ lam t)
      (picardSumY' q a c y₀ y₁ lam x) (Icc c d) x := by
    simpa using (hasDerivWithinAt_Icc_of_continuousOn hcd hy'_cont hx).const_add y₀
  exact h2.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn h_eq_int) (h_eq_int hx)

private lemma picardSum_integral_eq {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) (lam : ℂ) :
    ∀ x ∈ Icc c d,
      picardSumY' q a c y₀ y₁ lam x - y₁ =
        ∫ t in c..x, (q t - lam * a ^ 2) * picardSumY q a c y₀ y₁ lam t := by
  obtain ⟨K, _, hsum, hK⟩ := picardSum_bound_setup a hcd hq y₀ y₁ lam
  set M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
  intro x hx
  have hsub_x : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have hq_cx : IntervalIntegrable q volume c x :=
    hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_x)
  have h_int_n (n : ℕ) : IntervalIntegrable
      (fun t ↦ (q t - lam * a ^ 2) * picardY q a c y₀ y₁ n lam t) volume c x := by
    have hc : ContinuousOn (picardY q a c y₀ y₁ n lam) (uIcc c x) := by
      rw [uIcc_of_le hx.1]; exact (picard_continuousOn a hcd hq y₀ y₁ lam n).1.mono hsub_x
    exact (hq_cx.sub intervalIntegrable_const).mul_continuousOn hc
  let g_dom : ℝ → ℝ := fun t ↦ ‖q t - lam * a ^ 2‖
  have hg_dom_int : IntervalIntegrable g_dom volume c x :=
    (hq_cx.sub intervalIntegrable_const).norm
  have h_dom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := c) (b := x)
    (fun n t ↦ g_dom t * (M₀ * K ^ n / (n.factorial : ℝ)))
    (fun n ↦ (intervalIntegrable_iff.mp (h_int_n n)).1)
    (fun n ↦ Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hx.1] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK n (hsub_x ⟨ht.1.le, ht.2⟩)).1 (norm_nonneg _))
    (Eventually.of_forall fun t _ ↦ hsum.mul_left (g_dom t))
    (by
      have h_eq : (fun t ↦ ∑' n : ℕ, g_dom t * (M₀ * K ^ n / (n.factorial : ℝ))) =
          fun t ↦ g_dom t * ∑' n : ℕ, M₀ * K ^ n / (n.factorial : ℝ) := by
        ext t; exact tsum_mul_left
      rw [h_eq]
      exact hg_dom_int.mul_const _)
    (Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hx.1] at ht
      have hsum_y : HasSum (fun n : ℕ ↦ picardY q a c y₀ y₁ n lam t)
          (picardSumY q a c y₀ y₁ lam t) :=
        (Summable.of_norm_bounded hsum fun n ↦
          (hK n (hsub_x ⟨ht.1.le, ht.2⟩)).1).hasSum
      exact hsum_y.mul_left _)
  have h_all : HasSum (fun n : ℕ ↦ picardY' q a c y₀ y₁ n lam x) (picardSumY' q a c y₀ y₁ lam x) :=
    (Summable.of_norm_bounded hsum fun n ↦ (hK n hx).2).hasSum
  have h_shift : HasSum (fun n : ℕ ↦ picardY' q a c y₀ y₁ (n + 1) lam x)
      (picardSumY' q a c y₀ y₁ lam x - y₁) := by
    simpa [picardY'] using (hasSum_nat_add_iff' 1).mpr h_all
  exact (h_dom.unique h_shift).symm

private lemma picardSum_isIntervalODESol {q : ℝ → ℂ} (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) (lam : ℂ) :
    IsIntervalODESol q a lam c d (picardSumY q a c y₀ y₁ lam) (picardSumY' q a c y₀ y₁ lam) :=
  ⟨(picardSum_continuousOn a hcd hq y₀ y₁ lam).1,
    (picardSum_continuousOn a hcd hq y₀ y₁ lam).2,
    picardSum_hasDerivWithinAt a hcd hq y₀ y₁ lam,
    fun x hx ↦ by
      rw [(picardSum_at_c q a c y₀ y₁ lam).2]
      exact picardSum_integral_eq a hcd hq y₀ y₁ lam x hx⟩

/-- Parametric forward existence and entire holomorphicity in `λ ∈ ℂ`: on any compact interval
`[c, d]` with `q ∈ L¹(c, d)` and initial data `(y₀, y₁)`, there exists a family
`(y(λ, x), y'(λ, x))` solving `-y'' + q(x) y = λ a^2 y` with `y(λ, c) = y₀`, `y'(λ, c) = y₁`,
and entire in `λ ∈ ℂ` at every point `x ∈ [c, d]`. -/
theorem exists_parametric_intervalODESol_forward {q : ℝ → ℂ} (a : ℂ) {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) :
    ∃ y y' : ℂ → ℝ → ℂ,
      (∀ lam : ℂ, IsIntervalODESol q a lam c d (y lam) (y' lam)) ∧
      (∀ lam : ℂ, y lam c = y₀ ∧ y' lam c = y₁) ∧
      (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ y lam x)) ∧
      (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ y' lam x)) := by
  refine ⟨picardSumY q a c y₀ y₁, picardSumY' q a c y₀ y₁,
    picardSum_isIntervalODESol a hcd hq y₀ y₁,
    picardSum_at_c q a c y₀ y₁, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · intro lam₀
    set R : ℝ := ‖lam₀‖ + 1
    obtain ⟨K, _, hK⟩ := picard_uniform_bound a hcd hq y₀ y₁ (by positivity : 0 ≤ R)
    set M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
    have hsum : Summable (fun n : ℕ ↦ M₀ * K ^ n / (n.factorial : ℝ)) :=
      ((Real.summable_pow_div_factorial K).mul_left M₀).congr fun n ↦ by ring
    have hc := (tendstoUniformlyOn_tsum hsum
      (fun n lam hlam ↦ (hK n (ball_subset_closedBall hlam) hx).1)).tendstoLocallyUniformlyOn
    have hdiff_on := hc.differentiableOn
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦
        ((picard_differentiable a hcd hq y₀ y₁ n hx).1).differentiableOn) isOpen_ball
    have hmem : lam₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; dsimp only [R]; linarith
    exact hdiff_on.differentiableAt (isOpen_ball.mem_nhds hmem)
  · intro lam₀
    set R : ℝ := ‖lam₀‖ + 1
    obtain ⟨K, _, hK⟩ := picard_uniform_bound a hcd hq y₀ y₁ (by positivity : 0 ≤ R)
    set M₀ : ℝ := ‖y₀‖ + ‖y₁‖ * (d - c) + ‖y₁‖
    have hsum : Summable (fun n : ℕ ↦ M₀ * K ^ n / (n.factorial : ℝ)) :=
      ((Real.summable_pow_div_factorial K).mul_left M₀).congr fun n ↦ by ring
    have hc := (tendstoUniformlyOn_tsum hsum
      (fun n lam hlam ↦ (hK n (ball_subset_closedBall hlam) hx).2)).tendstoLocallyUniformlyOn
    have hdiff_on := hc.differentiableOn
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦
        ((picard_differentiable a hcd hq y₀ y₁ n hx).2).differentiableOn) isOpen_ball
    have hmem : lam₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; dsimp only [R]; linarith
    exact hdiff_on.differentiableAt (isOpen_ball.mem_nhds hmem)

/-- Parametric backward existence and entire holomorphicity in `λ ∈ ℂ`: on any compact interval
`[c, d]` with `q ∈ L¹(c, d)` and terminal data `(y_d, y'_d)`, there exists a family
`(y(λ, x), y'(λ, x))` solving `-y'' + q(x) y = λ a^2 y` with `y(λ, d) = y_d`, `y'(λ, d) = y'_d`,
and entire in `λ ∈ ℂ` at every point `x ∈ [c, d]`. -/
theorem exists_parametric_intervalODESol_backward {q : ℝ → ℂ} (a : ℂ) {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (yd y'd : ℂ) :
    ∃ y y' : ℂ → ℝ → ℂ,
      (∀ lam : ℂ, IsIntervalODESol q a lam c d (y lam) (y' lam)) ∧
      (∀ lam : ℂ, y lam d = yd ∧ y' lam d = y'd) ∧
      (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ y lam x)) ∧
      (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ y' lam x)) := by
  have hq_rev : IntervalIntegrable (fun u ↦ q (c + d - u)) volume c d := by
    simpa [add_sub_cancel_left, add_sub_cancel_right] using (hq.comp_sub_left (c + d)).symm
  obtain ⟨z, z', hz_sol, hz_init, hz_diff, hz'_diff⟩ :=
    exists_parametric_intervalODESol_forward a hcd hq_rev yd (-y'd)
  refine ⟨fun lam x ↦ z lam (c + d - x), fun lam x ↦ -z' lam (c + d - x),
    fun lam ↦ ?_, fun lam ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hrev := isIntervalODESol_rev hq_rev (hz_sol lam)
    have hq_eq : (fun u ↦ q (c + d - (c + d - u))) = q := by ext u; simp
    rw [hq_eq] at hrev
    simpa [sub_sub_cancel] using hrev
  · obtain ⟨h1, h2⟩ := hz_init lam
    simp [add_sub_cancel_right, h1, h2]
  · have hmap : c + d - x ∈ Icc c d := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact hz_diff (c + d - x) hmap
  · have hmap : c + d - x ∈ Icc c d := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact (hz'_diff (c + d - x) hmap).neg

/-- Forward existence at a fixed spectral parameter `lam : ℂ`. -/
theorem exists_intervalODESol_forward {q : ℝ → ℂ} (a : ℂ) {lam : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) :
    ∃ y y' : ℝ → ℂ, IsIntervalODESol q a lam c d y y' ∧ y c = y₀ ∧ y' c = y₁ := by
  obtain ⟨y, y', hsol, hinit, _, _⟩ := exists_parametric_intervalODESol_forward a hcd hq y₀ y₁
  exact ⟨y lam, y' lam, hsol lam, hinit lam⟩

/-- Backward existence at a fixed spectral parameter `lam : ℂ`. -/
theorem exists_intervalODESol_backward {q : ℝ → ℂ} (a : ℂ) {lam : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (yd y'd : ℂ) :
    ∃ y y' : ℝ → ℂ, IsIntervalODESol q a lam c d y y' ∧ y d = yd ∧ y' d = y'd := by
  obtain ⟨y, y', hsol, hinit, _, _⟩ := exists_parametric_intervalODESol_backward a hcd hq yd y'd
  exact ⟨y lam, y' lam, hsol lam, hinit lam⟩

end Papers.arxiv_2402_05697
