module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2408_10378.SemilinearFTISS

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Trajectory-Level Semilinear FTISS and Global Mild Existence (`Theorem 2` & `Remark 1`)

Formalizes trajectory-level FTISS estimates, disturbance-free settling-time bounds, and global mild
existence via radial truncation for Section 2.3 of Sun, Zheng, and Zhu (`arXiv:2408.10378v1`) under
standard Lean axioms:

* `Papers.«arxiv-2408.10378».quadratic_sub_le_integral_of_structuralBound_on`,
  `Papers.«arxiv-2408.10378».upperRightDini_quadratic_le_of_structuralBound`,
  `Papers.«arxiv-2408.10378».theorem2_mildSolution_ftiss_bound`,
  `Papers.«arxiv-2408.10378».remark1_mildSolution_settlingTime_le`: Yosida quadratic dissipation on
  `[t₁, t₂] ⊆ [0, T]`, trajectory-level Dini bound, Theorem 2 FTISS estimate, and Remark 1
  settling-time bound without assuming uniqueness.
* `Papers.«arxiv-2408.10378».radialRetract`,
  `Papers.«arxiv-2408.10378».exists_semilinearMildSolution_of_structuralBound`,
  `Papers.«arxiv-2408.10378».exists_semilinearMildSolution_of_structuralBound_of_finiteDimensional`,
  `Papers.«arxiv-2408.10378».exists_continuous_unbounded_on_closedBall_lp2`,
  `Papers.«arxiv-2408.10378».theorem2_part1_counterexample_without_boundedOnBounded`: global mild
  existence for `\eqref{mild-sol}` via radial retraction, finite-dimensional specialization, and
  `ℓ²(ℕ)` counterexamples showing that neither **(H5)** alone nor **(H4)**, **(H5)**, and
  `\eqref{ro}` without boundedness on bounded sets ensures global mild existence.

## Source correspondence

Reference: `ftiss.tex`, Section 2.3 (`\label{4}`, lines 540–622):
Theorem 2 (`\label{th2}`, `\eqref{ro}`, `\eqref{mild-sol}`), Remark 1 (`\label{Rem-1}`), and
Remark 2 (`\label{rem.2}`, lines 621–622, contrasting finite-dimensional structural verification in
`exists_semilinearMildSolution_of_structuralBound_of_finiteDimensional` with PDE verification in
`ParabolicFTISS`). Line 554 invokes Pazy (1983, Chapter 6, Corollary 2.3) under **(H4)** and
**(H5)** without boundedness of `Ξ` on bounded state sets; on `ℓ²(ℕ)`, **(H4)**, **(H5)**, and
`\eqref{ro}` do not imply global mild existence
(`theorem2_part1_counterexample_without_boundedOnBounded`), whereas boundedness on bounded state
sets repairs global mild existence (`exists_semilinearMildSolution_of_structuralBound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2408_10378

/-! ### 1. Interval Yosida Quadratic Dissipation Inequality -/

section IntervalYosida

variable {X U Uc : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace U] [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]

/-- **Interval Yosida quadratic dissipation inequality**: if `x` is an inhomogeneous mild solution
of `ẋ = A x + f(t)` on `[0, ∞)` with continuous forcing `f` satisfying
`f s = Ξ s (x s) (u s.toNNReal)` on `[0, T]`, then under `IsSemilinearStructuralBound` the
quadratic energy `⟨P x(t), x(t)⟩` satisfies the integral dissipation inequality on every
`[t₁, t₂] ⊆ [0, T]`. -/
theorem quadratic_sub_le_integral_of_structuralBound_on
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (u : Uc) (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s))
    {f : ℝ → X} (hf : ContinuousOn f (Ici 0)) {x₀ : X} {x : ℝ → X}
    (hx : TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator f x₀ x)
    {T : ℝ} (hf_eq : ∀ s ∈ Icc 0 T, f s = Ξ s (x s) (u s.toNNReal))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ⟪P (x t₂), x t₂⟫_ℝ - ⟪P (x t₁), x t₁⟫_ℝ ≤
      ∫ s in t₁..t₂, (-b * ‖x s‖ ^ τ + c * ‖x s‖ * ζ ‖u‖) := by
  rcases ht₁₂.eq_or_lt with rfl | ht_lt
  · simp
  · obtain ⟨hζ, hb_pos, hc_pos, hτ, hro_ineq⟩ := isSemilinearStructuralBound_iff.mp hro
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    have hIcc_sub : Icc t₁ t₂ ⊆ Icc 0 T := fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
    let μ_n : ℕ → ℝ := fun n ↦ max ω 0 + 1 + (n : ℝ)
    have hμ_gt : ∀ n : ℕ, ω < μ_n n := fun n ↦ by
      dsimp only [μ_n]; linarith [le_max_left ω 0, Nat.cast_nonneg (α := ℝ) n]
    have hμ_tend : Tendsto μ_n atTop atTop := tendsto_atTop_mono
      (fun n ↦ by dsimp only [μ_n]; linarith [le_max_right ω 0]) tendsto_natCast_atTop_atTop
    let R_n : ℕ → X →L[ℝ] X := fun n ↦ μ_n n • S.resolvent hb (μ_n n) (hμ_gt n)
    have hR_tend : ∀ y : X, Tendsto (fun n ↦ R_n n y) atTop (𝓝 y) := fun y ↦
      ((S.tendsto_smul_resolventFun_apply hb y).comp hμ_tend).congr fun n ↦ by
        dsimp only [R_n, Function.comp_def, smul_apply]; rw [S.resolventFun_of_lt hb (hμ_gt n)]; rfl
    have hR_bd : ∀ᶠ n in atTop, ‖R_n n‖ ≤ 2 * M :=
      ((Filter.tendsto_atTop.mp hμ_tend) (2 * |ω| + 1)).mono fun n hn ↦ by
        have hμ_nn : 0 ≤ μ_n n := by linarith [abs_nonneg ω]
        have hden : μ_n n / 2 ≤ μ_n n - ω := by linarith [le_abs_self ω]
        have hM_nn : 0 ≤ M := (zero_lt_one.trans_le hb.one_le).le
        dsimp only [R_n]; rw [norm_smul, Real.norm_of_nonneg hμ_nn]
        calc μ_n n * ‖S.resolvent hb (μ_n n) (hμ_gt n)‖
            ≤ μ_n n * (M / (μ_n n - ω)) :=
              mul_le_mul_of_nonneg_left (S.resolvent_norm_le hb (μ_n n) (hμ_gt n)) hμ_nn
          _ ≤ μ_n n * (M / (μ_n n / 2)) := by gcongr
          _ = 2 * M := by field_simp [show μ_n n ≠ 0 by linarith [abs_nonneg ω]]
    have hR_dom : ∀ (n : ℕ) (z : X), R_n n z ∈ S.domain := fun n z ↦
      S.domain.smul_mem (μ_n n) (S.resolvent_mem_domain hb (μ_n n) (hμ_gt n) z)
    let Φ_n : ℕ → ℝ → ℝ := fun n s ↦
      2 * ⟪P (S.generator ⟨R_n n (x s), S.generator_domain.symm ▸ hR_dom n (x s)⟩),
        R_n n (x s)⟫_ℝ + 2 * ⟪R_n n (f s), P (R_n n (x s))⟫_ℝ
    let Ψ : ℝ → ℝ := fun s ↦ -b * ‖x s‖ ^ τ + c * ‖x s‖ * ζ ‖u‖
    let rhs_n : ℕ → ℝ → ℝ := fun n s ↦
      (-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖) +
        2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ
    have hΦ_le : ∀ n : ℕ, ∀ s ∈ Ioc t₁ t₂, Φ_n n s ≤ rhs_n n s := fun n s hs ↦ by
      have hro_s := hro_ineq s (ht₁.trans_lt hs.1) (R_n n (x s)) (hR_dom n (x s)) u
      have hsplit : Φ_n n s =
          (2 * ⟪P (S.generator ⟨R_n n (x s), S.generator_domain.symm ▸ hR_dom n (x s)⟩),
            R_n n (x s)⟫_ℝ + 2 * ⟪Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ) +
            2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ := by
        dsimp only [Φ_n]; rw [add_assoc]; congr 1; rw [← mul_add, ← inner_add_left, add_sub_cancel]
      rw [hsplit]; dsimp only [rhs_n]; linarith
    have hrhs_tend_pt : ∀ s ∈ Icc t₁ t₂, Tendsto (fun n ↦ rhs_n n s) atTop (𝓝 (Ψ s)) := by
      intro s hs; have hRx_s := hR_tend (x s)
      have hΞ_tend : Tendsto (fun n ↦ Ξ s (R_n n (x s)) (u s.toNNReal)) atTop (𝓝 (f s)) := by
        rw [hf_eq s (hIcc_sub hs)]
        exact (hΞ.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
          fun _ ↦ ⟨(hIcc_sub hs).1, trivial, trivial⟩).continuousAt.tendsto.comp hRx_s
      have hdiff : Tendsto (fun n ↦ R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal))
          atTop (𝓝 0) := by simpa only [sub_self] using (hR_tend (f s)).sub hΞ_tend
      have h1 : Tendsto (fun n ↦ -b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖) atTop
          (𝓝 (Ψ s)) := (tendsto_const_nhds.mul ((Real.continuous_rpow_const
        (by linarith [hτ.1])).continuousAt.tendsto.comp hRx_s.norm)).add
          ((tendsto_const_nhds.mul hRx_s.norm).mul_const _)
      have h2 : Tendsto (fun n ↦ 2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
          P (R_n n (x s))⟫_ℝ) atTop (𝓝 0) := by
        have hP_tend : Tendsto (fun n ↦ P (R_n n (x s))) atTop (𝓝 (P (x s))) :=
          P.continuous.continuousAt.tendsto.comp hRx_s
        simpa only [inner_zero_left, mul_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (hdiff.inner hP_tend)
      simpa only [rhs_n, add_zero] using h1.add h2
    have hx_icc : ContinuousOn x (Icc t₁ t₂) :=
      hx.continuousOn.mono (hIcc_sub.trans Icc_subset_Ici_self)
    have hf_icc : ContinuousOn f (Icc t₁ t₂) := hf.mono (hIcc_sub.trans Icc_subset_Ici_self)
    have hK_img : IsCompact (x '' Icc t₁ t₂) := isCompact_Icc.image_of_continuousOn hx_icc
    obtain ⟨M_x, hMx_bd⟩ := hK_img.isBounded.exists_norm_le
    obtain ⟨M_f, hMf_bd⟩ := (isCompact_Icc.image_of_continuousOn hf_icc).isBounded.exists_norm_le
    let R_x : ℝ := max M_x 1; let R_f : ℝ := max M_f 1
    let G_pt : X × Icc t₁ t₂ → X := fun p ↦ Ξ p.2.1 (x p.2.1 + p.1) (u p.2.1.toNNReal)
    have hG_pt_cont : Continuous G_pt := by
      have hx_sub := hx.continuousOn.comp_continuous (f := fun s : Icc t₁ t₂ ↦ s.1)
        continuous_subtype_val fun s ↦ (hIcc_sub s.2).1
      exact hΞ.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
        (((hx_sub.comp continuous_snd).add continuous_fst).prodMk ((hu_cont.comp
          continuous_real_toNNReal).comp (continuous_subtype_val.comp continuous_snd))))
        fun p ↦ ⟨(hIcc_sub p.2.2).1, trivial, trivial⟩
    obtain ⟨δ_tube, hδ_pos, C_Ξ, hC_Ξ⟩ :
        ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ (h : X) (s : Icc t₁ t₂), ‖h‖ < δ → ‖G_pt (h, s)‖ ≤ C := by
      have : CompactSpace (Icc t₁ t₂) := isCompact_iff_compactSpace.mp isCompact_Icc
      obtain ⟨C₀, hC₀⟩ := (isCompact_univ (X := Icc t₁ t₂)).exists_bound_of_continuousOn
        (hG_pt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨δ, hδ_p, htube⟩ := isCompact_univ.exists_pos_forall_norm_lt
        (Q := fun (h : X) (s : Icc t₁ t₂) ↦ ‖G_pt (h, s)‖ ≤ max C₀ 0 + 1) fun s hs ↦
          (hG_pt_cont.continuousAt.norm.eventually_lt_const
            ((hC₀ s hs).trans_lt (by linarith [le_max_left C₀ 0]))).mono fun _ hz ↦ hz.le
      exact ⟨δ, hδ_p, max C₀ 0 + 1, fun h s hh ↦ htube hh s trivial⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hR_bd
    have hEqui : EquicontinuousOn (fun m (y : X) ↦ R_n (m + N₁) y) (x '' Icc t₁ t₂) := by
      refine (Metric.equicontinuous_of_continuity_modulus (fun r : ℝ ↦ (2 * M) * r) ?_ _
        fun y z m ↦ ?_).equicontinuousOn _
      · have htend : Tendsto (fun r : ℝ ↦ (2 * M) * r) (𝓝 0) (𝓝 ((2 * M) * 0)) :=
          (continuous_const.mul continuous_id : Continuous (fun r : ℝ ↦ (2 * M) * r)).tendsto 0
        simpa only [mul_zero] using htend
      · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact ((R_n (m + N₁)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hN₁ _ (Nat.le_add_left _ _)) (norm_nonneg _))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (EquicontinuousOn.tendstoUniformlyOn_of_tendsto hEqui hK_img
        fun y _ ↦ (hR_tend y).comp (tendsto_add_atTop_nat N₁)) δ_tube hδ_pos)
    let M_2 : ℝ := max (2 * M) 1
    let C_unif : ℝ := b * (M_2 * R_x) ^ τ + c * (M_2 * R_x) * ζ ‖u‖ +
      2 * (M_2 * R_f + max C_Ξ 0) * (‖P‖ * (M_2 * R_x))
    have hrhs_cont : ∀ n : ℕ, ContinuousOn (rhs_n n) (Icc t₁ t₂) := fun n ↦ by
      have hRx_c := (R_n n).continuous.comp_continuousOn hx_icc
      have hRf_c := (R_n n).continuous.comp_continuousOn hf_icc
      have hΞ_c : ContinuousOn (fun s ↦ Ξ s (R_n n (x s)) (u s.toNNReal)) (Icc t₁ t₂) :=
        hΞ.comp (continuousOn_id.prodMk (hRx_c.prodMk
          ((hu_cont.comp continuous_real_toNNReal).continuousOn.mono
            (hIcc_sub.trans Icc_subset_Ici_self))))
          fun s hs ↦ ⟨(hIcc_sub hs).1, trivial, trivial⟩
      exact ((continuousOn_const.mul ((Real.continuous_rpow_const
        (by linarith [hτ.1])).comp_continuousOn hRx_c.norm)).add
        ((continuousOn_const.mul hRx_c.norm).mul continuousOn_const)).add
        (continuousOn_const.mul ((hRf_c.sub hΞ_c).inner (P.continuous.comp_continuousOn hRx_c)))
    have h_dom : ∀ᶠ n in atTop, ∀ᵐ s ∂(volume.restrict (Ioc t₁ t₂)), ‖rhs_n n s‖ ≤ C_unif := by
      refine (hR_bd.and (eventually_ge_atTop (N₂ + N₁))).mono fun n ⟨hn, hn₀⟩ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2⟩
      have hRn_le : ‖R_n n‖ ≤ M_2 := hn.trans (le_max_left _ _)
      have hRx_le : ‖R_n n (x s)‖ ≤ M_2 * R_x := ((R_n n).le_opNorm _).trans (mul_le_mul hRn_le
        ((hMx_bd _ ⟨s, hsIcc, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
      have hRf_le : ‖R_n n (f s)‖ ≤ M_2 * R_f := ((R_n n).le_opNorm _).trans (mul_le_mul hRn_le
        ((hMf_bd _ ⟨s, hsIcc, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
      have htail : ‖R_n n (x s) - x s‖ < δ_tube := by
        have hadd : n - N₁ + N₁ = n := Nat.sub_add_cancel ((Nat.le_add_left N₁ N₂).trans hn₀)
        simpa [hadd, dist_eq_norm, norm_sub_rev] using
          hN₂ (n - N₁) (Nat.le_sub_of_add_le hn₀) (x s) ⟨s, hsIcc, rfl⟩
      have hΞ_le : ‖Ξ s (R_n n (x s)) (u s.toNNReal)‖ ≤ max C_Ξ 0 := by
        simpa only [G_pt, add_sub_cancel] using
          (hC_Ξ (R_n n (x s) - x s) ⟨s, hsIcc⟩ htail).trans (le_max_left _ _)
      have h1 : ‖-b * ‖R_n n (x s)‖ ^ τ‖ ≤ b * (M_2 * R_x) ^ τ := by
        rw [norm_mul, norm_neg, Real.norm_of_nonneg hb_pos.le,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hRx_le (by linarith [hτ.1])) hb_pos.le
      have h2 : ‖c * ‖R_n n (x s)‖ * ζ ‖u‖‖ ≤ c * (M_2 * R_x) * ζ ‖u‖ := by
        have hζ_nn : 0 ≤ ζ ‖u‖ := hζ.nonneg (norm_nonneg _)
        rw [Real.norm_of_nonneg (by positivity)]; gcongr
      have h3 : ‖2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal),
          P (R_n n (x s))⟫_ℝ‖ ≤ 2 * (M_2 * R_f + max C_Ξ 0) * (‖P‖ * (M_2 * R_x)) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
        have hd := (norm_sub_le (R_n n (f s))
          (Ξ s (R_n n (x s)) (u s.toNNReal))).trans (add_le_add hRf_le hΞ_le)
        have hPbd := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hRx_le (norm_nonneg P))
        calc 2 * |⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ|
            ≤ 2 * (‖R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal)‖ *
                ‖P (R_n n (x s))‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
          _ ≤ 2 * ((M_2 * R_f + max C_Ξ 0) * (‖P‖ * (M_2 * R_x))) := by gcongr
          _ = 2 * (M_2 * R_f + max C_Ξ 0) * (‖P‖ * (M_2 * R_x)) := by ring
      have ht1 := norm_add_le (-b * ‖R_n n (x s)‖ ^ τ + c * ‖R_n n (x s)‖ * ζ ‖u‖)
        (2 * ⟪R_n n (f s) - Ξ s (R_n n (x s)) (u s.toNNReal), P (R_n n (x s))⟫_ℝ)
      have ht2 := norm_add_le (-b * ‖R_n n (x s)‖ ^ τ) (c * ‖R_n n (x s)‖ * ζ ‖u‖)
      dsimp only [rhs_n, C_unif]; linarith
    have hRHS_tend : Tendsto (fun n ↦ ∫ s in Ioc t₁ t₂, rhs_n n s) atTop
        (𝓝 (∫ s in Ioc t₁ t₂, Ψ s)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_unif)
        (.of_forall fun n ↦ ((hrhs_cont n).aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
        h_dom (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hrhs_tend_pt s ⟨hs.1.le, hs.2⟩)
    have hLHS_tend : Tendsto (fun n ↦ ⟪P (R_n n (x t₂)), R_n n (x t₂)⟫_ℝ -
        ⟪P (R_n n (x t₁)), R_n n (x t₁)⟫_ℝ) atTop (𝓝 (⟪P (x t₂), x t₂⟫_ℝ - ⟪P (x t₁), x t₁⟫_ℝ)) :=
      ((P.continuous.continuousAt.tendsto.comp (hR_tend (x t₂))).inner (hR_tend (x t₂))).sub
        ((P.continuous.continuousAt.tendsto.comp (hR_tend (x t₁))).inner (hR_tend (x t₁)))
    have h_step : ∀ᶠ n in atTop,
        ⟪P (R_n n (x t₂)), R_n n (x t₂)⟫_ℝ - ⟪P (R_n n (x t₁)), R_n n (x t₁)⟫_ℝ ≤
          ∫ s in Ioc t₁ t₂, rhs_n n s := hR_bd.mono fun n _ ↦ by
      have hA_R : ∀ z : X, S.generator ⟨R_n n z, S.generator_domain.symm ▸ hR_dom n z⟩ =
          LinearPMap.yosidaApproximation S.generator (μ_n n) z := fun z ↦ by
        have hμ_res := S.mem_resolventSet_generator hb (hμ_gt n)
        have hdom_eq : (⟨R_n n z, S.generator_domain.symm ▸ hR_dom n z⟩ : S.generator.domain) =
            μ_n n • ⟨LinearPMap.resolvent S.generator (μ_n n) z,
              LinearPMap.resolvent_mem_domain hμ_res z⟩ :=
          Subtype.ext (by simp [R_n, S.generator_resolvent_eq hb (hμ_gt n)])
        rw [hdom_eq, S.generator.map_smul]
        exact (LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hμ_res z).symm
      have hΦ_cont0 : ContinuousOn (Φ_n n) (Icc 0 t₂) := by
        let B := LinearPMap.yosidaApproximation S.generator (μ_n n)
        have heq : EqOn (Φ_n n) (fun s ↦ 2 * ⟪P (B (x s)), R_n n (x s)⟫_ℝ +
            2 * ⟪R_n n (f s), P (R_n n (x s))⟫_ℝ) (Icc 0 t₂) := fun s _ ↦ by
          dsimp only [Φ_n]; rw [hA_R (x s)]
        refine ContinuousOn.congr ?_ heq
        have hx_c : ContinuousOn x (Icc 0 t₂) := hx.continuousOn.mono Icc_subset_Ici_self
        have hf_c : ContinuousOn f (Icc 0 t₂) := hf.mono Icc_subset_Ici_self
        exact (continuousOn_const.mul ((P.continuous.comp B.continuous).comp_continuousOn hx_c
          |>.inner ((R_n n).continuous.comp_continuousOn hx_c))).add
          (continuousOn_const.mul (((R_n n).continuous.comp_continuousOn hf_c).inner
            (P.continuous.comp_continuousOn ((R_n n).continuous.comp_continuousOn hx_c))))
      have hq2 := quadratic_sub_eq_intervalIntegral_yosida S hb (hμ_gt n) hP hf hx t₂
        (ht₁.trans ht₁₂)
      have hq1 := quadratic_sub_eq_intervalIntegral_yosida S hb (hμ_gt n) hP hf hx t₁ ht₁
      have hi1 : IntervalIntegrable (Φ_n n) volume 0 t₁ :=
        (uIcc_of_le ht₁ ▸ hΦ_cont0.mono (Icc_subset_Icc_right ht₁₂)).intervalIntegrable
      have hi2 : IntervalIntegrable (Φ_n n) volume t₁ t₂ :=
        (uIcc_of_le ht₁₂ ▸ hΦ_cont0.mono (Icc_subset_Icc_left ht₁)).intervalIntegrable
      have hdiff := congrArg₂ (· - ·) hq2 hq1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left,
        intervalIntegral.integral_of_le ht₁₂] at hdiff
      rw [show ⟪P (R_n n (x t₂)), R_n n (x t₂)⟫_ℝ - ⟪P (R_n n (x t₁)), R_n n (x t₁)⟫_ℝ =
        ∫ s in Ioc t₁ t₂, Φ_n n s by linarith]
      exact setIntegral_mono_on
        ((hΦ_cont0.mono (Icc_subset_Icc_left ht₁)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hrhs_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc (hΦ_le n)
    rw [intervalIntegral.integral_of_le ht₁₂]
    exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend h_step

/-! ### 2. Trajectory-Level Dini Dissipation, Theorem 2 Bound, and Remark 1 Settling Time -/

private lemma upperRightDini_quadratic_le_on
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (u : Uc) (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s))
    {f : ℝ → X} (hf : ContinuousOn f (Ici 0)) {x₀ : X} {x : ℝ → X}
    (hx : TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator f x₀ x)
    {T : ℝ} (hf_eq : ∀ s ∈ Icc 0 T, f s = Ξ s (x s) (u s.toNNReal))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 b) {t : ℝ} (ht : t ∈ Ico 0 T)
    (hux : ((c / ε₀) * ζ ‖u‖) ^ (1 / (τ - 1)) ≤ ‖x t‖) :
    let μ₂ : ℝ := max ‖P‖ μ₁; let σ₀ : ℝ := τ / 2; let M : ℝ := (b - ε₀) * μ₂ ^ (-σ₀)
    Real.upperRightDini (fun s ↦ ⟪P (x s), x s⟫_ℝ) t ≤
      ((-M * ⟪P (x t), x t⟫_ℝ ^ σ₀ : ℝ) : EReal) := by
  intro μ₂ σ₀ M; obtain ⟨hζ, -, hc_pos, hτ, -⟩ := isSemilinearStructuralBound_iff.mp hro
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hco.1 (le_max_right _ _)
  have hτ_sub : 0 < τ - 1 := sub_pos.mpr hτ.1
  let g_ext : ℝ → ℝ := fun r ↦ -b * ‖x (projIcc 0 T hT r)‖ ^ τ + c * ‖x (projIcc 0 T hT r)‖ * ζ ‖u‖
  have hg_cont : Continuous g_ext := by
    have hx_p : Continuous (fun r : ℝ ↦ x (projIcc 0 T hT r)) :=
      hx.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun r ↦ (projIcc 0 T hT r).2.1
    exact (continuous_const.mul ((Real.continuous_rpow_const (by linarith [hτ.1])).comp
      hx_p.norm)).add ((continuous_const.mul hx_p.norm).mul continuous_const)
  have hgt : g_ext t = -b * ‖x t‖ ^ τ + c * ‖x t‖ * ζ ‖u‖ := by
    simp [g_ext, projIcc_of_mem hT ⟨ht.1, ht.2.le⟩]
  have h_slope_tend : Tendsto (slope (fun s : ℝ ↦ ∫ r in t..s, g_ext r) t) (𝓝[>] t) (𝓝 (g_ext t)) :=
    (hasDerivAt_iff_tendsto_slope.mp (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable t t) (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt)).mono_left (nhdsWithin_mono _ fun _ hs ↦ ne_of_gt hs)
  have h_dini_g : Real.upperRightDini (fun s ↦ ⟪P (x s), x s⟫_ℝ) t ≤ ((g_ext t : ℝ) : EReal) := by
    rw [Real.upperRightDini_def]
    let L : EReal := Filter.limsup
      (fun s : ℝ ↦ ((slope (fun r ↦ ⟪P (x r), x r⟫_ℝ) t s : ℝ) : EReal)) (𝓝[>] t)
    have h_ev : ∀ ε > (0 : ℝ), L ≤ ((g_ext t + ε : ℝ) : EReal) := fun ε hε ↦ by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioo_mem_nhdsGT ht.2,
        h_slope_tend (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with s hs hlt
      have hq := quadratic_sub_le_integral_of_structuralBound_on S hP hro hΞ u hu_cont hf hx hf_eq
        ht.1 hs.1.le hs.2.le
      have hint_eq : (∫ r in t..s, (-b * ‖x r‖ ^ τ + c * ‖x r‖ * ζ ‖u‖)) = ∫ r in t..s, g_ext r :=
        intervalIntegral.integral_congr fun r hr ↦ by
          simp [g_ext, projIcc_of_mem hT
            ⟨ht.1.trans (uIcc_of_le hs.1.le ▸ hr).1, (uIcc_of_le hs.1.le ▸ hr).2.trans hs.2.le⟩]
      have hsl_le : slope (fun r ↦ ⟪P (x r), x r⟫_ℝ) t s ≤
          slope (fun w : ℝ ↦ ∫ r in t..w, g_ext r) t s := by
        simp only [slope_def_field, intervalIntegral.integral_same, sub_zero, ← hint_eq]
        exact div_le_div_of_nonneg_right hq (sub_pos.mpr hs.1).le
      exact EReal.coe_le_coe_iff.mpr (hsl_le.trans hlt.le)
    change L ≤ ((g_ext t : ℝ) : EReal); cases hL : L with
    | bot => exact bot_le
    | top => exact absurd (hL ▸ h_ev 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
    | coe v =>
        rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 := h_ev ε hε; rwa [hL, EReal.coe_le_coe_iff] at h1
  have hux' : c * ‖x t‖ * ζ ‖u‖ ≤ ε₀ * ‖x t‖ ^ τ := by
    rcases eq_or_ne ‖x t‖ 0 with hx0 | hx_ne
    · rw [hx0]; simp [Real.zero_rpow (by linarith [hτ.1] : τ ≠ 0)]
    · have hx_pos : 0 < ‖x t‖ := lt_of_le_of_ne (norm_nonneg _) hx_ne.symm
      have hb0 : 0 ≤ (c / ε₀) * ζ ‖u‖ :=
        mul_nonneg (div_nonneg hc_pos.le hε₀.1.le) (hζ.nonneg (norm_nonneg _))
      have hpow : (c / ε₀) * ζ ‖u‖ ≤ ‖x t‖ ^ (τ - 1) := by
        have hbase := Real.rpow_le_rpow (Real.rpow_nonneg hb0 _) hux hτ_sub.le
        rwa [← Real.rpow_mul hb0, one_div_mul_cancel hτ_sub.ne', Real.rpow_one] at hbase
      have hrpow_add : ‖x t‖ * ‖x t‖ ^ (τ - 1) = ‖x t‖ ^ τ := by
        rw [mul_comm, ← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
      calc c * ‖x t‖ * ζ ‖u‖ = (ε₀ * ‖x t‖) * ((c / ε₀) * ζ ‖u‖) := by field_simp [hε₀.1.ne']
        _ ≤ (ε₀ * ‖x t‖) * ‖x t‖ ^ (τ - 1) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hε₀.1.le hx_pos.le)
        _ = ε₀ * ‖x t‖ ^ τ := by rw [mul_assoc, hrpow_add]
  have hgt_le : g_ext t ≤ -M * ⟪P (x t), x t⟫_ℝ ^ σ₀ := by
    have hpow_ge : (μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P (x t), x t⟫_ℝ ^ (1 / 2 : ℝ)) ^ τ ≤ ‖x t‖ ^ τ :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hμ₂_pos.le _)
        (Real.rpow_nonneg (hco.inner_nonneg _) _))
        (hco.sqrt_inner_le_norm hμ₂_pos (le_max_left _ _) (x t)) (by linarith [hτ.1])
    have hmul_pow : (μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P (x t), x t⟫_ℝ ^ (1 / 2 : ℝ)) ^ τ =
        μ₂ ^ (-σ₀) * ⟪P (x t), x t⟫_ℝ ^ σ₀ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hμ₂_pos.le _) (Real.rpow_nonneg (hco.inner_nonneg _) _),
        ← Real.rpow_mul hμ₂_pos.le, ← Real.rpow_mul (hco.inner_nonneg _)]
      congr 2 <;> dsimp only [σ₀] <;> ring
    have hstep : -(b - ε₀) * ‖x t‖ ^ τ ≤ -(b - ε₀) * (μ₂ ^ (-σ₀) * ⟪P (x t), x t⟫_ℝ ^ σ₀) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hmul_pow ▸ hpow_ge) (sub_nonneg.mpr hε₀.2.le)
    dsimp only [M]; linarith
  exact h_dini_g.trans (EReal.coe_le_coe_iff.mpr hgt_le)

/-- **Trajectory-level upper-right Dini dissipation**: along any global mild solution `x` of
`ẋ = A x + Ξ(t, x, u(t))` under `IsSemilinearStructuralBound`, whenever `0 ≤ t` and
`χ(‖u‖) ≤ ‖x(t)‖`, `D⁺(s ↦ ⟨P x(s), x(s)⟩)(t) ≤ -M ⟨P x(t), x(t)⟩ ^ (τ / 2)`. -/
theorem upperRightDini_quadratic_le_of_structuralBound
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (u : Uc) (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s)) {x₀ : X} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ x)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 b) {t : ℝ} (ht : 0 ≤ t)
    (hux : ((c / ε₀) * ζ ‖u‖) ^ (1 / (τ - 1)) ≤ ‖x t‖) :
    let μ₂ : ℝ := max ‖P‖ μ₁
    let σ₀ : ℝ := τ / 2
    let M : ℝ := (b - ε₀) * μ₂ ^ (-σ₀)
    Real.upperRightDini (fun s ↦ ⟪P (x s), x s⟫_ℝ) t ≤
      ((-M * ⟪P (x t), x t⟫_ℝ ^ σ₀ : ℝ) : EReal) := by
  have hf : ContinuousOn (fun s ↦ Ξ s (x s) (u s.toNNReal)) (Ici 0) :=
    hΞ.comp (continuousOn_id.prodMk (hx.continuousOn.prodMk
      (hu_cont.comp continuous_real_toNNReal).continuousOn)) fun s hs ↦ ⟨hs, trivial, trivial⟩
  exact upperRightDini_quadratic_le_on S hco hP hro hΞ u hu_cont hf
    (hx.isInhomogeneousMildSolution hf) (T := t + 1) (fun _ _ ↦ rfl) hε₀ ⟨ht, lt_add_one t⟩ hux

/-- **Trajectory-level semilinear FTISS**: under `IsSemilinearStructuralBound`, there exist
comparison functions `β ∈ GKL` and `γ ∈ K` depending only on `(P, μ₁, ζ, b, c, τ)` such that
every global mild solution `x` of `ẋ = A x + Ξ(t, x, u(t))` satisfies
`‖x(t)‖ ≤ β(‖x₀‖, t) + γ(‖u‖)` for `t ≥ 0`. -/
theorem theorem2_mildSolution_ftiss_bound
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ)) :
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassGKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : X) (u : Uc), Continuous (fun s : ℝ≥0 ↦ u s) →
        ∀ {x : ℝ → X}, IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ x →
          ∀ {t : ℝ}, 0 ≤ t → ‖x t‖ ≤ β ‖x₀‖ t + γ ‖u‖ := by
  obtain ⟨hζ, hb_pos, hc_pos, hτ, -⟩ := isSemilinearStructuralBound_iff.mp hro
  let ε₀ : ℝ := b / 2; have hε₀ : ε₀ ∈ Ioo 0 b := ⟨half_pos hb_pos, half_lt_self hb_pos⟩
  let μ₂ : ℝ := max ‖P‖ μ₁; have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hco.1 (le_max_right _ _)
  let σ₀ : ℝ := τ / 2
  have hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [σ₀]; linarith [hτ.1], by dsimp only [σ₀]; linarith [hτ.2]⟩
  let M : ℝ := (b - ε₀) * μ₂ ^ (-σ₀)
  have hM : 0 < M := mul_pos (sub_pos.mpr hε₀.2) (Real.rpow_pos_of_pos hμ₂_pos _)
  let α₁ : ℝ → ℝ := fun r ↦ μ₁ * r ^ 2; let α₂ : ℝ → ℝ := fun r ↦ μ₂ * r ^ 2
  let χ : ℝ → ℝ := fun r ↦ ((c / ε₀) * ζ r) ^ (1 / (τ - 1))
  have hα₁ : ODE.IsClassKInf α₁ := by
    simpa [α₁, Real.rpow_two] using isClassKInf_const_mul_rpow hco.1 zero_lt_two
  have hα₂ : ODE.IsClassKInf α₂ := by
    simpa [α₂, Real.rpow_two] using isClassKInf_const_mul_rpow hμ₂_pos zero_lt_two
  have hχ : ODE.IsClassK χ := isClassK_rpow_comp
    (hζ.const_mul (div_pos hc_pos hε₀.1)) (one_div_pos.mpr (sub_pos.mpr hτ.1))
  refine ⟨fun s r ↦ kInftyInv α₁ (ftissDecayAux M σ₀ (α₂ s) r), kInftyInv α₁ ∘ α₂ ∘ χ,
    (isClassGKL_ftissDecayAux hM hσ₀).comp_classK (isClassKInf_kInftyInv hα₁).isClassK
      hα₂.isClassK, (isClassKInf_kInftyInv hα₁).isClassK.comp (hα₂.isClassK.comp hχ),
    fun x₀ u hu_cont {x} hx {t} ht ↦ ?_⟩
  let g : ℝ → ℝ := fun r ↦ ⟪P (x r), x r⟫_ℝ; let C : ℝ := α₂ (χ ‖u‖)
  have hC_nn : 0 ≤ C := hα₂.isClassK.nonneg (hχ.nonneg (norm_nonneg u))
  have hdec_nn : 0 ≤ ftissDecayAux M σ₀ (α₂ ‖x₀‖) t :=
    (isClassGKL_ftissDecayAux hM hσ₀).nonneg (hα₂.isClassK.nonneg (norm_nonneg x₀)) ht
  have hβ_nn := kInftyInv_nonneg hα₁ hdec_nn; have hγ_nn := kInftyInv_nonneg hα₁ hC_nn
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((P.continuous.inner continuous_id).comp_continuousOn hx.continuousOn).mono Icc_subset_Ici_self
  have hsand : ∀ z : X, α₁ ‖z‖ ≤ ⟪P z, z⟫_ℝ ∧ ⟪P z, z⟫_ℝ ≤ α₂ ‖z‖ := fun z ↦
    ⟨hco.2 z, (inner_apply_self_le_opNorm_mul_sq P z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖z‖))⟩
  have hdini_above : ∀ r : ℝ, 0 ≤ r → C < g r →
      Real.upperRightDini g r ≤ ((-M * g r ^ σ₀ : ℝ) : EReal) := fun r hr hgt ↦
    upperRightDini_quadratic_le_of_structuralBound S hco hP hro hΞ u hu_cont hx hε₀ hr
      (hα₂.isClassK.lt_of_apply_lt (hχ.nonneg (norm_nonneg u)) (norm_nonneg _)
        (hgt.trans_le (hsand (x r)).2)).le
  dsimp only [Function.comp_apply]; by_cases henter : ∃ s ∈ Icc 0 t, g s ≤ C
  · obtain ⟨s, hs, hgs⟩ := henter
    have hgt : g t ≤ C := le_of_continuousOn_of_upperRightDini_nonpos_above
      (hg_cont.mono (Icc_subset_Icc_left hs.1)) hgs
      (fun r hr hgr ↦ (hdini_above r (hs.1.trans hr.1.le) hgr).trans
        (EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le)
          (Real.rpow_nonneg (hco.inner_nonneg _) _)))) t ⟨hs.2, le_rfl⟩
    linarith [(le_kInftyInv_iff hα₁ (norm_nonneg _) hC_nn).mpr ((hsand (x t)).1.trans hgt)]
  · push Not at henter
    have hdecay := le_ftissDecayAux_of_upperRightDini_le hM hσ₀ hg_cont
      (fun r _ ↦ hco.inner_nonneg _)
      (fun r hr _ ↦ hdini_above r hr.1.le (henter r ⟨hr.1.le, hr.2.le⟩)) t ⟨ht, le_rfl⟩
    have hmono := monotoneOn_ftissDecayAux_left hM hσ₀ t (hco.inner_nonneg x₀)
      (hα₂.isClassK.nonneg (norm_nonneg x₀)) (hsand x₀).2
    rw [show g 0 = ⟪P x₀, x₀⟫_ℝ by simp [g, hx.apply_zero]] at hdecay
    linarith [(le_kInftyInv_iff hα₁ (norm_nonneg _) hdec_nn).mpr
      ((hsand (x t)).1.trans (hdecay.trans hmono))]

/-- **Trajectory-level disturbance-free settling time**: when `‖u‖ = 0`, every global mild
solution `x` of `ẋ = A x + Ξ(t, x, u(t))` from `x₀` reaches `0` by time
`2 * ‖P‖ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2)`. -/
theorem remark1_mildSolution_settlingTime_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    {x₀ : X} {u : Uc} (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s)) (hu : ‖u‖ = 0)
    {x : ℝ → X} (hx : IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ x) {t : ℝ}
    (ht : 2 * ‖P‖ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2) ≤ t) :
    x t = 0 := by
  by_cases hX : Nontrivial X; swap
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX; exact Subsingleton.elim _ _
  have ht_max : 2 * max ‖P‖ μ₁ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2) ≤ t := by
    rwa [max_eq_left hco.le_opNorm]
  obtain ⟨hζ, hb_pos, -, hτ, -⟩ := isSemilinearStructuralBound_iff.mp hro
  let μ₂ : ℝ := max ‖P‖ μ₁; let σ₀ : ℝ := τ / 2
  let Tstar : ℝ := 2 * μ₂ ^ (τ / 2) / ((2 - τ) * b) * ⟪P x₀, x₀⟫_ℝ ^ (1 - τ / 2)
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hco.1 (le_max_right _ _)
  have hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [σ₀]; linarith [hτ.1], by dsimp only [σ₀]; linarith [hτ.2]⟩
  have h2mτ : 0 < 2 - τ := sub_pos.mpr hτ.2
  have h_eps : ∀ {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 b) {s : ℝ} (hs0 : 0 ≤ s),
      ftissSettlingTime ((b - ε₀) * μ₂ ^ (-σ₀)) σ₀ ⟪P x₀, x₀⟫_ℝ ≤ s → x s = 0 := by
    intro ε₀ hε₀ s hs0 hsettle
    have hM : 0 < (b - ε₀) * μ₂ ^ (-σ₀) :=
      mul_pos (sub_pos.mpr hε₀.2) (Real.rpow_pos_of_pos hμ₂_pos _)
    have hχ0 : ((c / ε₀) * ζ ‖u‖) ^ (1 / (τ - 1)) = 0 := by
      rw [hu, hζ.map_zero, mul_zero, Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hτ.1)).ne']
    have hdecay := le_ftissDecayAux_of_upperRightDini_le (f := fun r ↦ ⟪P (x r), x r⟫_ℝ) hM hσ₀
      (((P.continuous.inner continuous_id).comp_continuousOn hx.continuousOn).mono
        Icc_subset_Ici_self)
      (fun r _ ↦ hco.inner_nonneg _)
      (fun r hr _ ↦ upperRightDini_quadratic_le_of_structuralBound S hco hP hro hΞ u hu_cont hx
        hε₀ hr.1.le (by rw [hχ0]; exact norm_nonneg _)) s ⟨hs0, le_rfl⟩
    rw [hx.apply_zero, ftissDecayAux_eq_zero_of_ge hsettle] at hdecay
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right ((hco.2 (x s)).trans hdecay) hco.1) (sq_nonneg _)))
  rcases (hco.inner_nonneg x₀).eq_or_lt with hV0 | hVpos
  · have hT0 : Tstar = 0 := by
      dsimp only [Tstar]; rw [← hV0, Real.zero_rpow (by linarith [hτ.2]), mul_zero]
    have hft0 : ftissSettlingTime ((b - b / 2) * μ₂ ^ (-σ₀)) σ₀ ⟪P x₀, x₀⟫_ℝ = 0 := by
      rw [ftissSettlingTime_def, ← hV0, Real.zero_rpow (sub_pos.mpr hσ₀.2).ne', zero_div]
    exact h_eps ⟨half_pos hb_pos, half_lt_self hb_pos⟩ (hT0 ▸ ht_max) (hft0 ▸ (hT0 ▸ ht_max))
  · have hTstar_pos : 0 < Tstar := by
      have := Real.rpow_pos_of_pos hμ₂_pos (τ / 2)
      have := Real.rpow_pos_of_pos hVpos (1 - τ / 2); dsimp only [Tstar]; positivity
    have h_gt : ∀ s : ℝ, Tstar < s → x s = 0 := fun s hs ↦ by
      have hs_pos : 0 < s := hTstar_pos.trans hs; have hdiff_pos : 0 < s - Tstar := sub_pos.mpr hs
      let ε₀ : ℝ := min (b / 2) (b * (s - Tstar) / (2 * s))
      have hε₀ : ε₀ ∈ Ioo 0 b := ⟨lt_min (half_pos hb_pos) (by positivity),
        (min_le_left _ _).trans_lt (half_lt_self hb_pos)⟩
      have hbe_pos : 0 < b - ε₀ := sub_pos.mpr hε₀.2
      have hT_eq : ftissSettlingTime ((b - ε₀) * μ₂ ^ (-σ₀)) σ₀ ⟪P x₀, x₀⟫_ℝ =
          (b / (b - ε₀)) * Tstar := by
        rw [ftissSettlingTime_def]; dsimp only [σ₀, Tstar]
        rw [show (1 : ℝ) - τ / 2 = (2 - τ) / 2 by ring, Real.rpow_neg hμ₂_pos.le]
        field_simp [hbe_pos.ne', hb_pos.ne', h2mτ.ne', (Real.rpow_pos_of_pos hμ₂_pos (τ / 2)).ne']
      have hε₀_le : ε₀ ≤ b * (s - Tstar) / (2 * s) := min_le_right _ _
      have h_le_s : (b / (b - ε₀)) * Tstar ≤ s := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hbe_pos]
        have h1 : 2 * s * ε₀ ≤ b * (s - Tstar) := (le_div_iff₀' (by positivity)).mp hε₀_le
        have h2 : ε₀ * s ≤ b * (s - Tstar) := by nlinarith [hε₀.1.le, hs_pos]
        linarith
      exact h_eps hε₀ hs_pos.le (hT_eq ▸ h_le_s)
    rcases lt_or_eq_of_le ht_max with hlt | heq
    · exact h_gt t hlt
    · have hT_eq : Tstar = t := heq
      rw [← hT_eq]
      have hseq_tend : Tendsto (fun n : ℕ ↦ Tstar + 1 / ((n : ℝ) + 1)) atTop (𝓝 Tstar) := by
        simpa [one_div] using
          (tendsto_const_nhds (x := Tstar)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have htend_x : Tendsto (fun n : ℕ ↦ x (Tstar + 1 / ((n : ℝ) + 1))) atTop (𝓝 (x Tstar)) :=
        (hx.continuousOn.continuousAt (Ici_mem_nhds hTstar_pos)).tendsto.comp hseq_tend
      exact tendsto_nhds_unique htend_x (tendsto_const_nhds.congr
        fun n ↦ (h_gt _ (lt_add_of_pos_right _ (by positivity))).symm)

end IntervalYosida

/-! ### 3. Radial Retraction and Global Mild Solution Existence (`\eqref{mild-sol}`) -/

section RadialTruncation

/-- Radial retraction onto the closed ball of radius `R` in a real normed space:
`radialRetract R x = (R / max R ‖x‖) • x`. For `0 < R`, `max R ‖x‖ ≥ R > 0` everywhere. -/
def radialRetract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (R : ℝ) (x : X) : X :=
  (R / max R ‖x‖) • x

/-- Definitional expansion of `radialRetract`. -/
theorem radialRetract_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (R : ℝ) (x : X) :
    radialRetract R x = (R / max R ‖x‖) • x := by rfl

/-- Evaluation of `radialRetract` at `0`. -/
@[simp]
theorem radialRetract_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (R : ℝ) :
    radialRetract R (0 : X) = 0 := by simp [radialRetract_def]

/-- Continuity of `radialRetract R` for `0 < R`. -/
theorem continuous_radialRetract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) : Continuous (radialRetract R : X → X) := by
  rw [show (radialRetract R : X → X) = fun x ↦ (R / max R ‖x‖) • x from
    funext (radialRetract_def R)]
  exact (continuous_const.div (continuous_const.max continuous_norm)
    fun x ↦ (hR.trans_le (le_max_left R ‖x‖)).ne').smul continuous_id

/-- Norm bound `‖radialRetract R x‖ ≤ R` for `0 < R`. -/
theorem norm_radialRetract_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) (x : X) : ‖radialRetract R x‖ ≤ R := by
  have hmax_pos : 0 < max R ‖x‖ := hR.trans_le (le_max_left R ‖x‖)
  rw [radialRetract_def, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmax_pos.le),
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_of_le_one_right hR.le ((div_le_one hmax_pos).mpr (le_max_right R ‖x‖))

/-- Identity property `radialRetract R x = x` inside the closed ball `‖x‖ ≤ R` (`0 < R`). -/
theorem radialRetract_of_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) {x : X} (hx : ‖x‖ ≤ R) : radialRetract R x = x := by
  rw [radialRetract_def, max_eq_left hx, div_self hR.ne', one_smul]

variable {X U Uc : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace U] [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]

/-- **Global semilinear mild existence via radial truncation**: under immediate compactness of `S`,
continuity of `Ξ`, coercivity and positivity of `P`, `IsSemilinearStructuralBound`, and
boundedness of `y ↦ Ξ(t, y, u(t))` on bounded subsets of `[0, T] × X`, the semilinear evolution
equation admits a global mild solution on `[0, ∞)` for every `x₀ : X`. -/
theorem exists_semilinearMildSolution_of_structuralBound
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hcomp : S.IsImmediatelyCompact)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (u : Uc) (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s))
    (hbd : ∀ (T R : ℝ), 0 ≤ T → 0 ≤ R →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ y : X, ‖y‖ ≤ R → ‖Ξ t y (u t.toNNReal)‖ ≤ K)
    (x₀ : X) :
    ∃ x : ℝ → X, IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ x := by
  obtain ⟨hζ, hb_pos, hc_pos, -, -⟩ := isSemilinearStructuralBound_iff.mp hro
  let ε₀ : ℝ := b / 2; have hε₀ : ε₀ ∈ Ioo 0 b := ⟨half_pos hb_pos, half_lt_self hb_pos⟩
  let μ₂ : ℝ := max ‖P‖ μ₁; have hμ₁_pos : 0 < μ₁ := hco.1
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos (le_max_right _ _)
  let χ_u : ℝ := ((c / ε₀) * ζ ‖u‖) ^ (1 / (τ - 1))
  have hχ_nn : 0 ≤ χ_u := Real.rpow_nonneg
    (mul_nonneg (div_nonneg hc_pos.le hε₀.1.le) (hζ.nonneg (norm_nonneg u))) _
  let V_max : ℝ := max ⟪P x₀, x₀⟫_ℝ (μ₂ * χ_u ^ 2)
  have hVmax_nn : 0 ≤ V_max := (hco.inner_nonneg x₀).trans (le_max_left _ _)
  let R : ℝ := Real.sqrt ((V_max + 1) / μ₁)
  have hdiv_pos : 0 < (V_max + 1) / μ₁ := div_pos (by linarith) hμ₁_pos
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdiv_pos
  have hR_sq : μ₁ * R ^ 2 = V_max + 1 := by
    dsimp only [R]; rw [Real.sq_sqrt hdiv_pos.le, mul_div_cancel₀ _ hμ₁_pos.ne']
  have hx₀_lt_R : ‖x₀‖ < R := by
    have hsq_lt : ‖x₀‖ ^ 2 < R ^ 2 := lt_of_mul_lt_mul_left
      ((hco.2 x₀).trans_lt ((le_max_left ⟪P x₀, x₀⟫_ℝ (μ₂ * χ_u ^ 2)).trans_lt
        (by linarith [hR_sq] : V_max < μ₁ * R ^ 2))) hμ₁_pos.le
    nlinarith [norm_nonneg x₀, hR_pos]
  let G_R : ℝ → X → X := fun s y ↦ Ξ s (radialRetract R y) (u s.toNNReal)
  have hGR_cont : ContinuousOn (fun p : ℝ × X ↦ G_R p.1 p.2) (Ici 0 ×ˢ univ) :=
    hΞ.comp (continuous_fst.continuousOn.prodMk
      (((continuous_radialRetract hR_pos).comp continuous_snd).continuousOn.prodMk
        ((hu_cont.comp (continuous_real_toNNReal.comp continuous_fst)).continuousOn)))
      fun p hp ↦ ⟨hp.1, trivial, trivial⟩
  obtain ⟨x_R, hxR⟩ := exists_semilinearMildSolution_of_isImmediatelyCompact S hcomp hGR_cont
    (fun T hT ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hbd T R hT hR_pos.le
      exact ⟨K, 0, hK_nn, le_rfl, fun t ht y ↦ by
        simpa using hK t ht (radialRetract R y) (norm_radialRetract_le hR_pos y)⟩) x₀
  have hxR_le : ∀ t : ℝ, 0 ≤ t → ‖x_R t‖ ≤ R := by
    intro T hT; by_contra! hRT
    let B : Set ℝ := Icc 0 T ∩ (fun s ↦ ‖x_R s‖) ⁻¹' Ici R
    have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B :=
      (((hxR.continuousOn.mono Icc_subset_Ici_self).norm).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).csInf_mem ⟨T, ⟨hT, le_rfl⟩, hRT.le⟩ hB_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
      linarith [show R ≤ ‖x₀‖ by simpa [B, ← h0, hxR.apply_zero] using ht₁_mem.2]
    have hxR_on_t₁ : ∀ s ∈ Icc 0 t₁, ‖x_R s‖ ≤ R := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hslt
      · by_contra! hgt
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
          ((hxR.continuousOn.norm.continuousAt (Ici_mem_nhds ht₁_pos)) (Ioi_mem_nhds hgt))
        let s' : ℝ := max (t₁ / 2) (t₁ - δ / 2)
        have hs'_lt : s' < t₁ := max_lt (half_lt_self ht₁_pos) (by linarith)
        have hs'_gt : R < ‖x_R s'‖ := hball (by
          rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
          linarith [le_max_right (t₁ / 2) (t₁ - δ / 2)])
        exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨(half_pos ht₁_pos).le.trans (le_max_left _ _),
          hs'_lt.le.trans ht₁_mem.1.2⟩, hs'_gt.le⟩) hs'_lt
      · by_contra! hgt
        exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨hs.1, hslt.le.trans ht₁_mem.1.2⟩, hgt.le⟩) hslt
    have hf_R : ContinuousOn (fun s ↦ G_R s (x_R s)) (Ici 0) :=
      hGR_cont.comp (continuousOn_id.prodMk hxR.continuousOn) fun s hs ↦ ⟨hs, trivial⟩
    have hf_eq : ∀ s ∈ Icc 0 t₁, G_R s (x_R s) = Ξ s (x_R s) (u s.toNNReal) := fun s hs ↦ by
      dsimp only [G_R]; rw [radialRetract_of_norm_le hR_pos (hxR_on_t₁ s hs)]
    have hM_pos : 0 < (b - ε₀) * μ₂ ^ (-(τ / 2)) :=
      mul_pos (sub_pos.mpr hε₀.2) (Real.rpow_pos_of_pos hμ₂_pos _)
    let gV : ℝ → ℝ := fun s ↦ ⟪P (x_R s), x_R s⟫_ℝ
    have hV_t₁ : gV t₁ ≤ V_max :=
      le_of_continuousOn_of_upperRightDini_nonpos_above
        (((P.continuous.inner continuous_id).comp_continuousOn hxR.continuousOn).mono
          Icc_subset_Ici_self)
        (by change ⟪P (x_R 0), x_R 0⟫_ℝ ≤ max ⟪P x₀, x₀⟫_ℝ (μ₂ * χ_u ^ 2)
            rw [hxR.apply_zero]; exact le_max_left _ _)
        (fun s hs hgt ↦ by
          have hsq : μ₂ * χ_u ^ 2 < μ₂ * ‖x_R s‖ ^ 2 := ((le_max_right _ _).trans_lt hgt).trans_le
            ((inner_apply_self_le_opNorm_mul_sq P (x_R s)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
          have hχ_le : χ_u ≤ ‖x_R s‖ := by
            have := lt_of_mul_lt_mul_left hsq hμ₂_pos.le
            by_contra! hlt; nlinarith [norm_nonneg (x_R s)]
          exact (upperRightDini_quadratic_le_on S hco hP hro hΞ u hu_cont hf_R
            (hxR.isInhomogeneousMildSolution hf_R) hf_eq hε₀ ⟨hs.1.le, hs.2⟩ hχ_le).trans
            (EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM_pos.le)
              (Real.rpow_nonneg (hco.inner_nonneg _) _)))) t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hV_low : V_max + 1 ≤ gV t₁ := by
      calc V_max + 1 = μ₁ * R ^ 2 := hR_sq.symm
        _ ≤ μ₁ * ‖x_R t₁‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le ht₁_mem.2 2) hμ₁_pos.le
        _ ≤ gV t₁ := hco.2 (x_R t₁)
    linarith
  have hx_f : ContinuousOn (fun s ↦ Ξ s (x_R s) (u s.toNNReal)) (Ici 0) :=
    hΞ.comp (continuousOn_id.prodMk (hxR.continuousOn.prodMk
      (hu_cont.comp continuous_real_toNNReal).continuousOn)) fun s hs ↦ ⟨hs, trivial, trivial⟩
  refine ⟨x_R, isSemilinearMildSolution_of_continuousOn hxR.continuousOn hx_f fun t ht ↦ ?_⟩
  rw [hxR.eq_duhamel ht, S.duhamel_apply, S.duhamel_apply]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  dsimp only [G_R]; rw [radialRetract_of_norm_le hR_pos (hxR_le s hs.1.le)]

end RadialTruncation

section FiniteDimensionalExistence

variable {X U Uc : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace U] [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U]

/-- **Unconditional finite-dimensional global mild existence**: when `X` is finite-dimensional,
closed balls in `X` are compact (`ProperSpace X`) and `S` is automatically immediately compact, so
continuity of `Ξ` and `IsSemilinearStructuralBound` alone imply global mild existence on
`[0, ∞)`. -/
theorem exists_semilinearMildSolution_of_structuralBound_of_finiteDimensional
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {P : X →L[ℝ] X} {μ₁ : ℝ} (hco : IsCoerciveOperatorWith P μ₁) (hP : IsPositiveOperator P)
    {Ξ : ℝ → X → U → X} {ζ : ℝ → ℝ} {b c τ : ℝ}
    (hro : IsSemilinearStructuralBound (Uc := Uc) S P Ξ ζ b c τ)
    (hΞ : ContinuousOn (fun p : ℝ × X × U ↦ Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ))
    (u : Uc) (hu_cont : Continuous (fun s : ℝ≥0 ↦ u s)) (x₀ : X) :
    ∃ x : ℝ → X, IsSemilinearMildSolution S (fun s y ↦ Ξ s y (u s.toNNReal)) x₀ x := by
  have hcomp : S.IsImmediatelyCompact :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mpr fun t _ ↦
      LinearMap.HasFiniteRange.isCompactOperator
        (show Submodule.FG ((S.realOperator t : X →ₗ[ℝ] X).range) from
          Module.Finite.fg_top.of_le le_top)
  refine exists_semilinearMildSolution_of_structuralBound S hcomp hco hP hro hΞ u hu_cont ?_ x₀
  intro T R _ _
  let φ : ℝ × X → X := fun p ↦ Ξ p.1 p.2 (u p.1.toNNReal)
  have hφ_cont : ContinuousOn φ (Icc 0 T ×ˢ closedBall 0 R) :=
    hΞ.comp (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
      (hu_cont.comp (continuous_real_toNNReal.comp continuous_fst)).continuousOn))
      fun p hp ↦ ⟨hp.1.1, trivial, trivial⟩
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.prod (isCompact_closedBall 0 R)).image_of_continuousOn
    hφ_cont).isBounded.exists_norm_le
  exact ⟨max M₀ 0, le_max_right _ _, fun t ht y hy ↦
    (hM₀ (φ (t, y)) ⟨(t, y), ⟨ht, mem_closedBall_zero_iff.mpr hy⟩, rfl⟩).trans (le_max_left _ _)⟩

end FiniteDimensionalExistence

/-! ### 4. Infinite-Dimensional Counterexample: Continuity Without Boundedness on Closed Balls -/

section Lp2Counterexample

/-- On the separable infinite-dimensional Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`, there exists
a globally continuous nonlinear operator `F : ℓ²(ℕ) → ℓ²(ℕ)` that is unbounded on the closed unit
ball `closedBall 0 1` (attaining norm `n + 1` at `(1 / 2) • e_n ∈ closedBall 0 1`), showing that
global continuity alone does not imply boundedness on bounded sets in infinite dimensions. -/
theorem exists_continuous_unbounded_on_closedBall_lp2 :
    ∃ F : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      Continuous F ∧
      (∀ n : ℕ, ∃ x ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, ‖F x‖ = (n : ℝ) + 1) ∧
      ¬ BddAbove ((fun x ↦ ‖F x‖) '' closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  let c_pt : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ (1 / 2 : ℝ) • e n
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    have hsq : ‖e n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_single_left, lp.single_apply_self]; simp
    nlinarith [norm_nonneg (e n)]
  have hc_dist : ∀ {n m : ℕ}, n ≠ m → (2 / 3 : ℝ) < ‖c_pt n - c_pt m‖ := fun {n m} hne ↦ by
    have horth : ⟪e n, e m⟫_ℝ = 0 := by
      rw [lp.inner_single_left, lp.single_apply_ne 2 m 1 hne, inner_zero_right]
    have hsub_sq : ‖e n - e m‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (e n) (e m),
        horth, he_norm n, he_norm m]; norm_num
    have hc_sq : ‖c_pt n - c_pt m‖ ^ 2 = 1 / 2 := by
      dsimp only [c_pt]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
        hsub_sq]; norm_num
    by_contra! hle; nlinarith [norm_nonneg (c_pt n - c_pt m)]
  let φ : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun n x ↦ ((n : ℝ) + 1) * max 0 (1 - 4 * ‖x - c_pt n‖)
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦ continuous_const.mul (continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).norm)))
  have hφ_supp : ∀ {n : ℕ} {y : lp (fun _ : ℕ ↦ ℝ) 2}, φ n y ≠ 0 → ‖y - c_pt n‖ < 1 / 4 := by
    intro n y hne; by_contra! hge; exact right_ne_zero_of_mul hne (max_eq_left (by linarith))
  have hdisj : ∀ (x y₁ y₂ : lp (fun _ : ℕ ↦ ℝ) 2) {n m : ℕ},
      y₁ ∈ ball x (1 / 12) → y₂ ∈ ball x (1 / 12) → φ n y₁ ≠ 0 → φ m y₂ ≠ 0 → n = m := by
    intro x y₁ y₂ n m hy₁ hy₂ hn hm; by_contra hne
    have hd1 : ‖y₁ - x‖ < 1 / 12 := by simpa [mem_ball, dist_eq_norm] using hy₁
    have hd2 : ‖x - y₂‖ < 1 / 12 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy₂
    have hs1 : ‖c_pt n - y₁‖ < 1 / 4 := by simpa [norm_sub_rev] using hφ_supp hn
    have heq : c_pt n - c_pt m = (c_pt n - y₁) + (y₁ - x) + (x - y₂) + (y₂ - c_pt m) := by abel
    have ha1 := norm_add_le ((c_pt n - y₁) + (y₁ - x) + (x - y₂)) (y₂ - c_pt m)
    have ha2 := norm_add_le ((c_pt n - y₁) + (y₁ - x)) (x - y₂)
    rw [← heq] at ha1; linarith [norm_add_le (c_pt n - y₁) (y₁ - x), hφ_supp hm, hc_dist hne]
  let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ ∑' n : ℕ, φ n x
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hex : ∃ n : ℕ, ∃ y ∈ ball x (1 / 12), φ n y ≠ 0
    · obtain ⟨n₀, y₀, hy₀, hn₀⟩ := hex
      refine (hφ_cont n₀).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 12)] with y hy
      exact tsum_eq_single n₀ fun n hn ↦ by by_contra hne0; exact hn (hdisj x y y₀ hy hy₀ hne0 hn₀)
    · push Not at hex
      refine (continuousAt_const (x := x) (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 12)] with y hy
      simp [f, hex _ y hy]
  let F : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦ f x • e 0
  have hF_eval : ∀ n : ℕ, c_pt n ∈ closedBall 0 1 ∧ ‖F (c_pt n)‖ = (n : ℝ) + 1 := fun n ↦ by
    have hc_mem : c_pt n ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff]; dsimp only [c_pt]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm n]; norm_num
    have hfn : f (c_pt n) = (n : ℝ) + 1 := by
      rw [show f (c_pt n) = φ n (c_pt n) from tsum_eq_single n fun m hm ↦ by
        by_contra hne0; linarith [hφ_supp hne0, hc_dist hm.symm]]; simp [φ]
    refine ⟨hc_mem, ?_⟩
    dsimp only [F]; rw [hfn, norm_smul, Real.norm_of_nonneg (by positivity), he_norm 0, mul_one]
  refine ⟨F, hf_cont.smul continuous_const, fun n ↦ ⟨c_pt n, (hF_eval n).1, (hF_eval n).2⟩, ?_⟩
  rintro ⟨B, hB⟩; let n : ℕ := Nat.floor (max B 0) + 1
  have hle : (n : ℝ) + 1 ≤ B := (hF_eval n).2 ▸ hB ⟨c_pt n, (hF_eval n).1, rfl⟩
  have hgt : max B 0 < (n : ℝ) := by
    simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max B 0)
  linarith [le_max_left B 0]

/-! ### 5. Infinite-Dimensional Counterexample to Theorem 2 Part 1 Without Boundedness on Balls -/

private abbrev Lp2 : Type := lp (fun _ : ℕ ↦ ℝ) 2
private lemma hasDerivAt_eq {f : ℝ → ℝ} (g : ℝ → ℝ) {f' : ℝ} (g' : ℝ) {x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ y, g y = f y) (hd : f' = g') : HasDerivAt g g' x :=
  (h.congr_deriv hd).congr_of_eventuallyEq (Eventually.of_forall hf)

private def oscThetaCore (τ : ℝ) : ℝ := (Real.pi / 2) * Real.sin (Real.pi * τ / 2) ^ 2
private def oscThetaCoreDeriv (τ : ℝ) : ℝ :=
  (Real.pi ^ 2 / 2) * Real.sin (Real.pi * τ / 2) * Real.cos (Real.pi * τ / 2)
private def oscTheta (τ : ℝ) : ℝ := oscThetaCore (min 1 (max 0 τ))
private def oscThetaDeriv (τ : ℝ) : ℝ := oscThetaCoreDeriv (min 1 (max 0 τ))

private lemma oscTheta_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : oscTheta τ = 0 := by
  simp [oscTheta, oscThetaCore, max_eq_left hτ]
private lemma oscTheta_of_one_le {τ : ℝ} (hτ : 1 ≤ τ) : oscTheta τ = Real.pi / 2 := by
  simp [oscTheta, oscThetaCore, max_eq_right (zero_le_one.trans hτ), min_eq_left hτ]
private lemma oscThetaDeriv_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : oscThetaDeriv τ = 0 := by
  simp [oscThetaDeriv, oscThetaCoreDeriv, max_eq_left hτ]
private lemma oscThetaDeriv_of_one_le {τ : ℝ} (hτ : 1 ≤ τ) : oscThetaDeriv τ = 0 := by
  simp [oscThetaDeriv, oscThetaCoreDeriv, max_eq_right (zero_le_one.trans hτ), min_eq_left hτ]

private lemma hasDerivAt_oscTheta (τ : ℝ) : HasDerivAt oscTheta (oscThetaDeriv τ) τ := by
  have hcore : ∀ s : ℝ, HasDerivAt oscThetaCore (oscThetaCoreDeriv s) s := fun s ↦ by
    have hlin := hasDerivAt_eq (fun x ↦ Real.pi * x / 2) (Real.pi / 2)
      (((hasDerivAt_id' s).const_mul Real.pi).div_const 2) (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_eq oscThetaCore (oscThetaCoreDeriv s)
      ((((Real.hasDerivAt_sin (Real.pi * s / 2)).comp s hlin).pow 2).const_mul (Real.pi / 2))
      (fun _ ↦ rfl) (by dsimp only [oscThetaCoreDeriv, Function.comp_apply]; ring)
  rcases lt_trichotomy τ 0 with hlt0 | rfl | hgt0
  · rw [oscThetaDeriv_of_nonpos hlt0.le]; exact (hasDerivAt_const τ 0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun _ hx ↦ oscTheta_of_nonpos hx.le)
  · rw [oscThetaDeriv_of_nonpos le_rfl]
    have hd_l : HasDerivWithinAt oscTheta 0 (Iic 0) 0 := (hasDerivWithinAt_const 0 (Iic 0) 0).congr
      (fun _ hx ↦ oscTheta_of_nonpos hx) (oscTheta_of_nonpos le_rfl)
    have hc0 : oscThetaCoreDeriv 0 = 0 := by simp [oscThetaCoreDeriv]
    have hd_r : HasDerivWithinAt oscTheta 0 (Icc 0 1) 0 := ((hc0 ▸ hcore 0).hasDerivWithinAt).congr
      (fun _ hx ↦ by simp [oscTheta, max_eq_right hx.1, min_eq_right hx.2]) (by simp [oscTheta])
    exact (hd_l.union hd_r).hasDerivAt
      (Iic_union_Icc_eq_Iic (zero_le_one' ℝ) ▸ Iic_mem_nhds (zero_lt_one' ℝ))
  · rcases lt_trichotomy τ 1 with hlt1 | rfl | hgt1
    · rw [show oscThetaDeriv τ = oscThetaCoreDeriv τ by
        simp [oscThetaDeriv, max_eq_right hgt0.le, min_eq_right hlt1.le]]
      exact (hcore τ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1)
        fun _ hx ↦ by simp [oscTheta, max_eq_right hx.1.le, min_eq_right hx.2.le])
    · rw [oscThetaDeriv_of_one_le le_rfl]
      have hc1 : oscThetaCoreDeriv 1 = 0 := by simp [oscThetaCoreDeriv]
      have hd_l : HasDerivWithinAt oscTheta 0 (Icc 0 1) 1 :=
        ((hc1 ▸ hcore 1).hasDerivWithinAt).congr
          (fun _ hx ↦ by simp [oscTheta, max_eq_right hx.1, min_eq_right hx.2]) (by simp [oscTheta])
      have hd_r : HasDerivWithinAt oscTheta 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Ici 1) (Real.pi / 2)).congr
          (fun _ hx ↦ oscTheta_of_one_le hx) (oscTheta_of_one_le le_rfl)
      exact (hd_l.union hd_r).hasDerivAt
        (Icc_union_Ici_eq_Ici (zero_le_one' ℝ) ▸ Ici_mem_nhds (zero_lt_one' ℝ))
    · rw [oscThetaDeriv_of_one_le hgt1.le]
      exact (hasDerivAt_const τ (Real.pi / 2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun _ hx ↦ oscTheta_of_one_le hx.le)

private def oscCoord : ℕ → ℝ → ℝ
  | 0, u => Real.cos (oscTheta u)
  | m + 1, u => Real.sin (oscTheta (u - m)) * Real.cos (oscTheta (u - ((m : ℝ) + 1)))
private def oscCoordDeriv : ℕ → ℝ → ℝ
  | 0, u => -Real.sin (oscTheta u) * oscThetaDeriv u
  | m + 1, u => (Real.cos (oscTheta (u - m)) * oscThetaDeriv (u - m)) *
      Real.cos (oscTheta (u - ((m : ℝ) + 1))) + Real.sin (oscTheta (u - m)) *
      (-Real.sin (oscTheta (u - ((m : ℝ) + 1))) * oscThetaDeriv (u - ((m : ℝ) + 1)))

private lemma hasDerivAt_oscCoord (k : ℕ) (u : ℝ) :
    HasDerivAt (oscCoord k) (oscCoordDeriv k u) u := by
  cases k with
  | zero => exact (Real.hasDerivAt_cos (oscTheta u)).comp u (hasDerivAt_oscTheta u)
  | succ m =>
      have h1 := (Real.hasDerivAt_sin (oscTheta (u - m))).comp u
        ((hasDerivAt_oscTheta (u - m)).comp u ((hasDerivAt_id' u).sub_const (m : ℝ)))
      have h2 := (Real.hasDerivAt_cos (oscTheta (u - ((m : ℝ) + 1)))).comp u
        ((hasDerivAt_oscTheta (u - ((m : ℝ) + 1))).comp u
          ((hasDerivAt_id' u).sub_const ((m : ℝ) + 1)))
      exact hasDerivAt_eq (oscCoord (m + 1)) (oscCoordDeriv (m + 1) u) (h1.mul h2) (fun _ ↦ rfl)
        (by dsimp only [oscCoordDeriv, Function.comp_apply]; ring)

private lemma oscCoord_zero_of_lt {N k : ℕ} {u : ℝ} (hu : u ≤ (N : ℝ)) (hk : N < k) :
    oscCoord k u = 0 ∧ oscCoordDeriv k u = 0 := by
  cases k with
  | zero => exact absurd hk (Nat.not_lt_zero N)
  | succ m =>
      have hm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
      simp [oscCoord, oscCoordDeriv, oscTheta_of_nonpos (by linarith : u - (m : ℝ) ≤ 0),
        oscThetaDeriv_of_nonpos (by linarith : u - (m : ℝ) ≤ 0)]

private lemma sum_oscCoord_sq_eq_one {N : ℕ} {u : ℝ} (hu : u ≤ (N : ℝ)) :
    ∑ k ∈ Finset.range (N + 1), oscCoord k u ^ 2 = 1 := by
  have hind : ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1), oscCoord k u ^ 2) + Real.sin (oscTheta (u - M)) ^ 2 = 1 := by
    intro M; induction M with
    | zero => simp [oscCoord]
    | succ n ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hstep : oscCoord (n + 1) u ^ 2 + Real.sin (oscTheta (u - ((n + 1 : ℕ) : ℝ))) ^ 2 =
            Real.sin (oscTheta (u - n)) ^ 2 := by
          rw [Nat.cast_add, Nat.cast_one]; rcases le_or_gt u ((n : ℝ) + 1) with hle | hgt
          · simp [oscCoord, oscTheta_of_nonpos (show u - ((n : ℝ) + 1) ≤ 0 by linarith)]
          · simp [oscCoord, oscTheta_of_one_le (show (1 : ℝ) ≤ u - n by linarith)]
        linarith
  have h := hind N
  rwa [oscTheta_of_nonpos (by linarith : u - (N : ℝ) ≤ 0), Real.sin_zero, zero_pow two_ne_zero,
    add_zero] at h

private def oscTime (t : ℝ) : ℝ := t / (1 - t)
private def oscTimeDeriv (t : ℝ) : ℝ := 1 / (1 - t) ^ 2
private def oscRad (t : ℝ) : ℝ := 1 - t / 2
private lemma monotoneOn_oscTime : MonotoneOn oscTime (Iio 1) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
  have hd₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁; have hd₂ : 0 < 1 - t₂ := sub_pos.mpr ht₂
  have hdiff : oscTime t₂ - oscTime t₁ = (t₂ - t₁) / ((1 - t₂) * (1 - t₁)) := by
    dsimp only [oscTime]; field_simp [hd₁.ne', hd₂.ne']; ring
  linarith [div_nonneg (sub_nonneg.mpr hle) (mul_pos hd₂ hd₁).le]

private def oscVec (a : ℕ → ℝ → ℝ) (t : ℝ) : Lp2 :=
  ∑ k ∈ Finset.range (⌊oscTime t⌋₊ + 2), a k t • lp.single 2 k (1 : ℝ)
private lemma oscVec_eq_sum {a : ℕ → ℝ → ℝ}
    (ha0 : ∀ {M k : ℕ} {t : ℝ}, oscTime t ≤ (M : ℝ) → M < k → a k t = 0)
    {N : ℕ} {t : ℝ} (ht : oscTime t ≤ (N : ℝ)) :
    oscVec a t = ∑ k ∈ Finset.range (N + 1), a k t • lp.single 2 k (1 : ℝ) := by
  rcases (Nat.floor_le_of_le (by exact_mod_cast ht)).eq_or_lt with h_eq | h_lt
  · dsimp only [oscVec]; rw [h_eq, Finset.sum_range_succ, ha0 ht (Nat.lt_succ_self N), zero_smul,
      add_zero]
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    have hgt : ⌊oscTime t⌋₊ + 1 < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
    have hu_le : oscTime t ≤ ((⌊oscTime t⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (oscTime t)).le
    rw [ha0 hu_le hgt, zero_smul]

private lemma continuousOn_oscVec {a : ℕ → ℝ → ℝ} (ha_cont : ∀ k, ContinuousOn (a k) (Iio 1))
    (ha0 : ∀ {M k : ℕ} {t : ℝ}, oscTime t ≤ (M : ℝ) → M < k → a k t = 0) :
    ContinuousOn (oscVec a) (Iio 1) := fun t₀ ht₀ ↦ by
  let T : ℝ := (t₀ + 1) / 2; let N : ℕ := ⌊oscTime T⌋₊ + 1
  have hT_lt : T < 1 := by dsimp only [T]; linarith [mem_Iio.mp ht₀]
  have ht₀_T : t₀ < T := by dsimp only [T]; linarith [mem_Iio.mp ht₀]
  have hT_le : oscTime T ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one (oscTime T)).le
  exact (((continuousOn_finsetSum (Finset.range (N + 1)) fun k _ ↦
    (ha_cont k).smul (continuousOn_const (c := (lp.single 2 k 1 : Lp2)))).continuousAt
      (Iio_mem_nhds ht₀)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht₀_T)
        fun t ht ↦ oscVec_eq_sum ha0
          ((monotoneOn_oscTime (ht.trans hT_lt) hT_lt ht.le).trans hT_le))).continuousWithinAt

private lemma oscVec_apply {a : ℕ → ℝ → ℝ}
    (ha0 : ∀ {M k : ℕ} {t : ℝ}, oscTime t ≤ (M : ℝ) → M < k → a k t = 0)
    (t : ℝ) (k : ℕ) : (oscVec a t) k = a k t := by
  let N : ℕ := max k (⌊oscTime t⌋₊ + 1)
  have hle1 : oscTime t ≤ ((⌊oscTime t⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one (oscTime t)).le
  rw [oscVec_eq_sum ha0 (hle1.trans (Nat.cast_le.mpr (le_max_right k _))), lp.coeFn_sum,
    Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne 2 j 1 hj.symm, smul_zero])
      (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)))).elim),
    lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one]

private def oscCurve (t : ℝ) : Lp2 := oscVec (fun k s ↦ oscRad s * oscCoord k (oscTime s)) t
private def oscDeriv (t : ℝ) : Lp2 :=
  oscVec (fun k s ↦ (-1 / 2) * oscCoord k (oscTime s) +
    oscRad s * (oscCoordDeriv k (oscTime s) * oscTimeDeriv s)) t
private def oscGen (t : ℝ) : Lp2 :=
  oscVec (fun k s ↦ -((k : ℝ) + 1) * (oscRad s * oscCoord k (oscTime s))) t

private lemma continuousOn_oscCurve_deriv_gen :
    ContinuousOn oscCurve (Iio 1) ∧ ContinuousOn oscDeriv (Iio 1) ∧
      ContinuousOn oscGen (Iio 1) := by
  have hrad := (by unfold oscRad; fun_prop : Continuous oscRad).continuousOn (s := Iio 1)
  have htime : ContinuousOn oscTime (Iio 1) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ ht ↦ (sub_pos.mpr ht).ne'
  have htd : ContinuousOn oscTimeDeriv (Iio 1) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun _ ht ↦ pow_ne_zero 2 (sub_pos.mpr ht).ne'
  have hc : ∀ k, Continuous (oscCoord k) := fun k ↦ by
    cases k <;> unfold oscCoord oscTheta oscThetaCore <;> fun_prop
  have hcd : ∀ k, Continuous (oscCoordDeriv k) := fun k ↦ by
    have hθ : Continuous oscTheta := by unfold oscTheta oscThetaCore; fun_prop
    have hd : Continuous oscThetaDeriv := by unfold oscThetaDeriv oscThetaCoreDeriv; fun_prop
    cases k <;> unfold oscCoordDeriv <;> fun_prop
  exact ⟨continuousOn_oscVec (fun k ↦ hrad.mul ((hc k).comp_continuousOn htime))
      (fun ht hk ↦ by simp [(oscCoord_zero_of_lt ht hk).1]),
    continuousOn_oscVec (fun k ↦ (continuousOn_const.mul ((hc k).comp_continuousOn htime)).add
      (hrad.mul (((hcd k).comp_continuousOn htime).mul htd)))
      (fun ht hk ↦ by simp [(oscCoord_zero_of_lt ht hk).1, (oscCoord_zero_of_lt ht hk).2]),
    continuousOn_oscVec (fun k ↦ continuousOn_const.mul (hrad.mul ((hc k).comp_continuousOn htime)))
      (fun ht hk ↦ by simp [(oscCoord_zero_of_lt ht hk).1])⟩

private lemma oscCurve_apply (t : ℝ) (k : ℕ) : (oscCurve t) k = oscRad t * oscCoord k (oscTime t) :=
  oscVec_apply (fun ht hk ↦ by simp [(oscCoord_zero_of_lt ht hk).1]) t k
private lemma oscDeriv_apply (t : ℝ) (k : ℕ) : (oscDeriv t) k = (-1 / 2) * oscCoord k (oscTime t) +
    oscRad t * (oscCoordDeriv k (oscTime t) * oscTimeDeriv t) :=
  oscVec_apply (fun ht hk ↦ by simp [(oscCoord_zero_of_lt ht hk).1, (oscCoord_zero_of_lt ht hk).2])
    t k
private lemma oscGen_apply (t : ℝ) (k : ℕ) : (oscGen t) k = -((k : ℝ) + 1) * (oscCurve t) k := by
  rw [oscGen, oscVec_apply (fun ht hk ↦ by simp [(oscCoord_zero_of_lt ht hk).1]), oscCurve_apply]

private lemma hasDerivAt_oscCurve_apply {t : ℝ} (ht : t < 1) (k : ℕ) :
    HasDerivAt (fun s ↦ (oscCurve s) k) ((oscDeriv t) k) t := by
  have hd : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hden := hasDerivAt_eq (fun s ↦ 1 - s) (-1)
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)) (fun _ ↦ rfl) (by ring)
  have htime := hasDerivAt_eq oscTime (oscTimeDeriv t) ((hasDerivAt_id' t).div hden hd)
    (fun _ ↦ rfl) (by dsimp only [oscTimeDeriv]; field_simp [hd]; ring)
  have hrad := hasDerivAt_eq oscRad (-1 / 2)
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2)) (fun _ ↦ rfl) (by ring)
  rw [oscDeriv_apply]
  exact (hrad.mul ((hasDerivAt_oscCoord k (oscTime t)).comp t htime)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ oscCurve_apply s k)

private lemma oscCurve_norm_and_inner {t : ℝ} (ht : t < 1) :
    ‖oscCurve t‖ = 1 - t / 2 ∧ 2 * ⟪oscDeriv t, oscCurve t⟫_ℝ = -(1 - t / 2) := by
  let T : ℝ := (t + 1) / 2; let N : ℕ := ⌊oscTime T⌋₊ + 1
  have hT_lt : T < 1 := by dsimp only [T]; linarith
  have ht_T : t < T := by dsimp only [T]; linarith
  have hT_le : oscTime T ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one (oscTime T)).le
  have hu_le_T : ∀ s < T, oscTime s ≤ (N : ℝ) := fun s hs ↦
    (monotoneOn_oscTime (hs.trans hT_lt) hT_lt hs.le).trans hT_le
  have hinner_sum : ∀ (b : ℕ → ℝ) (y : Lp2),
      ⟪∑ j ∈ Finset.range (N + 1), b j • lp.single 2 j (1 : ℝ), y⟫_ℝ =
        ∑ j ∈ Finset.range (N + 1), b j * y j := fun b y ↦ by
    rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, lp.inner_single_left]; simp [mul_comm]
  have hsum_sq : ∀ s < T, ∑ j ∈ Finset.range (N + 1), ((oscCurve s) j) ^ 2 = (1 - s / 2) ^ 2 :=
    fun s hs ↦ by
      rw [show ∑ j ∈ Finset.range (N + 1), ((oscCurve s) j) ^ 2 =
          oscRad s ^ 2 * ∑ j ∈ Finset.range (N + 1), oscCoord j (oscTime s) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [oscCurve_apply]; ring,
        sum_oscCoord_sq_eq_one (hu_le_T s hs), mul_one]; rfl
  have hnorm : ‖oscCurve t‖ = 1 - t / 2 := by
    have hsq : ‖oscCurve t‖ ^ 2 = (1 - t / 2) ^ 2 := by
      have hcurve_sum : oscCurve t = ∑ k ∈ Finset.range (N + 1),
          (oscRad t * oscCoord k (oscTime t)) • lp.single 2 k (1 : ℝ) :=
        oscVec_eq_sum (a := fun k s ↦ oscRad s * oscCoord k (oscTime s))
          (fun ht' hk ↦ by simp [(oscCoord_zero_of_lt ht' hk).1]) (hu_le_T t ht_T)
      rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [hcurve_sum]
      rw [hinner_sum, ← hsum_sq t ht_T]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [oscCurve_apply]; ring
    nlinarith [norm_nonneg (oscCurve t)]
  have hd1 : HasDerivAt (fun s ↦ ∑ j ∈ Finset.range (N + 1), ((oscCurve s) j) ^ 2)
      (∑ j ∈ Finset.range (N + 1), 2 * ((oscCurve t) j * (oscDeriv t) j)) t :=
    (HasDerivAt.sum (u := Finset.range (N + 1)) fun j _ ↦
      hasDerivAt_eq (fun s ↦ ((oscCurve s) j) ^ 2) (2 * ((oscCurve t) j * (oscDeriv t) j))
        ((hasDerivAt_oscCurve_apply ht j).pow 2) (fun _ ↦ rfl)
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  have h1 := hasDerivAt_eq (fun s ↦ 1 - s / 2) (-1 / 2)
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2)) (fun _ ↦ rfl) (by ring)
  have hd2 := (hasDerivAt_eq (fun s ↦ (1 - s / 2) ^ 2) (-(1 - t / 2)) (h1.pow 2) (fun _ ↦ rfl)
    (by ring)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht_T) hsum_sq)
  refine ⟨hnorm, ?_⟩
  dsimp only [oscDeriv]
  rw [oscVec_eq_sum (a := fun k s ↦ (-1 / 2) * oscCoord k (oscTime s) +
      oscRad s * (oscCoordDeriv k (oscTime s) * oscTimeDeriv s))
      (fun ht' hk ↦ by simp [(oscCoord_zero_of_lt ht' hk).1, (oscCoord_zero_of_lt ht' hk).2])
      (hu_le_T t ht_T), hinner_sum, Finset.mul_sum, ← hd1.unique hd2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← oscDeriv_apply t j]; ring

private def oscSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup Lp2 :=
  (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
    (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup

private lemma oscCurve_eq_duhamel {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    oscCurve t = oscSemigroup.realOperator t (oscCurve 0) +
      ∫ s in Ioc 0 t, oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s) := by
  have hreal : ∀ {r : ℝ}, 0 ≤ r → ∀ (y : Lp2) (k : ℕ),
      (oscSemigroup.realOperator r y) k = Real.exp (-(r * ((k : ℝ) + 1))) * y k := fun hr y k ↦ by
    dsimp only [oscSemigroup]; rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_apply_apply_apply,
      Real.coe_toNNReal _ hr]; simp
  rw [← intervalIntegral.integral_of_le ht.1]
  have hconv_cont : ContinuousOn
      (fun s ↦ oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s)) (Icc 0 t) :=
    oscSemigroup.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((continuousOn_oscCurve_deriv_gen.2.1.sub continuousOn_oscCurve_deriv_gen.2.2).mono
        fun _ hs ↦ hs.2.trans_lt ht.2)
  have hint : IntervalIntegrable
      (fun s ↦ oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s)) volume 0 t :=
    (uIcc_of_le ht.1 ▸ hconv_cont).intervalIntegrable
  ext k; simp only [lp.coeFn_add, Pi.add_apply, hreal ht.1]
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (-((t - s) * ((k : ℝ) + 1))) * ((oscDeriv s) k - (oscGen s) k)
  have heval_pt : ∀ s ≤ t, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
      (oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s)) = φ' s := fun s hs ↦ by
    change (oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s)) k = φ' s
    rw [hreal (sub_nonneg.mpr hs), lp.coeFn_sub, Pi.sub_apply]
  have heval : (∫ s in (0 : ℝ)..t, oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s)) k =
      ∫ s in (0 : ℝ)..t, φ' s := by
    change lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k
      (∫ s in (0 : ℝ)..t, oscSemigroup.realOperator (t - s) (oscDeriv s - oscGen s)) = _
    rw [← (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun s hs ↦ heval_pt s (uIcc_of_le ht.1 ▸ hs).2
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-((t - s) * ((k : ℝ) + 1))) * (oscCurve s) k
  have hφ_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hlin := hasDerivAt_eq (fun r ↦ -((t - r) * ((k : ℝ) + 1))) ((k : ℝ) + 1)
      ((((hasDerivAt_const s t).sub (hasDerivAt_id' s)).mul_const ((k : ℝ) + 1)).neg)
      (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_eq φ (φ' s)
      (((Real.hasDerivAt_exp (-((t - s) * ((k : ℝ) + 1)))).comp s hlin).mul
        (hasDerivAt_oscCurve_apply ((uIcc_of_le ht.1 ▸ hs).2.trans_lt ht.2) k))
      (fun _ ↦ rfl) (by dsimp only [φ', Function.comp_apply]; rw [oscGen_apply]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
    (uIcc_of_le ht.1 ▸ (((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp_continuousOn
      hconv_cont).congr fun s hs ↦ (heval_pt s hs.2).symm)).intervalIntegrable
  dsimp only [φ] at hftc
  rw [heval, hftc]; simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul, sub_zero]; ring

private def oscTubeRadius (t : ℝ) : ℝ :=
  min (1 / 8) (min ((1 - t) / 8) (1 / (16 * (‖oscGen t‖ + ‖oscDeriv t‖ + 1))))
private def oscTubeCutoff (t : ℝ) (x : Lp2) : ℝ :=
  if t < 1 then max 0 (min 1 (2 - 2 * ‖x - oscCurve t‖ / oscTubeRadius t)) else 0
private def oscOuterNonlin (x : Lp2) : Lp2 := (-(Real.sqrt ‖x‖ / ‖x‖)) • x
private def oscNonlin (t : ℝ) (x : Lp2) (_ : Lp2) : Lp2 :=
  oscTubeCutoff t x • (oscDeriv t - oscGen t) + (1 - oscTubeCutoff t x) • oscOuterNonlin x

private lemma oscTubeRadius_pos {t : ℝ} (ht : t < 1) : 0 < oscTubeRadius t :=
  lt_min (by norm_num) (lt_min (by linarith) (div_pos zero_lt_one (by positivity)))
private lemma continuousOn_oscTubeRadius : ContinuousOn oscTubeRadius (Iio 1) :=
  continuousOn_const.inf (((continuousOn_const.sub continuousOn_id).div_const 8).inf
    (continuousOn_const.div (continuousOn_const.mul
      ((continuousOn_oscCurve_deriv_gen.2.2.norm.add
        continuousOn_oscCurve_deriv_gen.2.1.norm).add continuousOn_const)) fun _ _ ↦ by positivity))
private lemma oscTubeCutoff_eq_zero_of_le {t : ℝ} {x : Lp2}
    (hx : oscTubeRadius t ≤ ‖x - oscCurve t‖) : oscTubeCutoff t x = 0 := by
  dsimp only [oscTubeCutoff]; split_ifs with ht
  · have := (le_div_iff₀ (oscTubeRadius_pos ht)).mpr (by linarith : 2 * oscTubeRadius t ≤
      2 * ‖x - oscCurve t‖)
    exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  · rfl

private lemma continuous_oscNonlin_pair : Continuous (fun q : ℝ × Lp2 ↦ oscNonlin q.1 q.2 0) := by
  have hout_c : Continuous oscOuterNonlin := by
    have hnorm : ∀ y : Lp2, ‖oscOuterNonlin y‖ = Real.sqrt ‖y‖ := fun y ↦ by
      dsimp only [oscOuterNonlin]; by_cases hy : y = 0
      · simp [hy]
      · have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le),
          div_mul_cancel₀ _ hp.ne']
    rw [continuous_iff_continuousAt]; intro x; by_cases hx : x = 0
    · subst hx; rw [ContinuousAt, show oscOuterNonlin 0 = 0 by simp [oscOuterNonlin],
        tendsto_iff_norm_sub_tendsto_zero]
      have ht : Tendsto (fun y : Lp2 ↦ Real.sqrt ‖y‖) (𝓝 0) (𝓝 (Real.sqrt ‖(0 : Lp2)‖)) :=
        (Real.continuous_sqrt.comp continuous_norm).continuousAt.tendsto
      rw [norm_zero, Real.sqrt_zero] at ht; exact ht.congr fun y ↦ by rw [sub_zero, hnorm]
    · exact (((Real.continuous_sqrt.comp continuous_norm).continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).neg).smul continuousAt_id
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩; rcases lt_or_ge t₀ 1 with hlt | hge
  · let S_lt : Set (ℝ × Lp2) := Iio 1 ×ˢ univ
    have hfst : MapsTo Prod.fst S_lt (Iio 1) := fun _ hq ↦ hq.1
    have hη_c : ContinuousOn (fun q : ℝ × Lp2 ↦
        max 0 (min 1 (2 - 2 * ‖q.2 - oscCurve q.1‖ / oscTubeRadius q.1))) S_lt :=
      continuousOn_const.sup (continuousOn_const.inf (continuousOn_const.sub
        ((continuousOn_const.mul (continuousOn_snd.sub
          (continuousOn_oscCurve_deriv_gen.1.comp continuousOn_fst hfst)).norm).div
          (continuousOn_oscTubeRadius.comp continuousOn_fst hfst)
          fun _ hq ↦ (oscTubeRadius_pos hq.1).ne')))
    have htot_c := (hη_c.smul ((continuousOn_oscCurve_deriv_gen.2.1.sub
      continuousOn_oscCurve_deriv_gen.2.2).comp continuousOn_fst hfst)).add
      (((continuousOn_const (c := (1 : ℝ))).sub hη_c).smul
        (hout_c.comp continuous_snd).continuousOn)
    have hmem : S_lt ∈ 𝓝 (t₀, x₀) := (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, trivial⟩
    exact (htot_c.continuousAt hmem).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem
      fun q hq ↦ by
        have hq1 : q.1 < 1 := hq.1; simp only [oscNonlin, oscTubeCutoff, hq1, ↓reduceIte]; rfl)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Summable.tendsto_atTop_zero ((lp.memℓp x₀).summable (by norm_num)))
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 12) ^ 2)))
    have ht_low_lt : 1 - 1 / ((N : ℝ) + 2) < t₀ :=
      lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]) hge
    refine ((hout_c.comp continuous_snd).continuousAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_Ioi.prod isOpen_ball).mem_nhds
        ⟨ht_low_lt, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 24)⟩) fun q hq ↦ ?_)
    have hη0 : oscTubeCutoff q.1 q.2 = 0 := by
      by_cases hq1 : q.1 < 1
      · have hden_pos : 0 < 1 - q.1 := sub_pos.mpr hq1
        have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hq_gt : 1 - 1 / ((N : ℝ) + 2) < q.1 := hq.1
        have hu_gt : (N : ℝ) + 1 < oscTime q.1 := by
          have h1 : (N : ℝ) + 2 < 1 / (1 - q.1) := (lt_div_iff₀ hden_pos).mpr (by
            have := (lt_div_iff₀ hN_pos).mp (show 1 - q.1 < 1 / ((N : ℝ) + 2) by linarith)
            linarith)
          have h2 : oscTime q.1 = 1 / (1 - q.1) - 1 := by
            dsimp only [oscTime]; field_simp [hden_pos.ne']; ring
          linarith
        let u := oscTime q.1
        have hu_nn : 0 ≤ u := by dsimp only [u]; linarith [Nat.cast_nonneg (α := ℝ) N]
        have hN_fl : N ≤ ⌊u⌋₊ := Nat.le_floor (by dsimp only [u]; linarith)
        have hsq1 : oscCoord ⌊u⌋₊ u ^ 2 + oscCoord (⌊u⌋₊ + 1) u ^ 2 = 1 := by
          have hlo : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
          have hhi : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
          cases hfl : ⌊u⌋₊ with
          | zero =>
              rw [hfl, Nat.cast_zero, zero_add] at hhi
              simp [oscCoord, oscTheta_of_nonpos (by linarith : u - 1 ≤ 0)]
          | succ m =>
              rw [hfl, Nat.cast_add, Nat.cast_one] at hlo hhi
              rw [show oscCoord (m + 1) u = Real.cos (oscTheta (u - ((m : ℝ) + 1))) by
                  dsimp only [oscCoord]
                  rw [oscTheta_of_one_le (by linarith : (1 : ℝ) ≤ u - m)]; simp,
                show oscCoord (m + 1 + 1) u = Real.sin (oscTheta (u - ((m : ℝ) + 1))) by
                  dsimp only [oscCoord]; rw [Nat.cast_add, Nat.cast_one,
                    oscTheta_of_nonpos (by linarith : u - ((m : ℝ) + 1 + 1) ≤ 0)]; simp]
              exact Real.cos_sq_add_sin_sq _
        obtain ⟨k, hkN, hck⟩ : ∃ k : ℕ, N ≤ k ∧ 1 / 2 ≤ |oscCoord k u| := by
          by_contra! hall
          nlinarith [hall ⌊u⌋₊ hN_fl, hall (⌊u⌋₊ + 1) (hN_fl.trans (Nat.le_succ _)),
            sq_abs (oscCoord ⌊u⌋₊ u), sq_abs (oscCoord (⌊u⌋₊ + 1) u),
            abs_nonneg (oscCoord ⌊u⌋₊ u), abs_nonneg (oscCoord (⌊u⌋₊ + 1) u)]
        have hwk : 1 / 4 < |(oscCurve q.1) k| := by
          rw [oscCurve_apply, abs_mul, abs_of_pos (by dsimp only [oscRad]; linarith)]
          nlinarith [show 1 / 2 < oscRad q.1 by dsimp only [oscRad]; linarith]
        have hx0k : |x₀ k| < 1 / 12 := by
          have hsq : |x₀ k| ^ 2 < (1 / 12 : ℝ) ^ 2 := by
            simpa [Real.rpow_two, Real.norm_eq_abs] using hN k hkN
          nlinarith [abs_nonneg (x₀ k)]
        have hdiff_k : |q.2 k - x₀ k| < 1 / 24 := by
          simpa [Real.norm_eq_abs] using
            (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (q.2 - x₀) k).trans_lt
              (by simpa [mem_ball, dist_eq_norm] using hq.2)
        have hnorm_ge : 1 / 8 ≤ ‖q.2 - oscCurve q.1‖ := by
          have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (q.2 - oscCurve q.1) k
          rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hle
          have htri1 := abs_add_le (q.2 k - x₀ k) (x₀ k)
          have htri2 := abs_add_le (q.2 k) (oscCurve q.1 k - q.2 k)
          rw [sub_add_cancel] at htri1; rw [add_sub_cancel] at htri2; linarith
        exact oscTubeCutoff_eq_zero_of_le ((min_le_left _ _).trans hnorm_ge)
      · simp [oscTubeCutoff, hq1]
    simp [oscNonlin, hη0]

private lemma isSemilinearStructuralBound_oscNonlin :
    IsSemilinearStructuralBound (Uc := ℝ≥0 →ᵇ Lp2) oscSemigroup
      (ContinuousLinearMap.id ℝ Lp2) oscNonlin id (1 / 8) 1 (3 / 2) := by
  have hgen_nonpos : ∀ (v : Lp2) (hv : v ∈ oscSemigroup.domain),
      ⟪oscSemigroup.generator ⟨v, oscSemigroup.generator_domain.symm ▸ hv⟩, v⟫_ℝ ≤ 0 :=
    fun v hv ↦ by
    rw [lp.inner_eq_tsum]; refine tsum_nonpos fun k ↦ ?_; dsimp only [oscSemigroup]
    rw [TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_generator_apply_apply]
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (v k), show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
  rw [isSemilinearStructuralBound_iff]
  refine ⟨⟨continuousOn_id, rfl, strictMono_id.strictMonoOn _⟩, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun t _ x hx u ↦ ?_⟩
  simp only [ContinuousLinearMap.id_apply, one_mul, id_eq]
  have hu_nn : 0 ≤ ‖x‖ * ‖u‖ := mul_nonneg (norm_nonneg x) (norm_nonneg u)
  let Ax : Lp2 := oscSemigroup.generator ⟨x, oscSemigroup.generator_domain.symm ▸ hx⟩
  have hη_bds : 0 ≤ oscTubeCutoff t x ∧ oscTubeCutoff t x ≤ 1 := by
    dsimp only [oscTubeCutoff]; split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hsplit : 2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscNonlin t x (u t.toNNReal), x⟫_ℝ =
      oscTubeCutoff t x * (2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscDeriv t - oscGen t, x⟫_ℝ) +
      (1 - oscTubeCutoff t x) * (2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscOuterNonlin x, x⟫_ℝ) := by
    dsimp only [oscNonlin]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    ring
  have hout_inner : ⟪oscOuterNonlin x, x⟫_ℝ = -‖x‖ ^ (3 / 2 : ℝ) := by
    dsimp only [oscOuterNonlin]; by_cases hx0 : x = 0
    · simp [hx0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real, Real.sqrt_eq_rpow]
      have hmul : ‖x‖ ^ (1 / 2 : ℝ) / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 : ℝ) := by
        rw [Real.rpow_one]; field_simp [hpos.ne']
      rw [neg_mul, hmul, ← Real.rpow_add hpos]; norm_num
  have hout : 2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscOuterNonlin x, x⟫_ℝ ≤ -(1 / 8) * ‖x‖ ^ (3 / 2 : ℝ) := by
    linarith [hgen_nonpos x hx, hout_inner, Real.rpow_nonneg (norm_nonneg x) (3 / 2 : ℝ)]
  have hin : oscTubeCutoff t x * (2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscDeriv t - oscGen t, x⟫_ℝ) ≤
      oscTubeCutoff t x * (-(1 / 8) * ‖x‖ ^ (3 / 2 : ℝ)) := by
    rcases hη_bds.1.eq_or_lt with hη0 | hη_pos
    · rw [← hη0, zero_mul, zero_mul]
    · have ht1 : t < 1 := by by_contra hnot; simp [oscTubeCutoff, hnot] at hη_pos
      have hdist : ‖x - oscCurve t‖ < oscTubeRadius t := by
        by_contra! hge; linarith [oscTubeCutoff_eq_zero_of_le hge]
      have hw_dom : oscCurve t ∈ oscSemigroup.domain := by
        dsimp only [oscSemigroup]
        rw [TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_mem_domain_iff,
          show (fun k : ℕ ↦ (((k : ℝ≥0) + 1 : ℝ≥0) : ℝ) * (oscCurve t) k) = ⇑(-oscGen t) by
            ext k; simp only [lp.coeFn_neg, Pi.neg_apply, oscGen_apply, NNReal.coe_add,
              NNReal.coe_natCast, NNReal.coe_one]; ring]
        exact lp.memℓp (-oscGen t)
      have hw_gen : oscSemigroup.generator
          ⟨oscCurve t, oscSemigroup.generator_domain.symm ▸ hw_dom⟩ = oscGen t := by
        ext k; dsimp only [oscSemigroup]
        rw [TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_generator_apply_apply,
          oscGen_apply]; simp
      let z : Lp2 := x - oscCurve t
      have hz_dom : z ∈ oscSemigroup.domain := oscSemigroup.domain.sub_mem hx hw_dom
      let Az : Lp2 := oscSemigroup.generator ⟨z, oscSemigroup.generator_domain.symm ▸ hz_dom⟩
      have hAz_eq : Ax - oscGen t = Az :=
        hw_gen ▸ (oscSemigroup.generator.map_sub ⟨x, _⟩ ⟨oscCurve t, _⟩).symm
      have hAz_w : ⟪Az, oscCurve t⟫_ℝ = ⟪z, oscGen t⟫_ℝ := by
        rw [← hw_gen, lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
        dsimp only [Az, oscSemigroup]
        rw [TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_generator_apply_apply,
          TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_generator_apply_apply]
        simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, RCLike.inner_apply,
          conj_trivial]; ring
      have hxw : x = z + oscCurve t := (sub_add_cancel x (oscCurve t)).symm
      have h_alg : 2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscDeriv t - oscGen t, x⟫_ℝ = 2 * ⟪Az, z⟫_ℝ +
          2 * ⟪z, oscGen t⟫_ℝ + 2 * ⟪oscDeriv t, oscCurve t⟫_ℝ + 2 * ⟪oscDeriv t, z⟫_ℝ := by
        rw [show 2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscDeriv t - oscGen t, x⟫_ℝ =
            2 * ⟪Ax - oscGen t, x⟫_ℝ + 2 * ⟪oscDeriv t, x⟫_ℝ by
              rw [inner_sub_left, inner_sub_left]; ring,
          hAz_eq, hxw, inner_add_right, inner_add_right, hAz_w]; ring
      have hden_rad : 0 < 16 * (‖oscGen t‖ + ‖oscDeriv t‖ + 1) := by positivity
      have hrad_mul : 16 * (‖oscGen t‖ + ‖oscDeriv t‖ + 1) * oscTubeRadius t ≤ 1 :=
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
          hden_rad.le).trans_eq (mul_one_div_cancel hden_rad.ne')
      have htube_prod : 2 * ‖z‖ * (‖oscGen t‖ + ‖oscDeriv t‖) ≤ 1 / 8 := by
        linarith [mul_le_mul hdist.le (show ‖oscGen t‖ + ‖oscDeriv t‖ ≤
          ‖oscGen t‖ + ‖oscDeriv t‖ + 1 by linarith) (by positivity) (oscTubeRadius_pos ht1).le]
      obtain ⟨hnorm_w, hinner_w⟩ := oscCurve_norm_and_inner ht1
      have hcs2 : ⟪oscDeriv t, z⟫_ℝ ≤ ‖z‖ * ‖oscDeriv t‖ := by
        simpa [mul_comm] using real_inner_le_norm (oscDeriv t) z
      have hT_in_le : 2 * ⟪Ax, x⟫_ℝ + 2 * ⟪oscDeriv t - oscGen t, x⟫_ℝ ≤ -3 / 8 := by
        rw [h_alg, hinner_w]; linarith [hgen_nonpos z hz_dom, real_inner_le_norm z (oscGen t)]
      have hz_lt : ‖z‖ < 1 / 8 :=
        lt_of_lt_of_le (show ‖z‖ < oscTubeRadius t from hdist) (min_le_left _ _)
      have hx_le_num : ‖x‖ ≤ 25 / 16 := by
        have htri : ‖x‖ ≤ ‖z‖ + ‖oscCurve t‖ := hxw ▸ norm_add_le z (oscCurve t)
        rw [hnorm_w] at htri; linarith
      have hx_norm_le : ‖x‖ ≤ (5 / 4 : ℝ) ^ (2 : ℝ) := hx_le_num.trans_eq (by norm_num)
      have hrpow_le : ‖x‖ ^ (3 / 2 : ℝ) ≤ 125 / 64 :=
        (Real.rpow_le_rpow (norm_nonneg x) hx_norm_le (by norm_num)).trans_eq
          ((Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 4) 2 (3 / 2)).symm.trans (by norm_num))
      exact mul_le_mul_of_nonneg_left (by linarith) hη_bds.1
  rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hout (sub_nonneg.mpr hη_bds.2)]

/-- **Counterexample without boundedness on bounded sets**: on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`,
let `S` be the diagonal multiplication semigroup `(S(t) x)_n = e^{-(n + 1) t} x_n`,
`U = X = ℓ²(ℕ)`, and `P = id`. There exists a continuous nonlinearity
`Ξ : ℝ → ℓ²(ℕ) → ℓ²(ℕ) → ℓ²(ℕ)` such that `S.IsImmediatelyCompact`, continuity of `Ξ` on
`[0, ∞) × ℓ²(ℕ) × ℓ²(ℕ)`, positivity and coercivity of `P` (`μ₁ = 1`), and
`IsSemilinearStructuralBound` on `ℝ≥0 →ᵇ ℓ²(ℕ)` (with `b = 1 / 8`, `c = 1`, `τ = 3 / 2`, `ζ = id`)
all hold simultaneously, yet for zero control `u = 0` and `x₀ = lp.single 2 0 1` no global mild
solution exists on `[0, ∞)`. -/
theorem theorem2_part1_counterexample_without_boundedOnBounded :
    let S := (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup
    let P := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    ∃ Ξ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      S.IsImmediatelyCompact ∧
      ContinuousOn (fun p : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 ↦
          Ξ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) ∧
      IsPositiveOperator P ∧
      IsCoerciveOperatorWith P 1 ∧
      IsSemilinearStructuralBound (Uc := ℝ≥0 →ᵇ lp (fun _ : ℕ ↦ ℝ) 2) S P Ξ id (1 / 8) 1
        (3 / 2) ∧
      ¬ ∃ x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        IsSemilinearMildSolution S
          (fun s y ↦ Ξ s y ((0 : ℝ≥0 →ᵇ lp (fun _ : ℕ ↦ ℝ) 2) s.toNNReal))
          (lp.single 2 0 1) x := by
  refine ⟨oscNonlin,
    TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_nat_isImmediatelyCompact
      (by norm_num), (continuous_oscNonlin_pair.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn,
    isPositiveOperator_id, isCoerciveOperatorWith_id_one, isSemilinearStructuralBound_oscNonlin, ?_⟩
  rintro ⟨x, hx⟩
  have hw0 : oscCurve 0 = lp.single 2 0 (1 : ℝ) := by
    ext k; rw [oscCurve_apply, show oscTime 0 = 0 by simp [oscTime],
      show oscRad 0 = 1 by norm_num [oscRad], one_mul]
    cases k with
    | zero => simp [oscCoord, oscTheta_of_nonpos le_rfl]
    | succ m => rw [(oscCoord_zero_of_lt (N := 0) (by norm_num) (Nat.zero_lt_succ m)).1,
        lp.single_apply_ne 2 0 1 (Nat.succ_ne_zero m)]
  have hS_eq :
      (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
        (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup = oscSemigroup := rfl
  have hx_duhamel_of_tube : ∀ {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1),
      (∀ s ∈ Ioo 0 r, ‖x s - oscCurve s‖ ≤ oscTubeRadius s / 2) → x r = oscCurve r := by
    intro r hr hsub; have h1 := hx.eq_duhamel hr.1; have h2 := oscCurve_eq_duhamel hr
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_apply, hS_eq, ← hw0,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo] at h2
    rw [h1, h2]; congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_lt1 : s < 1 := hs.2.trans hr.2
    have hdiv := (div_le_one (oscTubeRadius_pos hs_lt1)).mpr
      (by linarith [hsub s hs] : 2 * ‖x s - oscCurve s‖ ≤ oscTubeRadius s)
    have hη1 : oscTubeCutoff s (x s) = 1 := by
      simp only [oscTubeCutoff, hs_lt1, ↓reduceIte]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hosc_s :
        oscNonlin s (x s) ((0 : ℝ≥0 →ᵇ Lp2) s.toNNReal) = oscDeriv s - oscGen s := by
      simp [oscNonlin, hη1]
    rw [hosc_s]
  have hx_eq : ∀ T ∈ Ico (0 : ℝ) 1, x T = oscCurve T := fun T hT ↦
    hx_duhamel_of_tube hT fun t ht ↦ by
      by_contra! hbad
      let g_gap : ℝ → ℝ := fun s ↦ ‖x s - oscCurve s‖ - oscTubeRadius s / 2
      have hsub_io : Icc 0 T ⊆ Iio 1 := fun _ hs ↦ hs.2.trans_lt hT.2
      let B : Set ℝ := Icc 0 T ∩ g_gap ⁻¹' Ici 0
      have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.1⟩
      let t₁ : ℝ := sInf B
      have ht₁_mem : t₁ ∈ B := (((((hx.continuousOn.mono Icc_subset_Ici_self).sub
        (continuousOn_oscCurve_deriv_gen.1.mono hsub_io)).norm).sub
          ((continuousOn_oscTubeRadius.mono hsub_io).div_const 2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici).csInf_mem ⟨t, ⟨ht.1.le, ht.2.le⟩, (sub_pos.mpr hbad).le⟩ hB_bdd
      have ht₁_lt1 : t₁ < 1 := ht₁_mem.1.2.trans_lt hT.2
      have hxt₁ : x t₁ = oscCurve t₁ := hx_duhamel_of_tube ⟨ht₁_mem.1.1, ht₁_lt1⟩ fun s hs ↦ by
        by_contra! hgt; exact not_lt_of_ge (csInf_le hB_bdd
          ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, (sub_pos.mpr hgt).le⟩) hs.2
      have hge0 : 0 ≤ g_gap t₁ := ht₁_mem.2
      dsimp only [g_gap] at hge0; rw [hxt₁, sub_self, norm_zero] at hge0
      linarith [oscTubeRadius_pos ht₁_lt1]
  let t_seq : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) + 1)
  have ht_mem : ∀ n : ℕ, t_seq n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg n) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  have ht_tend : Tendsto t_seq atTop (𝓝 1) := by
    rw [show t_seq = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) by
      ext n; dsimp only [t_seq]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring]
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_iff_norm_sub_tendsto_zero.mp
    ((hx.continuousOn.continuousAt (Ici_mem_nhds zero_lt_one)).tendsto.comp ht_tend))
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Summable.tendsto_atTop_zero ((lp.memℓp (x 1)).summable (by norm_num)))
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 4) ^ 2)))
  let n : ℕ := max N₁ N₂
  have htn_osc : oscTime (t_seq n) = (n : ℝ) := by
    dsimp only [oscTime, t_seq]; have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) by field_simp [hden]; ring]
    field_simp [hden]
  have hcoord_self : oscCoord n (n : ℝ) = 1 := by
    cases n with
    | zero => simp [oscCoord, oscTheta_of_nonpos le_rfl]
    | succ m =>
        rw [Nat.cast_add, Nat.cast_one]; dsimp only [oscCoord]
        rw [oscTheta_of_one_le (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1 - m),
          oscTheta_of_nonpos (by linarith : (m : ℝ) + 1 - ((m : ℝ) + 1) ≤ 0)]; simp
  have hxn_eval : (x (t_seq n)) n = 1 - t_seq n / 2 := by
    rw [hx_eq (t_seq n) (ht_mem n), oscCurve_apply, htn_osc, hcoord_self, mul_one, oscRad]
  have hdiff_lt : |(x (t_seq n)) n - (x 1) n| < 1 / 4 := by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x (t_seq n) - x 1) n).trans_lt
        (hN₁ n (le_max_left _ _))
  have hx1_lt : |(x 1) n| < 1 / 4 := by
    have hsq : |(x 1) n| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      simpa [Real.rpow_two, Real.norm_eq_abs] using hN₂ n (le_max_right _ _)
    nlinarith [abs_nonneg ((x 1) n)]
  have htri := abs_add_le ((x (t_seq n)) n - (x 1) n) ((x 1) n)
  rw [sub_add_cancel] at htri; linarith [le_abs_self ((x (t_seq n)) n), (ht_mem n).2, hxn_eval]

end Lp2Counterexample

end Papers.arxiv_2408_10378
