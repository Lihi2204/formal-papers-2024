module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00014.DuhamelOperators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Repeated Riemann–Liouville Integration and Caputo Fractional Inversion

Repeated Riemann–Liouville fractional integration, Taylor polynomial remainder splits, and Caputo
fractional derivative inversion on $(0, T)$ for continuous and $C^n([0, T])$ forcing functions,
supporting Theorem 2.2 of Dharmendra Kumar Singh, *On Generalized Free Electron Laser Equation*
(`arXiv:2411.00014`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Repeated Riemann–Liouville Integration of Continuous and Smooth Forcing Functions -/

lemma hasDerivAt_riemannLiouvilleIntegral_one {g : ℝ → ℂ} {T : ℝ} (_hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioo 0 T) :
    HasDerivAt (MeasureTheory.riemannLiouvilleIntegral 1 0 g) (g μ) μ := by
  have hd := intervalIntegral.integral_hasDerivAt_right (b := μ)
    ((hg.mono (Icc_subset_Icc_right hμ.2.le)).intervalIntegrable_of_Icc hμ.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) μ hμ)
    (hg.continuousAt (Icc_mem_nhds hμ.1 hμ.2))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
  rw [MeasureTheory.riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp

lemma continuousOn_riemannLiouvilleIntegral_Icc {α T : ℝ} {g : ℝ → ℂ}
    (hα : 0 < α) (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (MeasureTheory.riemannLiouvilleIntegral α 0 g) (Icc 0 T) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hcont := continuousOn_duhamel_of_rpow_bound
    (K := fun s : ℝ ↦ ((s ^ (α - 1) / Real.Gamma α : ℝ) : ℂ))
    (g := g) (α := α - 1) (M_K := (Real.Gamma α)⁻¹) (by linarith) hT (by positivity)
    (Complex.continuous_ofReal.continuousOn.comp
      ((continuousOn_id.rpow_const fun _ (hs : _ ∈ Ioi 0) ↦ Or.inl hs.ne').div_const _)
      (mapsTo_univ _ _))
    (fun s hs ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) hGα.le)]
      exact le_of_eq (by ring))
    hg
  refine hcont.congr fun μ hμ ↦ ?_
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  dsimp only
  rw [intervalIntegral.integral_of_le hμ.1, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [Complex.real_smul]

lemma riemannLiouvilleIntegral_zero_left (α : ℝ) (g : ℝ → ℂ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 g 0 = 0 := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  simp

lemma contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat :
    ∀ (m : ℕ), 1 ≤ m → ∀ {g : ℝ → ℂ} {T : ℝ}, 0 < T → ContinuousOn g (Icc 0 T) →
      ContDiffOn ℝ m (MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0 g) (Ioo 0 T) ∧
        (∀ j < m, ∀ μ ∈ Ioo 0 T,
          iteratedDeriv j (MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0 g) μ =
            MeasureTheory.riemannLiouvilleIntegral ((m - j : ℕ) : ℝ) 0 g μ) ∧
        (∀ μ ∈ Ioo 0 T,
          iteratedDeriv m (MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0 g) μ = g μ)
  | 0, hm, _, _, _, _ => by omega
  | 1, _, g, T, hT, hg => by
    simp only [Nat.cast_one]
    have hcd : ContDiffOn ℝ 1 (MeasureTheory.riemannLiouvilleIntegral 1 0 g) (Ioo 0 T) := by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun μ hμ ↦
        (hasDerivAt_riemannLiouvilleIntegral_one hT hg hμ).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (contDiffOn_zero.mpr (hg.mono Ioo_subset_Icc_self)).congr fun μ hμ ↦
        (hasDerivAt_riemannLiouvilleIntegral_one hT hg hμ).deriv
    refine ⟨hcd, fun j hj μ _ ↦ ?_, fun μ hμ ↦ ?_⟩
    · interval_cases j
      simp
    · rw [iteratedDeriv_one]
      exact (hasDerivAt_riemannLiouvilleIntegral_one hT hg hμ).deriv
  | m + 2, _, g, T, hT, hg => by
    obtain ⟨hcd_m, hid_lt, hid_eq⟩ :=
      contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat (m + 1) (by omega) hT hg
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsem : EqOn (MeasureTheory.riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) 0 g)
        (MeasureTheory.riemannLiouvilleIntegral 1 0
          (MeasureTheory.riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 g)) (Ioo 0 T) := by
      intro μ hμ
      have h := riemannLiouvilleIntegral_semigroup_of_integrableOn zero_lt_one hm1_pos
        (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hg.mono Ioc_subset_Icc_self)
        (Ioo_subset_Ioc_self hμ)
      rw [show (1 : ℝ) + ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at h
      exact h.symm
    have hcont_m1 := continuousOn_riemannLiouvilleIntegral_Icc hm1_pos hT hg
    have hd_all : ∀ μ ∈ Ioo 0 T,
        HasDerivAt (MeasureTheory.riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) 0 g)
          (MeasureTheory.riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 g μ) μ := by
      intro μ hμ
      refine (hasDerivAt_riemannLiouvilleIntegral_one hT hcont_m1 hμ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using hsem hy
    have hcd_succ : ContDiffOn ℝ ((m + 1) + 1 : ℕ)
        (MeasureTheory.riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) 0 g) (Ioo 0 T) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun μ hμ ↦ (hd_all μ hμ).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact hcd_m.congr fun μ hμ ↦ (hd_all μ hμ).deriv
    refine ⟨hcd_succ, fun j hj μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
    · cases j with
      | zero => simp
      | succ j =>
        rw [iteratedDeriv_succ']
        have hev : deriv (MeasureTheory.riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) 0 g) =ᶠ[𝓝 μ]
            MeasureTheory.riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 g := by
          filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using (hd_all y hy).deriv
        rw [hev.iteratedDeriv_eq j, hid_lt j (by omega) μ hμ]
        congr 2; omega
    · rw [iteratedDeriv_succ']
      have hev : deriv (MeasureTheory.riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) 0 g) =ᶠ[𝓝 μ]
          MeasureTheory.riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 g := by
        filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using (hd_all y hy).deriv
      rw [hev.iteratedDeriv_eq (m + 1), hid_eq μ hμ]

lemma riemannLiouvilleIntegral_split_of_contDiffOn :
    ∀ (m : ℕ) {α T : ℝ}, 0 < α → 0 < T → ∀ {g : ℝ → ℂ}, ContDiffOn ℝ m g (Icc 0 T) →
      ∀ μ ∈ Ioc 0 T,
        MeasureTheory.riemannLiouvilleIntegral α 0 g μ =
          (∑ k ∈ Finset.range m,
            (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((α : ℂ) + (k : ℂ) + 1)) *
              (μ : ℂ) ^ ((α : ℂ) + (k : ℂ))) +
          MeasureTheory.riemannLiouvilleIntegral (α + (m : ℝ)) 0
            (iteratedDerivWithin m g (Icc 0 T)) μ
  | 0, α, T, hα, hT, g, hg, μ, hμ => by simp
  | m + 1, α, T, hα, hT, g, hg, μ, hμ => by
    have hg1 : ContDiffOn ℝ 1 g (Icc 0 T) := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    let g' : ℝ → ℂ := iteratedDerivWithin 1 g (Icc 0 T)
    have hg'_cont : ContinuousOn g' (Icc 0 T) :=
      hg1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
    have hg_ftc : ∀ t ∈ Icc 0 T, g t = g 0 + MeasureTheory.riemannLiouvilleIntegral 1 0 g' t := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
          (f := g) (f' := g') (a := 0) (b := t) (fa := g 0) (fb := g t) ht0
          (fun s hs ↦ by
            have hnhds : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
            have hd_at : DifferentiableAt ℝ g s :=
              ((hg1.contDiffWithinAt ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableWithinAt
                one_ne_zero).differentiableAt hnhds
            have hder : deriv g s = g' s := by
              dsimp only [g']
              rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
            exact hder ▸ hd_at.hasDerivAt)
          ((hg'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht0.le)
          ((hg1.continuousOn 0 ⟨le_rfl, hT.le⟩).mono_left
            (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
              ⟨Iio T, isOpen_Iio, hT, fun s hs ↦ ⟨le_of_lt hs.2, le_of_lt hs.1⟩⟩)))
          ((hg1.continuousOn t ht).mono_left
            (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
              ⟨Ioi 0, isOpen_Ioi, ht0, fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩⟩)))
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        have hcongr : ∫ s in Ioo 0 t, ((t - s) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • g' s =
            ∫ s in Ioo 0 t, g' s :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
        rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le, hftc]
        ring
    have hrl_const : MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ g 0) μ =
        (iteratedDerivWithin 0 g (Icc 0 T) 0 / Complex.Gamma ((α : ℂ) + (0 : ℕ) + 1)) *
          (μ : ℂ) ^ ((α : ℂ) + (0 : ℕ)) := by
      have h1 : (fun _ : ℝ ↦ g 0) = fun t : ℝ ↦ g 0 * (t : ℂ) ^ (0 : ℂ) := by
        ext t; simp
      have hpull : MeasureTheory.riemannLiouvilleIntegral α 0
            (fun t : ℝ ↦ g 0 * (t : ℂ) ^ (0 : ℂ)) μ =
          g 0 * MeasureTheory.riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ (t : ℂ) ^ (0 : ℂ)) μ := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [h1, hpull, riemannLiouvilleIntegral_cpow hα (by simp) hμ.1, iteratedDerivWithin_zero]
      simp [div_eq_mul_inv]; ring
    have hrl_g' : MeasureTheory.riemannLiouvilleIntegral α 0
          (MeasureTheory.riemannLiouvilleIntegral 1 0 g') μ =
        MeasureTheory.riemannLiouvilleIntegral (α + 1) 0 g' μ :=
      riemannLiouvilleIntegral_semigroup_of_integrableOn hα zero_lt_one
        (hg'_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hg'_cont.mono Ioc_subset_Icc_self) hμ
    have hrl_sum : MeasureTheory.riemannLiouvilleIntegral α 0 g μ =
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ g 0) μ +
          MeasureTheory.riemannLiouvilleIntegral α 0
            (MeasureTheory.riemannLiouvilleIntegral 1 0 g') μ := by
      have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 g μ =
          MeasureTheory.riemannLiouvilleIntegral α 0
            ((fun _ : ℝ ↦ g 0) + MeasureTheory.riemannLiouvilleIntegral 1 0 g') μ :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦
          hg_ftc t ⟨ht.1.le, ht.2.le.trans hμ.2⟩
      have hcont_i1 := continuousOn_riemannLiouvilleIntegral_Icc zero_lt_one hT hg'_cont
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add
        (riemannLiouvilleIntegrable_of_continuousOn_Icc hα hT continuousOn_const hμ)
        (riemannLiouvilleIntegrable_of_continuousOn_Icc hα hT hcont_i1 hμ)]
    have hg'_cd : ContDiffOn ℝ m g' (Icc 0 T) := by
      dsimp only [g']
      rw [iteratedDerivWithin_one]
      exact hg.derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have ih :=
      riemannLiouvilleIntegral_split_of_contDiffOn m (by linarith : 0 < α + 1) hT hg'_cd μ hμ
    have hg'_iter : ∀ k : ℕ, iteratedDerivWithin k g' (Icc 0 T) =
        iteratedDerivWithin (k + 1) g (Icc 0 T) := fun k ↦ by
      dsimp only [g']
      rw [iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
    rw [hrl_sum, hrl_const, hrl_g', ih, Finset.sum_range_succ']
    simp_rw [hg'_iter]
    have hcast_sum : ∀ k ∈ Finset.range m,
        (iteratedDerivWithin (k + 1) g (Icc 0 T) 0 /
            Complex.Gamma (((α + 1 : ℝ) : ℂ) + (k : ℂ) + 1)) *
          (μ : ℂ) ^ (((α + 1 : ℝ) : ℂ) + (k : ℂ)) =
        (iteratedDerivWithin (k + 1) g (Icc 0 T) 0 /
            Complex.Gamma ((α : ℂ) + ((k + 1 : ℕ) : ℂ) + 1)) *
          (μ : ℂ) ^ ((α : ℂ) + ((k + 1 : ℕ) : ℂ)) := fun k _ ↦ by
      have he1 : ((α + 1 : ℝ) : ℂ) + (k : ℂ) = (α : ℂ) + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [he1]
    rw [Finset.sum_congr rfl hcast_sum]
    have ha_m : α + 1 + (m : ℝ) = α + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [ha_m]
    ring

lemma caputo_riemannLiouvilleIntegral_props {n : ℕ} {a T : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ)) (hT : 0 < T)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 T))
    (hg_reg : a = (n : ℝ) ∨ ContDiffOn ℝ n g (Icc 0 T)) :
    ContDiffOn ℝ n (MeasureTheory.riemannLiouvilleIntegral a 0 g) (Ioo 0 T) ∧
      IntegrableOn (iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral a 0 g)) (Ioo 0 T) ∧
      (∀ r < n, Tendsto (iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral a 0 g))
        (𝓝[>] 0) (𝓝 0)) ∧
      (∀ μ ∈ Ioo 0 T, caputoDeriv n a (MeasureTheory.riemannLiouvilleIntegral a 0 g) μ = g μ) := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases hg_reg with rfl | hg_cd
  · obtain ⟨hcd, hid_lt, hid_eq⟩ :=
      contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat n hn hT hg
    refine ⟨hcd, ?_, ?_, fun μ hμ ↦ ?_⟩
    · exact (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun μ hμ ↦ (hid_eq μ hμ).symm) measurableSet_Ioo
    · intro r hr
      have hev : iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g) =ᶠ[𝓝[>] 0]
          MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0 g := by
        filter_upwards [Ioo_mem_nhdsGT hT] with y hy using hid_lt r hr y hy
      have hpos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcont := continuousOn_riemannLiouvilleIntegral_Icc hpos hT hg
      have hlim : Tendsto (MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0 g)
          (𝓝[>] 0) (𝓝 (MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0 g 0)) :=
        (hcont 0 ⟨le_rfl, hT.le⟩).mono_left
          (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
            ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
      rw [riemannLiouvilleIntegral_zero_left] at hlim
      exact hlim.congr' hev.symm
    · rw [caputoDeriv_of_eq, hid_eq μ hμ]
  · rcases hhi.eq_or_lt with rfl | hlt
    · obtain ⟨hcd, hid_lt, hid_eq⟩ :=
        contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat n hn hT hg
      refine ⟨hcd, ?_, ?_, fun μ hμ ↦ ?_⟩
      · exact (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun μ hμ ↦ (hid_eq μ hμ).symm) measurableSet_Ioo
      · intro r hr
        have hev : iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g) =ᶠ[𝓝[>] 0]
            MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0 g := by
          filter_upwards [Ioo_mem_nhdsGT hT] with y hy using hid_lt r hr y hy
        have hpos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcont := continuousOn_riemannLiouvilleIntegral_Icc hpos hT hg
        have hlim : Tendsto (MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0 g)
            (𝓝[>] 0) (𝓝 (MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0 g 0)) :=
          (hcont 0 ⟨le_rfl, hT.le⟩).mono_left
            (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
              ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
        rw [riemannLiouvilleIntegral_zero_left] at hlim
        exact hlim.congr' hev.symm
      · rw [caputoDeriv_of_eq, hid_eq μ hμ]
    · let gn : ℝ → ℂ := iteratedDerivWithin n g (Icc 0 T)
      have hgn_cont : ContinuousOn gn (Icc 0 T) :=
        hg_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
      let P : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.range n,
        (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
          (t : ℂ) ^ ((a : ℂ) + (k : ℂ))
      let R : ℝ → ℂ := MeasureTheory.riemannLiouvilleIntegral (a + (n : ℝ)) 0 gn
      have hsplit : EqOn (MeasureTheory.riemannLiouvilleIntegral a 0 g) (P + R) (Ioo 0 T) :=
        fun μ hμ ↦ riemannLiouvilleIntegral_split_of_contDiffOn n ha hT hg_cd μ
          (Ioo_subset_Ioc_self hμ)
      have hP_cd : ContDiffOn ℝ n P (Ioo 0 T) :=
        ContDiffOn.sum fun k _ ↦
          contDiffOn_const.mul
            ((contDiffOn_ofReal_cpow (n : WithTop ℕ∞) ((a : ℂ) + (k : ℂ))).mono
              Ioo_subset_Ioi_self)
      have hR_sem : EqOn R (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0
          (MeasureTheory.riemannLiouvilleIntegral a 0 gn)) (Ioo 0 T) := by
        intro μ hμ
        have h := riemannLiouvilleIntegral_semigroup_of_integrableOn
          (α := (n : ℝ)) (β := a) (by positivity) ha
          (hgn_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (hgn_cont.mono Ioc_subset_Icc_self) (Ioo_subset_Ioc_self hμ)
        rw [show (n : ℝ) + a = a + (n : ℝ) by ring] at h
        exact h.symm
      have hagn_cont := continuousOn_riemannLiouvilleIntegral_Icc ha hT hgn_cont
      obtain ⟨hR_cd0, hR_id_lt, hR_id_eq⟩ :=
        contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat n hn hT hagn_cont
      have hR_cd : ContDiffOn ℝ n R (Ioo 0 T) := hR_cd0.congr hR_sem
      have hPR_cd : ContDiffOn ℝ n (P + R) (Ioo 0 T) := hP_cd.add hR_cd
      refine ⟨hPR_cd.congr hsplit, ?_, ?_, fun μ hμ ↦ ?_⟩
      · have hP_id : ∀ t ∈ Ioo 0 T, iteratedDeriv n P t = ∑ k ∈ Finset.range n,
            (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
              ((∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ))) := by
          intro t ht
          dsimp only [P]
          rw [iteratedDeriv_fun_sum (I := Finset.range n) fun k _ ↦
            contDiffAt_const.mul
              ((contDiffOn_ofReal_cpow (n : WithTop ℕ∞) ((a : ℂ) + (k : ℂ))).contDiffAt
                (isOpen_Ioi.mem_nhds ht.1))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow n _ ht.1]
        have hP_int : IntegrableOn (iteratedDeriv n P) (Ioo 0 T) := by
          have hterm_int : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦
              (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                ((∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                  (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ)))) (Ioo 0 T) := by
            intro k
            have hre_k : -1 < ((a : ℂ) + (k : ℂ) - (n : ℂ)).re := by
              simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
              linarith [Nat.cast_nonneg (α := ℝ) k]
            refine ((integrableOn_rpow_Ioo hre_k hT).const_mul
              (‖iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)‖ *
                ‖∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))‖)).mono' ?_ ?_
            · exact (continuousOn_const.mul
                (continuousOn_const.mul
                  ((contDiffOn_ofReal_cpow (⊤ : ℕ∞) _).continuousOn.mono
                    Ioo_subset_Ioi_self))).aestronglyMeasurable measurableSet_Ioo
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
              exact le_of_eq (by ring)
          have hint_sum : ∀ s : Finset ℕ, IntegrableOn (fun t : ℝ ↦ ∑ k ∈ s,
              (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                ((∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                  (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ)))) (Ioo 0 T) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih =>
              simp only [Finset.sum_insert hk]
              exact (hterm_int k).add ih
          exact (hint_sum (Finset.range n)).congr_fun (fun t ht ↦ (hP_id t ht).symm)
            measurableSet_Ioo
        have hR_id : ∀ t ∈ Ioo 0 T, iteratedDeriv n R t =
            MeasureTheory.riemannLiouvilleIntegral a 0 gn t := by
          intro t ht
          have hev : R =ᶠ[𝓝 t] MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0
              (MeasureTheory.riemannLiouvilleIntegral a 0 gn) := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using hR_sem hy
          rw [hev.iteratedDeriv_eq n, hR_id_eq t ht]
        have hR_int : IntegrableOn (iteratedDeriv n R) (Ioo 0 T) :=
          (hagn_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
            (fun t ht ↦ (hR_id t ht).symm) measurableSet_Ioo
        refine (hP_int.add hR_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        have hev : MeasureTheory.riemannLiouvilleIntegral a 0 g =ᶠ[𝓝 t] P + R := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using hsplit hy
        rw [hev.iteratedDeriv_eq n,
          iteratedDeriv_add (hP_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))
            (hR_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))]
        rfl
      · intro r hr
        have hev : iteratedDeriv r (MeasureTheory.riemannLiouvilleIntegral a 0 g) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ iteratedDeriv r P t + iteratedDeriv r R t := by
          filter_upwards [Ioo_mem_nhdsGT hT] with t ht
          have hev_t : MeasureTheory.riemannLiouvilleIntegral a 0 g =ᶠ[𝓝 t] P + R := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using hsplit hy
          rw [hev_t.iteratedDeriv_eq r,
            iteratedDeriv_add ((hP_cd.of_le (by exact_mod_cast hr.le)).contDiffAt
              (isOpen_Ioo.mem_nhds ht))
              ((hR_cd.of_le (by exact_mod_cast hr.le)).contDiffAt (isOpen_Ioo.mem_nhds ht))]
        have hP_lim : Tendsto (iteratedDeriv r P) (𝓝[>] 0) (𝓝 0) := by
          have hev_p : iteratedDeriv r P =ᶠ[𝓝[>] 0] fun t : ℝ ↦ ∑ k ∈ Finset.range n,
              (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                ((∏ j ∈ Finset.range r, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                  (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (r : ℂ))) := by
            filter_upwards [Ioo_mem_nhdsGT hT] with t ht
            dsimp only [P]
            have hle_rn : ((r : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
              exact_mod_cast hr.le
            rw [iteratedDeriv_fun_sum (I := Finset.range n) fun k _ ↦
              contDiffAt_const.mul
                (((contDiffOn_ofReal_cpow (n : WithTop ℕ∞) ((a : ℂ) + (k : ℂ))).of_le
                  hle_rn).contDiffAt (isOpen_Ioi.mem_nhds ht.1))]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow r _ ht.1]
          refine Tendsto.congr' hev_p.symm ?_
          have hlim_k : ∀ k : ℕ, Tendsto
              (fun t : ℝ ↦
                (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                  ((∏ j ∈ Finset.range r, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                    (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (r : ℂ))))
              (𝓝[>] 0) (𝓝 0) := by
            intro k
            have hpos : 0 < ((a : ℂ) + (k : ℂ) - (r : ℂ)).re := by
              simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
              have hr1 : (r : ℝ) ≤ (n : ℝ) - 1 := by
                have : r + 1 ≤ n := by omega
                have hcast : ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
                push_cast at hcast; linarith
              linarith [Nat.cast_nonneg (α := ℝ) k]
            have hcont_cp := (Complex.continuous_ofReal_cpow_const hpos).continuousAt (x := 0)
            have hlim_cp : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (r : ℂ)))
                (𝓝[>] 0) (𝓝 0) := by
              have h0 : ((0 : ℝ) : ℂ) ^ ((a : ℂ) + (k : ℂ) - (r : ℂ)) = 0 := by
                rw [Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by simp [h] at hpos)]
              rw [← h0]
              exact hcont_cp.tendsto.mono_left nhdsWithin_le_nhds
            simpa only [mul_zero] using (hlim_cp.const_mul _).const_mul _
          suffices hsum : ∀ s : Finset ℕ, Tendsto
              (fun t : ℝ ↦ ∑ k ∈ s,
                (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                  ((∏ j ∈ Finset.range r, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                    (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (r : ℂ))))
              (𝓝[>] 0) (𝓝 0) from hsum (Finset.range n)
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            simp only [Finset.sum_insert hk]
            simpa only [add_zero] using (hlim_k k).add ih
        have hR_lim : Tendsto (iteratedDeriv r R) (𝓝[>] 0) (𝓝 0) := by
          have hev_r : iteratedDeriv r R =ᶠ[𝓝[>] 0]
              MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0
                (MeasureTheory.riemannLiouvilleIntegral a 0 gn) := by
            filter_upwards [Ioo_mem_nhdsGT hT] with t ht
            have hev_t : R =ᶠ[𝓝 t] MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0
                (MeasureTheory.riemannLiouvilleIntegral a 0 gn) := by
              filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using hR_sem hy
            rw [hev_t.iteratedDeriv_eq r, hR_id_lt r hr t ht]
          have hpos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hcont := continuousOn_riemannLiouvilleIntegral_Icc hpos hT hagn_cont
          have hlim : Tendsto (MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0
              (MeasureTheory.riemannLiouvilleIntegral a 0 gn)) (𝓝[>] 0)
              (𝓝 (MeasureTheory.riemannLiouvilleIntegral ((n - r : ℕ) : ℝ) 0
                (MeasureTheory.riemannLiouvilleIntegral a 0 gn) 0)) :=
            (hcont 0 ⟨le_rfl, hT.le⟩).mono_left
              (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
                ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
          rw [riemannLiouvilleIntegral_zero_left] at hlim
          exact hlim.congr' hev_r.symm
        simpa only [add_zero] using (hP_lim.add hR_lim).congr' hev.symm
      · rw [caputoDeriv_congr_Ioo hμ hsplit,
          caputoDeriv_add hμ hP_cd hR_cd
            (fun _ ↦ by
              have hP_id : EqOn (iteratedDeriv n P) (fun t : ℝ ↦ ∑ k ∈ Finset.range n,
                  (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                    ((∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                      (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ)))) (Ioo 0 μ) := by
                intro t ht
                dsimp only [P]
                rw [iteratedDeriv_fun_sum (I := Finset.range n) fun k _ ↦
                  contDiffAt_const.mul
                    ((contDiffOn_ofReal_cpow (n : WithTop ℕ∞) ((a : ℂ) + (k : ℂ))).contDiffAt
                      (isOpen_Ioi.mem_nhds ht.1))]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow n _ ht.1]
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
              have hint_sum : IntegrableOn (fun t : ℝ ↦
                  ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                    (∑ k ∈ Finset.range n,
                      (iteratedDerivWithin k g (Icc 0 T) 0 /
                        Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                        ((∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                          (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ))))) (Ioo 0 μ) := by
                have hrew : (fun t : ℝ ↦
                    ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                      (∑ k ∈ Finset.range n,
                        (iteratedDerivWithin k g (Icc 0 T) 0 /
                          Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                          ((∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))) *
                            (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ))))) =
                    fun t : ℝ ↦ ∑ k ∈ Finset.range n,
                      (iteratedDerivWithin k g (Icc 0 T) 0 /
                        Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) *
                        (∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ)))) •
                        (((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                          (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ))) := by
                  ext t
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul]; ring
                have hterm_int : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦
                    (iteratedDerivWithin k g (Icc 0 T) 0 /
                      Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) *
                      (∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ)))) •
                      (((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                        (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ)))) (Ioo 0 μ) := by
                  intro k
                  have hre_k : -1 < ((a : ℂ) + (k : ℂ) - (n : ℂ)).re := by
                    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
                      Complex.natCast_re]
                    linarith [Nat.cast_nonneg (α := ℝ) k]
                  have hcp := riemannLiouvilleIntegrable_cpow (sub_pos.mpr hlt) hre_k hμ.1.le
                  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hcp
                  exact hcp.smul (iteratedDerivWithin k g (Icc 0 T) 0 /
                    Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) *
                    (∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ))))
                have hsum_int : ∀ s : Finset ℕ, IntegrableOn (fun t : ℝ ↦ ∑ k ∈ s,
                    (iteratedDerivWithin k g (Icc 0 T) 0 /
                      Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) *
                      (∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ)))) •
                      (((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                        (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ)))) (Ioo 0 μ) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert k s hk ih =>
                    simp only [Finset.sum_insert hk]
                    exact (hterm_int k).add ih
                rw [hrew]
                exact hsum_int (Finset.range n)
              exact hint_sum.congr_fun
                (fun _ ht ↦ by dsimp only; rw [hP_id ht]) measurableSet_Ioo)
            (fun _ ↦ by
              have hR_id : EqOn (iteratedDeriv n R)
                  (MeasureTheory.riemannLiouvilleIntegral a 0 gn) (Ioo 0 μ) := by
                intro t ht
                have hev : R =ᶠ[𝓝 t] MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0
                    (MeasureTheory.riemannLiouvilleIntegral a 0 gn) := by
                  filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hμ.2⟩] with y hy
                  exact hR_sem hy
                rw [hev.iteratedDeriv_eq n, hR_id_eq t ⟨ht.1, ht.2.trans hμ.2⟩]
              exact (riemannLiouvilleIntegrable_of_continuousOn_Icc (sub_pos.mpr hlt) hT hagn_cont
                (Ioo_subset_Ioc_self hμ)).congr
                (eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) fun _ ht ↦ by
                  rw [hR_id ht]))]
        have hP_cap : caputoDeriv n a P μ = ∑ k ∈ Finset.range n,
            (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 1)) *
              (μ : ℂ) ^ (k : ℂ) := by
          dsimp only [P]
          rw [caputoDeriv_sum (Finset.range n) hμ
            (fun k _ ↦ contDiffOn_const.mul
              ((contDiffOn_ofReal_cpow (n : WithTop ℕ∞) ((a : ℂ) + (k : ℂ))).mono
                Ioo_subset_Ioi_self))
            (fun _ k _ ↦ by
              have hre_k : -1 < ((a : ℂ) + (k : ℂ) - (n : ℂ)).re := by
                simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
                linarith [Nat.cast_nonneg (α := ℝ) k]
              have hcp := riemannLiouvilleIntegrable_cpow (sub_pos.mpr hlt) hre_k hμ.1.le
              rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hcp ⊢
              have heq : EqOn (iteratedDeriv n (fun t : ℝ ↦
                    (iteratedDerivWithin k g (Icc 0 T) 0 /
                      Complex.Gamma ((a : ℂ) + (k : ℂ) + 1)) *
                      (t : ℂ) ^ ((a : ℂ) + (k : ℂ))))
                  (fun t : ℝ ↦ (iteratedDerivWithin k g (Icc 0 T) 0 /
                    Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) *
                    (∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ)))) *
                    (t : ℂ) ^ ((a : ℂ) + (k : ℂ) - (n : ℂ))) (Ioo 0 μ) := fun t ht ↦ by
                rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow n _ ht.1]; ring
              let ck : ℂ := iteratedDerivWithin k g (Icc 0 T) 0 /
                Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) *
                (∏ j ∈ Finset.range n, ((a : ℂ) + (k : ℂ) - (j : ℂ)))
              exact IntegrableOn.congr_fun (hcp.const_mul ck)
                (fun _ ht ↦ by
                  dsimp only [ck]; rw [heq ht, Complex.real_smul, Complex.real_smul]; ring)
                measurableSet_Ioo)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hre_k : (n : ℝ) - 1 < ((a : ℂ) + (k : ℂ)).re := by
            simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hG_ne : Complex.Gamma ((a : ℂ) + (k : ℂ) + 1) ≠ 0 :=
            Complex.Gamma_ne_zero_of_re_pos (by simp at hre_k ⊢; linarith)
          rw [caputoDeriv_const_mul, caputoDeriv_cpow hhi hre_k hμ.1,
            show (a : ℂ) + (k : ℂ) + 1 - (a : ℂ) = (k : ℂ) + 1 by ring,
            show (a : ℂ) + (k : ℂ) - (a : ℂ) = (k : ℂ) by ring]
          field_simp [hG_ne]
        have hR_cap : caputoDeriv n a R μ =
            MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 gn μ := by
          rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def]
          have hcongr :
              MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (iteratedDeriv n R) μ =
              MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (MeasureTheory.riemannLiouvilleIntegral a 0 gn) μ :=
            MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ by
              have hev : R =ᶠ[𝓝 t] MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0
                  (MeasureTheory.riemannLiouvilleIntegral a 0 gn) := by
                filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hμ.2⟩] with y hy
                exact hR_sem hy
              rw [hev.iteratedDeriv_eq n, hR_id_eq t ⟨ht.1, ht.2.trans hμ.2⟩]
          have hsem := riemannLiouvilleIntegral_semigroup_of_integrableOn (sub_pos.mpr hlt) ha
            (hgn_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (hgn_cont.mono Ioc_subset_Icc_self) (Ioo_subset_Ioc_self hμ)
          rw [show (n : ℝ) - a + a = (n : ℝ) by ring] at hsem
          rw [hcongr, hsem]
        -- Differentiate the `α = 1` Taylor split of `g` at `μ` to recover `g μ`:
        have hsplit1 : EqOn (MeasureTheory.riemannLiouvilleIntegral 1 0 g)
            (fun y : ℝ ↦ (∑ k ∈ Finset.range n,
              (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 2)) *
                (y : ℂ) ^ ((k : ℂ) + 1)) +
              MeasureTheory.riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 gn y) (Ioo 0 T) := by
          intro y hy
          have h := riemannLiouvilleIntegral_split_of_contDiffOn n zero_lt_one hT hg_cd y
            (Ioo_subset_Ioc_self hy)
          rw [h]
          have hsum1 : ∑ k ∈ Finset.range n,
                (iteratedDerivWithin k g (Icc 0 T) 0 /
                  Complex.Gamma (((1 : ℝ) : ℂ) + (k : ℂ) + 1)) *
                  (y : ℂ) ^ (((1 : ℝ) : ℂ) + (k : ℂ)) =
              ∑ k ∈ Finset.range n,
                (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 2)) *
                  (y : ℂ) ^ ((k : ℂ) + 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have he1 : ((1 : ℝ) : ℂ) + (k : ℂ) + 1 = (k : ℂ) + 2 := by push_cast; ring
            have he2 : ((1 : ℝ) : ℂ) + (k : ℂ) = (k : ℂ) + 1 := by push_cast; ring
            rw [he1, he2]
          have hn1 : (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsum1, hn1]
        have hd_lhs := hasDerivAt_riemannLiouvilleIntegral_one hT hg hμ
        have hd_sum : HasDerivAt
            (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
              (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 2)) *
                (y : ℂ) ^ ((k : ℂ) + 1))
            (∑ k ∈ Finset.range n,
              (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 1)) *
                (μ : ℂ) ^ (k : ℂ)) μ := by
          have hd_k : ∀ k ∈ Finset.range n, HasDerivAt
              (fun y : ℝ ↦ (iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 2)) *
                (y : ℂ) ^ ((k : ℂ) + 1))
              ((iteratedDerivWithin k g (Icc 0 T) 0 / Complex.Gamma ((k : ℂ) + 1)) *
                (μ : ℂ) ^ (k : ℂ)) μ := fun k _ ↦ by
            have hcp : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ ((k : ℂ) + 1))
                (((k : ℂ) + 1) * (μ : ℂ) ^ ((k : ℂ) + 1 - 1)) μ := by
              simpa only [mul_one] using
                ((hasDerivAt_id' (μ : ℂ)).cpow_const
                  (Complex.ofReal_mem_slitPlane.mpr hμ.1)).comp_ofReal
            refine (hcp.const_mul _).congr_deriv ?_
            have hG_ne : Complex.Gamma ((k : ℂ) + 2) ≠ 0 :=
              Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
            have hG_rel : (k : ℂ) + 2 = ((k : ℂ) + 1) + 1 := by ring
            rw [add_sub_cancel_right, hG_rel, Complex.Gamma_add_one (s := (k : ℂ) + 1)
              (by intro h; have := congr_arg Complex.re h; simp at this
                  linarith [Nat.cast_nonneg (α := ℝ) k])]
            field_simp [hG_ne]
          exact HasDerivAt.fun_sum hd_k
        have hsem_n1 : EqOn (MeasureTheory.riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 gn)
            (MeasureTheory.riemannLiouvilleIntegral 1 0
              (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 gn)) (Ioo 0 T) := by
          intro y hy
          have h := riemannLiouvilleIntegral_semigroup_of_integrableOn zero_lt_one
            (by positivity : (0 : ℝ) < (n : ℝ))
            (hgn_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (hgn_cont.mono Ioc_subset_Icc_self) (Ioo_subset_Ioc_self hy)
          rw [show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h
          exact h.symm
        have hd_rem : HasDerivAt (MeasureTheory.riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 gn)
            (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 gn μ) μ := by
          refine (hasDerivAt_riemannLiouvilleIntegral_one hT
            (continuousOn_riemannLiouvilleIntegral_Icc (by positivity) hT hgn_cont)
            hμ).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using hsem_n1 hy
        have hd_rhs := (hd_sum.add hd_rem).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
          simpa only [Pi.add_apply] using hsplit1 hy)
        rw [hP_cap, hR_cap, ← hd_lhs.unique hd_rhs]

/-! ### Continuity of the Generalized FEL Kernel and Resolvent Volterra Identity -/

lemma continuousOn_felKernel_Ioi (b : ℂ) {c : ℂ} (hc : 0 < c.re) {ρ x : ℝ} (hρ : 0 < ρ)
    (hx : 0 ≤ x) (ζ : ℝ) :
    ContinuousOn (felKernel b c ρ x ζ) (Ioi 0) := by
  have hent : ContDiff ℝ (⊤ : ℕ∞)
      (Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      (Complex.analyticOnNhd_upperIncompleteMittagLeffler (by simp [hρ]) b hc hx z
        (mem_univ z)).contDiffAt).restrict_scalars ℝ
  exact (contDiffOn_ofReal_cpow (⊤ : ℕ∞) (b - 1)).continuousOn.mul
    (hent.continuous.comp_continuousOn (continuousOn_const.mul
      ((contDiffOn_ofReal_cpow (⊤ : ℕ∞) (ρ : ℂ)).continuousOn)))

lemma felResolventKernel_split {a : ℝ} {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    (ha : 0 < a) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {s : ℝ} (hs : 0 < s) :
    felResolventKernel a b c «ω» ρ x ζ s =
      (s : ℂ) ^ ((a : ℂ) - 1) / Complex.Gamma (a : ℂ) +
        «ω» * powCauchyPrabhakarSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ s := by
  have _ := hb
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  have hsum := summable_powCauchyPrabhakar_term (γ := (a : ℂ) - 1) hσ hc «ω» hρ hx ζ hs
  rw [felResolventKernel_eq_powCauchyPrabhakar, powCauchyPrabhakar_def, hsum.tsum_eq_zero_add,
    powCauchyPrabhakarSucc_def,
    ← (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ hs).tsum_mul_left]
  congr 1
  · simp [Complex.cauchyConvPrabhakar_zero_order, div_eq_mul_inv]
  · refine tsum_congr fun k ↦ ?_
    have h1 : (a : ℂ) - 1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
        (a : ℂ) - 1 + ((a : ℂ) + b) + ((a : ℂ) + b) * (k : ℂ) := by push_cast; ring
    have h2 : (a : ℂ) - 1 + 1 + ((a : ℂ) + b) * ((k + 1 : ℕ) : ℂ) =
        (a : ℂ) - 1 + ((a : ℂ) + b) + 1 + ((a : ℂ) + b) * (k : ℂ) := by push_cast; ring
    rw [pow_succ', h1, h2]
    ring

lemma felResolvent_duhamel_eq {a T : ℝ} (ha : 0 < a) {b c : ℂ} (hb : 0 < b.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    (∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t) =
      MeasureTheory.riemannLiouvilleIntegral a 0 g μ +
        «ω» * duhamelPowSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g μ := by
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  have hγ_tail : -1 < ((a : ℂ) - 1 + ((a : ℂ) + b)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_g0 : 0 ≤ M_g := (norm_nonneg (g 0)).trans (hM_g 0 ⟨le_rfl, hμ.1.le.trans hμ.2⟩)
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((μ - t : ℝ) : ℂ) ^ ((a : ℂ) - 1) / Complex.Gamma (a : ℂ)) * g t)
      volume 0 μ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
    have hpow : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (a - 1)) (Ioo 0 μ) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := μ) (by linarith)).comp_sub_left μ |>.symm
    refine ((hpow.div_const ‖Complex.Gamma (a : ℂ)‖).const_mul M_g).mono' ?_ ?_
    · have hcp : ContinuousOn (fun t : ℝ ↦ ((μ - t : ℝ) : ℂ) ^ ((a : ℂ) - 1)) (Ioo 0 μ) :=
        (contDiffOn_ofReal_cpow (⊤ : ℕ∞) _).continuousOn.comp
          (continuousOn_const.sub continuousOn_id) fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2
      exact ((hcp.div_const _).mul
        (hg.mono fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hμ.2⟩)).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
      have hre : ((a : ℂ) - 1).re = a - 1 := by simp
      rw [hre]
      calc ((μ - t) ^ (a - 1) / ‖Complex.Gamma (a : ℂ)‖) * ‖g t‖
          ≤ ((μ - t) ^ (a - 1) / ‖Complex.Gamma (a : ℂ)‖) * M_g :=
            mul_le_mul_of_nonneg_left (hM_g t ⟨ht.1.le, ht.2.le.trans hμ.2⟩)
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (norm_nonneg _))
        _ = M_g * ((μ - t) ^ (a - 1) / ‖Complex.Gamma (a : ℂ)‖) := by ring
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ «ω» * (powCauchyPrabhakarSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c
        «ω» ρ x ζ (μ - t) * g t)) volume 0 μ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
    obtain ⟨M_K, hM_K0, hM_K⟩ := exists_norm_powCauchyPrabhakarSucc_le
      ((a : ℂ) - 1 + ((a : ℂ) + b)) hσ hc «ω» hρ hx ζ T
    have hpow : IntegrableOn
        (fun t : ℝ ↦ (μ - t) ^ ((a : ℂ) - 1 + ((a : ℂ) + b)).re) (Ioo 0 μ) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := μ) hγ_tail).comp_sub_left μ |>.symm
    refine (hpow.const_mul (‖«ω»‖ * M_K * M_g)).mono' ?_ ?_
    · have hkp : ContinuousOn
          (fun t : ℝ ↦ powCauchyPrabhakarSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c
            «ω» ρ x ζ (μ - t)) (Ioo 0 μ) :=
        (continuousOn_powCauchyPrabhakarSucc_Ioi _ hσ hc «ω» hρ hx ζ).comp
          (continuousOn_const.sub continuousOn_id) fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2
      exact (continuousOn_const.mul (hkp.mul
        (hg.mono fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hμ.2⟩))).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul, norm_mul]
      have hk := hM_K (μ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hμ.2]⟩
      have hg_t := hM_g t ⟨ht.1.le, ht.2.le.trans hμ.2⟩
      calc ‖«ω»‖ * (‖powCauchyPrabhakarSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c
              «ω» ρ x ζ (μ - t)‖ * ‖g t‖)
          ≤ ‖«ω»‖ * ((M_K * (μ - t) ^ ((a : ℂ) - 1 + ((a : ℂ) + b)).re) * M_g) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hk hg_t (norm_nonneg _)
                (mul_nonneg hM_K0 (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)))
              (norm_nonneg _)
        _ = (‖«ω»‖ * M_K * M_g) * (μ - t) ^ ((a : ℂ) - 1 + ((a : ℂ) + b)).re := by ring
  have hcongr : ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t =
      ∫ t in (0 : ℝ)..μ,
        ((((μ - t : ℝ) : ℂ) ^ ((a : ℂ) - 1) / Complex.Gamma (a : ℂ)) * g t +
          «ω» * (powCauchyPrabhakarSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c
            «ω» ρ x ζ (μ - t) * g t)) := by
    rw [intervalIntegral.integral_of_le hμ.1.le, intervalIntegral.integral_of_le hμ.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [felResolventKernel_split hb hc ha «ω» hρ hx ζ (sub_pos.mpr ht.2)]
    ring
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    ← duhamelPowSucc_def]
  congr 1
  rw [MeasureTheory.riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hμ.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
    Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.Gamma_ofReal]

lemma felKernel_conv_felResolvent_duhamel {a T : ℝ} (ha : 0 < a) {b c : ℂ} (hb : 0 < b.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    (∫ s in (0 : ℝ)..μ, felKernel b c ρ x ζ s *
        (∫ t in (0 : ℝ)..(μ - s), felResolventKernel a b c «ω» ρ x ζ ((μ - s) - t) * g t)) =
      duhamelPowSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ g μ := by
  have _ := hb
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  have hγ_res : -1 < ((a : ℂ) - 1).re := by simp; linarith
  obtain ⟨M_ker, hM_ker0, hM_ker⟩ := exists_norm_felKernel_le hc hρ hx ζ T
  obtain ⟨M_res, hM_res0, hM_res⟩ := exists_norm_powCauchyPrabhakar_le
    ((a : ℂ) - 1) hσ hc «ω» hρ hx ζ T
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_g0 : 0 ≤ M_g := (norm_nonneg (g 0)).trans (hM_g 0 ⟨le_rfl, hμ.1.le.trans hμ.2⟩)
  have hsub_s : ∫ s in (0 : ℝ)..μ, felKernel b c ρ x ζ s *
        (∫ t in (0 : ℝ)..(μ - s), felResolventKernel a b c «ω» ρ x ζ ((μ - s) - t) * g t) =
      ∫ τ in (0 : ℝ)..μ, felKernel b c ρ x ζ (μ - τ) *
        (∫ t in (0 : ℝ)..τ, felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := μ)
      (fun τ ↦ felKernel b c ρ x ζ (μ - τ) *
        (∫ t in (0 : ℝ)..τ, felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t)) μ
    simpa [sub_self, sub_sub_cancel] using h
  let m : Measure ℝ := volume.restrict (Ioo 0 μ)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hker_cont : ContinuousOn (felKernel b c ρ x ζ) (Ioi 0) :=
    continuousOn_felKernel_Ioi b hc hρ hx ζ
  have hres_cont : ContinuousOn (felResolventKernel a b c «ω» ρ x ζ) (Ioi 0) :=
    continuousOn_powCauchyPrabhakar_Ioi _ hσ hc «ω» hρ hx ζ
  let F : ℝ × ℝ → ℂ := S.indicator fun p ↦
    felKernel b c ρ x ζ (μ - p.1) * (felResolventKernel a b c «ω» ρ x ζ (p.1 - p.2) * g p.2)
  have hF_meas : AEStronglyMeasurable F (m.prod m) := by
    have hK_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ felKernel b c ρ x ζ (μ - p.1) *
          (felResolventKernel a b c «ω» ρ x ζ (p.1 - p.2) * g p.2))
        ((m.prod m).restrict S) := by
      have hcont : ContinuousOn
          (fun p : ℝ × ℝ ↦ felKernel b c ρ x ζ (μ - p.1) *
            (felResolventKernel a b c «ω» ρ x ζ (p.1 - p.2) * g p.2))
          ((Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) :=
        ((hker_cont.comp (continuousOn_const.sub continuous_fst.continuousOn)
          fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦
            sub_pos.mpr (mem_prod.mp hp.1).1.2).mul
          ((hres_cont.comp (continuous_fst.continuousOn.sub continuous_snd.continuousOn)
            fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦ sub_pos.mpr hp.2).mul
            (hg.comp continuous_snd.continuousOn
              fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦
                ⟨(mem_prod.mp hp.1).2.1.le,
                 (mem_prod.mp hp.1).2.2.le.trans hμ.2⟩)))
      have hres : ((m.prod m).restrict S) = volume.restrict ((Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) := by
        dsimp only [m]
        rw [Measure.prod_restrict, Measure.restrict_restrict hS, inter_comm,
          ← Measure.volume_eq_prod]
      rw [hres]
      exact hcont.aestronglyMeasurable ((measurableSet_Ioo.prod measurableSet_Ioo).inter hS)
    exact (aestronglyMeasurable_indicator_iff hS).mpr hK_prod
  let C_maj : ℝ := M_ker * M_res * M_g
  have hC_maj : 0 ≤ C_maj := by positivity
  have hbeta_int : ∀ t ∈ Ioo 0 μ,
      IntegrableOn (fun τ : ℝ ↦ (μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1)) (Ioo t μ) := by
    intro t ht
    have hbeta0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := t) (q := μ) (α := a - 1) (β := b.re - 1) (by linarith) (by linarith)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).mp
      (hbeta0.congr fun τ hτ ↦ ?_)
    rw [uIoc_of_le ht.2.le] at hτ
    rw [abs_of_pos (sub_pos.mpr hτ.1), abs_of_nonpos (sub_nonpos.mpr hτ.2),
      neg_sub, mul_comm]
  have hF_int : Integrable F (m.prod m) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hdom : IntegrableOn (fun τ : ℝ ↦
          C_maj * ((μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1))) (Ioo t μ) :=
        (hbeta_int t ht).const_mul C_maj
      have hint_ioo : Integrable ((Ioo t μ).indicator fun τ : ℝ ↦
          felKernel b c ρ x ζ (μ - τ) *
            (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t)) m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
        dsimp only [m]
        rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le)]
        refine hdom.mono' ?_ ?_
        · exact (((hker_cont.comp (continuousOn_const.sub continuousOn_id)
            fun τ (hτ : τ ∈ Ioo t μ) ↦ sub_pos.mpr hτ.2).mul
            ((hres_cont.comp (continuousOn_id.sub continuousOn_const)
              fun τ (hτ : τ ∈ Ioo t μ) ↦ sub_pos.mpr hτ.1).mul
              continuousOn_const))).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [norm_mul, norm_mul]
          have h1 := hM_ker (μ - τ) ⟨sub_pos.mpr hτ.2, by linarith [ht.1, hτ.1, hμ.2]⟩
          have h2 := hM_res (τ - t) ⟨sub_pos.mpr hτ.1, by linarith [ht.1, hτ.2, hμ.2]⟩
          have h3 := hM_g t ⟨ht.1.le, ht.2.le.trans hμ.2⟩
          have hre : ((a : ℂ) - 1).re = a - 1 := by simp
          rw [hre] at h2
          dsimp only [C_maj]
          calc ‖felKernel b c ρ x ζ (μ - τ)‖ *
                  (‖felResolventKernel a b c «ω» ρ x ζ (τ - t)‖ * ‖g t‖)
              ≤ (M_ker * (μ - τ) ^ (b.re - 1)) * ((M_res * (τ - t) ^ (a - 1)) * M_g) :=
                mul_le_mul h1
                  (mul_le_mul h2 h3 (norm_nonneg _)
                    (mul_nonneg hM_res0 (Real.rpow_nonneg (sub_nonneg.mpr hτ.1.le) _)))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg hM_ker0 (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
            _ = (M_ker * M_res * M_g) * ((μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1)) := by ring
      refine hint_ioo.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      by_cases htτ : t < τ
      · have hmemS : (τ, t) ∈ S := htτ
        have hmemI : τ ∈ Ioo t μ := ⟨htτ, hτ.2⟩
        simp [F, hmemS, hmemI]
      · have hmemS : (τ, t) ∉ S := htτ
        have hmemI : τ ∉ Ioo t μ := fun h ↦ htτ h.1
        simp [F, hmemS, hmemI]
    · have hGb : 0 < Real.Gamma b.re := Real.Gamma_pos_of_pos hb
      have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hGba : 0 < Real.Gamma (b.re + a) := Real.Gamma_pos_of_pos (by linarith)
      have hdom_t : IntegrableOn (fun t : ℝ ↦
          (C_maj * (Real.Gamma b.re * Real.Gamma a / Real.Gamma (b.re + a))) *
            (μ - t) ^ (b.re + a - 1)) (Ioo 0 μ) := by
        have hp : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (b.re + a - 1)) (Ioo 0 μ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := μ) (by linarith : -1 < b.re + a - 1)).comp_sub_left μ |>.symm
        exact hp.const_mul _
      have hm_swap : AEStronglyMeasurable (fun t : ℝ ↦ ∫ τ : ℝ, ‖F (τ, t)‖ ∂m) m :=
        (hF_meas.norm.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
      refine hdom_t.mono' hm_swap ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      let g_rhs : ℝ → ℝ := (Ioo t μ).indicator fun τ ↦
        C_maj * ((μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1))
      have hint_rhs : Integrable g_rhs m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
        dsimp only [m]
        rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le)]
        exact (hbeta_int t ht).const_mul C_maj
      have hae_le : ∀ᵐ τ ∂m, ‖F (τ, t)‖ ≤ g_rhs τ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases htτ : t < τ
        · have hmemS : (τ, t) ∈ S := htτ
          have hmemI : τ ∈ Ioo t μ := ⟨htτ, hτ.2⟩
          simp only [F, g_rhs, hmemS, hmemI, indicator_of_mem]
          rw [norm_mul, norm_mul]
          have h1' := hM_ker (μ - τ) ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, hμ.2]⟩
          have h2' := hM_res (τ - t) ⟨sub_pos.mpr htτ, by linarith [ht.1, hτ.2, hμ.2]⟩
          have h3' := hM_g t ⟨ht.1.le, ht.2.le.trans hμ.2⟩
          have hre : ((a : ℂ) - 1).re = a - 1 := by simp
          rw [hre] at h2'
          dsimp only [C_maj]
          calc ‖felKernel b c ρ x ζ (μ - τ)‖ *
                  (‖felResolventKernel a b c «ω» ρ x ζ (τ - t)‖ * ‖g t‖)
              ≤ (M_ker * (μ - τ) ^ (b.re - 1)) * ((M_res * (τ - t) ^ (a - 1)) * M_g) :=
                mul_le_mul h1'
                  (mul_le_mul h2' h3' (norm_nonneg _)
                    (mul_nonneg hM_res0 (Real.rpow_nonneg (sub_nonneg.mpr htτ.le) _)))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg hM_ker0 (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
            _ = (M_ker * M_res * M_g) * ((μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1)) := by ring
        · have hmemS : (τ, t) ∉ S := htτ
          have hmemI : τ ∉ Ioo t μ := fun h ↦ htτ h.1
          simp [F, g_rhs, hmemS, hmemI]
      have hae_eq : (fun τ : ℝ ↦ ‖F (τ, t)‖) =ᵐ[m] (Ioo t μ).indicator fun τ ↦
          ‖felKernel b c ρ x ζ (μ - τ) *
            (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t)‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases htτ : t < τ
        · have hmemS : (τ, t) ∈ S := htτ
          have hmemI : τ ∈ Ioo t μ := ⟨htτ, hτ.2⟩
          simp [F, hmemS, hmemI]
        · have hmemS : (τ, t) ∉ S := htτ
          have hmemI : τ ∉ Ioo t μ := fun h ↦ htτ h.1
          simp [F, hmemS, hmemI]
      have hind_meas : AEStronglyMeasurable ((Ioo t μ).indicator fun τ : ℝ ↦
          ‖felKernel b c ρ x ζ (μ - τ) *
            (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t)‖) m := by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
        dsimp only [m]
        rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le)]
        exact (((hker_cont.comp (continuousOn_const.sub continuousOn_id)
          fun τ (hτ : τ ∈ Ioo t μ) ↦ sub_pos.mpr hτ.2).mul
          ((hres_cont.comp (continuousOn_id.sub continuousOn_const)
            fun τ (hτ : τ ∈ Ioo t μ) ↦ sub_pos.mpr hτ.1).mul
            continuousOn_const)).norm).aestronglyMeasurable
          measurableSet_Ioo
      have hmeas_lhs : AEStronglyMeasurable (fun τ : ℝ ↦ ‖F (τ, t)‖) m :=
        hind_meas.congr hae_eq.symm
      have hint_lhs : Integrable (fun τ : ℝ ↦ ‖F (τ, t)‖) m :=
        hint_rhs.mono' hmeas_lhs (by
          filter_upwards [hae_le] with τ hτ
          rwa [Real.norm_of_nonneg (norm_nonneg _)])
      have h1 : ∫ τ : ℝ, ‖F (τ, t)‖ ∂m ≤ ∫ τ : ℝ, g_rhs τ ∂m :=
        integral_mono_ae hint_lhs hint_rhs hae_le
      refine h1.trans_eq ?_
      dsimp only [g_rhs]
      rw [integral_indicator measurableSet_Ioo]
      dsimp only [m]
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le), integral_const_mul]
      have hbeta : ∫ τ in Ioo t μ, (μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1) =
          (Real.Gamma b.re * Real.Gamma a / Real.Gamma (b.re + a)) * (μ - t) ^ (b.re + a - 1) := by
        have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hb
          (by linarith : -1 < a - 1) ht.2
        rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
        have hcongr : ∫ τ in Ioo t μ, ((μ - τ) ^ (b.re - 1) / Real.Gamma b.re) • (τ - t) ^ (a - 1) =
            (Real.Gamma b.re)⁻¹ * ∫ τ in Ioo t μ, (μ - τ) ^ (b.re - 1) * (τ - t) ^ (a - 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
          rw [smul_eq_mul]; ring
        rw [hcongr] at hrl
        have hmul := congr_arg (fun z ↦ Real.Gamma b.re * z) hrl
        rw [← mul_assoc, mul_inv_cancel₀ hGb.ne', one_mul] at hmul
        rw [hmul, show a - 1 + 1 = a by ring, show b.re + (a - 1) + 1 = b.re + a by ring,
          show b.re + (a - 1) = b.re + a - 1 by ring]
        ring
      rw [hbeta]
      ring
  have hswap := integral_integral_swap (f := fun τ t ↦ F (τ, t)) hF_int
  have hlhs : ∫ τ, ∫ t, F (τ, t) ∂m ∂m =
      ∫ τ in (0 : ℝ)..μ, felKernel b c ρ x ζ (μ - τ) *
        (∫ t in (0 : ℝ)..τ, felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t) := by
    dsimp only [m]
    rw [intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have h1 : ∫ t in Ioo 0 μ, F (τ, t) = ∫ t in Ioo 0 μ, (Ioo 0 τ).indicator
        (fun t ↦ felKernel b c ρ x ζ (μ - τ) *
          (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t)) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      by_cases htτ : t < τ
      · have hmemS : (τ, t) ∈ S := htτ
        have hmemI : t ∈ Ioo 0 τ := ⟨ht.1, htτ⟩
        simp [F, hmemS, hmemI]
      · have hmemS : (τ, t) ∉ S := htτ
        have hmemI : t ∉ Ioo 0 τ := fun h ↦ htτ h.2
        simp [F, hmemS, hmemI]
    rw [h1, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le),
      intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo, integral_const_mul]
  have hrhs : ∫ t, ∫ τ, F (τ, t) ∂m ∂m =
      duhamelPowSucc ((a : ℂ) + b - 1) ((a : ℂ) + b) c «ω» ρ x ζ g μ := by
    dsimp only [m]
    rw [duhamelPowSucc_def, intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1 : ∫ τ in Ioo 0 μ, F (τ, t) = ∫ τ in Ioo 0 μ, (Ioo t μ).indicator
        (fun τ ↦ felKernel b c ρ x ζ (μ - τ) *
          (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t)) τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      by_cases htτ : t < τ
      · have hmemS : (τ, t) ∈ S := htτ
        have hmemI : τ ∈ Ioo t μ := ⟨htτ, hτ.2⟩
        simp [F, hmemS, hmemI]
      · have hmemS : (τ, t) ∉ S := htτ
        have hmemI : τ ∉ Ioo t μ := fun h ↦ htτ h.1
        simp [F, hmemS, hmemI]
    have hshift : ∫ τ in t..μ, felKernel b c ρ x ζ (μ - τ) *
          (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t) =
        ∫ u in (0 : ℝ)..(μ - t), felKernel b c ρ x ζ (μ - t - u) *
          (felResolventKernel a b c «ω» ρ x ζ u * g t) := by
      have h := intervalIntegral.integral_comp_sub_right (a := t) (b := μ)
        (fun u ↦ felKernel b c ρ x ζ (μ - t - u) *
          (felResolventKernel a b c «ω» ρ x ζ u * g t)) t
      have hcongr : ∫ τ in t..μ, felKernel b c ρ x ζ (μ - τ) *
            (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t) =
          ∫ τ in t..μ, felKernel b c ρ x ζ (μ - t - (τ - t)) *
            (felResolventKernel a b c «ω» ρ x ζ (τ - t) * g t) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        ring_nf
      rw [hcongr, h, sub_self]
    rw [h1, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le, hshift]
    have hsub_u : ∫ u in (0 : ℝ)..(μ - t), felKernel b c ρ x ζ (μ - t - u) *
          (felResolventKernel a b c «ω» ρ x ζ u * g t) =
        (∫ s in (0 : ℝ)..(μ - t), felKernel b c ρ x ζ s *
          felResolventKernel a b c «ω» ρ x ζ ((μ - t) - s)) * g t := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := μ - t)
        (fun s ↦ felKernel b c ρ x ζ s * felResolventKernel a b c «ω» ρ x ζ ((μ - t) - s))
        (μ - t)
      simp only [sub_self, sub_zero, sub_sub_cancel] at h
      have h1' : ∫ u in (0 : ℝ)..(μ - t), felKernel b c ρ x ζ (μ - t - u) *
            (felResolventKernel a b c «ω» ρ x ζ u * g t) =
          (∫ u in (0 : ℝ)..(μ - t), felKernel b c ρ x ζ (μ - t - u) *
            felResolventKernel a b c «ω» ρ x ζ u) * g t := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [h1', h]
    have hconv := felKernel_conv_powCauchyPrabhakar hb hc hγ_res hσ «ω» hρ hx ζ
      (sub_pos.mpr ht.2)
    have hexp : (a : ℂ) - 1 + b = (a : ℂ) + b - 1 := by ring
    simp_rw [felResolventKernel_eq_powCauchyPrabhakar] at hsub_u ⊢
    rw [hsub_u, hconv, hexp]
  rw [hsub_s, ← hlhs, ← hrhs, hswap]

end Papers.arxiv_2411_00014
