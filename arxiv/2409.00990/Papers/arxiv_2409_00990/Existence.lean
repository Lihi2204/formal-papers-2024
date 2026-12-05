module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2409_00990.Approximation
public import Papers.arxiv_2409_00990.Defs
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Existence of Interior Subsonic Solutions and Pure Subsonic Regularity

This module establishes the existence of interior subsonic steady-state solutions to the
one-dimensional isothermal semiconductor Euler–Poisson system with sonic boundary conditions,
together with the existence and `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]` regularity of strictly subsonic
steady-state solutions from Siying Li, Ming Mei, Kaijun Zhang, and Guojing Zhang,
`arXiv:2409.00990v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».exists_interiorSubsonicSolution`: existence of an interior subsonic
  weak solution `ρ` with sonic boundary values `ρ(0) = ρ(1) = 1` for every relaxation time `τ > 0`
  and subsonic doping profile `b ∈ L^∞(0, 1)` satisfying `1 < dopingLower b`.
* `Papers.«arxiv-2409.00990».wkp_top_two_contDiffOn_and_holderOnWith_one`: general one-dimensional
  embedding `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]` into continuously differentiable functions on `[0, 1]`
  with Lipschitz (`HolderOnWith L 1` and `TauCeti.HolderSpace 1`) first derivative.
* `Papers.«arxiv-2409.00990».exists_pureSubsonicSolution`: existence of a strictly subsonic weak
  solution `ρ` with boundary values `ρ(0) = ρL > 1` and `ρ(1) = ρR > 1` for subsonic doping `b`.
* `Papers.«arxiv-2409.00990».IsPureSubsonicSolution.exists_wkp_top_two_and_c11`: every pure
  subsonic weak solution belongs to `W^{2,∞}(0, 1)` and satisfies `C^{1,1}[0, 1]` regularity.

## Source correspondence

* Lemma 1.1 (`\label{le4}`, existence of interior subsonic steady-state solution):
  `exists_interiorSubsonicSolution` (using the regularized approximation and Arzelà–Ascoli limit in
  `Papers.«arxiv-2409.00990».Approximation`).
* Abstract and Remark 1.2 (`\label{r2}`, pure subsonic existence and `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]`
  regularity): `wkp_top_two_contDiffOn_and_holderOnWith_one`, `exists_pureSubsonicSolution`,
  `IsPureSubsonicSolution.exists_wkp_top_two_and_c11`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2409_00990

private theorem integrableOn_of_memLp_top_Ioo {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn b (Ioo (0 : ℝ) 1) volume :=
  (hb.mono_exponent le_top).integrable le_top

private theorem uIcc_zero_one_eq : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

private theorem uIcc_zero_subset_uIcc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le hx.1, uIcc_zero_one_eq]
  exact fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩

private theorem intervalIntegrable_of_memLp_top_Ioo {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable b volume a c :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (integrableOn_of_memLp_top_Ioo hb)).mono_set
    (uIcc_subset_uIcc (uIcc_zero_one_eq.symm ▸ ha) (uIcc_zero_one_eq.symm ▸ hc))

private theorem interior_gt_half_of_limit {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) (hbMin : 1 < dopingLower b)
    {wLim ELim : ℝ → ℝ} (hwLim_cont : Continuous wLim) (hELim_cont : Continuous ELim)
    (hwLim_bd : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ wLim x)
    (hwLim_int : ∀ x ∈ Icc (0 : ℝ) 1,
      wLim x = 1 / 2 + ∫ s in (0 : ℝ)..x, (ELim s - 1 / (τ * potentialInv (wLim s))))
    (hELim_int : ∀ x ∈ Icc (0 : ℝ) 1,
      ELim x = ELim 0 + ∫ s in (0 : ℝ)..x, (potentialInv (wLim s) - b s)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 1 / 2 < wLim x := by
  let gLim : ℝ → ℝ := fun s ↦ ELim s - 1 / (τ * potentialInv (wLim s))
  have hgLim_cont : Continuous gLim :=
    hELim_cont.sub <| continuous_const.div
      (continuous_const.mul (continuous_potentialInv.comp hwLim_cont))
      fun s ↦ by have := one_le_potentialInv (wLim s); positivity
  have hwLim_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt wLim (gLim x) x := fun x hx ↦ by
    have hprim : HasDerivAt (fun t ↦ 1 / 2 + ∫ s in (0 : ℝ)..t, gLim s) (gLim x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hgLim_cont.intervalIntegrable 0 x)
        (hgLim_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hgLim_cont.continuousAt).const_add (1 / 2)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact hwLim_int t (Ioo_subset_Icc_self ht)
  have hE_sub : ∀ a c : ℝ, a ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      ELim c - ELim a = ∫ s in a..c, (potentialInv (wLim s) - b s) := by
    intro a c ha hc
    have ha_eq := hELim_int a ha
    have hc_eq := hELim_int c hc
    have hf2_int : IntervalIntegrable (fun s ↦ potentialInv (wLim s) - b s) volume 0 1 :=
      ((continuous_potentialInv.comp hwLim_cont).intervalIntegrable 0 1).sub
        (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    have hsplit := intervalIntegral.integral_interval_sub_left
      (hf2_int.mono_set (uIcc_zero_subset_uIcc hc))
      (hf2_int.mono_set (uIcc_zero_subset_uIcc ha))
    linarith
  intro x₀ hx₀
  by_contra hle
  have hx₀_eq : wLim x₀ = 1 / 2 :=
    le_antisymm (not_lt.mp hle) (hwLim_bd x₀ (Ioo_subset_Icc_self hx₀))
  have hmin_x₀ : IsLocalMin wLim x₀ := by
    refine Eventually.mono (Ioo_mem_nhds hx₀.1 hx₀.2) fun t ht ↦ ?_
    rw [hx₀_eq]
    exact hwLim_bd t (Ioo_subset_Icc_self ht)
  have hgx₀ : gLim x₀ = 0 := by
    rw [← (hwLim_deriv x₀ hx₀).deriv]
    exact hmin_x₀.deriv_eq_zero
  have hEx₀ : ELim x₀ = 1 / τ := by
    have hg_def : gLim x₀ = ELim x₀ - 1 / (τ * potentialInv (wLim x₀)) := rfl
    rw [hgx₀, hx₀_eq, potentialInv_half, mul_one] at hg_def
    linarith
  set m : ℝ := (1 + dopingLower b) / 2
  have hm_gt : 1 < m := by dsimp [m]; linarith
  have hm_lt : m < dopingLower b := by dsimp [m]; linarith
  have hFm_gt : 1 / 2 < potentialF m := (half_lt_potentialF_iff hm_gt.le).2 hm_gt
  have hnhds_m : ∀ᶠ t in 𝓝 x₀, wLim t < potentialF m :=
    hwLim_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (by rw [hx₀_eq]; exact hFm_gt))
  rcases Metric.mem_nhds_iff.mp (hnhds_m.and (Ioo_mem_nhds hx₀.1 hx₀.2)) with ⟨δ₀, hδ₀, hδ₀_sub⟩
  set t₁ : ℝ := x₀ - δ₀ / 2
  have ht₁_lt : t₁ < x₀ := by dsimp [t₁]; linarith
  have ht₁_ball : ∀ s ∈ Icc t₁ x₀, s ∈ Metric.ball x₀ δ₀ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    dsimp [t₁] at hs
    linarith [hs.1]
  have ht₁_Ioo : t₁ ∈ Ioo (0 : ℝ) 1 := (hδ₀_sub (ht₁_ball t₁ ⟨le_rfl, ht₁_lt.le⟩)).2
  have hs_Ioo : ∀ s ∈ Icc t₁ x₀, s ∈ Ioo (0 : ℝ) 1 := fun s hs ↦
    (hδ₀_sub (ht₁_ball s hs)).2
  have hs_lt_Fm : ∀ s ∈ Icc t₁ x₀, wLim s < potentialF m := fun s hs ↦
    (hδ₀_sub (ht₁_ball s hs)).1
  have hg_nonneg_left : ∀ s ∈ Icc t₁ x₀, 0 ≤ gLim s := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hs_Ioo s hs)
    have hx₀01 : x₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx₀
    have hEdiff := hE_sub s x₀ hs01 hx₀01
    have hint_le : ∫ r in s..x₀, (potentialInv (wLim r) - b r) ≤
        (m - dopingLower b) * (x₀ - s) := by
      rw [intervalIntegral.integral_of_le hs.2]
      have hioo : ∫ r in Ioc s x₀, (potentialInv (wLim r) - b r) =
          ∫ r in Ioo s x₀, (potentialInv (wLim r) - b r) := integral_Ioc_eq_integral_Ioo
      rw [hioo]
      have hsub_ioo : Ioo s x₀ ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
        ⟨lt_of_le_of_lt hs01.1 hr.1, lt_of_lt_of_le hr.2 hx₀01.2⟩
      have hint1 : IntegrableOn (fun r ↦ potentialInv (wLim r) - b r) (Ioo s x₀) volume := by
        have hf2_int : IntervalIntegrable (fun r ↦ potentialInv (wLim r) - b r) volume 0 1 :=
          ((continuous_potentialInv.comp hwLim_cont).intervalIntegrable 0 1).sub
            (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        have hs_u : s ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ hs01
        have hx₀_u : x₀ ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ hx₀01
        exact (hf2_int.mono_set (uIcc_subset_uIcc hs_u hx₀_u)).1.mono_set Ioo_subset_Ioc_self
      have hmono : ∫ r in Ioo s x₀, (potentialInv (wLim r) - b r) ≤
          ∫ _ in Ioo s x₀, (m - dopingLower b) := by
        refine integral_mono_ae hint1 (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioo (ae_dopingLower_le hb),
          ae_restrict_mem measurableSet_Ioo] with r hrb hrIoo
        have hr_mem : r ∈ Icc t₁ x₀ := ⟨hs.1.trans hrIoo.1.le, hrIoo.2.le⟩
        have hp_le : potentialInv (wLim r) ≤ m :=
          (potentialInv_le_iff hm_gt.le).2 (hs_lt_Fm r hr_mem).le
        linarith
      have hconst : ∫ _ in Ioo s x₀, (m - dopingLower b) = (m - dopingLower b) * (x₀ - s) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hs.2, smul_eq_mul, mul_comm]
      linarith
    have hEs_ge : 1 / τ ≤ ELim s := by
      have hnn_diff : 0 ≤ (dopingLower b - m) * (x₀ - s) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hs.2)
      linarith
    have hp1 : 1 ≤ potentialInv (wLim s) := one_le_potentialInv (wLim s)
    have hinv_le : 1 / (τ * potentialInv (wLim s)) ≤ 1 / τ :=
      div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
    dsimp [gLim]
    linarith
  have hg_pos_mid : 0 < gLim ((t₁ + x₀) / 2) := by
    have hm_mem : (t₁ + x₀) / 2 ∈ Icc t₁ x₀ := ⟨by linarith, by linarith⟩
    have hs01 : (t₁ + x₀) / 2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hs_Ioo _ hm_mem)
    have hx₀01 : x₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx₀
    have hEdiff := hE_sub ((t₁ + x₀) / 2) x₀ hs01 hx₀01
    have hle_m : (t₁ + x₀) / 2 ≤ x₀ := by linarith
    have hint_le : ∫ r in ((t₁ + x₀) / 2)..x₀, (potentialInv (wLim r) - b r) ≤
        (m - dopingLower b) * (x₀ - (t₁ + x₀) / 2) := by
      rw [intervalIntegral.integral_of_le hle_m]
      have hioo : ∫ r in Ioc ((t₁ + x₀) / 2) x₀, (potentialInv (wLim r) - b r) =
          ∫ r in Ioo ((t₁ + x₀) / 2) x₀, (potentialInv (wLim r) - b r) :=
        integral_Ioc_eq_integral_Ioo
      rw [hioo]
      have hsub_ioo : Ioo ((t₁ + x₀) / 2) x₀ ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
        ⟨lt_of_le_of_lt hs01.1 hr.1, lt_of_lt_of_le hr.2 hx₀01.2⟩
      have hint1 : IntegrableOn (fun r ↦ potentialInv (wLim r) - b r)
          (Ioo ((t₁ + x₀) / 2) x₀) volume := by
        have hf2_int : IntervalIntegrable (fun r ↦ potentialInv (wLim r) - b r) volume 0 1 :=
          ((continuous_potentialInv.comp hwLim_cont).intervalIntegrable 0 1).sub
            (intervalIntegrable_of_memLp_top_Ioo hb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        have hs_u : (t₁ + x₀) / 2 ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ hs01
        have hx₀_u : x₀ ∈ uIcc (0 : ℝ) 1 := uIcc_zero_one_eq.symm ▸ hx₀01
        exact (hf2_int.mono_set (uIcc_subset_uIcc hs_u hx₀_u)).1.mono_set Ioo_subset_Ioc_self
      have hmono : ∫ r in Ioo ((t₁ + x₀) / 2) x₀, (potentialInv (wLim r) - b r) ≤
          ∫ _ in Ioo ((t₁ + x₀) / 2) x₀, (m - dopingLower b) := by
        refine integral_mono_ae hint1 (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioo (ae_dopingLower_le hb),
          ae_restrict_mem measurableSet_Ioo] with r hrb hrIoo
        have hr_mem : r ∈ Icc t₁ x₀ := ⟨hm_mem.1.trans hrIoo.1.le, hrIoo.2.le⟩
        have hp_le : potentialInv (wLim r) ≤ m :=
          (potentialInv_le_iff hm_gt.le).2 (hs_lt_Fm r hr_mem).le
        linarith
      have hconst : ∫ _ in Ioo ((t₁ + x₀) / 2) x₀, (m - dopingLower b) =
          (m - dopingLower b) * (x₀ - (t₁ + x₀) / 2) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hle_m, smul_eq_mul, mul_comm]
      linarith
    have hEs_gt : 1 / τ < ELim ((t₁ + x₀) / 2) := by
      have hpos_diff : 0 < (dopingLower b - m) * (x₀ - (t₁ + x₀) / 2) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hp1 : 1 ≤ potentialInv (wLim ((t₁ + x₀) / 2)) := one_le_potentialInv _
    have hinv_le : 1 / (τ * potentialInv (wLim ((t₁ + x₀) / 2))) ≤ 1 / τ :=
      div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
    dsimp [gLim]
    linarith
  have hdiff_w : wLim x₀ - wLim t₁ = ∫ s in t₁..x₀, gLim s := by
    have ht₁_01 : t₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₁_Ioo
    have hx₀_01 : x₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx₀
    have h1 := hwLim_int x₀ hx₀_01
    have h2 := hwLim_int t₁ ht₁_01
    have hsplit := intervalIntegral.integral_interval_sub_left
      (hgLim_cont.intervalIntegrable (μ := volume) 0 x₀)
      (hgLim_cont.intervalIntegrable (μ := volume) 0 t₁)
    linarith
  have hint_pos : 0 < ∫ s in t₁..x₀, gLim s :=
    intervalIntegral.integral_pos ht₁_lt hgLim_cont.continuousOn
      (fun s hs ↦ hg_nonneg_left s (Ioc_subset_Icc_self hs))
      ⟨(t₁ + x₀) / 2, ⟨by linarith, by linarith⟩, hg_pos_mid⟩
  have hw_t₁_ge : 1 / 2 ≤ wLim t₁ := hwLim_bd t₁ (Ioo_subset_Icc_self ht₁_Ioo)
  linarith

private theorem exists_w1p_of_continuous_hasWeakLineDerivOn {u u' : ℝ → ℝ}
    (hu_cont : Continuous u) (hu'_mem : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u u' 1) :
    ∃ U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one U ⟨x, hx⟩ = u x) ∧
      ((TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u') := by
  have hu_mem : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hu_cont.continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hF : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u
      (fun x ↦ InnerProductSpace.toDual ℝ ℝ (u' x)) := by
    refine (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall
      hweak.locallyIntegrableOn fun _ ↦ ?_
    simpa using hweak
  have hD : MemLp (fun x ↦ InnerProductSpace.toDual ℝ ℝ (u' x)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hu'_mem
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem hD hF
  have hU_grad_ae : (TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u' := by
    filter_upwards [hU_grad] with x hx
    simpa using hx
  let uMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ u x.1, hu_cont.continuousOn.domRestrict⟩
  have huMap_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one U = uMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one U uMap).2
    filter_upwards [hU_val, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [projIcc_of_mem zero_le_one hxicc]
    exact hx
  refine ⟨U, fun x hx ↦ ?_, hU_grad_ae⟩
  rw [huMap_eq]
  rfl

private theorem exists_w1p_of_continuous_hasDerivAt_Ioo {u u' : ℝ → ℝ}
    (hu_cont : Continuous u) (hu'_cont : Continuous u')
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x) :
    ∃ U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one U ⟨x, hx⟩ = u x) ∧
      ((TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u') := by
  have hu'_mem : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hu'_cont.continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u u' 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hu'_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (hderiv x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  exact exists_w1p_of_continuous_hasWeakLineDerivOn hu_cont hu'_mem hweak

private theorem exists_w1p_of_integral_formula {E f : ℝ → ℝ}
    (hE_cont : Continuous E) (hf_mem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hE_int : ∀ x ∈ Icc (0 : ℝ) 1, E x = E 0 + ∫ s in (0 : ℝ)..x, f s) :
    ∃ EClass : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one EClass ⟨x, hx⟩ = E x) ∧
      ((TauCeti.W1p.gradient EClass : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f) := by
  have hf_loc : LocallyIntegrableOn f (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.locallyIntegrableOn (hf_mem.integrable (by norm_num))
  have hf_int : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hf_mem.integrable (by norm_num))
  have hE_weak_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ E f 1 := by
    rw [TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hf_loc
      (t₀ := 1 / 2) ⟨by norm_num, by norm_num⟩]
    refine ⟨E (1 / 2), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hmidIcc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hEt := hE_int t htIcc
    have hEm := hE_int (1 / 2) hmidIcc
    have hsplit := intervalIntegral.integral_interval_sub_left
      (hf_int.mono_set (uIcc_zero_subset_uIcc htIcc))
      (hf_int.mono_set (uIcc_zero_subset_uIcc hmidIcc))
    linarith
  exact exists_w1p_of_continuous_hasWeakLineDerivOn hE_cont hf_mem hE_weak_line

private theorem interiorSubsonic_weak_of_limit {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    {wLim ELim : ℝ → ℝ} (hwLim_cont : Continuous wLim) (hELim_cont : Continuous ELim)
    (hwLim0 : wLim 0 = 1 / 2) (hwLim1 : wLim 1 = 1 / 2)
    (hwLim_gt : ∀ x ∈ Ioo (0 : ℝ) 1, 1 / 2 < wLim x)
    (hwLim_int : ∀ x ∈ Icc (0 : ℝ) 1,
      wLim x = 1 / 2 + ∫ s in (0 : ℝ)..x, (ELim s - 1 / (τ * potentialInv (wLim s))))
    (hELim_int : ∀ x ∈ Icc (0 : ℝ) 1,
      ELim x = ELim 0 + ∫ s in (0 : ℝ)..x, (potentialInv (wLim s) - b s)) :
    ∃ ρ : ℝ → ℝ, IsInteriorSubsonicSolution τ b ρ := by
  let ρ : ℝ → ℝ := fun x ↦ potentialInv (wLim (projIcc 0 1 zero_le_one x))
  have hρ_cont : Continuous ρ :=
    continuous_potentialInv.comp (hwLim_cont.comp (continuous_subtype_val.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1))))
  have hρ_ge_one : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ ρ x := fun _ _ ↦ one_le_potentialInv _
  have hρ0 : ρ 0 = 1 := by simp [ρ, hwLim0]
  have hρ1 : ρ 1 = 1 := by simp [ρ, hwLim1]
  let gLim : ℝ → ℝ := fun s ↦ ELim s - 1 / (τ * potentialInv (wLim s))
  have hgLim_cont : Continuous gLim :=
    hELim_cont.sub <| continuous_const.div
      (continuous_const.mul (continuous_potentialInv.comp hwLim_cont))
      fun s ↦ by have := one_le_potentialInv (wLim s); positivity
  have hwLim_deriv_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt wLim (gLim x) x := fun x hx ↦ by
    have hprim : HasDerivAt (fun t ↦ 1 / 2 + ∫ s in (0 : ℝ)..t, gLim s) (gLim x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hgLim_cont.intervalIntegrable 0 x)
        (hgLim_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hgLim_cont.continuousAt).const_add (1 / 2)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact hwLim_int t (Ioo_subset_Icc_self ht)
  let sFun : ℝ → ℝ := fun x ↦ (ρ x - 1) ^ 2
  let sDeriv : ℝ → ℝ := fun x ↦ 2 * ρ x ^ 3 / (ρ x + 1) * gLim x
  have hsDeriv_cont : Continuous sDeriv := by
    refine ((continuous_const.mul (hρ_cont.pow 3)).div (hρ_cont.add continuous_const) ?_).mul
      hgLim_cont
    intro x
    have h1 := one_le_potentialInv (wLim (projIcc 0 1 zero_le_one x))
    change ρ x + 1 ≠ 0
    dsimp [ρ]
    linarith
  have hsFun_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt sFun (sDeriv x) x := fun x hx ↦ by
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hw_gt : 1 / 2 < wLim x := hwLim_gt x hx
    have hρ_nhds : ρ =ᶠ[𝓝 x] fun t ↦ potentialInv (wLim t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      dsimp [ρ]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    have hρ_deriv : HasDerivAt ρ
        (potentialInv (wLim x) ^ 3 / ((potentialInv (wLim x) + 1) * (potentialInv (wLim x) - 1)) *
          gLim x) x :=
      ((hasDerivAt_potentialInv hw_gt).comp x (hwLim_deriv_Ioo x hx)).congr_of_eventuallyEq hρ_nhds
    have hsq : HasDerivAt (fun t ↦ (ρ t - 1) ^ 2)
        ((2 : ℕ) * (ρ x - 1) ^ (2 - 1) *
          (potentialInv (wLim x) ^ 3 /
            ((potentialInv (wLim x) + 1) * (potentialInv (wLim x) - 1)) * gLim x)) x :=
      (hρ_deriv.sub_const 1).pow 2
    refine hsq.congr_deriv ?_
    have hρx_eq : ρ x = potentialInv (wLim x) := by
      dsimp [ρ]; rw [projIcc_of_mem zero_le_one hxIcc]
    have hρ1_gt : 1 < ρ x := hρx_eq ▸ one_lt_potentialInv_iff.2 hw_gt
    have hne1 : ρ x - 1 ≠ 0 := sub_ne_zero.2 hρ1_gt.ne'
    have hne2 : ρ x + 1 ≠ 0 := by linarith
    dsimp [sDeriv]
    rw [← hρx_eq]
    norm_num
    field_simp
  obtain ⟨S, hS_rep', hS_grad_ae⟩ :=
    exists_w1p_of_continuous_hasDerivAt_Ioo ((hρ_cont.sub continuous_const).pow 2)
      hsDeriv_cont hsFun_deriv
  have hS_rep : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩ :=
    fun x hx ↦ (hS_rep' x hx).symm
  have hS_trace0 : S ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply]
    apply Prod.ext
    · dsimp only; rw [← hS_rep 0 ⟨le_rfl, zero_le_one⟩, hρ0]; norm_num
    · dsimp only; rw [← hS_rep 1 ⟨zero_le_one, le_rfl⟩, hρ1]; norm_num
  have hρ_mem : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hρ_cont.continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hEd_mem : MemLp (fun x ↦ ρ x - b x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hρ_mem.sub (hb.mono_exponent le_top)
  have hELim_eq : ∀ x ∈ Icc (0 : ℝ) 1, ELim x = ELim 0 + ∫ s in (0 : ℝ)..x, (ρ s - b s) := by
    intro x hx
    rw [hELim_int x hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hx hs)
    dsimp [ρ]
    rw [projIcc_of_mem zero_le_one hsIcc]
  obtain ⟨EClass, hE_rep, hE_grad_ae⟩ :=
    exists_w1p_of_integral_formula hELim_cont hEd_mem hELim_eq
  have hE_weak : ∀ φ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
      (∫ x in Ioo (0 : ℝ) 1,
        ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0 := by
    intro φ hφ0
    have hibp :=
      TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one EClass φ
    have hφ_tr : TauCeti.W1p.intervalTraceL zero_lt_one φ = 0 :=
      TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hφ0
    rw [hφ_tr] at hibp
    simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero, zero_sub] at hibp
    have hL_ae : (fun x ↦ ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one EClass
          (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient φ x) := by
      filter_upwards [hS_grad_ae, ae_restrict_mem measurableSet_Ioo] with x hxS hxIoo
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
      rw [hxS, projIcc_of_mem zero_le_one hxIcc, hE_rep x hxIcc]
      have hρ_pos : 0 < ρ x := by linarith [hρ_ge_one x hxIcc]
      have hρx_eq : ρ x = potentialInv (wLim x) := by
        dsimp [ρ]; rw [projIcc_of_mem zero_le_one hxIcc]
      have hterm1 : (ρ x + 1) / (2 * ρ x ^ 3) * sDeriv x = gLim x := by
        dsimp [sDeriv]
        have hne1 : ρ x + 1 ≠ 0 := by linarith
        have hne3 : ρ x ≠ 0 := hρ_pos.ne'
        field_simp
      rw [hterm1]
      dsimp [gLim]
      rw [← hρx_eq]
      ring
    have hR_ae : (fun x ↦ (ρ x - b x) * TauCeti.W1p.value φ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ TauCeti.W1p.gradient EClass x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one x)) := by
      filter_upwards [hE_grad_ae, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φ]
        with x hxE hxφ
      rw [hxE, hxφ]
    have hL_eq : (∫ x in Ioo (0 : ℝ) 1,
        ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) =
        ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one EClass
          (projIcc 0 1 zero_le_one t) * TauCeti.W1p.gradient φ t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hL_ae
    have hR_eq : (∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) =
        ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient EClass t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hR_ae
    rw [hL_eq, hR_eq, hibp]
    ring
  exact ⟨ρ, (isInteriorSubsonicSolution_def τ b ρ).2
    ⟨hρ_ge_one, hρ0, hρ1, S, hS_trace0, hS_rep, hE_weak⟩⟩

/-- **Existence of interior subsonic steady-state solutions**:
for every relaxation time `τ > 0` and doping profile `b ∈ L^∞(0, 1)` with
`1 < dopingLower b`, there exists an interior subsonic solution `ρ` with sonic boundary conditions
`ρ(0) = ρ(1) = 1`. -/
theorem exists_interiorSubsonicSolution {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbMin : 1 < dopingLower b) :
    ∃ ρ : ℝ → ℝ, IsInteriorSubsonicSolution τ b ρ := by
  obtain ⟨wLim, ELim, B, _, hwLim_cont, hELim_cont, hwLim0, hwLim1, hwLim_bd, hwLim_int,
    hELim_int⟩ := exists_subsonic_arzela_limit hτ hb hbMin
  have hwLim_gt := interior_gt_half_of_limit hτ hb hbMin hwLim_cont hELim_cont
    (fun x hx ↦ (hwLim_bd x hx).1) hwLim_int hELim_int
  exact interiorSubsonic_weak_of_limit hτ hb hwLim_cont hELim_cont hwLim0 hwLim1 hwLim_gt
    hwLim_int hELim_int

/-! ### 4. Pure Subsonic Existence (`ρL, ρR > 1`) and `W^{2,∞}` Regularity -/

/-- **Existence of pure subsonic steady-state solutions**:
for every relaxation time `τ > 0`, doping profile `b ∈ L^∞(0, 1)` with `1 < dopingLower b`, and
subsonic boundary densities `ρL > 1`, `ρR > 1`, there exists a pure subsonic weak solution
`ρ` bounded strictly away from the sonic state `1` on `[0, 1]` with `ρ(0) = ρL` and `ρ(1) = ρR`. -/
theorem exists_pureSubsonicSolution {τ ρL ρR : ℝ} (hτ : 0 < τ) (hρL : 1 < ρL) (hρR : 1 < ρR)
    {b : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbMin : 1 < dopingLower b) :
    ∃ ρ : ℝ → ℝ, IsPureSubsonicSolution τ ρL ρR b ρ := by
  set B : ℝ := max (dopingUpper b) (max ρL ρR)
  have hBub : dopingUpper b ≤ B := le_max_left _ _
  have hρL_B : ρL ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hρR_B : ρR ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB1 : 1 ≤ B := hρL.le.trans hρL_B
  set m_min : ℝ := min (dopingLower b) (min ρL ρR)
  have hm_gt : 1 < m_min := lt_min hbMin (lt_min hρL hρR)
  set ε : ℝ := potentialF m_min - 1 / 2
  have hε_pos : 0 < ε := sub_pos.2 ((half_lt_potentialF_iff hm_gt.le).2 hm_gt)
  have hε_def : 1 / 2 + ε = potentialF m_min := by dsimp [ε]; ring
  have hεMin : 1 / 2 + ε ≤ potentialF (dopingLower b) := by
    rw [hε_def]
    exact strictMonoOn_potentialF.monotoneOn hm_gt.le hbMin.le (min_le_left _ _)
  have hwL_lo : 1 / 2 + ε ≤ potentialF ρL := by
    rw [hε_def]
    exact strictMonoOn_potentialF.monotoneOn hm_gt.le hρL.le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hwR_lo : 1 / 2 + ε ≤ potentialF ρR := by
    rw [hε_def]
    exact strictMonoOn_potentialF.monotoneOn hm_gt.le hρR.le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hwL_hi : potentialF ρL ≤ potentialF B :=
    strictMonoOn_potentialF.monotoneOn hρL.le hB1 hρL_B
  have hwR_hi : potentialF ρR ≤ potentialF B :=
    strictMonoOn_potentialF.monotoneOn hρR.le hB1 hρR_B
  obtain ⟨w, E, hw_cont, hE_cont, hw0, hw1, hw_bd, hw_int, hE_int⟩ :=
    exists_unclamped_bvp_solution hτ hε_pos hb hbMin hBub hεMin hwL_lo hwR_lo hwL_hi hwR_hi
  let ρ : ℝ → ℝ := fun x ↦ potentialInv (w (projIcc 0 1 zero_le_one x))
  have hρ_cont : Continuous ρ :=
    continuous_potentialInv.comp (hw_cont.comp (continuous_subtype_val.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1))))
  have hρ_ge_m : ∀ x ∈ Icc (0 : ℝ) 1, m_min ≤ ρ x := fun x hx ↦ by
    dsimp [ρ]
    rw [projIcc_of_mem zero_le_one hx]
    have hlo : 1 / 2 + ε ≤ w x := (hw_bd x hx).1
    have hhalf : 1 / 2 ≤ w x := le_trans (by linarith) hlo
    rw [le_potentialInv_iff hhalf hm_gt.le, ← hε_def]
    exact hlo
  have hρ0 : ρ 0 = ρL := by
    dsimp [ρ]
    rw [projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩, hw0, potentialInv_potentialF hρL.le]
  have hρ1 : ρ 1 = ρR := by
    dsimp [ρ]
    rw [projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩, hw1, potentialInv_potentialF hρR.le]
  let g : ℝ → ℝ := fun s ↦ E s - 1 / (τ * potentialInv (w s))
  have hg_cont : Continuous g :=
    hE_cont.sub <| continuous_const.div
      (continuous_const.mul (continuous_potentialInv.comp hw_cont))
      fun s ↦ by have := one_le_potentialInv (w s); positivity
  have hw_deriv_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (g x) x := fun x hx ↦ by
    have hprim : HasDerivAt (fun t ↦ potentialF ρL + ∫ s in (0 : ℝ)..t, g s) (g x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hg_cont.continuousAt).const_add (potentialF ρL)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact hw_int t (Ioo_subset_Icc_self ht)
  let rDeriv : ℝ → ℝ := fun x ↦ ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * g x
  have hrDeriv_cont : Continuous rDeriv := by
    refine ((hρ_cont.pow 3).div ((hρ_cont.add continuous_const).mul
      (hρ_cont.sub continuous_const)) ?_).mul hg_cont
    intro x
    have h1 : m_min ≤ ρ (projIcc 0 1 zero_le_one x) :=
      hρ_ge_m (projIcc 0 1 zero_le_one x) (projIcc 0 1 zero_le_one x).2
    have h1' : 1 < ρ x := hm_gt.trans_le (by
      dsimp [ρ] at h1 ⊢
      rwa [projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one x).2] at h1)
    have hsub : ρ x - 1 ≠ 0 := sub_ne_zero.2 h1'.ne'
    have hadd : ρ x + 1 ≠ 0 := by linarith
    exact mul_ne_zero hadd hsub
  have hρ_deriv_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt ρ (rDeriv x) x := fun x hx ↦ by
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hw_gt : 1 / 2 < w x := by linarith [(hw_bd x hxIcc).1]
    have hρ_nhds : ρ =ᶠ[𝓝 x] fun t ↦ potentialInv (w t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      dsimp [ρ]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    have hcomp := ((hasDerivAt_potentialInv hw_gt).comp x (hw_deriv_Ioo x hx)).congr_of_eventuallyEq
      hρ_nhds
    have hρx_eq : ρ x = potentialInv (w x) := by
      dsimp [ρ]; rw [projIcc_of_mem zero_le_one hxIcc]
    simpa only [rDeriv, hρx_eq] using hcomp
  have hρ_mem : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hρ_cont.continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨R, hR_rep, hR_grad_ae⟩ :=
    exists_w1p_of_continuous_hasDerivAt_Ioo hρ_cont hrDeriv_cont hρ_deriv_Ioo
  have hEd_mem : MemLp (fun x ↦ ρ x - b x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hρ_mem.sub (hb.mono_exponent le_top)
  have hE_eq : ∀ x ∈ Icc (0 : ℝ) 1, E x = E 0 + ∫ s in (0 : ℝ)..x, (ρ s - b s) := by
    intro x hx
    rw [hE_int x hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hx hs)
    dsimp [ρ]
    rw [projIcc_of_mem zero_le_one hsIcc]
  obtain ⟨EClass, hE_rep, hE_grad_ae⟩ :=
    exists_w1p_of_integral_formula hE_cont hEd_mem hE_eq
  have hR_weak : ∀ φ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
      (∫ x in Ioo (0 : ℝ) 1,
        ((1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0 := by
    intro φ hφ0
    have hibp :=
      TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one EClass φ
    have hφ_tr : TauCeti.W1p.intervalTraceL zero_lt_one φ = 0 :=
      TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hφ0
    rw [hφ_tr] at hibp
    simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero, zero_sub] at hibp
    have hL_ae : (fun x ↦ ((1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one EClass
          (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient φ x) := by
      filter_upwards [hR_grad_ae, ae_restrict_mem measurableSet_Ioo] with x hxR hxIoo
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
      rw [hxR, projIcc_of_mem zero_le_one hxIcc, hE_rep x hxIcc]
      have hρ_gt : 1 < ρ x := hm_gt.trans_le (hρ_ge_m x hxIcc)
      have hρ_pos : 0 < ρ x := zero_lt_one.trans hρ_gt
      have hρx_eq : ρ x = potentialInv (w x) := by
        dsimp [ρ]; rw [projIcc_of_mem zero_le_one hxIcc]
      have hterm1 : (1 / ρ x - 1 / ρ x ^ 3) * rDeriv x = g x := by
        dsimp [rDeriv]
        have hne1 : ρ x - 1 ≠ 0 := sub_ne_zero.2 hρ_gt.ne'
        have hne2 : ρ x + 1 ≠ 0 := by linarith
        have hne3 : ρ x ≠ 0 := hρ_pos.ne'
        field_simp
        ring
      rw [hterm1]
      dsimp [g]
      rw [← hρx_eq]
      ring
    have hR_ae : (fun x ↦ (ρ x - b x) * TauCeti.W1p.value φ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ TauCeti.W1p.gradient EClass x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one x)) := by
      filter_upwards [hE_grad_ae, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φ]
        with x hxE hxφ
      rw [hxE, hxφ]
    have hL_eq : (∫ x in Ioo (0 : ℝ) 1,
        ((1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) =
        ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one EClass
          (projIcc 0 1 zero_le_one t) * TauCeti.W1p.gradient φ t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hL_ae
    have hR_eq : (∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) =
        ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient EClass t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hR_ae
    rw [hL_eq, hR_eq, hibp]
    ring
  exact ⟨ρ, (isPureSubsonicSolution_def τ ρL ρR b ρ).2
    ⟨hρL, hρR, ⟨m_min, hm_gt, hρ_ge_m⟩, hρ0, hρ1, R, fun x hx ↦ (hR_rep x hx).symm, hR_weak⟩⟩

private theorem pureSubsonic_exists_continuous_field {τ ρL ρR : ℝ} (hτ : 0 < τ)
    {b ρ : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hρ : IsPureSubsonicSolution τ ρL ρR b ρ) :
    ∃ (ρMin : ℝ) (R : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (Econt : ℝ → ℝ),
      1 < ρMin ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ρMin ≤ ρ x) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        ρ x = TauCeti.W1p.intervalRepresentativeL zero_lt_one R ⟨x, hx⟩) ∧
      ContinuousOn Econt (Icc 0 1) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ Econt
        (fun x ↦ ρ x - b x) 1 ∧
      ((TauCeti.W1p.gradient R : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * (Econt x - 1 / (τ * ρ x))) := by
  have hρ_cont : ContinuousOn ρ (Icc 0 1) := hρ.continuousOn
  obtain ⟨_, _, ⟨ρMin, hρMin_gt, hρMin_le⟩, _, _, R, hRrep, hRweak⟩ :=
    (isPureSubsonicSolution_def τ ρL ρR b ρ).mp hρ
  let A : ℝ → ℝ := fun x ↦
    (1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x + 1 / (τ * ρ x)
  have hA_loc : LocallyIntegrableOn A (Ioo (0 : ℝ) 1) volume := by
    have hA_mem2 : MemLp A 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hcoef_cont : ContinuousOn (fun x ↦ 1 / ρ x - 1 / ρ x ^ 3) (Icc 0 1) := by
        refine (continuousOn_const.div hρ_cont ?_).sub
          (continuousOn_const.div (hρ_cont.pow 3) ?_)
        · intro x hx; linarith [hρMin_le x hx]
        · intro x hx
          have : 0 < ρ x := by linarith [hρMin_le x hx]
          positivity
      have hcoef_bd : ∃ C₁ : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |1 / ρ x - 1 / ρ x ^ 3| ≤ C₁ := by
        obtain ⟨xM, _, hMax⟩ :=
          isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcoef_cont.abs
        refine ⟨|1 / ρ xM - 1 / ρ xM ^ 3|, fun x hx ↦ hMax (Ioo_subset_Icc_self hx)⟩
      rcases hcoef_bd with ⟨C₁, hC₁⟩
      have hterm1 : MemLp (fun x ↦ (1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x) 2
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine ((Lp.memLp (TauCeti.W1p.gradient R)).norm.const_mul C₁).mono'
          ((hcoef_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo |>.mul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient R))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC₁ x hx) (abs_nonneg _)
      have hterm2_cont : ContinuousOn (fun x ↦ 1 / (τ * ρ x)) (Icc 0 1) :=
        continuousOn_const.div (continuousOn_const.mul hρ_cont) fun x hx ↦ by
          have : 0 < ρ x := by linarith [hρMin_le x hx]
          positivity
      have hterm2 : MemLp (fun x ↦ 1 / (τ * ρ x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact hterm2_cont
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      exact hterm1.add hterm2
    exact IntegrableOn.locallyIntegrableOn (hA_mem2.integrable (by norm_num))
  have hρb_loc : LocallyIntegrableOn (fun x ↦ ρ x - b x) (Ioo (0 : ℝ) 1) volume := by
    have hρ_mem2 : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact hρ_cont isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    exact IntegrableOn.locallyIntegrableOn
      (MemLp.integrable (by norm_num) (hρ_mem2.sub (hb.mono_exponent le_top)))
  have hA_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ A
      (fun x ↦ ρ x - b x) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hA_loc, hρb_loc, fun φ ↦ ?_⟩
    have hφ_cont : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hφ_deriv_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_cont.continuous_deriv le_rfl
    obtain ⟨φClass, hφ_rep, hφ_grad_ae⟩ := exists_w1p_of_continuous_hasDerivAt_Ioo
      hφ_cont.continuous hφ_deriv_cont fun x _ ↦
        ((hφ_cont.differentiable one_ne_zero) x).hasDerivAt
    have hφ_val : (TauCeti.W1p.value φClass : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (φ : ℝ → ℝ) := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φClass,
        ae_restrict_mem measurableSet_Ioo] with x hx hmem
      have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
      rw [hx, projIcc_of_mem zero_le_one hxicc, hφ_rep x hxicc]
    have hφ_supp : ∀ x ∉ Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
    have hφ0 : φClass ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
      rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
        TauCeti.W1p.intervalTraceL_apply]
      apply Prod.ext
      · dsimp only; rw [hφ_rep 0 ⟨le_rfl, zero_le_one⟩]; exact hφ_supp 0 (by simp)
      · dsimp only; rw [hφ_rep 1 ⟨zero_le_one, le_rfl⟩]; exact hφ_supp 1 (by simp)
    have hweak_eq := hRweak φClass hφ0
    have h1_eq : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • A x =
        ∫ x in Ioo (0 : ℝ) 1, A x * TauCeti.W1p.gradient φClass x := by
      have hsupp_l : ∀ x ∉ Ioo (0 : ℝ) 1, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • A x = 0 := fun x hx ↦ by
        have h0 : deriv (φ : ℝ → ℝ) x = 0 :=
          Function.notMem_support.1 fun h ↦ hx (φ.tsupport_subset (support_deriv_subset h))
        have hl : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
          simp [(((hφ_cont.differentiable one_ne_zero) x).hasDerivAt.hasFDerivAt.hasLineDerivAt
            (1 : ℝ)).lineDeriv]
        rw [hl, h0, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_l]
      refine integral_congr_ae ?_
      filter_upwards [hφ_grad_ae] with x hx
      have hl : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
        simp [(((hφ_cont.differentiable one_ne_zero) x).hasDerivAt.hasFDerivAt.hasLineDerivAt
          (1 : ℝ)).lineDeriv]
      rw [hl, ← hx, smul_eq_mul, mul_comm]
    have h2_eq : ∫ x, (φ : ℝ → ℝ) x • (ρ x - b x) =
        ∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φClass x := by
      have hsupp_r : ∀ x ∉ Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x • (ρ x - b x) = 0 := fun x hx ↦ by
        rw [hφ_supp x hx, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_r]
      refine integral_congr_ae ?_
      filter_upwards [hφ_val] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [h1_eq, h2_eq]
    linarith
  have hρb_int : IntegrableOn (fun x ↦ ρ x - b x) (Ioo (0 : ℝ) 1) volume := by
    have hρ_mem2 : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact hρ_cont isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    exact MemLp.integrable (by norm_num) (hρ_mem2.sub (hb.mono_exponent le_top))
  obtain ⟨Econt, hEcont_c, hEcont_ae⟩ := hA_weak.exists_continuousOn_ae_eq hρb_int
  have hE_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ Econt
      (fun x ↦ ρ x - b x) 1 := hA_weak.congr_ae hEcont_ae
  have hρ_grad_ae : (TauCeti.W1p.gradient R : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * (Econt x - 1 / (τ * ρ x)) := by
    filter_upwards [hEcont_ae, ae_restrict_mem measurableSet_Ioo] with x hxE hxIoo
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
    have hρ_gt : 1 < ρ x := hρMin_gt.trans_le (hρMin_le x hxIcc)
    have hρ_pos : 0 < ρ x := zero_lt_one.trans hρ_gt
    have hne1 : ρ x - 1 ≠ 0 := sub_ne_zero.2 hρ_gt.ne'
    have hne2 : ρ x + 1 ≠ 0 := by linarith
    have hne3 : ρ x ≠ 0 := hρ_pos.ne'
    dsimp [A] at hxE
    have hmul : (1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x = Econt x - 1 / (τ * ρ x) := by
      linarith
    have hfac : 1 / ρ x - 1 / ρ x ^ 3 = (ρ x + 1) * (ρ x - 1) / ρ x ^ 3 := by
      field_simp
      ring
    rw [hfac] at hmul
    calc TauCeti.W1p.gradient R x
        = ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) *
            ((ρ x + 1) * (ρ x - 1) / ρ x ^ 3 * TauCeti.W1p.gradient R x) := by field_simp
      _ = ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * (Econt x - 1 / (τ * ρ x)) := by rw [hmul]
  exact ⟨ρMin, R, Econt, hρMin_gt, hρMin_le, hRrep, hEcont_c, hE_weak, hρ_grad_ae⟩

/-- Elliptic `W^{2,∞}(0, 1)` regularity of every pure subsonic weak solution:
if `ρ` satisfies `IsPureSubsonicSolution τ ρL ρR b ρ` with `τ > 0` and `b ∈ L^∞(0, 1)`, then
`ρ` is represented in `TauCeti.Wkp volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ ⊤ 2` (and hence `C¹([0, 1])`
with Lipschitz continuous derivative). -/
theorem memWkp_two_top_of_pureSubsonicSolution {τ ρL ρR : ℝ} (hτ : 0 < τ)
    {b ρ : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hρ : IsPureSubsonicSolution τ ρL ρR b ρ) :
    ∃ W : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2,
      (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ := by
  have hρ_cont : ContinuousOn ρ (Icc 0 1) := hρ.continuousOn
  obtain ⟨ρMin, R, Econt, hρMin_gt, hρMin_le, hRrep, hEcont_c, hE_weak, hρ_grad_ae⟩ :=
    pureSubsonic_exists_continuous_field hτ hb hρ
  have hρ_max_ex : ∃ ρMax : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ρ x ≤ ρMax := by
    obtain ⟨xM, _, hMax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hρ_cont
    exact ⟨ρ xM, fun x hx ↦ hMax hx⟩
  rcases hρ_max_ex with ⟨ρMax, hρMax_ge⟩
  have hρb_int : IntegrableOn (fun x ↦ ρ x - b x) (Ioo (0 : ℝ) 1) volume := by
    have hρ_mem2 : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact hρ_cont isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    exact MemLp.integrable (by norm_num) (hρ_mem2.sub (hb.mono_exponent le_top))
  let r' : ℝ → ℝ := fun x ↦
    ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * (Econt x - 1 / (τ * ρ x))
  have hr'_cont : ContinuousOn r' (Icc 0 1) := by
    refine ((hρ_cont.pow 3).div ((hρ_cont.add continuousOn_const).mul
      (hρ_cont.sub continuousOn_const)) ?_).mul (hEcont_c.sub ?_)
    · intro x hx
      have h1 : 1 < ρ x := hρMin_gt.trans_le (hρMin_le x hx)
      exact mul_ne_zero (by change ρ x + 1 ≠ 0; linarith)
        (by change ρ x - 1 ≠ 0; exact sub_ne_zero.2 h1.ne')
    · refine continuousOn_const.div (continuousOn_const.mul hρ_cont) fun x hx ↦ ?_
      have h1 : 0 < ρ x := by linarith [hρMin_le x hx]
      positivity
  have hρ_top : MemLp ρ ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hρ_cont isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self ⊤
  have hr'_top : MemLp r' ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hr'_cont isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self ⊤
  have hρ_ftc : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = ρ 0 + ∫ s in (0 : ℝ)..t, r' s := fun t ht ↦ by
    have h1 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one R
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ⟨t, ht⟩
    rw [← hRrep 0 ⟨le_rfl, zero_le_one⟩, ← hRrep t ht] at h1
    have hint_eq : ∫ s in (0 : ℝ)..t, (TauCeti.W1p.gradient R : ℝ → ℝ) s =
        ∫ s in (0 : ℝ)..t, r' s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hρ_grad_ae)
    linarith
  have hρ_ac : AbsolutelyContinuousOnInterval ρ 0 1 := by
    have hr'_i : IntervalIntegrable r' volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((hr'_top.mono_exponent le_top).integrable le_top)
    have hconst := (LipschitzWith.const (ρ 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := (0 : ℝ)) (b := (1 : ℝ))
    refine (hconst.add (hr'_i.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc)).congr fun t ht ↦ ?_
    simp only [Pi.add_apply]
    exact (hρ_ftc t (uIcc_zero_one_eq ▸ ht)).symm
  have hE_ac : AbsolutelyContinuousOnInterval Econt 0 1 :=
    hE_weak.absolutelyContinuousOnInterval hρb_int hEcont_c EventuallyEq.rfl zero_le_one
  have hE_ae_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt Econt (ρ t - b t) t :=
    hE_weak.ae_hasDerivAt (hEcont_c.mono Ioo_subset_Icc_self) EventuallyEq.rfl zero_le_one
  let Φ : ℝ → ℝ := fun s ↦ s ^ 3 / ((s + 1) * (s - 1))
  let Φ' : ℝ → ℝ := fun s ↦
    (3 * s ^ 2 * ((s + 1) * (s - 1)) - s ^ 3 * (2 * s)) / ((s + 1) * (s - 1)) ^ 2
  have hΦ_deriv : ∀ s : ℝ, 1 < s → HasDerivAt Φ (Φ' s) s := fun s hs ↦ by
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have hden_eq : (fun x : ℝ ↦ (x + 1) * (x - 1)) = fun x : ℝ ↦ x ^ 2 - 1 := by
      ext x; ring
    have hden : HasDerivAt (fun x : ℝ ↦ (x + 1) * (x - 1)) (2 * s) s := by
      rw [hden_eq]
      simpa using (hasDerivAt_pow 2 s).sub_const 1
    have hne : (s + 1) * (s - 1) ≠ 0 := mul_ne_zero (by linarith) (sub_ne_zero.2 hs.ne')
    exact hnum.div hden hne
  have hΦ_cont : ContinuousOn Φ (Icc ρMin ρMax) := by
    refine (continuousOn_pow 3).div
      ((continuousOn_id.add continuousOn_const).mul (continuousOn_id.sub continuousOn_const))
      fun s hs ↦ ?_
    have h1 : 1 < s := hρMin_gt.trans_le hs.1
    exact mul_ne_zero (by linarith) (sub_ne_zero.2 h1.ne')
  have hΦ'_cont : ContinuousOn Φ' (Icc ρMin ρMax) := by
    refine (((continuousOn_const.mul (continuousOn_pow 2)).mul
      ((continuousOn_id.add continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).sub
      ((continuousOn_pow 3).mul (continuousOn_const.mul continuousOn_id))).div
      (((continuousOn_id.add continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const)).pow 2) fun s hs ↦ ?_
    have h1 : 1 < s := hρMin_gt.trans_le hs.1
    exact pow_ne_zero 2 (mul_ne_zero (by linarith) (sub_ne_zero.2 h1.ne'))
  have hΦρ_ac : AbsolutelyContinuousOnInterval (fun x ↦ Φ (ρ x)) 0 1 := by
    have hΦ_lip : ∃ L : ℝ≥0, LipschitzOnWith L Φ (Icc ρMin ρMax) := by
      obtain ⟨sM, _, hMax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨ρMin, le_rfl, (hρMin_le 0 ⟨le_rfl, zero_le_one⟩).trans
          (hρMax_ge 0 ⟨le_rfl, zero_le_one⟩)⟩ hΦ'_cont.abs
      set L0 : ℝ := |Φ' sM|
      have hL0_nn : 0 ≤ L0 := abs_nonneg _
      refine ⟨L0.toNNReal, (convex_Icc ρMin ρMax).lipschitzOnWith_of_nnNorm_deriv_le
        (fun s hs ↦ (hΦ_deriv s (hρMin_gt.trans_le hs.1)).differentiableAt)
        (fun s hs ↦ ?_)⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal L0 hL0_nn,
        (hΦ_deriv s (hρMin_gt.trans_le hs.1)).deriv]
      exact hMax hs
    rcases hΦ_lip with ⟨L, hL⟩
    exact hL.comp_absolutelyContinuousOnInterval (fun x hx ↦
      ⟨hρMin_le x (uIcc_zero_one_eq ▸ hx), hρMax_ge x (uIcc_zero_one_eq ▸ hx)⟩) hρ_ac
  have hρ_ae_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt ρ (r' t) t := by
    let r'Ext : ℝ → ℝ := fun x ↦ r' (projIcc 0 1 zero_le_one x)
    have hr'Ext_cont : Continuous r'Ext :=
      hr'_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦
        (projIcc 0 1 zero_le_one x).2
    filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with t ht0 ht1 hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    have hr'Ext_eq : r'Ext t = r' t := by
      dsimp [r'Ext]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htIoo)]
    have hprim : HasDerivAt (fun x ↦ ρ 0 + ∫ s in (0 : ℝ)..x, r'Ext s) (r' t) t := by
      rw [← hr'Ext_eq]
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hr'Ext_cont.intervalIntegrable 0 t)
        (hr'Ext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hr'Ext_cont.continuousAt).const_add (ρ 0)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have hcongr : ∫ r in (0 : ℝ)..s, r'Ext r = ∫ r in (0 : ℝ)..s, r' r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hrIcc : r ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ (uIcc_zero_subset_uIcc hsIcc hr)
      dsimp [r'Ext]
      rw [projIcc_of_mem zero_le_one hrIcc]
    rw [hcongr]
    exact hρ_ftc s hsIcc
  have hΦρ_ae_deriv :
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (fun x ↦ Φ (ρ x)) (Φ' (ρ t) * r' t) t := by
    filter_upwards [hρ_ae_deriv] with t ht hmem
    have htm : t ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ uIoc_subset_uIcc hmem
    exact (hΦ_deriv (ρ t) (hρMin_gt.trans_le (hρMin_le t htm))).comp t (ht hmem)
  let gE : ℝ → ℝ := fun x ↦ Econt x - 1 / (τ * ρ x)
  let gE' : ℝ → ℝ := fun x ↦ (ρ x - b x) + r' x / (τ * ρ x ^ 2)
  have hinvρ_ac : AbsolutelyContinuousOnInterval (fun x ↦ 1 / (τ * ρ x)) 0 1 := by
    set L_inv : ℝ := 1 / (τ * ρMin ^ 2)
    have hL_nn : 0 ≤ L_inv := by positivity
    have hlip : LipschitzOnWith L_inv.toNNReal (fun s : ℝ ↦ 1 / (τ * s)) (Icc ρMin ρMax) := by
      refine (convex_Icc ρMin ρMax).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_
      · intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        exact ((hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id s).const_mul τ)
          (mul_ne_zero hτ.ne' hs_pos.ne')).differentiableAt
      · intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        have hd : HasDerivAt (fun x : ℝ ↦ 1 / (τ * x)) (-1 / (τ * s ^ 2)) s := by
          have h0 := (hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id s).const_mul τ)
            (mul_ne_zero hτ.ne' hs_pos.ne')
          refine h0.congr_deriv ?_
          have hτ_ne : τ ≠ 0 := hτ.ne'
          have hs_ne : s ≠ 0 := hs_pos.ne'
          simp only [id_eq]
          field_simp
          ring
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal L_inv hL_nn,
          hd.deriv, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num)
            (mul_pos hτ (sq_pos_of_pos hs_pos)).le)]
        have hden : τ * ρMin ^ 2 ≤ τ * s ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hs.1 2) hτ.le
        have hden_pos : 0 < τ * ρMin ^ 2 :=
          mul_pos hτ (sq_pos_of_pos (zero_lt_one.trans hρMin_gt))
        have hdiv := div_le_div_of_nonneg_left zero_le_one hden_pos hden
        dsimp [L_inv]
        simpa [neg_div] using hdiv
    exact hlip.comp_absolutelyContinuousOnInterval (fun x hx ↦
      ⟨hρMin_le x (uIcc_zero_one_eq ▸ hx), hρMax_ge x (uIcc_zero_one_eq ▸ hx)⟩) hρ_ac
  have hinvρ_ae_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ 1 / (τ * ρ x)) (-r' t / (τ * ρ t ^ 2)) t := by
    filter_upwards [hρ_ae_deriv] with t ht hmem
    have htm : t ∈ Icc (0 : ℝ) 1 := uIcc_zero_one_eq ▸ uIoc_subset_uIcc hmem
    have hρt_pos : 0 < ρ t := by linarith [hρMin_le t htm]
    have hd : HasDerivAt (fun x : ℝ ↦ 1 / (τ * x)) (-1 / (τ * ρ t ^ 2)) (ρ t) := by
      have h0 := (hasDerivAt_const (ρ t) (1 : ℝ)).div ((hasDerivAt_id (ρ t)).const_mul τ)
        (mul_ne_zero hτ.ne' hρt_pos.ne')
      refine h0.congr_deriv ?_
      have hτ_ne : τ ≠ 0 := hτ.ne'
      have hρt_ne : ρ t ≠ 0 := hρt_pos.ne'
      simp only [id_eq]
      field_simp
      ring
    refine (hd.comp t (ht hmem)).congr_deriv ?_
    ring
  have hgE_ac : AbsolutelyContinuousOnInterval gE 0 1 := hE_ac.sub hinvρ_ac
  have hgE_ae_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt gE (gE' t) t := by
    filter_upwards [hE_ae_deriv, hinvρ_ae_deriv] with t ht1 ht2 hmem
    have hsub := (ht1 hmem).sub (ht2 hmem)
    refine hsub.congr_deriv ?_
    dsimp [gE']
    ring
  let r'' : ℝ → ℝ := fun x ↦ Φ' (ρ x) * r' x * gE x + Φ (ρ x) * gE' x
  have hr'_ac : AbsolutelyContinuousOnInterval r' 0 1 :=
    (hΦρ_ac.smul hgE_ac).congr fun _ _ ↦ rfl
  have hr'_ae_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt r' (r'' t) t := by
    filter_upwards [hΦρ_ae_deriv, hgE_ae_deriv] with t ht1 ht2 hmem
    exact (ht1 hmem).mul (ht2 hmem)
  have hr''_mem_top : MemLp r'' ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 : MemLp (fun x ↦ Φ' (ρ x) * r' x * gE x) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hc : ContinuousOn (fun x ↦ Φ' (ρ x) * r' x * gE x) (Icc 0 1) := by
        refine ((hΦ'_cont.comp hρ_cont fun x hx ↦ ⟨hρMin_le x hx, hρMax_ge x hx⟩).mul hr'_cont).mul
          (hEcont_c.sub ?_)
        exact continuousOn_const.div (continuousOn_const.mul hρ_cont) fun x hx ↦ by
          have : 0 < ρ x := by linarith [hρMin_le x hx]
          positivity
      exact ContinuousOn.memLp_restrict_of_subset_isCompact hc isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self ⊤
    have h2 : MemLp (fun x ↦ Φ (ρ x) * gE' x) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hΦ_m : MemLp (fun x ↦ Φ (ρ x)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact
          (hΦ_cont.comp hρ_cont fun x hx ↦ ⟨hρMin_le x hx, hρMax_ge x hx⟩)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ⊤
      have hgE'_m : MemLp gE' ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
        have h3 : MemLp (fun x ↦ r' x / (τ * ρ x ^ 2)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
          have hc : ContinuousOn (fun x ↦ r' x / (τ * ρ x ^ 2)) (Icc 0 1) :=
            hr'_cont.div (continuousOn_const.mul (hρ_cont.pow 2)) fun x hx ↦ by
              have : 0 < ρ x := by linarith [hρMin_le x hx]
              positivity
          exact ContinuousOn.memLp_restrict_of_subset_isCompact hc isCompact_Icc measurableSet_Ioo
            Ioo_subset_Icc_self ⊤
        exact (hρ_top.sub hb).add h3
      exact hΦ_m.mul hgE'_m
    exact h1.add h2
  have hr''_int : IntegrableOn r'' (Ioo (0 : ℝ) 1) volume :=
    (hr''_mem_top.mono_exponent le_top).integrable le_top
  have hr'_ftc : ∀ t ∈ Icc (0 : ℝ) 1, r' t = r' 0 + ∫ s in (0 : ℝ)..t, r'' s := by
    intro t ht
    have hsub_uicc : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    have hae_sub : ∀ᵐ s, s ∈ uIoc (0 : ℝ) t → HasDerivAt r' (r'' s) s := by
      filter_upwards [hr'_ae_deriv] with s hs hsm
      rw [uIoc_of_le ht.1] at hsm
      exact hs (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨hsm.1, hsm.2.trans ht.2⟩)
    have hint_t := (hr'_ac.mono hsub_uicc).integral_eq_sub_of_ae_hasDerivAt hae_sub
    linarith
  have hweak_r' : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ r' r'' 1 := by
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (v := (1 : ℝ)) (r' 0)
    have hint := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hr''_int
    refine ((hconst.add hint).congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add r''))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hr'_ftc t (Ioo_subset_Icc_self ht)).symm
  have hweak_ρ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ρ r' 1 := by
    have hr'_int : IntegrableOn r' (Ioo (0 : ℝ) 1) volume :=
      (hr'_top.mono_exponent le_top).integrable le_top
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (v := (1 : ℝ)) (ρ 0)
    have hint := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hr'_int
    refine ((hconst.add hint).congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add r'))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hρ_ftc t (Ioo_subset_Icc_self ht)).symm
  obtain ⟨W, hW_val, _, _⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hρ_top hr'_top hr''_mem_top hweak_ρ hweak_r'
  exact ⟨W, hW_val⟩

/-- One-dimensional Sobolev embedding `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]`:
every `W ∈ W^{2,∞}(0, 1)` admits a representative `ρ : ℝ → ℝ` agreeing almost everywhere with
`Wkp.value 2 W` on `(0, 1)` such that `ρ` is continuously differentiable on `[0, 1]` and its
derivative `deriv ρ` is Lipschitz continuous (`HolderOnWith L 1` and `TauCeti.HolderSpace`) on
`[0, 1]`. -/
theorem wkp_top_two_contDiffOn_and_holderOnWith_one
    (W : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2) :
    ∃ ρ : ℝ → ℝ,
      (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ ∧
      ContDiffOn ℝ 1 ρ (Set.Icc (0 : ℝ) 1) ∧
      (∃ L : ℝ≥0, HolderOnWith L 1 (deriv ρ) (Set.Icc (0 : ℝ) 1)) ∧
      (∃ h : TauCeti.HolderSpace 1 (Set.Icc (0 : ℝ) 1) ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
        deriv ρ x.1 = h x) := by
  let w₁ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ := TauCeti.Wkp.derivW1pL 0 1 ⊤ W
  let gMap : C(Icc (0 : ℝ) 1, ℝ) :=
    TauCeti.Wkp.derivIntervalRepresentativeL (p := ⊤) zero_lt_one W
  let g : ℝ → ℝ := fun x ↦ gMap (projIcc 0 1 zero_le_one x)
  let ρ : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL (p := ⊤) zero_lt_one (TauCeti.Wkp.lowerOrder 1 W)
      (projIcc 0 1 zero_le_one x)
  have hval_ae : (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ρ := by
    have h1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 W)
    rw [← TauCeti.Wkp.value_lowerOrder_one (u := W)]
    exact h1
  have hg_cont : Continuous g :=
    gMap.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))
  have hg_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] g :=
    TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one W
  have hρ_ftc : ∀ x ∈ Icc (0 : ℝ) 1, ρ x = ρ 0 + ∫ s in (0 : ℝ)..x, g s := by
    intro x hx
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 W) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ⟨x, hx⟩
    have hint_eq : ∫ s in (0 : ℝ)..x,
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) : ℝ → ℝ) s =
        ∫ s in (0 : ℝ)..x, g s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hg_ae
      filter_upwards [hae, volume.ae_ne 1] with s hs hs1 hsI
      rw [uIoc_of_le hx.1] at hsI
      exact hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans hx.2) hs1⟩
    have h0 : ρ 0 = TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 W) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      change TauCeti.W1p.intervalRepresentativeL (p := ⊤) zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 W) (projIcc 0 1 zero_le_one 0) = _
      rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    have hx' : ρ x = TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 W) ⟨x, hx⟩ := by
      change TauCeti.W1p.intervalRepresentativeL (p := ⊤) zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 W) (projIcc 0 1 zero_le_one x) = _
      rw [projIcc_of_mem zero_le_one hx]
    linarith
  let ρExt : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL (p := ⊤) zero_lt_one (TauCeti.Wkp.lowerOrder 1 W)
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ + ∫ s in (0 : ℝ)..x, g s
  have hρExt_deriv : ∀ x : ℝ, HasDerivAt ρExt (g x) x := fun x ↦ by
    simpa only [ρExt] using (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hg_cont.continuousAt).const_add _
  have hρExt_c1 : ContDiff ℝ 1 ρExt := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hρExt_deriv x).differentiableAt, ?_⟩
    have hfun : deriv ρExt = g := funext fun x ↦ (hρExt_deriv x).deriv
    rwa [hfun]
  have hρExt_ae : (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ρExt := by
    filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
    have h1 := hρ_ftc x hxIcc
    have h0 : ρ 0 = TauCeti.W1p.intervalRepresentativeL (p := ⊤) zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 W) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      change TauCeti.W1p.intervalRepresentativeL (p := ⊤) zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 W) (projIcc 0 1 zero_le_one 0) = _
      rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    rw [hx, h1, h0]
  have hg_lip : ∃ L : ℝ≥0, LipschitzOnWith L g (Icc 0 1) := by
    let u'' := TauCeti.W1p.gradient w₁
    have hbdd : ∃ C : ℝ, 0 ≤ C ∧
        ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), ‖u'' s‖ ≤ C := by
      refine ⟨lpNorm u'' ⊤ (volume.restrict (Ioo (0 : ℝ) 1)), lpNorm_nonneg, ?_⟩
      exact ae_le_lpNorm_exponent_top (Lp.memLp u'')
    obtain ⟨C, hC_nn, hC_ae⟩ := hbdd
    refine ⟨⟨C, hC_nn⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w₁
      ⟨s, hs⟩ ⟨t, ht⟩
    have hs_eq : g s = TauCeti.W1p.intervalRepresentativeL zero_lt_one w₁ ⟨s, hs⟩ := by
      change gMap (projIcc 0 1 zero_le_one s) = _
      rw [projIcc_of_mem zero_le_one hs]
      exact congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨s, hs⟩)
        (TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one W)
    have ht_eq : g t = TauCeti.W1p.intervalRepresentativeL zero_lt_one w₁ ⟨t, ht⟩ := by
      change gMap (projIcc 0 1 zero_le_one t) = _
      rw [projIcc_of_mem zero_le_one ht]
      exact congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨t, ht⟩)
        (TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one W)
    have hsub : g t - g s = ∫ r in s..t, u'' r := by
      rw [hs_eq, ht_eq, ← hftc]
    change dist (g s) (g t) ≤ (C : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (g s) (g t), abs_sub_comm s t, hsub,
      ← Real.norm_eq_abs]
    have hu''_int : IntervalIntegrable u'' volume s t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (MemLp.integrable le_top (Lp.memLp u''))).mono_set
        (uIcc_subset_uIcc (uIcc_zero_one_eq.symm ▸ hs) (uIcc_zero_one_eq.symm ▸ ht))
    rcases le_total s t with hst | hts
    · have hsub_ioo : Ioo s t ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
        ⟨lt_of_le_of_lt hs.1 hr.1, lt_of_lt_of_le hr.2 ht.2⟩
      have h1 : ‖∫ r in s..t, u'' r‖ ≤ ∫ r in s..t, ‖u'' r‖ :=
        intervalIntegral.norm_integral_le_integral_norm hst
      have h2 : ∫ r in s..t, ‖u'' r‖ = ∫ r in Ioo s t, ‖u'' r‖ := by
        rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
      have h3 : ∫ r in Ioo s t, ‖u'' r‖ ≤ ∫ _ in Ioo s t, C :=
        integral_mono_ae (hu''_int.norm.1.mono_set Ioo_subset_Ioc_self)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (ae_restrict_of_ae_restrict_of_subset hsub_ioo hC_ae)
      have h4 : ∫ _ in Ioo s t, C = C * (t - s) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hst, smul_eq_mul, mul_comm]
      calc ‖∫ r in s..t, u'' r‖ ≤ C * (t - s) := by linarith
        _ = C * |t - s| := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hsub_ioo : Ioo t s ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
        ⟨lt_of_le_of_lt ht.1 hr.1, lt_of_lt_of_le hr.2 hs.2⟩
      have h1 : ‖∫ r in t..s, u'' r‖ ≤ ∫ r in t..s, ‖u'' r‖ :=
        intervalIntegral.norm_integral_le_integral_norm hts
      have h2 : ∫ r in t..s, ‖u'' r‖ = ∫ r in Ioo t s, ‖u'' r‖ := by
        rw [intervalIntegral.integral_of_le hts, integral_Ioc_eq_integral_Ioo]
      have h3 : ∫ r in Ioo t s, ‖u'' r‖ ≤ ∫ _ in Ioo t s, C :=
        integral_mono_ae (hu''_int.symm.norm.1.mono_set Ioo_subset_Ioc_self)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (ae_restrict_of_ae_restrict_of_subset hsub_ioo hC_ae)
      have h4 : ∫ _ in Ioo t s, C = C * (s - t) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hts, smul_eq_mul, mul_comm]
      calc ‖∫ r in t..s, u'' r‖ ≤ C * (s - t) := by linarith
        _ = C * |t - s| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
  obtain ⟨L, hL⟩ := hg_lip
  have hderiv_eq : deriv ρExt = g := funext fun x ↦ (hρExt_deriv x).deriv
  have hHolder : HolderOnWith L 1 (deriv ρExt) (Icc 0 1) := by
    rw [hderiv_eq]
    simpa only [holderOnWith_one] using hL
  let gC : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ deriv ρExt x.1,
      (hderiv_eq ▸ hg_cont).comp continuous_subtype_val⟩
  let gBcf : (Icc (0 : ℝ) 1) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact gC
  have hgMem : MemHolder 1 (gBcf : Icc (0 : ℝ) 1 → ℝ) :=
    ⟨L, fun x y ↦ hHolder x.1 x.2 y.1 y.2⟩
  refine ⟨ρExt, hρExt_ae, hρExt_c1.contDiffOn, ⟨L, hHolder⟩,
    ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction gBcf hgMem, fun x ↦ ?_⟩⟩
  exact (TauCeti.HolderSpace.ofBoundedContinuousFunction_apply gBcf hgMem x).symm

/-- **Optimal `W^{2,∞}(0, 1) ↪ C^{1,1}[0, 1]` regularity of pure subsonic steady-state solutions**:
every pure subsonic weak solution `ρ` belongs to `W^{2,∞}(0, 1)` and equals on `[0, 1]` a
`C^{1,1}[0, 1]` function whose derivative is Lipschitz continuous on `[0, 1]`. -/
theorem IsPureSubsonicSolution.exists_wkp_top_two_and_c11 {τ ρL ρR : ℝ} (hτ : 0 < τ)
    {b ρ : ℝ → ℝ} (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hρ : IsPureSubsonicSolution τ ρL ρR b ρ) :
    (∃ W : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2,
      (TauCeti.Wkp.value 2 W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ) ∧
    ∃ ρRep : ℝ → ℝ,
      Set.EqOn ρ ρRep (Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 ρRep (Set.Icc (0 : ℝ) 1) ∧
      (∃ L : ℝ≥0, HolderOnWith L 1 (deriv ρRep) (Set.Icc (0 : ℝ) 1)) := by
  have hρ_cont : ContinuousOn ρ (Icc 0 1) := hρ.continuousOn
  obtain ⟨W, hW_ae⟩ := memWkp_two_top_of_pureSubsonicSolution hτ hb hρ
  obtain ⟨ρRep, hRep_ae, hRep_c1, hRep_holder, _⟩ := wkp_top_two_contDiffOn_and_holderOnWith_one W
  have heq_Ioo : Set.EqOn ρ ρRep (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq (hW_ae.symm.trans hRep_ae) isOpen_Ioo
      (hρ_cont.mono Ioo_subset_Icc_self) (hRep_c1.continuousOn.mono Ioo_subset_Icc_self)
  have heq_Icc : Set.EqOn ρ ρRep (Icc (0 : ℝ) 1) :=
    heq_Ioo.of_subset_closure hρ_cont hRep_c1.continuousOn Ioo_subset_Icc_self
      (closure_Ioo zero_ne_one).ge
  exact ⟨⟨W, hW_ae⟩, ρRep, heq_Icc, hRep_c1, hRep_holder⟩

end Papers.arxiv_2409_00990
