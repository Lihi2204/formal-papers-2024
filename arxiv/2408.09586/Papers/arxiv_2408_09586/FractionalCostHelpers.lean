module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09586.Defs

import Papers.arxiv_2408_09586.FractionalHsLp
import Papers.arxiv_2408_09586.StateExistence

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional `H^s(Ω)` State Coercivity Helpers (`arXiv:2408.09586v2`)

Internal helpers supporting Corollary 4.3 (`exists_minimizer_fractionalKernel` in
`Papers/arxiv_2408_09586/Existence.lean`): boundedness in `XZeroSpace Ω (fractionalKernel n s)` of
any sequence of weak state–control pairs `(u_k, g_k) ∈ NonlocalAdmissiblePairs` having uniformly
bounded `[u_k]_{H^s(Ω)}`, for every `0 < s < 1` and `n > 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### `H^s(Ω)` Coercivity on Admissible Pairs -/

section HsCoercivity

variable {n : ℕ}

private lemma exists_memLp_and_bound_of_hsSpace (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {q : ℝ} (hq : q ∈ Set.Ico 1 (sobolevCritFrac n s)) :
    ∃ C_emb : ℝ, 0 < C_emb ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, u ∈ HsSpace Ω s →
      MemLp u (ENNReal.ofReal q) (volume.restrict Ω) ∧
        (eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ C_emb * hsNorm Ω s u := by
  have hn0 : 0 < n := by omega
  have hbdd : IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hs2 : 2 * s < (n : ℝ) := by have : (2 : ℝ) < n := Nat.cast_lt.mpr hn; linarith
  obtain ⟨C_S, hCS, hsob⟩ := MeasureTheory.exists_eLpNorm_sobolevCrit_le_wspNorm hn0 hs0 hs1 hs2 hΩ
  let μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hq0 : 0 < q := by linarith [hq.1]
  have hqs0 : 0 < sobolevCritFrac n s := by linarith [hq.1, hq.2]
  let M_vol : ℝ := (volume.real Ω) ^ (1 / q - 1 / sobolevCritFrac n s)
  have hMvol_nn : 0 ≤ M_vol := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let C_emb : ℝ := C_S * M_vol + 1
  refine ⟨C_emb, by positivity, fun u hu ↦ ?_⟩
  have hu_wsp := (TauCeti.memWsp_def 2 s Ω u).mp (mem_hsSpace_iff.mp hu)
  have hcrit_le : eLpNorm u (ENNReal.ofReal (sobolevCritFrac n s)) μ ≤
      ENNReal.ofReal (C_S * hsNorm Ω s u) := by
    refine (hsob u (mem_hsSpace_iff.mp hu)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (wspNorm_two_le_hsNorm hu) hCS.le
  have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hq.2.le)
    hu_wsp.1.aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hqs0.le,
    Measure.restrict_apply_univ] at hhold
  have hvol_eq : (volume Ω) ^ (1 / q - 1 / sobolevCritFrac n s) = ENNReal.ofReal M_vol := by
    dsimp only [M_vol, Measure.real]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hq.2.le)),
      ENNReal.ofReal_toReal hbdd.measure_lt_top.ne]
  have hhs_nn : 0 ≤ hsNorm Ω s u := by
    rw [hsNorm_def]
    exact add_nonneg ENNReal.toReal_nonneg (TauCeti.gagliardoSeminorm_nonneg 2 s Ω u)
  have hq_le : eLpNorm u (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C_emb * hsNorm Ω s u) := by
    calc eLpNorm u (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal (C_S * hsNorm Ω s u) * ENNReal.ofReal M_vol :=
          hhold.trans (mul_le_mul' hcrit_le (le_of_eq hvol_eq))
      _ = ENNReal.ofReal (C_S * hsNorm Ω s u * M_vol) :=
          (ENNReal.ofReal_mul (mul_nonneg hCS.le hhs_nn)).symm
      _ ≤ ENNReal.ofReal (C_emb * hsNorm Ω s u) :=
          ENNReal.ofReal_le_ofReal (by dsimp only [C_emb]; nlinarith)
  refine ⟨hq_le.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq_le
  have hnn : 0 ≤ C_emb * hsNorm Ω s u := mul_nonneg (by positivity) hhs_nn
  rwa [ENNReal.toReal_ofReal hnn] at hto

lemma hs_bounded_of_l2_and_hsSeminorm_bounded
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {p_seq : ℕ → XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s) ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hp_mem : ∀ k, p_seq k ∈
      NonlocalAdmissiblePairs Ω (fractionalKernel n s) s a₁ a₂ μ r q ω₀ c₀ δ C)
    {R₂ M₀ : ℝ} (hR₂ : ∀ k, (eLpNorm ((p_seq k).1.val : _ → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal ≤ R₂)
    (hM₀ : ∀ k, hsSeminorm (Ω : Set (EuclideanSpace ℝ (Fin n))) s
      ((p_seq k).1.val : _ → ℝ) ≤ M₀) :
    ∃ R_u : ℝ, ∀ k : ℕ, ‖(p_seq k).1‖ ≤ R_u := by
  have hn0 : 0 < n := by omega
  have hK := isAdmissibleKernel_fractionalKernel hn0 hs0 hs1
  have hqs := (hp_mem 0).1.1
  obtain ⟨ha₁, ha₂, _, _, hq2, _, _, _, _, _⟩ := (hp_mem 0).1.2.2.2.1
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  let μm := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hfin : IsFiniteMeasure μm := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  obtain ⟨C₁, hC₁, hL1⟩ := exists_memLp_and_bound_of_hsSpace hn hs0 hs1 hΩ
    ⟨le_rfl, (by linarith : (1 : ℝ) < sobolevCritFrac n s)⟩
  obtain ⟨Cq, hCq, hLq⟩ := exists_memLp_and_bound_of_hsSpace hn hs0 hs1 hΩ ⟨by linarith, hqs⟩
  let B_hs : ℝ := R₂ + M₀
  have hB_nn : 0 ≤ B_hs := by
    have h0 : 0 ≤ (eLpNorm ((p_seq 0).1.val : _ → ℝ) 2 μm).toReal := ENNReal.toReal_nonneg
    have h1 : 0 ≤ hsSeminorm (Ω : Set _) s ((p_seq 0).1.val : _ → ℝ) := by
      rw [hsSeminorm_def]; exact TauCeti.gagliardoSeminorm_nonneg 2 s _ _
    linarith [hR₂ 0, hM₀ 0]
  let R_sq : ℝ := a₁ * (C₁ * B_hs) + a₂ * (Cq * B_hs) ^ q
  refine ⟨Real.sqrt (max R_sq 0), fun k ↦ ?_⟩
  have hu_hs : ((p_seq k).1.val : _ → ℝ) ∈ HsSpace (Ω : Set _) s :=
    ((xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set _)).choose_spec.2
      (p_seq k).1.val (XZeroSpace.memXSpace_val hn0 hK (p_seq k).1)).1
  have hhs_le : hsNorm (Ω : Set _) s ((p_seq k).1.val : _ → ℝ) ≤ B_hs := by
    rw [hsNorm_def]; linarith [hR₂ k, hM₀ k]
  obtain ⟨hmem1, hbd1⟩ := hL1 _ hu_hs
  obtain ⟨hmemq, hbdq⟩ := hLq _ hu_hs
  have h_int1 : ∫ x in (Ω : Set _), |(p_seq k).1.val x| ≤ C₁ * B_hs := by
    have h1 : Integrable (fun x ↦ (p_seq k).1.val x) μm :=
      memLp_one_iff_integrable.mp (by simpa using hmem1)
    have hle : ∫ x in (Ω : Set _), |(p_seq k).1.val x| =
        (eLpNorm ((p_seq k).1.val : _ → ℝ) (ENNReal.ofReal 1) μm).toReal := by
      rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          h1.aestronglyMeasurable.norm]
      congr 1; exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs ((p_seq k).1.val x)).symm
    rw [hle]
    exact hbd1.trans (mul_le_mul_of_nonneg_left hhs_le hC₁.le)
  have h_intq : ∫ x in (Ω : Set _), |(p_seq k).1.val x| ^ q ≤ (Cq * B_hs) ^ q := by
    have hq0 : 0 < q := by linarith
    have hint_eq : ∫ x in (Ω : Set _), |(p_seq k).1.val x| ^ q =
        ((eLpNorm ((p_seq k).1.val : _ → ℝ) (ENNReal.ofReal q) μm).toReal) ^ q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hmemq.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
        ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (((Real.continuous_rpow_const hq0.le).comp continuous_abs).measurable.comp_aemeasurable
            hmemq.aestronglyMeasurable.aemeasurable).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    rw [hint_eq]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (hbdq.trans (mul_le_mul_of_nonneg_left hhs_le hCq.le)) hq0.le
  have heq0 : nonlocalEnergyFrechet (p_seq k).2 (p_seq k).1 (p_seq k).1 = 0 :=
    (hp_mem k).2 (p_seq k).1
  rw [nonlocalEnergyFrechet_def, sub_eq_zero, real_inner_self_eq_norm_sq] at heq0
  have hnorm_sq : ‖(p_seq k).1‖ ^ 2 ≤ max R_sq 0 := by
    classical
    have hg_growth := (hp_mem k).1.2.2.2.1.2.2.2.2.2.2.2.2.1
    have hcar := isCaratheodoryNemytskii_extendZero (hp_mem k).1.2.2.2.1
    have h1 : Integrable (fun x ↦ |(p_seq k).1.val x|) μm :=
      (memLp_one_iff_integrable.mp (by simpa using hmem1)).abs
    have hq0 : 0 < q := by linarith
    have h2 : Integrable (fun x ↦ |(p_seq k).1.val x| ^ q) μm := by
      have he := hmemq.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hmemq.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at he
      have hlt : ∫⁻ x, ‖|(p_seq k).1.val x| ^ q‖ₑ ∂μm < ⊤ := by
        have hcon : ∀ x, ‖|(p_seq k).1.val x| ^ q‖ₑ = ‖(p_seq k).1.val x‖ₑ ^ q := fun x ↦ by
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
            Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
        simp_rw [hcon]
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he; exact lt_irrefl ⊤ he
      exact ⟨(((Real.continuous_rpow_const hq0.le).comp
        continuous_abs).measurable.comp_aemeasurable
        hmemq.aestronglyMeasurable.aemeasurable).aestronglyMeasurable, hlt⟩
    have hprod_int : Integrable (fun x ↦ (p_seq k).2 x ((p_seq k).1.val x) * (p_seq k).1.val x)
        μm := by
      have haesm : AEStronglyMeasurable
          (fun x ↦ (p_seq k).2 x ((p_seq k).1.val x) * (p_seq k).1.val x) μm := by
        have hcomp := MeasureTheory.PDE.aestronglyMeasurable_comp_of_caratheodory
          (ae_restrict_mem Ω.isOpen.measurableSet) hcar.measurable_left hcar.continuous_right
          (Lp.aestronglyMeasurable (p_seq k).1.val).restrict
        refine (hcomp.mul (Lp.aestronglyMeasurable (p_seq k).1.val).restrict).congr ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have hx' : x ∈ Ω := hx
        simp [hx']
      refine ((h1.const_mul a₁).add (h2.const_mul a₂)).mono' haesm ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hpt := hg_growth x hx ((p_seq k).1.val x)
      have hmul := mul_le_mul_of_nonneg_right hpt (abs_nonneg ((p_seq k).1.val x))
      have hpow : |(p_seq k).1.val x| ^ (q - 1) * |(p_seq k).1.val x| =
          |(p_seq k).1.val x| ^ q := by
        by_cases hz : (p_seq k).1.val x = 0
        · simp [hz, (by linarith : q ≠ 0)]
        · rw [← Real.rpow_add_one (abs_pos.mpr hz).ne', sub_add_cancel]
      rw [add_mul, mul_assoc, hpow] at hmul
      exact hmul
    calc ‖(p_seq k).1‖ ^ 2
        = ∫ x in (Ω : Set _), (p_seq k).2 x ((p_seq k).1.val x) * (p_seq k).1.val x := heq0
      _ ≤ ∫ x in (Ω : Set _), (a₁ * |(p_seq k).1.val x| + a₂ * |(p_seq k).1.val x| ^ q) := by
          refine integral_mono_ae hprod_int ((h1.const_mul a₁).add (h2.const_mul a₂)) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hpt := hg_growth x hx ((p_seq k).1.val x)
          have hpow : |(p_seq k).1.val x| ^ (q - 1) * |(p_seq k).1.val x| =
              |(p_seq k).1.val x| ^ q := by
            by_cases hz : (p_seq k).1.val x = 0
            · simp [hz, (by linarith : q ≠ 0)]
            · rw [← Real.rpow_add_one (abs_pos.mpr hz).ne', sub_add_cancel]
          calc (p_seq k).2 x ((p_seq k).1.val x) * (p_seq k).1.val x
              ≤ |(p_seq k).2 x ((p_seq k).1.val x) * (p_seq k).1.val x| := le_abs_self _
            _ = |(p_seq k).2 x ((p_seq k).1.val x)| * |(p_seq k).1.val x| := abs_mul _ _
            _ ≤ (a₁ + a₂ * |(p_seq k).1.val x| ^ (q - 1)) * |(p_seq k).1.val x| :=
                mul_le_mul_of_nonneg_right hpt (abs_nonneg _)
            _ = a₁ * |(p_seq k).1.val x| + a₂ * |(p_seq k).1.val x| ^ q := by
                rw [add_mul, mul_assoc, hpow]
      _ = a₁ * (∫ x in (Ω : Set _), |(p_seq k).1.val x|) +
            a₂ * (∫ x in (Ω : Set _), |(p_seq k).1.val x| ^ q) := by
          rw [integral_add (h1.const_mul a₁) (h2.const_mul a₂), integral_const_mul,
            integral_const_mul]
      _ ≤ a₁ * (C₁ * B_hs) + a₂ * (Cq * B_hs) ^ q := by gcongr
      _ ≤ max R_sq 0 := le_max_left _ _
  exact Real.le_sqrt_of_sq_le hnorm_sq

private lemma ar_lower_bound_pos {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {μ ω₀ c₀ : ℝ}
    (hμ : 0 < μ) (hω₀ : 0 < ω₀) (hc₀ : 0 < c₀)
    (hg_cont : ∀ x ∈ Ω, Continuous fun t ↦ g x t)
    (har : ∀ x ∈ Ω, ∀ t : ℝ, ω₀ ≤ |t| →
      c₀ ≤ μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {t : ℝ} (ht : ω₀ ≤ t) :
    (c₀ / ω₀ ^ μ) * t ^ (μ - 1) ≤ g x t := by
  let h_f : ℝ → ℝ := fun τ ↦ antiderivG g x τ * τ ^ (-μ)
  have h_deriv : ∀ τ : ℝ, 0 < τ → HasDerivAt h_f
      ((g x τ * τ - μ * antiderivG g x τ) * τ ^ (-μ - 1)) τ := fun τ hτ ↦ by
    have hG : HasDerivAt (antiderivG g x) (g x τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont x hx).intervalIntegrable 0 τ)
        ((hg_cont x hx).stronglyMeasurableAtFilter volume (𝓝 τ))
        (hg_cont x hx).continuousAt
    convert hG.mul (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')) using 1
    have hpow : τ ^ (-μ) = τ * τ ^ (-μ - 1) := by
      rw [← Real.rpow_one_add' hτ.le (by linarith : (1 : ℝ) + (-μ - 1) ≠ 0)]; ring_nf
    rw [hpow]; ring
  have hmono : MonotoneOn h_f (Icc ω₀ t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ω₀ t)
      (fun τ hτ ↦ (h_deriv τ (hω₀.trans_le hτ.1)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (h_deriv τ (lt_trans hω₀
        (by rw [interior_Icc] at hτ; exact hτ.1))).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ; have hτ0 : 0 < τ := hω₀.trans hτ.1
    rw [(h_deriv τ hτ0).deriv]
    have har_τ := (har x hx τ (by rw [abs_of_pos hτ0]; exact hτ.1.le)).2
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hτ0.le _)
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; dsimp only [h_f] at hle
  have ht0 : 0 < t := hω₀.trans_le ht
  have har_ω := (har x hx ω₀ (by rw [abs_of_pos hω₀])).1
  have hG_t : (c₀ / μ) * ω₀ ^ (-μ) * t ^ μ ≤ antiderivG g x t := by
    calc (c₀ / μ) * ω₀ ^ (-μ) * t ^ μ
        ≤ (antiderivG g x ω₀ * ω₀ ^ (-μ)) * t ^ μ := by
          gcongr; rw [div_le_iff₀ hμ]; linarith
      _ ≤ (antiderivG g x t * t ^ (-μ)) * t ^ μ :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
      _ = antiderivG g x t := by
          rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
  have htg := (har x hx t (by rw [abs_of_pos ht0]; exact ht)).2
  have ht_mul : (c₀ / ω₀ ^ μ) * t ^ μ ≤ t * g x t := by
    calc (c₀ / ω₀ ^ μ) * t ^ μ
        = μ * ((c₀ / μ) * ω₀ ^ (-μ) * t ^ μ) := by
          rw [Real.rpow_neg hω₀.le, div_eq_mul_inv]; field_simp [hμ.ne']
      _ ≤ μ * antiderivG g x t := mul_le_mul_of_nonneg_left hG_t hμ.le
      _ ≤ t * g x t := htg
  have ht_eq : (c₀ / ω₀ ^ μ) * t ^ μ = t * ((c₀ / ω₀ ^ μ) * t ^ (μ - 1)) := by
    have hp : t ^ μ = t * t ^ (μ - 1) := by
      rw [← Real.rpow_one_add' ht0.le (by linarith : (1 : ℝ) + (μ - 1) ≠ 0)]; ring_nf
    rw [hp]; ring
  rw [ht_eq] at ht_mul
  exact le_of_mul_le_mul_left ht_mul ht0

private lemma l2_norm_negPart_bounded_of_large_pos_set
    (hn : 0 < n) {s : ℝ} (hs0 : 0 ≤ s)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩm : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ HsSpace Ω s)
    {M₀ : ℝ} (hM₀ : hsSeminorm Ω s u ≤ M₀)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hEm : MeasurableSet E_set) (hE_sub : E_set ⊆ Ω)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hvol : δ₀ ≤ volume.real E_set)
    (hpos : ∀ x ∈ E_set, 0 ≤ u x) :
    (fun y ↦ max (-u y) 0) ∈ HsSpace Ω s ∧
      hsSeminorm Ω s (fun y ↦ max (-u y) 0) ≤ M₀ ∧
      ∫ y in Ω, (max (-u y) 0) ^ 2 ≤ M₀ ^ 2 * D ^ ((n : ℝ) + 2 * s) / δ₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  let u_neg : E → ℝ := fun y ↦ max (-u y) 0
  have hu_wsp := (TauCeti.memWsp_def 2 s Ω u).mp (mem_hsSpace_iff.mp hu)
  have h_gag_le : TauCeti.gagliardoEnergy 2 s Ω u_neg ≤ TauCeti.gagliardoEnergy 2 s Ω u :=
    TauCeti.gagliardoEnergy_negPart_le zero_le_two s Ω u
  have h_mem2 : MemLp u_neg 2 (volume.restrict Ω) := by
    have haesm : AEStronglyMeasurable u_neg (volume.restrict Ω) :=
      (continuous_max.comp ((continuous_neg.comp continuous_id).prodMk continuous_const)
        |>.measurable.comp_aemeasurable hu_wsp.1.aestronglyMeasurable.aemeasurable
        ).aestronglyMeasurable
    refine (by simpa using hu_wsp.1 : MemLp u 2 (volume.restrict Ω)).mono haesm
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have h_wsp_neg : u_neg ∈ HsSpace Ω s :=
    mem_hsSpace_iff.mpr ((TauCeti.memWsp_def 2 s Ω u_neg).mpr
      ⟨by simpa using h_mem2, ne_top_of_le_ne_top hu_wsp.2 h_gag_le⟩)
  have hM₀_nn : 0 ≤ M₀ := (TauCeti.gagliardoSeminorm_nonneg 2 s Ω u).trans hM₀
  have h_semi_neg : hsSeminorm Ω s u_neg ≤ M₀ := by
    refine le_trans ?_ hM₀
    rw [hsSeminorm_def, TauCeti.gagliardoSeminorm_def, hsSeminorm_def,
      TauCeti.gagliardoSeminorm_def]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hu_wsp.2 h_gag_le) (by norm_num)
  have h_gag_real : (TauCeti.gagliardoEnergy 2 s Ω u).toReal ≤ M₀ ^ 2 := by
    have hs_sq : hsSeminorm Ω s u ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (TauCeti.gagliardoSeminorm_nonneg 2 s Ω u) hM₀ 2
    rwa [hsSeminorm_def, TauCeti.gagliardoSeminorm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul ENNReal.toReal_nonneg, show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one] at hs_sq
  have h_gag_enn : TauCeti.gagliardoEnergy 2 s Ω u ≤ ENNReal.ofReal (M₀ ^ 2) := by
    rw [← ENNReal.ofReal_toReal hu_wsp.2]
    exact ENNReal.ofReal_le_ofReal h_gag_real
  have h_exp_nn : 0 ≤ (n : ℝ) + 2 * s := by positivity
  have h_low : ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s))⁻¹ * volume E_set *
      ∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume ≤ TauCeti.gagliardoEnergy 2 s Ω u_neg := by
    rw [TauCeti.gagliardoEnergy_def, hfin]
    have hsub_int : ∫⁻ x in E_set, ∫⁻ y in Ω,
        ‖u_neg x - u_neg y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume ≤
        ∫⁻ x in Ω, ∫⁻ y in Ω,
          ‖u_neg x - u_neg y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume :=
      lintegral_mono_set hE_sub
    refine le_trans ?_ hsub_int
    have hpt_int : ∀ x ∈ E_set,
        ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s))⁻¹ * ∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume ≤
        ∫⁻ y in Ω, ‖u_neg x - u_neg y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume := by
      intro x hxE
      have hux0 : u_neg x = 0 := max_eq_right (neg_nonpos.mpr (hpos x hxE))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hΩm] with y hyΩ
      rw [hux0, zero_sub, eNorm_neg]
      have hxy : ‖x - y‖ ≤ D := hdiam x (hE_sub hxE) y hyΩ
      have hDpow_pos : 0 < D ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hD _
      have hden_le : ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ≤ ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h_exp_nn]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxy h_exp_nn)
      rw [div_eq_mul_inv, mul_comm (‖u_neg y‖ₑ ^ (2 : ℝ)) _]
      refine mul_le_mul_left ?_ _
      rw [ENNReal.ofReal_inv_of_pos hDpow_pos]
      exact ENNReal.inv_le_inv.mpr hden_le
    calc ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s))⁻¹ * volume E_set *
            ∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume
        = volume E_set *
            (ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s))⁻¹ *
              ∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume) := by ring
      _ = ∫⁻ _ in E_set,
            (ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s))⁻¹ * ∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume)
            ∂volume := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in E_set, ∫⁻ y in Ω,
            ‖u_neg x - u_neg y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume :=
          setLIntegral_mono_ae' hEm (ae_of_all _ hpt_int)
  have h_chain := (h_low.trans h_gag_le).trans h_gag_enn
  have hE_fin : volume E_set ≠ ⊤ := (hΩ_bdd.subset hE_sub).measure_lt_top.ne
  have hI_lt : ∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have he := h_mem2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      h_mem2.aestronglyMeasurable, ENNReal.toReal_ofNat] at he
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he
  have hreal_ineq : (D ^ ((n : ℝ) + 2 * s))⁻¹ * volume.real E_set *
      (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal ≤ M₀ ^ 2 := by
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_chain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.rpow_nonneg hD.le _)),
      ENNReal.toReal_ofReal (sq_nonneg M₀)] at hm
  have hint_eq : ∫ y in Ω, (u_neg y) ^ 2 = (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (h_mem2.aestronglyMeasurable.pow 2)]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ⟨h_wsp_neg, h_semi_neg, ?_⟩
  rw [hint_eq]
  have hI_nn : 0 ≤ (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal := ENNReal.toReal_nonneg
  have hDpow_pos : 0 < D ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hD _
  have hstep1 : δ₀ * (D ^ ((n : ℝ) + 2 * s))⁻¹ *
      (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal ≤ M₀ ^ 2 := by
    calc δ₀ * (D ^ ((n : ℝ) + 2 * s))⁻¹ * (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal
        ≤ volume.real E_set * (D ^ ((n : ℝ) + 2 * s))⁻¹ *
            (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal := by gcongr
      _ = (D ^ ((n : ℝ) + 2 * s))⁻¹ * volume.real E_set *
            (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal := by ring
      _ ≤ M₀ ^ 2 := hreal_ineq
  rw [le_div_iff₀ hδ₀]
  calc (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal * δ₀
      = D ^ ((n : ℝ) + 2 * s) * (δ₀ * (D ^ ((n : ℝ) + 2 * s))⁻¹ *
          (∫⁻ y in Ω, ‖u_neg y‖ₑ ^ (2 : ℝ) ∂volume).toReal) := by
        field_simp [hDpow_pos.ne']
    _ ≤ D ^ ((n : ℝ) + 2 * s) * M₀ ^ 2 := mul_le_mul_of_nonneg_left hstep1 hDpow_pos.le
    _ = M₀ ^ 2 * D ^ ((n : ℝ) + 2 * s) := by ring

private lemma exists_pos_bump_xZeroSpace (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (φ_b : ContDiffBump x₀)
      (φ₀ : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)),
      0 < r₁ ∧ Metric.ball x₀ r₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      φ_b.rIn = r₁ / 4 ∧ φ_b.rOut = r₁ / 2 ∧
      φ₀.val =ᵐ[volume] (φ_b : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), φ_b x := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let φ_b : ContDiffBump x₀ :=
    { rIn := r₁ / 4, rOut := r₁ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hK := isAdmissibleKernel_fractionalKernel hn hs0 hs1
  have hgc : HasCompactSupport (φ_b : E → ℝ) := φ_b.hasCompactSupport
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (φ_b : E → ℝ) := φ_b.contDiff
  have hgs : tsupport (φ_b : E → ℝ) ⊆ (Ω : Set E) :=
    φ_b.tsupport_eq.trans_subset
      ((Metric.closedBall_subset_ball (by dsimp [φ_b]; linarith)).trans hball_sub)
  have hg_memLp : MemLp (φ_b : E → ℝ) 2 volume := hg_cd.continuous.memLp_of_hasCompactSupport hgc
  let B : Set E := tsupport (φ_b : E → ℝ)
  have hB_cpt : IsCompact B := hgc.isCompact
  have hB_meas : MeasurableSet B := (isClosed_tsupport _).measurableSet
  obtain ⟨M_g, hMg⟩ := hB_cpt.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
  obtain ⟨L_g, hLg⟩ := (hgc.fderiv ℝ).isCompact.exists_bound_of_continuousOn
    ((hg_cd.continuous_fderiv (by simp)).continuousOn)
  let M₀ : ℝ := max M_g 1
  let L₀ : ℝ := max L_g 1
  let C_g : ℝ := max (L₀ ^ 2) ((2 * M₀) ^ 2)
  have hCg_pos : 0 < C_g := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMg_all : ∀ x : E, |φ_b x| ≤ M₀ := fun x ↦ by
    by_cases hx : x ∈ B
    · exact (hMg x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact (le_max_right _ _).trans' zero_le_one
  have hlip : ∀ x y : E, |φ_b x - φ_b y| ≤ L₀ * ‖x - y‖ := fun x y ↦ by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg_cd.differentiable (by simp) z) (fun z _ ↦ ?_) (mem_univ y) (mem_univ x)
    by_cases hz : z ∈ tsupport (fderiv ℝ (φ_b : E → ℝ))
    · exact (hLg z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact (le_max_right _ _).trans' zero_le_one
  have hdiff_bound : ∀ x y : E, (φ_b x - φ_b y) ^ 2 ≤ C_g * min (‖x - y‖ ^ 2) 1 := fun x y ↦ by
    rcases le_total (‖x - y‖ ^ 2) 1 with h1 | h1
    · rw [min_eq_left h1, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hlip x y) 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · rw [min_eq_right h1, ← sq_abs]
      have hab : |φ_b x - φ_b y| ≤ 2 * M₀ :=
        (abs_sub _ _).trans (by linarith [hMg_all x, hMg_all y])
      exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans
        (by nlinarith [le_max_right (L₀ ^ 2) ((2 * M₀) ^ 2)])
  have hK_aem : AEMeasurable (fractionalKernel n s) volume :=
    (continuous_norm.measurable.pow_const (-((n : ℝ) + 2 * s))).aemeasurable
  have hdiag : ∀ᵐ z ∂((volume : Measure E).prod volume), z.1 ≠ z.2 := ae_fst_ne_snd_hs hn
  let F_diff : E × E → ℝ := fun z ↦
    Real.sqrt (fractionalKernel n s (z.1 - z.2)) * (φ_b z.1 - φ_b z.2)
  let Φ : E × E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (min (‖z.1 - z.2‖ ^ 2) 1 * fractionalKernel n s (z.1 - z.2))
  have hF_memLp : MemLp F_diff 2 (volume.prod volume) := by
    have hint_min : ∫⁻ y : E,
        ENNReal.ofReal (min (‖y‖ ^ 2) 1 * fractionalKernel n s y) ∂volume < ⊤ :=
      (lintegral_mono fun y ↦ Real.ofReal_le_eNorm _).trans_lt hK.integrable_min.2
    have haem_min : AEMeasurable
        (fun w : E ↦ ENNReal.ofReal (min (‖w‖ ^ 2) 1 * fractionalKernel n s w)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((continuous_norm.pow 2).min continuous_const).measurable.aemeasurable.mul hK_aem)
    have haem_pair : AEMeasurable Φ (volume.prod volume) :=
      haem_min.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod_hs
    have hB1 : ∫⁻ z in B ×ˢ univ, Φ z ∂(volume.prod volume) < ⊤ := by
      rw [← Measure.prod_restrict, lintegral_prod _ (haem_pair.mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))]
      have hstep1 : ∀ x : E, ∫⁻ y : E, Φ (x, y) ∂volume =
          ∫⁻ y : E, ENNReal.ofReal (min (‖y‖ ^ 2) 1 * fractionalKernel n s y) ∂volume := fun x ↦ by
        let homeo : E ≃ₜ E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
        have heq : (fun y : E ↦ Φ (x, y)) =
            (fun w : E ↦ ENNReal.ofReal (min (‖w‖ ^ 2) 1 * fractionalKernel n s w)) ∘ homeo := by
          ext y; simp [Φ, homeo, sub_eq_add_neg]
        rw [heq]; exact ((measurePreserving_add_left volume x).comp
          (Measure.measurePreserving_neg volume)).lintegral_comp_emb homeo.measurableEmbedding
          (fun w : E ↦ ENNReal.ofReal (min (‖w‖ ^ 2) 1 * fractionalKernel n s w))
      simp_rw [Measure.restrict_univ, hstep1]
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hint_min hB_cpt.measure_lt_top
    have hB2 : ∫⁻ z in univ ×ˢ B, Φ z ∂(volume.prod volume) < ⊤ := by
      refine lt_of_le_of_lt ?_ hB1
      rw [← lintegral_indicator (MeasurableSet.univ.prod hB_meas),
        ← lintegral_indicator (hB_meas.prod MeasurableSet.univ)]
      have h1 : ∫⁻ z, ((univ : Set E) ×ˢ B).indicator Φ z ∂(volume.prod volume) =
          ∫⁻ z, ((B ×ˢ (univ : Set E)).indicator Φ) (Prod.swap z) ∂(volume.prod volume) := by
        refine lintegral_congr_ae (hdiag.mono fun z hne ↦ ?_)
        by_cases hz : z.2 ∈ B
        · have hneg : fractionalKernel n s (z.1 - z.2) = fractionalKernel n s (z.2 - z.1) := by
            simpa [neg_sub] using hK.even (z.2 - z.1) (sub_ne_zero.mpr hne.symm)
          simp only [mem_prod, mem_univ, and_true, hz, Set.indicator_of_mem,
            Prod.fst_swap, Prod.snd_swap, Φ]
          rw [norm_sub_rev, hneg]
        · simp [hz]
      rw [h1]
      exact ((Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))).lintegral_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding _).le
    have hsup_sub : {z : E × E | ‖F_diff z‖ₑ ^ (2 : ℝ) ≠ 0} ⊆ (B ×ˢ univ) ∪ (univ ×ˢ B) := by
      intro z hz; by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hnot
      apply hz; simp [F_diff, image_eq_zero_of_notMem_tsupport hnot.1,
        image_eq_zero_of_notMem_tsupport hnot.2]
    have hdom_all : ∫⁻ z, ‖F_diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
        ENNReal.ofReal C_g * ((∫⁻ z in B ×ˢ univ, Φ z ∂(volume.prod volume)) +
          (∫⁻ z in univ ×ˢ B, Φ z ∂(volume.prod volume))) := by
      rw [← setLIntegral_eq_of_support_subset hsup_sub]
      refine (setLIntegral_mono_ae (haem_pair.const_mul (ENNReal.ofReal C_g)).restrict
        (hdiag.mono fun z hne _ ↦ ?_)).trans
        ((lintegral_union_le (fun z ↦ ENNReal.ofReal C_g * Φ z) (B ×ˢ univ) (univ ×ˢ B)).trans_eq
          ?_)
      · have hKnn : 0 ≤ fractionalKernel n s (z.1 - z.2) := hK.nonneg _ (sub_ne_zero.mpr hne)
        have hsq : ‖F_diff z‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (fractionalKernel n s (z.1 - z.2) * (φ_b z.1 - φ_b z.2) ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          dsimp only [F_diff]; rw [mul_pow, Real.sq_sqrt hKnn]
        rw [hsq, ← ENNReal.ofReal_mul hCg_pos.le]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_le_mul_of_nonneg_left (hdiff_bound z.1 z.2) hKnn])
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add]
    have hF_meas : AEStronglyMeasurable F_diff (volume.prod volume) :=
      ((Real.continuous_sqrt.measurable.comp_aemeasurable
        (hK_aem.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod_hs)).mul
        ((hg_cd.continuous.comp continuous_fst).sub
          (hg_cd.continuous.comp continuous_snd)).measurable.aemeasurable).aestronglyMeasurable
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_meas,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hdom_all.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hB1, hB2⟩))).ne
  let φ₀ : XZeroSpace (Ω : Set _) (fractionalKernel n s) :=
    { val := hg_memLp.toLp (φ_b : E → ℝ)
      diff := hF_memLp.toLp F_diff
      ae_zero_compl := by
        filter_upwards [ae_restrict_of_ae hg_memLp.coeFn_toLp,
          ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx hxΩ
        rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hxB ↦ hxΩ (hgs hxB)
      diff_ae := by
        filter_upwards [hF_memLp.coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae hg_memLp.coeFn_toLp,
          Measure.quasiMeasurePreserving_snd.ae hg_memLp.coeFn_toLp] with z hzd hz1 hz2
        rw [hzd, hz1, hz2] }
  have hint_pos : 0 < ∫ x in (Ω : Set E), φ_b x := by
    have hint_b_all : Integrable (φ_b : E → ℝ) volume :=
      hg_cd.continuous.integrable_of_hasCompactSupport hgc
    have hint_b : Integrable (φ_b : E → ℝ) (volume.restrict (Ω : Set E)) :=
      hint_b_all.restrict
    have hsub_in : Metric.ball x₀ (r₁ / 4) ⊆ (Ω : Set E) :=
      (Metric.ball_subset_ball (by linarith)).trans hball_sub
    have hpos_ball : 0 < volume.real (Metric.ball x₀ (r₁ / 4)) := by
      have hm := Metric.measure_ball_pos (volume : Measure E) x₀ (by linarith : 0 < r₁ / 4)
      have hfin : volume (Metric.ball x₀ (r₁ / 4)) < ⊤ := Metric.isBounded_ball.measure_lt_top
      exact ENNReal.toReal_pos hm.ne' hfin.ne
    calc 0 < volume.real (Metric.ball x₀ (r₁ / 4)) := hpos_ball
      _ = ∫ x in Metric.ball x₀ (r₁ / 4), (1 : ℝ) := by simp [Measure.real]
      _ ≤ ∫ x in Metric.ball x₀ (r₁ / 4), φ_b x := by
          refine setIntegral_mono_on
            (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
            hint_b_all.integrableOn measurableSet_ball fun x hx ↦ ?_
          rw [φ_b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
      _ ≤ ∫ x in (Ω : Set E), φ_b x :=
          setIntegral_mono_set hint_b (ae_of_all _ fun x ↦ φ_b.nonneg' x)
            (ae_of_all _ fun _ hx ↦ hsub_in hx)
  exact ⟨x₀, r₁, φ_b, φ₀, hr₁, hball_sub, rfl, rfl, hg_memLp.coeFn_toLp, hint_pos⟩

private lemma compl_ball_fractionalKernel_integral_bound
    (hn : 0 < n) {s d₀ : ℝ} (hs0 : 0 < s) (hd₀ : 0 < d₀) :
    ∃ C_ext : ℝ, 0 < C_ext ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ y in (Metric.ball x d₀)ᶜ, ENNReal.ofReal (fractionalKernel n s (x - y)) ∂volume ≤
        ENNReal.ofReal C_ext := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  have hfin : (Module.finrank ℝ E : ℝ) = n := by rw [finrank_euclideanSpace_fin]
  have hint : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-((n : ℝ) + 2 * s)))
      (Metric.closedBall (0 : E) (d₀ / 2))ᶜ volume := by
    refine (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
      (half_pos hd₀)).mpr ?_
    rw [hfin]; linarith
  let C_ext : ℝ := (∫ h in (Metric.closedBall (0 : E) (d₀ / 2))ᶜ,
    ‖h‖ ^ (-((n : ℝ) + 2 * s))) + 1
  have hC_pos : 0 < C_ext := by
    have hnn : 0 ≤ ∫ h in (Metric.closedBall (0 : E) (d₀ / 2))ᶜ, ‖h‖ ^ (-((n : ℝ) + 2 * s)) :=
      integral_nonneg fun h ↦ Real.rpow_nonneg (norm_nonneg h) _
    dsimp only [C_ext]; linarith
  refine ⟨C_ext, hC_pos, fun x ↦ ?_⟩
  let homeo : E ≃ₜ E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  have hmp : MeasurePreserving homeo volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hpre : homeo ⁻¹' (Metric.ball x d₀)ᶜ = (Metric.ball (0 : E) d₀)ᶜ := by
    ext h; simp [homeo, Metric.mem_ball, dist_eq_norm]
  have h_eq1 : ∫⁻ y in (Metric.ball x d₀)ᶜ,
      ENNReal.ofReal (fractionalKernel n s (x - y)) ∂volume =
      ∫⁻ h in (Metric.ball (0 : E) d₀)ᶜ, ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + 2 * s))) ∂volume := by
    rw [← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_indicator measurableSet_ball.compl]
    have hfun : (fun h : E ↦ ((Metric.ball x d₀)ᶜ.indicator
          (fun y ↦ ENNReal.ofReal (fractionalKernel n s (x - y)))) (homeo h)) =
        (Metric.ball (0 : E) d₀)ᶜ.indicator
          (fun h ↦ ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + 2 * s)))) := by
      ext h
      by_cases hh : h ∈ (Metric.ball (0 : E) d₀)ᶜ
      · have hh' : homeo h ∈ (Metric.ball x d₀)ᶜ := by rwa [← Set.mem_preimage, hpre]
        rw [Set.indicator_of_mem hh', Set.indicator_of_mem hh]
        dsimp only [homeo, Homeomorph.trans_apply, fractionalKernel_def]
        simp [sub_add_cancel_left]
      · have hh' : homeo h ∉ (Metric.ball x d₀)ᶜ := by rwa [← Set.mem_preimage, hpre]
        simp [hh, hh']
    rw [← hfun]
    exact (hmp.lintegral_comp_emb homeo.measurableEmbedding _).symm
  rw [h_eq1]
  refine (lintegral_mono_set (Set.compl_subset_compl.mpr
    (Metric.closedBall_subset_ball (half_lt_self hd₀)))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]
  exact ENNReal.ofReal_le_ofReal (by dsimp only [C_ext]; linarith)

private lemma inner_xZeroSpace_bump_le (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [hfact : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ}
    (hball_sub : Metric.ball x₀ r₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (φ_b : ContDiffBump x₀) (hrOut : φ_b.rOut = r₁ / 2)
    (φ₀ : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s))
    (hφ₀_ae : φ₀.val =ᵐ[volume] (φ_b : EuclideanSpace ℝ (Fin n) → ℝ))
    {C_ext : ℝ} (hC_ext : 0 < C_ext)
    (hC_bd : ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ y in (Metric.ball x (r₁ / 2))ᶜ,
        ENNReal.ofReal (fractionalKernel n s (x - y)) ∂volume ≤ ENNReal.ofReal C_ext)
    (w : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)) :
    |inner ℝ w φ₀| ≤
      hsSeminorm (Ω : Set _) s (w.val : _ → ℝ) *
        hsSeminorm (Ω : Set _) s (φ₀.val : _ → ℝ) +
      2 * C_ext * ∫ x in (Ω : Set _), |w.val x| := by
  let E := EuclideanSpace ℝ (Fin n)
  let K := fractionalKernel n s
  have hK := isAdmissibleKernel_fractionalKernel hn hs0 hs1
  have hinner_eq := XZeroSpace.inner_eq_integral w φ₀
  let F : E × E → ℝ := fun z ↦ K (z.1 - z.2) * (w.val z.1 - w.val z.2) * (φ₀.val z.1 - φ₀.val z.2)
  have hF_int : Integrable F (volume.prod volume) := by
    have heq : F =ᵐ[volume.prod volume] fun z ↦ w.diff z * φ₀.diff z := by
      filter_upwards [w.diff_ae, φ₀.diff_ae, ae_fst_ne_snd_hs hn] with z hw hφ hne
      have hsq : Real.sqrt (K (z.1 - z.2)) * Real.sqrt (K (z.1 - z.2)) = K (z.1 - z.2) :=
        Real.mul_self_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))
      rw [hw, hφ]; dsimp only [F]
      calc K (z.1 - z.2) * (w.val z.1 - w.val z.2) * (φ₀.val z.1 - φ₀.val z.2)
          = (Real.sqrt (K (z.1 - z.2)) * Real.sqrt (K (z.1 - z.2))) *
              (w.val z.1 - w.val z.2) * (φ₀.val z.1 - φ₀.val z.2) := by rw [hsq]
        _ = _ := by ring
    exact (Lp.memLp w.diff |>.integrable_mul (Lp.memLp φ₀.diff)).congr heq.symm
  let hΩ_set : Set E := (Ω : Set E)
  have h_part : ∫ z : E × E, F z ∂(volume.prod volume) =
      (∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume)) +
      (∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume)) +
      (∫ z in hΩ_setᶜ ×ˢ hΩ_set, F z ∂(volume.prod volume)) := by
    have h12 : Disjoint (hΩ_set ×ˢ hΩ_set) (hΩ_set ×ˢ hΩ_setᶜ) :=
      Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
    have h123 : Disjoint ((hΩ_set ×ˢ hΩ_set) ∪ (hΩ_set ×ˢ hΩ_setᶜ)) (hΩ_setᶜ ×ˢ hΩ_set) :=
      Set.disjoint_union_left.mpr ⟨Set.disjoint_prod.mpr (Or.inl disjoint_compl_right),
        Set.disjoint_prod.mpr (Or.inl disjoint_compl_right)⟩
    have h1234 : Disjoint ((hΩ_set ×ˢ hΩ_set) ∪ (hΩ_set ×ˢ hΩ_setᶜ) ∪ (hΩ_setᶜ ×ˢ hΩ_set))
        (hΩ_setᶜ ×ˢ hΩ_setᶜ) :=
      Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨Set.disjoint_prod.mpr (Or.inr disjoint_compl_right),
            Set.disjoint_prod.mpr (Or.inl disjoint_compl_right)⟩,
        Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)⟩
    have huniv : ((hΩ_set ×ˢ hΩ_set) ∪ (hΩ_set ×ˢ hΩ_setᶜ) ∪ (hΩ_setᶜ ×ˢ hΩ_set) ∪
        (hΩ_setᶜ ×ˢ hΩ_setᶜ)) = Set.univ := by
      ext z; by_cases h1 : z.1 ∈ hΩ_set <;> by_cases h2 : z.2 ∈ hΩ_set <;> simp [h1, h2]
    have hm1 := hΩm.prod hΩm
    have hm2 := hΩm.prod hΩm.compl
    have hm3 := hΩm.compl.prod hΩm
    have hm4 := hΩm.compl.prod hΩm.compl
    have hzero4 : ∫ z in hΩ_setᶜ ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume) = 0 := by
      refine integral_eq_zero_of_ae ?_
      change ∀ᵐ z ∂((volume.prod volume).restrict (hΩ_setᶜ ×ˢ hΩ_setᶜ)), F z = 0
      rw [ae_restrict_iff' hm4]
      have hw0 : ∀ᵐ x ∂volume, x ∈ hΩ_setᶜ → w.val x = 0 := by
        have hw0' : ∀ᵐ x ∂volume.restrict hΩ_setᶜ, w.val x = 0 := w.ae_zero_compl
        exact (ae_restrict_iff' hΩm.compl).mp hw0'
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw0,
        Measure.quasiMeasurePreserving_snd.ae hw0] with z hz1 hz2 hmem
      simp [F, hz1 hmem.1, hz2 hmem.2]
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union h1234 hm4 (hF_int.integrableOn) (hF_int.integrableOn), hzero4, add_zero,
      setIntegral_union h123 hm3 (hF_int.integrableOn) (hF_int.integrableOn),
      setIntegral_union h12 hm2 (hF_int.integrableOn) (hF_int.integrableOn)]
  -- Bound the Ω × Ω term
  have hw_hs := ((xSpace_continuousEmbedding_hsSpace hn hK hΩ_set).choose_spec.2
    w.val (XZeroSpace.memXSpace_val hn hK w)).1
  have hφ_hs := ((xSpace_continuousEmbedding_hsSpace hn hK hΩ_set).choose_spec.2
    φ₀.val (XZeroSpace.memXSpace_val hn hK φ₀)).1
  have h_term1 : |∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume)| ≤
      hsSeminorm hΩ_set s (w.val : _ → ℝ) * hsSeminorm hΩ_set s (φ₀.val : _ → ℝ) := by
    have hin_eq : ∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume) =
        inner ℝ (hsDomainLp hn s hw_hs) (hsDomainLp hn s hφ_hs) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hsDomainLp hn s hw_hs,
        coeFn_hsDomainLp hn s hφ_hs,
        ae_restrict_of_ae (ae_fst_ne_snd_hs hn)] with z hzw hzφ hne
      rw [hzw, hzφ, RCLike.inner_apply, conj_trivial]
      have hnorm_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hpow_eq : (‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s)) * (‖z.1 - z.2‖ ^ ((n : ℝ) / 2 + s)) =
          ‖z.1 - z.2‖ ^ ((n : ℝ) + 2 * s) := by
        rw [← Real.rpow_add hnorm_pos]; congr 1; ring
      have hK_eq : K (z.1 - z.2) = (‖z.1 - z.2‖ ^ ((n : ℝ) + 2 * s))⁻¹ := by
        dsimp only [K]; rw [fractionalKernel_def, Real.rpow_neg (norm_nonneg _)]
      dsimp only [F]
      rw [hK_eq, ← hpow_eq]
      field_simp [(Real.rpow_pos_of_pos hnorm_pos _).ne']
    rw [hin_eq, ← norm_hsDomainLp hn s hw_hs, ← norm_hsDomainLp hn s hφ_hs]
    exact abs_real_inner_le_norm _ _
  -- Bound the Ω × Ωᶜ and Ωᶜ × Ω terms via |F z|
  have hfin : IsFiniteMeasure (volume.restrict hΩ_set) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfact.out.2.2.1.measure_lt_top⟩
  have h_w_mem1 : MemLp (w.val : _ → ℝ) 1 (volume.restrict hΩ_set) := by
    have h2 : MemLp (w.val : _ → ℝ) 2 (volume.restrict hΩ_set) := (Lp.memLp w.val).restrict hΩ_set
    exact h2.mono_exponent (by norm_num)
  have h_term2 : ∫⁻ z in hΩ_set ×ˢ hΩ_setᶜ, ‖F z‖ₑ ∂(volume.prod volume) ≤
      ENNReal.ofReal (C_ext * ∫ x in hΩ_set, |w.val x|) := by
    have hF_ae : ∀ᵐ z ∂((volume.prod volume).restrict (hΩ_set ×ˢ hΩ_setᶜ)),
        ‖F z‖ₑ ≤ ENNReal.ofReal (K (z.1 - z.2)) * ‖w.val z.1‖ₑ *
          ((Metric.ball x₀ (r₁ / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1) := by
      have hw0 : ∀ᵐ x ∂volume, x ∈ hΩ_setᶜ → w.val x = 0 := by
        have hw0' : ∀ᵐ x ∂volume.restrict hΩ_setᶜ, w.val x = 0 := w.ae_zero_compl
        exact (ae_restrict_iff' hΩm.compl).mp hw0'
      have hφ0 : ∀ᵐ x ∂volume, x ∈ hΩ_setᶜ → φ₀.val x = 0 := by
        have hφ0' : ∀ᵐ x ∂volume.restrict hΩ_setᶜ, φ₀.val x = 0 := φ₀.ae_zero_compl
        exact (ae_restrict_iff' hΩm.compl).mp hφ0'
      rw [ae_restrict_iff' (hΩm.prod hΩm.compl)]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw0,
        Measure.quasiMeasurePreserving_snd.ae hφ0,
        Measure.quasiMeasurePreserving_fst.ae hφ₀_ae,
        ae_fst_ne_snd_hs hn] with z hw2 hφ2 hφ1 hne hmem
      have hwz2 : w.val z.2 = 0 := hw2 hmem.2
      have hφz2 : φ₀.val z.2 = 0 := hφ2 hmem.2
      dsimp only [F]
      rw [hwz2, hφz2, sub_zero, sub_zero, hφ1, eNorm_mul, eNorm_mul,
        Real.eNorm_eq_ofReal (hK.nonneg _ (sub_ne_zero.mpr hne))]
      by_cases hbx : z.1 ∈ Metric.ball x₀ (r₁ / 2)
      · rw [Set.indicator_of_mem hbx, mul_one]; dsimp only [K]
        conv_rhs =>
          rw [← mul_one (ENNReal.ofReal (fractionalKernel n s (z.1 - z.2)) * ‖w.val z.1‖ₑ)]
        gcongr
        rw [Real.eNorm_eq_ofReal (φ_b.nonneg' z.1)]
        exact ENNReal.ofReal_le_one.mpr φ_b.le_one
      · have hzero : φ_b z.1 = 0 :=
          φ_b.zero_of_le_dist (hrOut ▸ not_lt.mp (by simpa [Metric.mem_ball] using hbx))
        rw [hzero, eNorm_zero, mul_zero, Set.indicator_of_notMem hbx, mul_zero]
    refine (lintegral_mono_ae hF_ae).trans ?_
    rw [← Measure.prod_restrict]
    have haemp : AEMeasurable (fun z : E × E ↦
        ENNReal.ofReal (K (z.1 - z.2)) * ‖w.val z.1‖ₑ *
          ((Metric.ball x₀ (r₁ / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1))
        ((volume.restrict hΩ_set).prod (volume.restrict hΩ_setᶜ)) := by
      have hKm : AEMeasurable K volume :=
        (continuous_norm.measurable.pow_const (-((n : ℝ) + 2 * s))).aemeasurable
      refine (((ENNReal.measurable_ofReal.comp_aemeasurable
        (hKm.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod_hs)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)).mul ?_).mul ?_
      · exact ((Lp.aestronglyMeasurable w.val).restrict.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).eNorm
      · exact ((measurable_one.indicator measurableSet_ball).comp measurable_fst).aemeasurable
    rw [lintegral_prod _ haemp]
    have hinner : ∀ x : E,
        ∫⁻ y in hΩ_setᶜ,
          ENNReal.ofReal (K (x - y)) * ‖w.val x‖ₑ *
            ((Metric.ball x₀ (r₁ / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂volume ≤
          ENNReal.ofReal C_ext * ‖w.val x‖ₑ := fun x ↦ by
      by_cases hbx : x ∈ Metric.ball x₀ (r₁ / 2)
      · simp_rw [Set.indicator_of_mem hbx, mul_one,
          mul_comm (ENNReal.ofReal (K (x - _))) ‖w.val x‖ₑ]
        rw [lintegral_const_mul' _ _ (by simp)]
        have hsub_compl : hΩ_setᶜ ⊆ (Metric.ball x (r₁ / 2))ᶜ := by
          intro y hyΩ hyb; apply hyΩ; refine hball_sub ?_
          rw [Metric.mem_ball] at hbx hyb ⊢
          calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
            _ < r₁ / 2 + r₁ / 2 := add_lt_add hyb hbx
            _ = r₁ := add_halves r₁
        calc ‖w.val x‖ₑ * ∫⁻ y in hΩ_setᶜ, ENNReal.ofReal (K (x - y)) ∂volume
            ≤ ‖w.val x‖ₑ * ∫⁻ y in (Metric.ball x (r₁ / 2))ᶜ,
                ENNReal.ofReal (K (x - y)) ∂volume := by gcongr
          _ ≤ ‖w.val x‖ₑ * ENNReal.ofReal C_ext := by gcongr; exact hC_bd x
          _ = ENNReal.ofReal C_ext * ‖w.val x‖ₑ := mul_comm _ _
      · simp [Set.indicator_of_notMem hbx]
    calc ∫⁻ x in hΩ_set, ∫⁻ y in hΩ_setᶜ,
            ENNReal.ofReal (K (x - y)) * ‖w.val x‖ₑ *
              ((Metric.ball x₀ (r₁ / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂volume ∂volume
        ≤ ∫⁻ x in hΩ_set, ENNReal.ofReal C_ext * ‖w.val x‖ₑ ∂volume :=
          setLIntegral_mono_ae' hΩm (ae_of_all _ fun x _ ↦ hinner x)
      _ = ENNReal.ofReal C_ext * ∫⁻ x in hΩ_set, ‖w.val x‖ₑ ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal C_ext * ENNReal.ofReal (∫ x in hΩ_set, |w.val x|) := by
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal
            (memLp_one_iff_integrable.mp h_w_mem1).abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
          exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (w.val x)
      _ = ENNReal.ofReal (C_ext * ∫ x in hΩ_set, |w.val x|) :=
          (ENNReal.ofReal_mul hC_ext.le).symm
  have h_term2_real : |∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume)| ≤
      C_ext * ∫ x in hΩ_set, |w.val x| := by
    have h1 : |∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume)| ≤
        ∫ z in hΩ_set ×ˢ hΩ_setᶜ, ‖F z‖ ∂(volume.prod volume) :=
      (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    have h2 : ∫ z in hΩ_set ×ˢ hΩ_setᶜ, ‖F z‖ ∂(volume.prod volume) =
        (∫⁻ z in hΩ_set ×ˢ hΩ_setᶜ, ‖F z‖ₑ ∂(volume.prod volume)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
        hF_int.integrableOn.norm.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun z ↦ by simp [Real.eNorm_eq_ofReal_abs]
    rw [h2] at h1
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_term2
    rw [ENNReal.toReal_ofReal (mul_nonneg hC_ext.le (integral_nonneg fun _ ↦ abs_nonneg _))] at hto
    exact h1.trans hto
  have h_term3_real : |∫ z in hΩ_setᶜ ×ˢ hΩ_set, F z ∂(volume.prod volume)| ≤
      C_ext * ∫ x in hΩ_set, |w.val x| := by
    have hswap : ∫ z in hΩ_setᶜ ×ˢ hΩ_set, F z ∂(volume.prod volume) =
        ∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume) := by
      rw [← integral_indicator (hΩm.compl.prod hΩm), ← integral_indicator (hΩm.prod hΩm.compl)]
      have h1 : (fun z : E × E ↦ ((hΩ_setᶜ ×ˢ hΩ_set).indicator F) z) =ᵐ[volume.prod volume]
          fun z ↦ ((hΩ_set ×ˢ hΩ_setᶜ).indicator F) (Prod.swap z) := by
        filter_upwards [ae_fst_ne_snd_hs hn] with z hne
        by_cases hz : z.1 ∈ hΩ_setᶜ ∧ z.2 ∈ hΩ_set
        · have hz' : Prod.swap z ∈ hΩ_set ×ˢ hΩ_setᶜ := ⟨hz.2, hz.1⟩
          rw [Set.indicator_of_mem (Set.mem_prod.mpr hz), Set.indicator_of_mem hz']
          dsimp only [F, Prod.fst_swap, Prod.snd_swap]
          have hneg : K (z.1 - z.2) = K (z.2 - z.1) := by
            simpa [neg_sub] using hK.even (z.2 - z.1) (sub_ne_zero.mpr hne.symm)
          rw [hneg]; ring
        · have hz' : Prod.swap z ∉ hΩ_set ×ˢ hΩ_setᶜ := fun h ↦ hz ⟨h.2, h.1⟩
          rw [Set.indicator_of_notMem (by simpa [Set.mem_prod] using hz),
            Set.indicator_of_notMem hz']
      rw [integral_congr_ae h1]
      have hmp : MeasurePreserving (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E)
          (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
      exact hmp.integral_comp' _
    rw [hswap]; exact h_term2_real
  rw [hinner_eq, h_part]
  calc |∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume) +
          ∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume) +
          ∫ z in hΩ_setᶜ ×ˢ hΩ_set, F z ∂(volume.prod volume)|
      ≤ |∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume)| +
          |∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume)| +
          |∫ z in hΩ_setᶜ ×ˢ hΩ_set, F z ∂(volume.prod volume)| := by
        linarith [abs_add_le (∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume) +
          ∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume))
          (∫ z in hΩ_setᶜ ×ˢ hΩ_set, F z ∂(volume.prod volume)),
          abs_add_le (∫ z in hΩ_set ×ˢ hΩ_set, F z ∂(volume.prod volume))
          (∫ z in hΩ_set ×ˢ hΩ_setᶜ, F z ∂(volume.prod volume))]
    _ ≤ hsSeminorm hΩ_set s (w.val : _ → ℝ) * hsSeminorm hΩ_set s (φ₀.val : _ → ℝ) +
          C_ext * (∫ x in hΩ_set, |w.val x|) + C_ext * (∫ x in hΩ_set, |w.val x|) :=
        add_le_add (add_le_add h_term1 h_term2_real) h_term3_real
    _ = hsSeminorm (Ω : Set _) s (w.val : _ → ℝ) * hsSeminorm (Ω : Set _) s (φ₀.val : _ → ℝ) +
          2 * C_ext * ∫ x in (Ω : Set _), |w.val x| := by
        dsimp only [hΩ_set]; ring

lemma absurd_of_pos_const_limit (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    {a₁ a₂ μ q ω₀ c₀ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hμ : 2 < μ) (hq2 : 2 < q) (hqs : q < sobolevCritFrac n s)
    (hω₀ : 0 < ω₀) (hc₀ : 0 < c₀)
    {u_seq : ℕ → XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s)}
    {g_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g_seq k p.1 p.2)
      ((Ω : Set _) ×ˢ Set.univ))
    (hgrowth : ∀ k, ∀ x ∈ (Ω : Set _), ∀ t : ℝ, |g_seq k x t| ≤ a₁ + a₂ * |t| ^ (q - 1))
    (har : ∀ k, ∀ x ∈ (Ω : Set _), ∀ t : ℝ, ω₀ ≤ |t| →
      c₀ ≤ μ * antiderivG (g_seq k) x t ∧ μ * antiderivG (g_seq k) x t ≤ t * g_seq k x t)
    (hweak : ∀ k (v : XZeroSpace (Ω : Set _) (fractionalKernel n s)),
      nonlocalEnergyFrechet (g_seq k) (u_seq k) v = 0)
    {M₀ : ℝ} (hhs_bd : ∀ k, hsSeminorm (Ω : Set _) s ((u_seq k).val : _ → ℝ) ≤ M₀)
    {t_seq : ℕ → ℝ} (ht_pos : ∀ k, 1 ≤ t_seq k) (ht_lim : Tendsto t_seq atTop atTop)
    (ht_l2 : ∀ k, eLpNorm ((t_seq k)⁻¹ • ((u_seq k).val : _ → ℝ)) 2
      (volume.restrict (Ω : Set _)) = 1)
    {c_lim : ℝ} (hc_pos : 0 < c_lim)
    (hw_l2 : Tendsto (fun k ↦ eLpNorm ((fun x ↦ (t_seq k)⁻¹ * (u_seq k).val x) -
      fun _ ↦ c_lim) 2 (volume.restrict (Ω : Set _))) atTop (𝓝 0)) :
    False := by
  let E := EuclideanSpace ℝ (Fin n)
  let μm := volume.restrict (Ω : Set E)
  have hn0 : 0 < n := by omega
  have hK := isAdmissibleKernel_fractionalKernel hn0 hs0 hs1
  have hbdd : IsBounded (Ω : Set E) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hfin : IsFiniteMeasure μm := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hΩ_vol_pos : 0 < volume.real (Ω : Set E) := by
    have hm := Ω.isOpen.measure_pos volume hΩ_ne
    exact ENNReal.toReal_pos hm.ne' hbdd.measure_lt_top.ne
  obtain ⟨R_diam, hR_diam_pos, hR_diam⟩ : ∃ D : ℝ, 0 < D ∧
      ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : E)
    refine ⟨2 * max R 1, by positivity, fun x hx y hy ↦ ?_⟩
    have hx1 : ‖x‖ < max R 1 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp (hR hx)).trans_le (le_max_left _ _)
    have hy1 : ‖y‖ < max R 1 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp (hR hy)).trans_le (le_max_left _ _)
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * max R 1 := by linarith
  obtain ⟨x₀, r₁, φ_b, φ₀, hr₁, hball_sub, _, hrOut, hφ₀_ae, hφ_int_pos⟩ :=
    exists_pos_bump_xZeroSpace hn0 hs0 hs1 hΩ_ne
  obtain ⟨C_ext, hC_ext_pos, hC_ext_bd⟩ :=
    compl_ball_fractionalKernel_integral_bound hn0 hs0 (half_pos hr₁)
  -- Uniform bound on |inner ((t_seq k)⁻¹ • u_seq k) φ₀|
  have hφ_hs := ((xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set E)).choose_spec.2
    φ₀.val (XZeroSpace.memXSpace_val hn0 hK φ₀)).1
  have hl2_l1_const : ∀ k : ℕ, ∫ x in (Ω : Set E), |((t_seq k)⁻¹ • u_seq k).val x| ≤
      (volume.real (Ω : Set E)) ^ (1 / 2 : ℝ) := by
    intro k
    have hmem2 : MemLp (((t_seq k)⁻¹ • u_seq k).val : _ → ℝ) 2 μm :=
      (Lp.memLp _).restrict (Ω : Set E)
    have h1_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hmem2.aestronglyMeasurable
    have hval_ae : (((t_seq k)⁻¹ • u_seq k).val : _ → ℝ) =ᵐ[volume]
        (t_seq k)⁻¹ • ((u_seq k).val : _ → ℝ) := Lp.coeFn_smul _ _
    have hn2 : eLpNorm (((t_seq k)⁻¹ • u_seq k).val : _ → ℝ) 2 μm = 1 := by
      rw [eLpNorm_congr_ae (ae_restrict_of_ae hval_ae)]; exact ht_l2 k
    rw [hn2, one_mul, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_one,
      one_div_one] at h1_le
    have hint : Integrable (fun x ↦ |((t_seq k)⁻¹ • u_seq k).val x|) μm :=
      (hmem2.mono_exponent (by norm_num) |>.integrable le_rfl).abs
    rw [eLpNorm_one_eq_lintegral_eNorm hmem2.aestronglyMeasurable] at h1_le
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hint.aestronglyMeasurable]
    have hcon : ∫⁻ x, ENNReal.ofReal |((t_seq k)⁻¹ • u_seq k).val x| ∂μm =
        ∫⁻ x, ‖((t_seq k)⁻¹ • u_seq k).val x‖ₑ ∂μm :=
      lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs _).symm
    rw [hcon]
    have hto := ENNReal.toReal_mono
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hbdd.measure_lt_top.ne).ne h1_le
    rw [← ENNReal.toReal_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Measure.real_def] at hto
    exact hto
  let B_lhs : ℝ := max M₀ 0 * hsSeminorm (Ω : Set E) s (φ₀.val : _ → ℝ) +
    2 * C_ext * (volume.real (Ω : Set E)) ^ (1 / 2 : ℝ)
  have hlhs_bd : ∀ k : ℕ, |inner ℝ ((t_seq k)⁻¹ • u_seq k) φ₀| ≤ B_lhs := fun k ↦ by
    have h_inner := inner_xZeroSpace_bump_le hn0 hs0 hs1 Ω.isOpen.measurableSet hball_sub φ_b
      hrOut φ₀ hφ₀_ae hC_ext_pos hC_ext_bd ((t_seq k)⁻¹ • u_seq k)
    have hw_hs_le : hsSeminorm (Ω : Set E) s (((t_seq k)⁻¹ • u_seq k).val : _ → ℝ) ≤ max M₀ 0 := by
      have hae : (((t_seq k)⁻¹ • u_seq k).val : _ → ℝ) =ᵐ[μm]
          (t_seq k)⁻¹ • ((u_seq k).val : _ → ℝ) := ae_restrict_of_ae (Lp.coeFn_smul _ _)
      rw [hsSeminorm_def, TauCeti.gagliardoSeminorm_congr_ae hae,
        TauCeti.gagliardoSeminorm_smul zero_lt_two,
        abs_of_pos (inv_pos.mpr (by linarith [ht_pos k])), ← hsSeminorm_def]
      have hle : (t_seq k)⁻¹ * hsSeminorm (Ω : Set E) s ((u_seq k).val : _ → ℝ) ≤
          1 * max M₀ 0 := by
        refine mul_le_mul (inv_le_one_of_one_le₀ (ht_pos k)) ((hhs_bd k).trans (le_max_left _ _))
          ?_ zero_le_one
        rw [hsSeminorm_def]; exact TauCeti.gagliardoSeminorm_nonneg 2 s _ _
      linarith
    have hφ_semi_nn : 0 ≤ hsSeminorm (Ω : Set E) s (φ₀.val : _ → ℝ) := by
      rw [hsSeminorm_def]; exact TauCeti.gagliardoSeminorm_nonneg 2 s _ _
    have hle1 := mul_le_mul_of_nonneg_right hw_hs_le hφ_semi_nn
    have hle2 := mul_le_mul_of_nonneg_left (hl2_l1_const k) (by positivity : 0 ≤ 2 * C_ext)
    calc |inner ℝ ((t_seq k)⁻¹ • u_seq k) φ₀|
        ≤ hsSeminorm (Ω : Set E) s (((t_seq k)⁻¹ • u_seq k).val : _ → ℝ) *
            hsSeminorm (Ω : Set E) s (φ₀.val : _ → ℝ) +
          2 * C_ext * ∫ x in (Ω : Set E), |((t_seq k)⁻¹ • u_seq k).val x| := h_inner
      _ ≤ max M₀ 0 * hsSeminorm (Ω : Set E) s (φ₀.val : _ → ℝ) +
            2 * C_ext * (volume.real (Ω : Set E)) ^ (1 / 2 : ℝ) := add_le_add hle1 hle2
  -- Measure of E_k = {x ∈ Ω | c_lim / 2 ≤ w_k x} tends to volume Ω
  let w_fun : ℕ → E → ℝ := fun k x ↦ (t_seq k)⁻¹ * (u_seq k).val x
  have hw_tendsto_compl : Tendsto (fun k : ℕ ↦
      volume.real ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x})) atTop (𝓝 0) := by
    have hmarkov : ∀ k : ℕ,
        volume.real ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) ≤
        (2 / c_lim) ^ 2 *
          (eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm).toReal ^ 2 := fun k ↦ by
      have hsub : (Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x} ⊆
          {x ∈ (Ω : Set E) | c_lim / 2 ≤ |w_fun k x - c_lim|} := by
        intro x ⟨hxΩ, hxnot⟩
        refine ⟨hxΩ, ?_⟩
        have hlt : w_fun k x < c_lim / 2 := not_le.mp fun h ↦ hxnot ⟨hxΩ, h⟩
        have h1 : c_lim / 2 ≤ c_lim - w_fun k x := by linarith
        exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      have hm_meas : MeasurableSet ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) := by
        rw [show {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x} =
            (Ω : Set E) ∩ {x | c_lim / 2 ≤ w_fun k x} from rfl]
        exact Ω.isOpen.measurableSet.diff (Ω.isOpen.measurableSet.inter
          (measurableSet_le measurable_const
            (((Lp.stronglyMeasurable (u_seq k).val).measurable).const_mul _)))
      have hcheb := mul_meas_ge_le_pow_eLpNorm (f := fun x ↦ w_fun k x - c_lim)
        μm two_ne_zero ENNReal.ofNat_ne_top (ENNReal.ofReal (c_lim / 2) ^ (2 : ℕ))
      simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hcheb
      have hset_le : volume ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) ≤
          μm {x | ENNReal.ofReal (c_lim / 2) ^ (2 : ℕ) ≤ ‖w_fun k x - c_lim‖ₑ ^ (2 : ℕ)} := by
        calc volume ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x})
            = μm ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) := by
              rw [Measure.restrict_apply hm_meas, Set.inter_eq_left.mpr Set.sdiff_subset]
          _ ≤ μm {x ∈ (Ω : Set E) | c_lim / 2 ≤ |w_fun k x - c_lim|} := measure_mono hsub
          _ = μm {x ∈ (Ω : Set E) | ENNReal.ofReal (c_lim / 2) ≤ ‖w_fun k x - c_lim‖ₑ} := by
              congr 1; ext x; simp [Real.eNorm_eq_ofReal_abs]
          _ ≤ μm {x | ENNReal.ofReal (c_lim / 2) ^ (2 : ℕ) ≤ ‖w_fun k x - c_lim‖ₑ ^ (2 : ℕ)} :=
              measure_mono fun _ hx ↦ pow_le_pow_left' hx.2 2
      have hprod_le : ENNReal.ofReal (c_lim / 2) ^ (2 : ℕ) *
            μm ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) ≤
          ENNReal.ofReal (c_lim / 2) ^ (2 : ℕ) *
            μm {x | ENNReal.ofReal (c_lim / 2) ^ (2 : ℕ) ≤ ‖w_fun k x - c_lim‖ₑ ^ (2 : ℕ)} := by
        rw [Measure.restrict_apply hm_meas, Set.inter_eq_left.mpr Set.sdiff_subset]
        exact mul_le_mul_right hset_le _
      have hfin_e : eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm ≠ ⊤ :=
        ((((Lp.memLp (u_seq k).val).const_mul _).restrict (Ω : Set E)).sub
          (memLp_const c_lim)).eLpNorm_lt_top.ne
      have hto := ENNReal.toReal_mono (ENNReal.pow_ne_top hfin_e) (hprod_le.trans hcheb)
      have h_vol : (μm ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x})).toReal =
          volume.real ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) := by
        rw [Measure.real_def, Measure.restrict_apply hm_meas,
          Set.inter_eq_left.mpr Set.sdiff_subset]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), h_vol] at hto
      have hc2_pos : 0 < (c_lim / 2) ^ 2 := by positivity
      calc volume.real ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x})
          ≤ (eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm).toReal ^ 2 / (c_lim / 2) ^ 2 :=
            (le_div_iff₀' hc2_pos).mpr hto
        _ = (2 / c_lim) ^ 2 * (eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm).toReal ^ 2 := by ring
    have h_lim_zero : Tendsto (fun k : ℕ ↦ (2 / c_lim) ^ 2 *
        (eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm).toReal ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm).toReal)
          atTop (𝓝 0) := by
        have hw_eq : ∀ k : ℕ, eLpNorm (fun x ↦ w_fun k x - c_lim) 2 μm =
            eLpNorm ((fun x ↦ (t_seq k)⁻¹ * (u_seq k).val x) - fun _ ↦ c_lim) 2
              (volume.restrict (Ω : Set E)) := fun _ ↦ rfl
        simp_rw [hw_eq]
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hw_l2
      simpa using (tendsto_const_nhds.mul (h1.pow 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim_zero
      (fun _ ↦ ENNReal.toReal_nonneg) hmarkov
  have h_large_pos : ∀ᶠ k in atTop,
      volume.real (Ω : Set E) / 2 ≤ volume.real {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x} ∧
      ω₀ ≤ t_seq k * (c_lim / 2) ∧
      ∫ x in {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}, φ_b x ≥
        (∫ x in (Ω : Set E), φ_b x) / 2 := by
    have h1 : ∀ᶠ k in atTop,
        volume.real ((Ω : Set E) \ {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}) ≤
          min (volume.real (Ω : Set E) / 2) ((∫ x in (Ω : Set E), φ_b x) / 2) :=
      hw_tendsto_compl.eventually (ge_mem_nhds (lt_min (half_pos hΩ_vol_pos) (half_pos hφ_int_pos)))
    have h2 : ∀ᶠ k in atTop, ω₀ ≤ t_seq k * (c_lim / 2) := by
      have hlim : Tendsto (fun k ↦ t_seq k * (c_lim / 2)) atTop atTop :=
        ht_lim.atTop_mul_const (half_pos hc_pos)
      exact hlim.eventually (Filter.eventually_ge_atTop ω₀)
    filter_upwards [h1, h2] with k hk1 hk2
    let E_k := {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}
    have hm_Ek : MeasurableSet E_k := by
      rw [show E_k = (Ω : Set E) ∩ {x | c_lim / 2 ≤ w_fun k x} from rfl]
      exact Ω.isOpen.measurableSet.inter (measurableSet_le measurable_const
        (((Lp.stronglyMeasurable (u_seq k).val).measurable).const_mul _))
    have hE_sub : E_k ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
    have h_vol_diff : volume.real (Ω : Set E) =
        volume.real E_k + volume.real ((Ω : Set E) \ E_k) := by
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add
        (hbdd.subset hE_sub).measure_lt_top.ne (hbdd.subset Set.sdiff_subset).measure_lt_top.ne,
        ← measure_union disjoint_sdiff_self_right (Ω.isOpen.measurableSet.diff hm_Ek),
        Set.union_sdiff_cancel hE_sub]
    have hint_b_all : Integrable (φ_b : E → ℝ) volume :=
      φ_b.continuous.integrable_of_hasCompactSupport φ_b.hasCompactSupport
    have h_int_split : ∫ x in (Ω : Set E), φ_b x =
        (∫ x in E_k, φ_b x) + ∫ x in (Ω : Set E) \ E_k, φ_b x := by
      have hint_b : IntegrableOn (φ_b : E → ℝ) (Ω : Set E) volume := hint_b_all.integrableOn
      rw [← setIntegral_union disjoint_sdiff_self_right (Ω.isOpen.measurableSet.diff hm_Ek)
        (hint_b.mono_set hE_sub) (hint_b.mono_set Set.sdiff_subset),
        Set.union_sdiff_cancel hE_sub]
    have h_bad_int : ∫ x in (Ω : Set E) \ E_k, φ_b x ≤
        volume.real ((Ω : Set E) \ E_k) := by
      calc ∫ x in (Ω : Set E) \ E_k, φ_b x
          ≤ ∫ _ in (Ω : Set E) \ E_k, (1 : ℝ) :=
            setIntegral_mono_on hint_b_all.integrableOn
              (integrableOn_const (hs := (hbdd.subset Set.sdiff_subset).measure_lt_top.ne))
              (Ω.isOpen.measurableSet.diff hm_Ek) fun _ _ ↦ φ_b.le_one
        _ = volume.real ((Ω : Set E) \ E_k) := by simp [Measure.real]
    refine ⟨by linarith [hk1.trans (min_le_left _ _)], hk2,
      by linarith [hk1.trans (min_le_right _ _)]⟩
  -- Now get uniform bound on negPart of u_seq k on large indices, and blow up RHS / t_seq k
  obtain ⟨Cq, hCq_pos, hLq⟩ := exists_memLp_and_bound_of_hsSpace hn hs0 hs1 hΩ
    ⟨by linarith, hqs⟩
  -- Also uniform bound on (q-1) exponent via L^q
  have hq1_pos : 0 < q - 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_large_pos
  let B_neg_l2 : ℝ := M₀ ^ 2 * R_diam ^ ((n : ℝ) + 2 * s) / (volume.real (Ω : Set E) / 2)
  have h_neg_l2_nn : 0 ≤ B_neg_l2 := by positivity
  let B_hs_neg : ℝ := Real.sqrt B_neg_l2 + max M₀ 0
  have h_rhs_lower : ∃ C_rhs : ℝ, ∀ k ≥ N₀,
      ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
        (t_seq k) ^ (μ - 2) - C_rhs ≤
      (∫ x in (Ω : Set E), g_seq k x ((u_seq k).val x) * φ_b x) / t_seq k := by
    let B_neg_int : ℝ :=
      a₁ * volume.real (Ω : Set E) +
      a₂ * (volume.real (Ω : Set E)) ^ (1 / q) * (Cq * B_hs_neg) ^ (q - 1) +
      (a₁ + a₂ * ω₀ ^ (q - 1)) * volume.real (Ω : Set E)
    refine ⟨B_neg_int, fun k hk ↦ ?_⟩
    obtain ⟨hk_vol, hk_t, hk_φ⟩ := hN₀ k hk
    let E_k := {x ∈ (Ω : Set E) | c_lim / 2 ≤ w_fun k x}
    have hm_Ek : MeasurableSet E_k := by
      rw [show E_k = (Ω : Set E) ∩ {x | c_lim / 2 ≤ w_fun k x} from rfl]
      exact Ω.isOpen.measurableSet.inter (measurableSet_le measurable_const
        (((Lp.stronglyMeasurable (u_seq k).val).measurable).const_mul _))
    have hE_sub : E_k ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
    have hu_hs := ((xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set E)).choose_spec.2
      (u_seq k).val (XZeroSpace.memXSpace_val hn0 hK (u_seq k))).1
    have hpos_Ek : ∀ x ∈ E_k, 0 ≤ (u_seq k).val x := fun x hx ↦ by
      have ht0 : 0 < t_seq k := by linarith [ht_pos k]
      have h1 : 0 ≤ w_fun k x := (half_pos hc_pos).le.trans hx.2
      have heq : (u_seq k).val x = t_seq k * w_fun k x := by
        dsimp only [w_fun]; rw [mul_inv_cancel_left₀ ht0.ne']
      rw [heq]; exact mul_nonneg ht0.le h1
    obtain ⟨h_uneg_hs, h_uneg_semi, h_uneg_l2⟩ :=
      l2_norm_negPart_bounded_of_large_pos_set hn0 hs0.le Ω.isOpen.measurableSet hbdd
        hR_diam_pos hR_diam hu_hs (hhs_bd k)
        hm_Ek hE_sub (half_pos hΩ_vol_pos) hk_vol hpos_Ek
    have h_uneg_norm : hsNorm (Ω : Set E) s (fun y ↦ max (-(u_seq k).val y) 0) ≤ B_hs_neg := by
      rw [hsNorm_def]
      have hl2_le : (eLpNorm (fun y ↦ max (-(u_seq k).val y) 0) 2 μm).toReal ≤
          Real.sqrt B_neg_l2 := by
        have hmem2 : MemLp (fun y ↦ max (-(u_seq k).val y) 0) 2 μm := by
          simpa using ((TauCeti.memWsp_def 2 s (Ω : Set E) _).mp (mem_hsSpace_iff.mp h_uneg_hs)).1
        have heq_sq : (eLpNorm (fun y ↦ max (-(u_seq k).val y) 0) 2 μm).toReal ^ 2 =
            ∫ y in (Ω : Set E), (max (-(u_seq k).val y) 0) ^ 2 := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hmem2.aestronglyMeasurable, ENNReal.toReal_ofNat, ← Real.rpow_natCast,
            ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
            show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
            integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
              ((hmem2.aestronglyMeasurable).pow 2)]
          congr 1; refine lintegral_congr fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        exact Real.le_sqrt_of_sq_le (heq_sq.symm ▸ h_uneg_l2)
      have h_sem : hsSeminorm (Ω : Set E) s (fun y ↦ max (-(u_seq k).val y) 0) ≤ max M₀ 0 :=
        h_uneg_semi.trans (le_max_left M₀ 0)
      dsimp only [B_hs_neg]; linarith
    obtain ⟨h_uneg_memq, h_uneg_q⟩ := hLq _ h_uneg_hs
    have h_uneg_q_bd : (eLpNorm (fun y ↦ max (-(u_seq k).val y) 0) (ENNReal.ofReal q) μm).toReal ≤
        Cq * B_hs_neg :=
      h_uneg_q.trans (mul_le_mul_of_nonneg_left h_uneg_norm hCq_pos.le)
    have hg_int : Integrable (fun x ↦ g_seq k x ((u_seq k).val x) * φ_b x) μm := by
      classical
      have haesm_g : AEStronglyMeasurable (fun x ↦ g_seq k x ((u_seq k).val x)) μm := by
        have hcar : MeasureTheory.PDE.IsCaratheodoryNemytskii
            (fun x t ↦ if x ∈ (Ω : Set E) then g_seq k x t else 0) (Ω : Set E) q a₁ a₂ := by
          refine ⟨Ω.isOpen.measurableSet, by linarith, ha₁.le, ha₂.le, fun t ↦ ?_,
            fun x hx ↦ ?_, fun x hx t ↦ by simp only [hx, ↓reduceIte]; exact hgrowth k x hx t⟩
          · have hcont_sub : Continuous fun x : (Ω : Set E) ↦ g_seq k x.1 t :=
              (hcont k).comp_continuous (continuous_subtype_val.prodMk continuous_const)
                fun x ↦ ⟨x.2, trivial⟩
            have hext := (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurable_extend
              hcont_sub.measurable (measurable_const (a := (0 : ℝ)))
            convert hext using 1; ext x
            by_cases hx : x ∈ (Ω : Set E)
            · simp only [hx, ↓reduceIte]
              exact (Subtype.val_injective.extend_apply
                (fun y : (Ω : Set E) ↦ g_seq k y.1 t) (fun _ ↦ (0 : ℝ)) ⟨x, hx⟩).symm
            · simp only [hx, ↓reduceIte]
              exact (Function.extend_apply' (f := Subtype.val)
                (fun y : (Ω : Set E) ↦ g_seq k y.1 t) (fun _ ↦ (0 : ℝ)) x
                (by rintro ⟨⟨a, ha_mem⟩, ha⟩; exact hx (ha ▸ ha_mem))).symm
          · simp only [hx, ↓reduceIte]
            exact (hcont k).comp_continuous (continuous_const.prodMk continuous_id)
              (fun t ↦ ⟨hx, trivial⟩)
        have hcomp := MeasureTheory.PDE.aestronglyMeasurable_comp_of_caratheodory
          (ae_restrict_mem Ω.isOpen.measurableSet) hcar.measurable_left hcar.continuous_right
          (Lp.aestronglyMeasurable (u_seq k).val).restrict
        refine hcomp.congr ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have hx' : x ∈ Ω := hx; simp [hx']
      have hmemq_u : MemLp ((u_seq k).val : _ → ℝ) (ENNReal.ofReal q) μm := (hLq _ hu_hs).1
      have h_q1_mem : Integrable (fun x ↦ |(u_seq k).val x| ^ (q - 1)) μm := by
        have he := hmemq_u.eLpNorm_lt_top
        have hq0 : 0 < q := by linarith
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top hmemq_u.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at he
        have hlt_q : ∫⁻ x, ‖(u_seq k).val x‖ₑ ^ q ∂μm < ⊤ := by
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he; exact lt_irrefl ⊤ he
        have h_le : Integrable (fun x ↦ 1 + |(u_seq k).val x| ^ q) μm := by
          refine (integrable_const 1).add ⟨(((Real.continuous_rpow_const hq0.le).comp
            continuous_abs).measurable.comp_aemeasurable
            hmemq_u.aestronglyMeasurable.aemeasurable).aestronglyMeasurable, ?_⟩
          refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt_q
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
            Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
        refine h_le.mono' ((((Real.continuous_rpow_const hq1_pos.le).comp
          continuous_abs).measurable.comp_aemeasurable
          hmemq_u.aestronglyMeasurable.aemeasurable).aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        by_cases hx1 : |(u_seq k).val x| ≤ 1
        · exact (Real.rpow_le_one (abs_nonneg _) hx1 hq1_pos.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
        · exact (Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le (by linarith)).trans
            (le_add_of_nonneg_left zero_le_one)
      refine ((integrable_const a₁).add (h_q1_mem.const_mul a₂)).mono'
        (haesm_g.mul φ_b.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      calc |g_seq k x ((u_seq k).val x)| * |φ_b x|
          ≤ |g_seq k x ((u_seq k).val x)| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [φ_b.nonneg' x], φ_b.le_one⟩) (abs_nonneg _)
        _ ≤ a₁ + a₂ * |(u_seq k).val x| ^ (q - 1) := by rw [mul_one]; exact hgrowth k x hx _
    have h_bad_bd : ∫ x in {x ∈ (Ω : Set E) | (u_seq k).val x < ω₀},
        |g_seq k x ((u_seq k).val x) * φ_b x| ≤ B_neg_int := by
      have h_uneg_q1_int : ∫ x in (Ω : Set E), (max (-(u_seq k).val x) 0) ^ (q - 1) ≤
          (volume.real (Ω : Set E)) ^ (1 / q) * (Cq * B_hs_neg) ^ (q - 1) := by
        have hp_le := ENNReal.ofReal_le_ofReal (by linarith : q - 1 ≤ q)
        have hhold :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le h_uneg_memq.aestronglyMeasurable
        have hq0 : 0 < q := by linarith
        have haesm_uneg_q1 : AEStronglyMeasurable
            (fun x ↦ (max (-(u_seq k).val x) 0) ^ (q - 1)) μm :=
          ((Real.continuous_rpow_const hq1_pos.le).measurable.comp_aemeasurable
            h_uneg_memq.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        have heq_l : (eLpNorm (fun y ↦ max (-(u_seq k).val y) 0)
              (ENNReal.ofReal (q - 1)) μm).toReal ^ (q - 1) =
            ∫ x in (Ω : Set E), (max (-(u_seq k).val x) 0) ^ (q - 1) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq1_pos).ne'
              ENNReal.ofReal_ne_top (h_uneg_memq.mono_exponent hp_le).aestronglyMeasurable,
            ENNReal.toReal_ofReal hq1_pos.le, ENNReal.toReal_rpow,
            ← ENNReal.rpow_mul, one_div_mul_cancel hq1_pos.ne', ENNReal.rpow_one,
            integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) haesm_uneg_q1]
          congr 1; refine lintegral_congr fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal (le_max_right _ _),
            ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hq1_pos.le]
        rw [← heq_l]
        simp only [ENNReal.toReal_ofReal hq1_pos.le, ENNReal.toReal_ofReal hq0.le,
          Measure.restrict_apply_univ] at hhold
        have hr_fin : eLpNorm (fun y ↦ max (-(u_seq k).val y) 0) (ENNReal.ofReal q) μm *
            (volume (Ω : Set E)) ^ (1 / (q - 1) - 1 / q) ≠ ⊤ :=
          ENNReal.mul_ne_top h_uneg_memq.eLpNorm_lt_top.ne
            (ENNReal.rpow_ne_top_of_nonneg
              (sub_nonneg.mpr (one_div_le_one_div_of_le hq1_pos (by linarith)))
              hbdd.measure_lt_top.ne)
        have hto := ENNReal.toReal_mono hr_fin hhold
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hto
        have hvol_exp : (1 / (q - 1) - 1 / q) * (q - 1) = 1 / q := by
          field_simp [hq0.ne', hq1_pos.ne']; ring
        have hle_prod : (eLpNorm (fun y ↦ max (-(u_seq k).val y) 0)
              (ENNReal.ofReal (q - 1)) μm).toReal ≤
            (Cq * B_hs_neg) * (volume.real (Ω : Set E)) ^ (1 / (q - 1) - 1 / q) :=
          hto.trans (mul_le_mul_of_nonneg_right h_uneg_q_bd
            (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        have hvol_nn : 0 ≤ volume.real (Ω : Set E) := ENNReal.toReal_nonneg
        have hpow_le := Real.rpow_le_rpow ENNReal.toReal_nonneg hle_prod hq1_pos.le
        rw [Real.mul_rpow (mul_nonneg hCq_pos.le (by positivity))
            (Real.rpow_nonneg hvol_nn _),
          ← Real.rpow_mul hvol_nn _ _, hvol_exp, mul_comm] at hpow_le
        exact hpow_le
      have h_uneg_q1_int_obj :
          Integrable (fun x ↦ (max (-(u_seq k).val x) 0) ^ (q - 1)) μm := by
        have hmem_q1 := h_uneg_memq.mono_exponent
          (ENNReal.ofReal_le_ofReal (by linarith : q - 1 ≤ q))
        have he := hmem_q1.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq1_pos).ne'
          ENNReal.ofReal_ne_top hmem_q1.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq1_pos.le] at he
        have hlt : ∫⁻ x, ‖(max (-(u_seq k).val x) 0) ^ (q - 1)‖ₑ ∂μm < ⊤ := by
          have hcon : ∀ x, ‖(max (-(u_seq k).val x) 0) ^ (q - 1)‖ₑ =
              ‖max (-(u_seq k).val x) 0‖ₑ ^ (q - 1) := fun x ↦ by
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (le_max_right _ _) _),
              Real.eNorm_eq_ofReal (le_max_right _ _),
              ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hq1_pos.le]
          simp_rw [hcon]
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he; exact lt_irrefl ⊤ he
        exact ⟨((Real.continuous_rpow_const hq1_pos.le).measurable.comp_aemeasurable
          hmem_q1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable, hlt⟩
      let Bad_k := {x ∈ (Ω : Set E) | (u_seq k).val x < ω₀}
      have hm_Bad : MeasurableSet Bad_k := by
        rw [show Bad_k = (Ω : Set E) ∩ {x | (u_seq k).val x < ω₀} from rfl]
        exact Ω.isOpen.measurableSet.inter
          (measurableSet_lt (Lp.stronglyMeasurable (u_seq k).val).measurable measurable_const)
      have hBad_sub : Bad_k ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
      let F_dom : E → ℝ := fun x ↦
        a₁ + a₂ * (max (-(u_seq k).val x) 0) ^ (q - 1) + (a₁ + a₂ * ω₀ ^ (q - 1))
      have hF_int : Integrable F_dom μm :=
        ((integrable_const a₁).add (h_uneg_q1_int_obj.const_mul a₂)).add
          (integrable_const (a₁ + a₂ * ω₀ ^ (q - 1)))
      have hg_abs_intOn : IntegrableOn (fun x ↦ |g_seq k x ((u_seq k).val x) * φ_b x|)
          (Ω : Set E) volume := hg_int.abs
      have hF_intOn : IntegrableOn F_dom (Ω : Set E) volume := hF_int
      calc ∫ x in Bad_k, |g_seq k x ((u_seq k).val x) * φ_b x|
          ≤ ∫ x in Bad_k, F_dom x := by
            refine setIntegral_mono_on (hg_abs_intOn.mono_set hBad_sub)
              (hF_intOn.mono_set hBad_sub) hm_Bad fun x hx ↦ ?_
            have hxΩ : x ∈ (Ω : Set E) := hx.1
            have hxlt : (u_seq k).val x < ω₀ := hx.2
            have hpt : |g_seq k x ((u_seq k).val x) * φ_b x| ≤
                |g_seq k x ((u_seq k).val x)| := by
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_le.mpr ⟨by linarith [φ_b.nonneg' x], φ_b.le_one⟩)
            refine hpt.trans ((hgrowth k x hxΩ _).trans ?_)
            by_cases hneg : (u_seq k).val x ≤ 0
            · have hab : |(u_seq k).val x| = max (-(u_seq k).val x) 0 := by
                rw [abs_of_nonpos hneg, max_eq_left (neg_nonneg.mpr hneg)]
              rw [hab]
              exact le_add_of_nonneg_right (by positivity)
            · have hpos : 0 < (u_seq k).val x := not_le.mp hneg
              have hab : |(u_seq k).val x| ≤ ω₀ := by
                rw [abs_of_pos hpos]; exact hxlt.le
              have hrp : |(u_seq k).val x| ^ (q - 1) ≤ ω₀ ^ (q - 1) :=
                Real.rpow_le_rpow (abs_nonneg _) hab hq1_pos.le
              have hle1 : a₁ + a₂ * |(u_seq k).val x| ^ (q - 1) ≤ a₁ + a₂ * ω₀ ^ (q - 1) := by
                gcongr
              exact hle1.trans (le_add_of_nonneg_left (by positivity))
        _ ≤ ∫ x in (Ω : Set E), F_dom x :=
            setIntegral_mono_set hF_int (ae_of_all _ fun x ↦ by dsimp [F_dom]; positivity)
              (ae_of_all _ fun _ hx ↦ hBad_sub hx)
        _ = a₁ * volume.real (Ω : Set E) +
              a₂ * (∫ x in (Ω : Set E), (max (-(u_seq k).val x) 0) ^ (q - 1)) +
              (a₁ + a₂ * ω₀ ^ (q - 1)) * volume.real (Ω : Set E) := by
            have h_add1 : ∫ x in (Ω : Set E), F_dom x =
                (∫ x in (Ω : Set E), (a₁ + a₂ * (max (-(u_seq k).val x) 0) ^ (q - 1))) +
                  ∫ _ in (Ω : Set E), (a₁ + a₂ * ω₀ ^ (q - 1)) :=
              integral_add ((integrable_const a₁).add (h_uneg_q1_int_obj.const_mul a₂))
                (integrable_const _)
            have h_add2 : (∫ x in (Ω : Set E), (a₁ + a₂ * (max (-(u_seq k).val x) 0) ^ (q - 1))) =
                (∫ _ in (Ω : Set E), a₁) +
                  ∫ x in (Ω : Set E), a₂ * (max (-(u_seq k).val x) 0) ^ (q - 1) :=
              integral_add (integrable_const a₁) (h_uneg_q1_int_obj.const_mul a₂)
            rw [h_add1, h_add2, integral_const_mul, setIntegral_const, setIntegral_const]
            simp only [Measure.real_def, smul_eq_mul]; ring
        _ ≤ B_neg_int := by
            dsimp only [B_neg_int]
            linarith [mul_le_mul_of_nonneg_left h_uneg_q1_int ha₂.le]
    let Good_k := {x ∈ (Ω : Set E) | ω₀ ≤ (u_seq k).val x}
    let Bad_k := {x ∈ (Ω : Set E) | (u_seq k).val x < ω₀}
    have hm_Good : MeasurableSet Good_k := by
      rw [show Good_k = (Ω : Set E) ∩ {x | ω₀ ≤ (u_seq k).val x} from rfl]
      exact Ω.isOpen.measurableSet.inter
        (measurableSet_le measurable_const (Lp.stronglyMeasurable (u_seq k).val).measurable)
    have hm_Bad : MeasurableSet Bad_k := by
      rw [show Bad_k = (Ω : Set E) ∩ {x | (u_seq k).val x < ω₀} from rfl]
      exact Ω.isOpen.measurableSet.inter
        (measurableSet_lt (Lp.stronglyMeasurable (u_seq k).val).measurable measurable_const)
    have hGood_sub : Good_k ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
    have hBad_sub : Bad_k ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
    have hcont_k : ∀ y ∈ (Ω : Set E), Continuous fun t ↦ g_seq k y t := fun y hy ↦
      (hcont k).comp_continuous (continuous_const.prodMk continuous_id) (fun t ↦ ⟨hy, trivial⟩)
    have hGood_nonneg : ∀ x ∈ Good_k, 0 ≤ g_seq k x ((u_seq k).val x) * φ_b x := fun x hx ↦ by
      have har_k := ar_lower_bound_pos (by linarith : 0 < μ) hω₀ hc₀ hcont_k (har k) hx.1 hx.2
      have hpow_nn : 0 ≤ (c₀ / ω₀ ^ μ) * ((u_seq k).val x) ^ (μ - 1) :=
        mul_nonneg (div_nonneg hc₀.le (Real.rpow_nonneg hω₀.le _))
          (Real.rpow_nonneg (hω₀.le.trans hx.2) _)
      exact mul_nonneg (hpow_nn.trans har_k) (φ_b.nonneg' x)
    have ht0 : 0 < t_seq k := by linarith [ht_pos k]
    have hg_intOn : IntegrableOn (fun x ↦ g_seq k x ((u_seq k).val x) * φ_b x)
        (Ω : Set E) volume := hg_int
    have h_good_lower :
        ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
          (t_seq k) ^ (μ - 1) ≤
        ∫ x in Good_k, g_seq k x ((u_seq k).val x) * φ_b x := by
      have hint_b : IntegrableOn (φ_b : E → ℝ) E_k volume :=
        (φ_b.continuous.integrable_of_hasCompactSupport φ_b.hasCompactSupport).integrableOn
      let coeff : ℝ := (c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * (t_seq k) ^ (μ - 1)
      have hcoeff_nn : 0 ≤ coeff := by positivity
      have hEk_sub_Good : E_k ⊆ Good_k := fun x hx ↦ by
        refine ⟨hx.1, ?_⟩
        have heq : (u_seq k).val x = t_seq k * w_fun k x := by
          dsimp only [w_fun]; rw [mul_inv_cancel_left₀ ht0.ne']
        calc ω₀ ≤ t_seq k * (c_lim / 2) := hk_t
          _ ≤ t_seq k * w_fun k x := mul_le_mul_of_nonneg_left hx.2 ht0.le
          _ = (u_seq k).val x := heq.symm
      calc ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
            (t_seq k) ^ (μ - 1)
          = coeff * ((∫ x in (Ω : Set E), φ_b x) / 2) := by dsimp only [coeff]; ring
        _ ≤ coeff * ∫ x in E_k, φ_b x := mul_le_mul_of_nonneg_left hk_φ hcoeff_nn
        _ = ∫ x in E_k, coeff * φ_b x := (integral_const_mul coeff _).symm
        _ ≤ ∫ x in E_k, g_seq k x ((u_seq k).val x) * φ_b x := by
            refine setIntegral_mono_on (hint_b.const_mul coeff)
              (hg_intOn.mono_set hE_sub) hm_Ek fun x hx ↦ ?_
            have hux_ge : t_seq k * (c_lim / 2) ≤ (u_seq k).val x := by
              have heq : (u_seq k).val x = t_seq k * w_fun k x := by
                dsimp only [w_fun]; rw [mul_inv_cancel_left₀ ht0.ne']
              rw [heq]; exact mul_le_mul_of_nonneg_left hx.2 ht0.le
            have har_x := ar_lower_bound_pos (by linarith : 0 < μ) hω₀ hc₀ hcont_k (har k) hx.1
              (hk_t.trans hux_ge)
            have hpow_le : (t_seq k * (c_lim / 2)) ^ (μ - 1) ≤ ((u_seq k).val x) ^ (μ - 1) :=
              Real.rpow_le_rpow (mul_nonneg ht0.le (half_pos hc_pos).le) hux_ge (by linarith)
            have hcoeff_eq : coeff = (c₀ / ω₀ ^ μ) * (t_seq k * (c_lim / 2)) ^ (μ - 1) := by
              dsimp only [coeff]
              rw [Real.mul_rpow ht0.le (half_pos hc_pos).le]; ring
            refine mul_le_mul_of_nonneg_right ?_ (φ_b.nonneg' x)
            calc coeff = (c₀ / ω₀ ^ μ) * (t_seq k * (c_lim / 2)) ^ (μ - 1) := hcoeff_eq
              _ ≤ (c₀ / ω₀ ^ μ) * ((u_seq k).val x) ^ (μ - 1) := by gcongr
              _ ≤ g_seq k x ((u_seq k).val x) := har_x
        _ ≤ ∫ x in Good_k, g_seq k x ((u_seq k).val x) * φ_b x :=
            setIntegral_mono_set (hg_intOn.mono_set hGood_sub)
              ((ae_restrict_iff' hm_Good).mpr (ae_of_all _ hGood_nonneg))
              (ae_of_all _ fun _ hx ↦ hEk_sub_Good hx)
    have h_split : ∫ x in (Ω : Set E), g_seq k x ((u_seq k).val x) * φ_b x =
        (∫ x in Good_k, g_seq k x ((u_seq k).val x) * φ_b x) +
        (∫ x in Bad_k, g_seq k x ((u_seq k).val x) * φ_b x) := by
      have hdisj : Disjoint Good_k Bad_k := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.2 h1.2
      have hunion : Good_k ∪ Bad_k = (Ω : Set E) := by
        ext x; exact ⟨fun h ↦ h.elim (fun hx ↦ hx.1) (fun hx ↦ hx.1),
          fun hx ↦ (le_or_gt ω₀ ((u_seq k).val x)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
      have hu_eq := setIntegral_union hdisj hm_Bad (hg_intOn.mono_set hGood_sub)
        (hg_intOn.mono_set hBad_sub)
      rwa [hunion] at hu_eq
    have h_bad_lower : -B_neg_int ≤ ∫ x in Bad_k, g_seq k x ((u_seq k).val x) * φ_b x := by
      have h1 : -(∫ x in Bad_k, g_seq k x ((u_seq k).val x) * φ_b x) ≤
          |∫ x in Bad_k, g_seq k x ((u_seq k).val x) * φ_b x| := neg_le_abs _
      have h2 : |∫ x in Bad_k, g_seq k x ((u_seq k).val x) * φ_b x| ≤
          ∫ x in Bad_k, |g_seq k x ((u_seq k).val x) * φ_b x| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ g_seq k x ((u_seq k).val x) * φ_b x)
      linarith [h_bad_bd]
    have h_sum_lower :
        ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
          (t_seq k) ^ (μ - 1) - B_neg_int ≤
        ∫ x in (Ω : Set E), g_seq k x ((u_seq k).val x) * φ_b x := by
      rw [h_split]; linarith
    have hB_nn : 0 ≤ B_neg_int := by
      dsimp only [B_neg_int]
      exact add_nonneg (add_nonneg (mul_nonneg ha₁.le ENNReal.toReal_nonneg)
        (mul_nonneg (mul_nonneg ha₂.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (Real.rpow_nonneg (mul_nonneg hCq_pos.le (by positivity)) _)))
        (mul_nonneg (add_nonneg ha₁.le (mul_nonneg ha₂.le (Real.rpow_nonneg hω₀.le _)))
          ENNReal.toReal_nonneg)
    have hdiv_pow : (t_seq k) ^ (μ - 1) / t_seq k = (t_seq k) ^ (μ - 2) := by
      rw [← Real.rpow_sub_one ht0.ne']; ring_nf
    have hdiv_B : B_neg_int / t_seq k ≤ B_neg_int := div_le_self hB_nn (ht_pos k)
    calc ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
          (t_seq k) ^ (μ - 2) - B_neg_int
        ≤ ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
            ((t_seq k) ^ (μ - 1) / t_seq k) - B_neg_int / t_seq k := by
          rw [hdiv_pow]; linarith
      _ = (((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
            (t_seq k) ^ (μ - 1) - B_neg_int) / t_seq k := by ring
      _ ≤ (∫ x in (Ω : Set E), g_seq k x ((u_seq k).val x) * φ_b x) / t_seq k :=
          div_le_div_of_nonneg_right h_sum_lower ht0.le
  obtain ⟨C_rhs, hC_rhs⟩ := h_rhs_lower
  have h_eq_k : ∀ k : ℕ, inner ℝ ((t_seq k)⁻¹ • u_seq k) φ₀ =
      (∫ x in (Ω : Set E), g_seq k x ((u_seq k).val x) * φ_b x) / t_seq k := fun k ↦ by
    have h0 := hweak k φ₀
    rw [nonlocalEnergyFrechet_def, sub_eq_zero] at h0
    rw [real_inner_smul_left, h0, div_eq_inv_mul]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hφ₀_ae] with x hx; rw [hx]
  have h_contra_lim : Tendsto (fun k ↦
      ((c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2)) *
        (t_seq k) ^ (μ - 2) - C_rhs) atTop atTop := by
    have hcoeff : 0 < (c₀ / ω₀ ^ μ) * (c_lim / 2) ^ (μ - 1) * ((∫ x in (Ω : Set E), φ_b x) / 2) :=
      mul_pos (mul_pos (div_pos hc₀ (Real.rpow_pos_of_pos hω₀ _))
        (Real.rpow_pos_of_pos (half_pos hc_pos) _)) (half_pos hφ_int_pos)
    have h1 := ((tendsto_rpow_atTop (by linarith : 0 < μ - 2)).comp ht_lim).const_mul_atTop hcoeff
    exact Filter.tendsto_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (Filter.eventually_ge_atTop (b + C_rhs)))
      dsimp only [Function.comp_def] at hN
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by linarith [hN k hk]⟩
  obtain ⟨K₁, hK₁⟩ :=
    eventually_atTop.mp (h_contra_lim.eventually (Filter.eventually_gt_atTop B_lhs))
  let k := max N₀ K₁
  have hk_bd := hlhs_bd k; have hk_low := hC_rhs k (le_max_left _ _)
  have hk_big := hK₁ k (le_max_right _ _)
  rw [h_eq_k k] at hk_bd
  linarith [le_abs_self ((∫ x in (Ω : Set E), g_seq k x ((u_seq k).val x) * φ_b x) / t_seq k)]

end HsCoercivity

end Papers.arxiv_2408_09586

end
