module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2403_00838.RecoverySequence
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Free-Bar $\Gamma$-Convergence (`\label{prop2}`) and Sharp-Interface Minimizers (Section 3)

This module establishes the full sequential $\Gamma$-convergence of the rescaled free-bar
energy functionals `{I_ε}_{ε > 0}` (`\label{eq7}`) to `I` (`\label{eq9}`) in the strong
`L¹(0, λ)` topology (`proposition_2_gamma_convergence`, `\label{prop2}`), together with the
global minimization analysis of `I` from Section 3 (lines 469–547, Figures 3–4) of Healey,
Paroni, and Rosakis (`arXiv:2403.00838`):

* For `λ = 1`, `H ≡ 1` is the unique global minimizer of `I` with `I[1] = 0`
  (`free_bar_limit_minimizer_eq_one`).
* For `λ > 1`, every finite-energy field has `#D(H) ≥ 1`, the minimum energy `C_{W*}` is
  attained by the single-end-crack configurations `1_{(0, 1)}` (Figure 3 / Figure 4(A)) and
  `1_{(λ - 1, λ)}` (Figure 4(B)), and any multi-crack configuration with `#D(H) ≥ 2`
  (Figure 4(C)–(F)) has energy `I[H] ≥ 2 C_{W*}` (`free_bar_limit_minimizer_gt_one`).

## Main declarations

* `Papers.«arxiv-2403.00838».proposition_2_gamma_convergence`: sequential $\Gamma$-convergence
  `I_ε → I` in `L¹(0, λ)` (`\label{prop2}`).
* `Papers.«arxiv-2403.00838».oneField`: homogeneous unbroken inverse-stretch field `H ≡ 1` on
  `(0, 1)`.
* `Papers.«arxiv-2403.00838».free_bar_limit_minimizer_eq_one`: unique global minimality of `H ≡ 1`
  for `λ = 1`.
* `Papers.«arxiv-2403.00838».rightCrackField`, `Papers.«arxiv-2403.00838».leftCrackField`:
  single-end-crack fields `1_{(0, 1)}` and `1_{(λ - 1, λ)}` for `λ > 1`.
* `Papers.«arxiv-2403.00838».free_bar_limit_minimizer_gt_one`: global minimum `C_{W*}`,
  minimality of single-end-crack configurations, and `I[H] ≥ 2 C_{W*}` for multi-crack states.

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{prop2}` (lines 446–467): `proposition_2_gamma_convergence`.
* Section 3, minimization of `\label{eq9}` (lines 469–547, Figures 3–4):
  `free_bar_limit_minimizer_eq_one`, `free_bar_limit_minimizer_gt_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Proposition 2: Sequential $\Gamma$-Convergence `I_ε → I` in `L¹(0, λ)` -/

/-- **Proposition 2 (`\label{prop2}`, sequential $\Gamma$-convergence)**: For `λ ≥ 1` and a
stored energy density `W` satisfying the growth condition `\label{eq8}`, the rescaled free-bar
energy functionals `{I_ε}_{ε > 0}` (`\label{eq7}`) $\Gamma$-converge in the strong `L¹(0, λ)`
topology to the sharp-interface functional `I` (`\label{eq9}`). -/
theorem proposition_2_gamma_convergence {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    GammaConverges (rescaledFreeBarEnergy W · lam) (sharpFreeBarEnergy W lam) := by
  classical
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  refine ⟨fun H eps HSeq heps_pos heps_lim hH_lim ↦
    sharpFreeBarEnergy_le_liminf hW hgrowth hlam heps_pos heps_lim hH_lim, ?_⟩
  intro H eps heps_pos heps_lim
  by_cases hfin : IsPiecewiseConstantOnInterval lam H ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), H y = 0 ∨ H y = 1) ∧
      (∫ y in (0 : ℝ)..lam, H y) = 1
  · obtain ⟨hPC, h01, hmean⟩ := hfin
    obtain ⟨m, t, c, hm, ht, ht0, htm, hc01, hcalt, _, hae_step, hjump_cnt⟩ :=
      exists_alternating_partition_of_pc_zero_one hPC h01
    have hsum_mean : ∑ i : Fin m, c i * (t i.succ - t i.castSucc) = 1 := by
      have h1 : (∫ y in (0 : ℝ)..lam, stepFun t c y) = 1 := by
        rw [← hmean, intervalIntegral.integral_of_le hlam0.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hlam0.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae hae_step.symm
      obtain ⟨_, h2⟩ := intervalIntegral_stepFun ht c m le_rfl
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by
        ext i; simp
      have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hfilt, ht0, hlast_eq, htm] at h2
      linarith
    obtain ⟨uSeq, deltaSeq, hu_c1, hdelta_bnd, hu_bnd, hu_int1, hu_pt, hu_limsup⟩ :=
      exists_smooth_recovery_seq hW hlam hm ht ht0 htm hc01 hcalt hsum_mean heps_pos heps_lim
    have hex_w : ∀ n, ∃ u1 : H1Interval lam,
        (TauCeti.W1p.value u1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] uSeq n ∧
        (TauCeti.W1p.gradient u1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] deriv (uSeq n) := by
      intro n
      let wFun : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, uSeq n t
      have hw_deriv : ∀ y, HasDerivAt wFun (uSeq n y) y := fun y ↦
        intervalIntegral.integral_hasDerivAt_right ((hu_c1 n).continuous.intervalIntegrable 0 y)
          ((hu_c1 n).continuous.stronglyMeasurableAtFilter volume (𝓝 y))
          (hu_c1 n).continuous.continuousAt
      have hd1_eq : deriv wFun = uSeq n := funext fun y ↦ (hw_deriv y).deriv
      have hw_c2 : ContDiff ℝ 2 wFun :=
        (contDiff_succ_iff_deriv (n := 1)).mpr
          ⟨fun y ↦ (hw_deriv y).differentiableAt, fun h ↦ by simp at h, hd1_eq ▸ hu_c1 n⟩
      have hd2_eq : iteratedDeriv 2 wFun = deriv (uSeq n) := by
        ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq]
      have hm0 : MemLp wFun 2 (volume.restrict (Ioo 0 lam)) :=
        (hw_c2.continuous.continuousOn).memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have hm1 : MemLp (deriv wFun) 2 (volume.restrict (Ioo 0 lam)) := by
        rw [hd1_eq]
        exact (hu_c1 n).continuous.continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      have hm2 : MemLp (iteratedDeriv 2 wFun) 2 (volume.restrict (Ioo 0 lam)) := by
        rw [hd2_eq]
        have hd_cont : Continuous (deriv (uSeq n)) := (contDiff_one_iff_deriv.mp (hu_c1 n)).2
        exact hd_cont.continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
      obtain ⟨w, _, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hw_c2.contDiffOn hm0 hm1 hm2
      rw [hd1_eq] at hw1
      rw [hd2_eq] at hw2
      refine ⟨TauCeti.Wkp.derivW1pL 0 lam 2 w, ?_, ?_⟩
      · rw [TauCeti.Wkp.value_derivW1pL]
        exact hw1
      · exact (TauCeti.Wkp.gradient_derivW1pL_ae w).trans hw2
    choose u1Seq hu1_val hu1_grad using hex_w
    have hu_memLp1 : ∀ n, MemLp (uSeq n) 1 (volume.restrict (Ioo 0 lam)) := fun n ↦
      (hu_c1 n).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1
    let HSeq : ℕ → L1Interval lam := fun n ↦ (hu_memLp1 n).toLp (uSeq n)
    have hHSeq_lim : Tendsto HSeq atTop (𝓝 H) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hdom : Tendsto (fun n ↦ ∫ y in Ioo 0 lam, |uSeq n y - stepFun t c y|) atTop (𝓝 0) := by
        suffices h : Tendsto (fun n ↦ ∫ y in Ioo 0 lam, |uSeq n y - stepFun t c y|) atTop
            (𝓝 (∫ _ in Ioo 0 lam, (0 : ℝ))) by
          simpa using h
        refine tendsto_integral_filter_of_dominated_convergence
          (l := atTop)
          (F := fun n y ↦ |uSeq n y - stepFun t c y|) (bound := fun _ ↦ (2 : ℝ))
          ?_ ?_ (integrableOn_const (C := (2 : ℝ)) (s := Ioo 0 lam) (μ := volume)
            (hs := measure_Ioo_lt_top.ne)) ?_
        · exact Eventually.of_forall fun n ↦
            ((hu_c1 n).continuous.aestronglyMeasurable.sub
              ((Lp.aestronglyMeasurable H).congr hae_step)).norm
        · refine Eventually.of_forall fun n ↦ ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [Real.norm_eq_abs, abs_abs]
          have hb1 := hu_bnd n y
          have hb2 : 0 ≤ stepFun t c y ∧ stepFun t c y ≤ 1 := by
            rw [stepFun_def]; split_ifs with hex
            · rcases hc01 hex.choose with h0 | h1
              · constructor <;> linarith [h0]
              · constructor <;> linarith [h1]
            · simp
          rw [abs_le]
          constructor <;> linarith [(hdelta_bnd n).1]
        · have hnull_range : volume (Set.range t) = 0 :=
            (Set.countable_range t).measure_zero volume
          have hnull_res : volume.restrict (Ioo 0 lam) (Set.range t) = 0 := by
            rw [Measure.restrict_apply' measurableSet_Ioo]
            exact measure_mono_null Set.inter_subset_left hnull_range
          have hae_not_range : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ∈ Ioo 0 lam \ Set.range t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              compl_mem_ae_iff.mpr hnull_res] with y hy1 hy2
            exact ⟨hy1, hy2⟩
          filter_upwards [hae_not_range] with y hy
          have hsub_lim : Tendsto (fun n ↦ uSeq n y - stepFun t c y) atTop (𝓝 0) := by
            simpa only [sub_self] using
              (hu_pt y hy).sub (tendsto_const_nhds (x := stepFun t c y))
          have habs_lim : Tendsto (fun n ↦ |uSeq n y - stepFun t c y|) atTop (𝓝 |(0 : ℝ)|) :=
            (continuous_abs.tendsto 0).comp hsub_lim
          simpa only [Function.comp_def, abs_zero] using habs_lim
      filter_upwards [Metric.tendsto_nhds.mp hdom δ hδ] with n hn
      have hdist_eq : dist (HSeq n) H = ∫ y in Ioo 0 lam, |uSeq n y - stepFun t c y| := by
        rw [dist_eq_norm, L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (HSeq n) H, MemLp.coeFn_toLp (hu_memLp1 n), hae_step]
          with y hy_sub hy_lp hy_st
        rw [hy_sub, Pi.sub_apply, Real.norm_eq_abs, hy_lp, hy_st]
      rw [hdist_eq]
      exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hn)
    refine ⟨HSeq, hHSeq_lim, ?_⟩
    have hsharp_eq : sharpFreeBarEnergy W lam H =
        ((surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ) : ℝ) : EReal) := by
      rw [sharpFreeBarEnergy_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hPC, h01, hmean⟩ h, hjump_cnt]
    rw [hsharp_eq]
    have hres_eq : ∀ n, rescaledFreeBarEnergy W (eps n) lam (HSeq n) =
        ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
          ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (uSeq n y))) := by
      intro n
      have hadm : IsAdmissibleFreeBar lam (u1Seq n) := by
        refine ⟨?_, ?_⟩
        · filter_upwards [hu1_val n] with y hy
          rw [hy]
          exact le_trans (hdelta_bnd n).1.le (hu_bnd n y).1
        · rw [← hu_int1 n, intervalIntegral.integral_of_le hlam0.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hlam0.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact integral_congr_ae (hu1_val n)
      have huH_n : (TauCeti.W1p.value (u1Seq n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HSeq n :=
        (hu1_val n).trans (MemLp.coeFn_toLp (hu_memLp1 n)).symm
      rw [rescaledFreeBarEnergy_eq_of_w1p W (heps_pos n) (u1Seq n) (HSeq n) huH_n hadm]
      congr 1
      have hcongr_lint : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
          ((eps n / 2) * (TauCeti.W1p.gradient (u1Seq n) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (u1Seq n) y))) =
          ∫⁻ y in Ioo 0 lam, ENNReal.ofReal
          ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (uSeq n y)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hu1_val n, hu1_grad n] with y hyv hyg
        rw [hyv, hyg]
      rw [hcongr_lint, intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcont_int : Continuous (fun y ↦
          (eps n / 2) * (deriv (uSeq n) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (uSeq n y)) := by
        have hd_cont : Continuous (deriv (uSeq n)) := (contDiff_one_iff_deriv.mp (hu_c1 n)).2
        refine (continuous_const.mul (hd_cont.pow 2)).add (continuous_const.mul ?_)
        exact (continuousOn_inverseStoredEnergy hW).comp_continuous (hu_c1 n).continuous
          (fun y ↦ le_trans (hdelta_bnd n).1.le (hu_bnd n y).1)
      have hint_on : IntegrableOn (fun y ↦
          (eps n / 2) * (deriv (uSeq n) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (uSeq n y)) (Ioo 0 lam) :=
        hcont_int.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have he1 : 0 ≤ eps n / 2 := (half_pos (heps_pos n)).le
      have he2 : 0 ≤ 1 / eps n := one_div_nonneg.mpr (heps_pos n).le
      have hfn_nonneg : ∀ y, 0 ≤ (eps n / 2) * (deriv (uSeq n) y) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (uSeq n y) := fun y ↦
        add_nonneg (mul_nonneg he1 (sq_nonneg _))
          (mul_nonneg he2 (inverseStoredEnergy_nonneg hW _))
      rw [ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hfn_nonneg)]
    simp_rw [hres_eq]
    have hmap := Monotone.map_limsup_of_continuousAt
      (F := atTop)
      (f := fun x : ℝ≥0∞ ↦ (x : EReal))
      (a := fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
        ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (uSeq n y))))
      (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
      continuous_coe_ennreal_ereal.continuousAt
    exact hmap ▸ hu_limsup
  · refine ⟨fun _ ↦ H, tendsto_const_nhds, ?_⟩
    have htop : sharpFreeBarEnergy W lam H = ⊤ := by
      rw [sharpFreeBarEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin]
    rw [htop]
    exact le_top

/-! ### Global Minimizers of the Sharp-Interface Functional `I[H]` (`\label{eq9}`) -/

/-- The homogeneous unbroken inverse-stretch field `H ≡ 1` in `L¹(0, 1)`. -/
def oneField : L1Interval 1 :=
  (ContinuousOn.memLp_restrict_of_subset_isCompact continuousOn_const
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1).toLp (fun _ ↦ 1)

/-- Almost-everywhere representative of `oneField` on `(0, 1)`. -/
lemma oneField_ae : (oneField : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1 :=
  MemLp.coeFn_toLp _

/-- Single-end-crack inverse-stretch field `H = 1` on `(0, 1)` and `H = 0` on `(1, λ)`
(Section 3, Figure 3(a) and Figure 4(A)). -/
def rightCrackField (lam : ℝ) (_hlam : 1 < lam) : L1Interval lam :=
  (memLp_one_iff_integrable.mpr <|
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      ((Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by split_ifs <;> simp)).toLp
    (fun y : ℝ ↦ if y < 1 then (1 : ℝ) else 0)

/-- Almost-everywhere representative of `rightCrackField` on `(0, λ)`. -/
lemma rightCrackField_ae (lam : ℝ) (hlam : 1 < lam) :
    (rightCrackField lam hlam : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y : ℝ ↦ if y < 1 then (1 : ℝ) else 0 :=
  MemLp.coeFn_toLp _

/-- Single-end-crack inverse-stretch field `H = 0` on `(0, λ - 1)` and `H = 1` on `(λ - 1, λ)`
(Section 3, Figure 4(B)). -/
def leftCrackField (lam : ℝ) : L1Interval lam :=
  (memLp_one_iff_integrable.mpr <|
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by split_ifs <;> simp)).toLp
    (fun y : ℝ ↦ if lam - 1 < y then (1 : ℝ) else 0)

/-- Almost-everywhere representative of `leftCrackField` on `(0, λ)`. -/
lemma leftCrackField_ae (lam : ℝ) :
    (leftCrackField lam : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y : ℝ ↦ if lam - 1 < y then (1 : ℝ) else 0 :=
  MemLp.coeFn_toLp _

/-- **Minimization of `I[H]` for `λ = 1` (Section 3, lines 470–472)**: `I[H] ≥ 0` for all
`H ∈ L¹(0, 1)`, and `I[H] = 0` if and only if `H = 1` (the unbroken specimen). -/
theorem free_bar_limit_minimizer_eq_one {W : ℝ → ℝ} (hW : IsStoredEnergy W) (H : L1Interval 1) :
    0 ≤ sharpFreeBarEnergy W 1 H ∧
    sharpFreeBarEnergy W 1 oneField = 0 ∧
    (sharpFreeBarEnergy W 1 H = 0 ↔ H = oneField) := by
  classical
  have hCW_pos : 0 < surfaceEnergyConst W := surfaceEnergyConst_pos hW
  have hone_ae : (oneField : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1 := oneField_ae
  have hone_pc : IsPiecewiseConstantOnInterval 1 (oneField : ℝ → ℝ) :=
    ⟨1, ![0, 1], ![1], zero_lt_one,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      rfl, rfl, fun i ↦ by fin_cases i; simpa using hone_ae⟩
  have hone_01 : ∀ᵐ y ∂volume.restrict (Ioo 0 1), (oneField : ℝ → ℝ) y = 0 ∨
      (oneField : ℝ → ℝ) y = 1 := by
    filter_upwards [hone_ae] with y hy; exact Or.inr hy
  have hone_mean : (∫ y in (0 : ℝ)..1, (oneField : ℝ → ℝ) y) = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_congr_ae hone_ae]
    simp [Measure.real]
  have hjump_empty : jumpSet 1 (fun _ : ℝ ↦ (1 : ℝ)) = ∅ := by
    ext y
    simp only [jumpSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h⟩
    exact h 1 zero_lt_one ⟨1, EventuallyEq.rfl⟩
  have hone_jump : jumpCount 1 (oneField : ℝ → ℝ) = 0 := by
    rw [jumpCount_congr_ae hone_ae, jumpCount_def, hjump_empty, Set.ncard_empty]
  have hone_energy : sharpFreeBarEnergy W 1 oneField = 0 := by
    rw [sharpFreeBarEnergy_def]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hone_pc, hone_01, hone_mean⟩ h, hone_jump]
    simp
  refine ⟨?_, hone_energy, ?_⟩
  · rw [sharpFreeBarEnergy_def]
    split_ifs
    · exact EReal.coe_nonneg.mpr (mul_nonneg hCW_pos.le (Nat.cast_nonneg _))
    · exact le_top
  · refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ hone_energy⟩
    rw [sharpFreeBarEnergy_def] at h0
    split_ifs at h0 with hfin
    · obtain ⟨_, h01, hmean⟩ := hfin
      have hmul0 : surfaceEnergyConst W * (jumpCount 1 (H : ℝ → ℝ) : ℝ) = 0 :=
        EReal.coe_eq_zero.mp h0
      have hjump0 : jumpCount 1 (H : ℝ → ℝ) = 0 :=
        Nat.cast_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hCW_pos.ne')
      -- Since `H ∈ {0, 1}` a.e. and `∫_0^1 H = 1`, `H = 1` a.e. on `(0, 1)`.
      have hint_eq1 : (∫ y in Ioo 0 1, (H : ℝ → ℝ) y) = 1 := by
        rwa [intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hmean
      have hint_diff0 : (∫ y in Ioo 0 1, (1 - (H : ℝ → ℝ) y)) = 0 := by
        rw [integral_sub (integrableOn_const (hs := by simp [Real.volume_Ioo]))
          (memLp_one_iff_integrable.mp (Lp.memLp H)), hint_eq1]
        simp [Measure.real]
      have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] fun y ↦ 1 - (H : ℝ → ℝ) y := by
        filter_upwards [h01] with y hy
        rcases hy with hy0 | hy1
        · simp [hy0]
        · simp [hy1]
      have hae_zero : (fun y ↦ 1 - (H : ℝ → ℝ) y) =ᵐ[volume.restrict (Ioo 0 1)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg
          ((integrableOn_const (hs := by simp [Real.volume_Ioo])).sub
            (memLp_one_iff_integrable.mp (Lp.memLp H)))).mp hint_diff0
      refine Lp.ext ?_
      filter_upwards [hae_zero, hone_ae] with y hy1 hy2
      have : (H : ℝ → ℝ) y = 1 := by linarith [show 1 - (H : ℝ → ℝ) y = 0 from hy1]
      rw [this, hy2]
    · exact absurd h0 (by simp)

/-- **Minimization of `I[H]` for `λ > 1` (Section 3, lines 472–547, Figures 3–4)**:
1. Every finite-energy field has `{y ∈ (0, λ) : H(y) = 0}` of measure `λ - 1` and `#D(H) ≥ 1`,
   giving the global lower bound `I[H] ≥ C_{W*}`.
2. Both single-end-crack configurations `rightCrackField` (`1_{(0, 1)}`, Figure 3 / Figure 4(A))
   and `leftCrackField` (`1_{(λ - 1, λ)}`, Figure 4(B)) have `#D = 1` and attain the minimum
   energy `C_{W*}`.
3. Any configuration with `#D(H) ≥ 2` (Figure 4(C)–(F)) satisfies `I[H] ≥ 2 C_{W*}`. -/
theorem free_bar_limit_minimizer_gt_one {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {lam : ℝ} (hlam : 1 < lam) :
    (∀ H : L1Interval lam, sharpFreeBarEnergy W lam H < ⊤ →
      volume {y ∈ Ioo 0 lam | (H : ℝ → ℝ) y = 0} = ENNReal.ofReal (lam - 1) ∧
      1 ≤ jumpCount lam (H : ℝ → ℝ)) ∧
    (∀ H : L1Interval lam,
      ((surfaceEnergyConst W : ℝ) : EReal) ≤ sharpFreeBarEnergy W lam H) ∧
    (jumpCount lam (rightCrackField lam hlam : ℝ → ℝ) = 1 ∧
      sharpFreeBarEnergy W lam (rightCrackField lam hlam) =
        ((surfaceEnergyConst W : ℝ) : EReal)) ∧
    (jumpCount lam (leftCrackField lam : ℝ → ℝ) = 1 ∧
      sharpFreeBarEnergy W lam (leftCrackField lam) =
        ((surfaceEnergyConst W : ℝ) : EReal)) ∧
    (∀ H : L1Interval lam, 2 ≤ jumpCount lam (H : ℝ → ℝ) →
      ((2 * surfaceEnergyConst W : ℝ) : EReal) ≤ sharpFreeBarEnergy W lam H) := by
  classical
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hCW_pos : 0 < surfaceEnergyConst W := surfaceEnergyConst_pos hW
  have hfin_prop : ∀ H : L1Interval lam, sharpFreeBarEnergy W lam H < ⊤ →
      volume {y ∈ Ioo 0 lam | (H : ℝ → ℝ) y = 0} = ENNReal.ofReal (lam - 1) ∧
      1 ≤ jumpCount lam (H : ℝ → ℝ) := by
    intro H hlt
    rw [sharpFreeBarEnergy_def] at hlt
    split_ifs at hlt with hfin
    · obtain ⟨hPC, h01, hmean⟩ := hfin
      obtain ⟨m, t, c, hm, ht, ht0, htm, hc01, hcalt, _, hae_step, hjump_cnt⟩ :=
        exists_alternating_partition_of_pc_zero_one hPC h01
      have hm2 : 2 ≤ m := by
        by_contra hlt_m
        have hm1 : m = 1 := by omega
        subst hm1
        have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
        have hstep_const : stepFun t c =ᵐ[volume.restrict (Ioo 0 lam)] fun _ ↦ c 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          refine stepFun_eq_of_mem_Ioo ht c 0 ?_
          rw [Fin.castSucc_zero, ht0, hlast, htm]
          exact hy
        have hint_c0 : (∫ y in (0 : ℝ)..lam, (H : ℝ → ℝ) y) = c 0 * lam := by
          rw [intervalIntegral.integral_of_le hlam0.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            integral_congr_ae (hae_step.trans hstep_const),
            setIntegral_const, smul_eq_mul, Measure.real,
            Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hlam0.le]
          ring
        rw [hmean] at hint_c0
        rcases hc01 0 with h0 | h1
        · rw [h0, zero_mul] at hint_c0; linarith
        · rw [h1, one_mul] at hint_c0; linarith
      have hjump_ge1 : 1 ≤ jumpCount lam (H : ℝ → ℝ) := by omega
      -- Compute `volume {y ∈ Ioo 0 lam | H y = 0} = ENNReal.ofReal (lam - 1)`.
      have hint_Ioo : (∫ y in Ioo 0 lam, (H : ℝ → ℝ) y) = 1 := by
        rwa [intervalIntegral.integral_of_le hlam0.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hmean
      let S1 : Set ℝ := {y ∈ Ioo 0 lam | (H : ℝ → ℝ) y = 1}
      let S0 : Set ℝ := {y ∈ Ioo 0 lam | (H : ℝ → ℝ) y = 0}
      have hS1_meas : MeasurableSet S1 :=
        measurableSet_Ioo.inter
          ((Lp.stronglyMeasurable H).measurableSet_eq_fun stronglyMeasurable_const)
      have hS0_meas : MeasurableSet S0 :=
        measurableSet_Ioo.inter
          ((Lp.stronglyMeasurable H).measurableSet_eq_fun stronglyMeasurable_const)
      have hae_ind :
          (H : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] S1.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, h01] with y hy hy01
        rcases hy01 with h0 | h1
        · have hnot : y ∉ S1 := fun h ↦ by linarith [h.2]
          rw [Set.indicator_of_notMem hnot, h0]
        · have hmem : y ∈ S1 := ⟨hy, h1⟩
          rw [Set.indicator_of_mem hmem, h1]
      have hvol_S1 : volume S1 = ENNReal.ofReal 1 := by
        have hint_ind : (∫ y in Ioo 0 lam, S1.indicator (fun _ ↦ (1 : ℝ)) y) = 1 := by
          rw [← integral_congr_ae hae_ind]; exact hint_Ioo
        rw [integral_indicator hS1_meas, Measure.restrict_restrict hS1_meas,
          Set.inter_eq_left.mpr (fun _ (h : _ ∈ S1) ↦ h.1), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real] at hint_ind
        have hfin_S1 : volume S1 ≠ ⊤ :=
          ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (fun _ (h : _ ∈ S1) ↦ h.1))
        rw [← ENNReal.ofReal_toReal hfin_S1, hint_ind]
      have hunion_ae : Ioo 0 lam =ᵐ[volume] (S0 ∪ S1 : Set ℝ) := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hsub : Ioo 0 lam \ (S0 ∪ S1) ⊆
              {a | 0 < a ∧ a < lam ∧ ¬(H : ℝ → ℝ) a = 0 ∧ ¬(H : ℝ → ℝ) a = 1} := by
            intro y hy
            refine ⟨hy.1.1, hy.1.2, fun h0 ↦ hy.2 (Or.inl ⟨hy.1, h0⟩),
              fun h1 ↦ hy.2 (Or.inr ⟨hy.1, h1⟩)⟩
          rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h01
          exact le_antisymm
            ((measure_mono hsub).trans (by simpa [and_assoc, not_or] using h01)) bot_le
        · have hemp : (S0 ∪ S1) \ Ioo 0 lam = ∅ := by
            ext y
            simp only [S0, S1, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false]
            tauto
          simp [hemp]
      have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun y h0 h1 ↦ by linarith [h0.2, h1.2]
      have hvol_sum : volume (Ioo 0 lam) = volume S0 + volume S1 := by
        rw [measure_congr hunion_ae, measure_union hdisj hS1_meas]
      rw [Real.volume_Ioo, sub_zero, hvol_S1] at hvol_sum
      have hS0_eq : volume S0 = ENNReal.ofReal (lam - 1) := by
        have h1 : ENNReal.ofReal lam = ENNReal.ofReal (lam - 1) + ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_add (by linarith) zero_le_one]
          ring_nf
        have h2 : ENNReal.ofReal 1 + volume S0 = ENNReal.ofReal 1 + ENNReal.ofReal (lam - 1) := by
          calc ENNReal.ofReal 1 + volume S0 = volume S0 + ENNReal.ofReal 1 := add_comm _ _
            _ = ENNReal.ofReal lam := hvol_sum.symm
            _ = ENNReal.ofReal (lam - 1) + ENNReal.ofReal 1 := h1
            _ = ENNReal.ofReal 1 + ENNReal.ofReal (lam - 1) := add_comm _ _
        exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp h2
      exact ⟨hS0_eq, hjump_ge1⟩
    · exact absurd hlt (lt_irrefl _)
  -- Helper to evaluate `jumpCount` and `sharpFreeBarEnergy` on a 2-cell step function.
  have htwo_cell : ∀ (H : L1Interval lam) (bp : ℝ) (c0 c1 : ℝ),
      0 < bp → bp < lam → (c0 = 0 ∨ c0 = 1) → (c1 = 0 ∨ c1 = 1) → c0 ≠ c1 →
      c0 * bp + c1 * (lam - bp) = 1 →
      ((H : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ if y < bp then c0 else c1) →
      jumpCount lam (H : ℝ → ℝ) = 1 ∧
        sharpFreeBarEnergy W lam H = ((surfaceEnergyConst W : ℝ) : EReal) := by
    intro H bp c0 c1 hbp0 hbplam hc0 hc1 hne hmean_c hae_H
    let t2 : Fin 3 → ℝ := ![0, bp, lam]
    let c2 : Fin 2 → ℝ := ![c0, c1]
    have ht2 : StrictMono t2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [t2]
    have hu2 : ∀ i : Fin 2, (H : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (t2 i.castSucc) (t2 i.succ))]
        fun _ ↦ c2 i := by
      intro i; fin_cases i
      · have hsub : Ioo (t2 (0 : Fin 2).castSucc) (t2 (0 : Fin 2).succ) ⊆ Ioo 0 lam := by
          intro x hx; dsimp [t2] at hx; exact ⟨hx.1, hx.2.trans hbplam⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_H,
          ae_restrict_mem measurableSet_Ioo] with y hy hyI
        dsimp [t2] at hyI
        rw [hy, ite_eq_left_iff.mpr fun h ↦ absurd hyI.2 h]; rfl
      · have hsub : Ioo (t2 (1 : Fin 2).castSucc) (t2 (1 : Fin 2).succ) ⊆ Ioo 0 lam := by
          intro x hx; dsimp [t2] at hx; exact ⟨hbp0.trans hx.1, hx.2⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_H,
          ae_restrict_mem measurableSet_Ioo] with y hy hyI
        dsimp [t2] at hyI
        rw [hy, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hyI.1.le)]; rfl
    have hPC : IsPiecewiseConstantOnInterval lam (H : ℝ → ℝ) :=
      ⟨2, t2, c2, by norm_num, ht2, rfl, rfl, hu2⟩
    have h01 : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), (H : ℝ → ℝ) y = 0 ∨ (H : ℝ → ℝ) y = 1 := by
      filter_upwards [hae_H] with y hy
      rw [hy]; split_ifs <;> assumption
    have hmean : (∫ y in (0 : ℝ)..lam, (H : ℝ → ℝ) y) = 1 := by
      rw [intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_congr_ae hae_H,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlam0.le]
      have hint_ite : ∀ a b : ℝ,
          IntervalIntegrable (fun y : ℝ ↦ if y < bp then c0 else c1) volume a b := by
        intro a b
        rw [intervalIntegrable_iff]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs]; split_ifs
        · rcases hc0 with h | h <;> simp [h]
        · rcases hc1 with h | h <;> simp [h]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hint_ite 0 bp) (hint_ite bp lam)
      have hleft : (∫ y in (0 : ℝ)..bp, if y < bp then c0 else c1) = c0 * bp := by
        rw [intervalIntegral.integral_of_le hbp0.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hae : (fun y : ℝ ↦ if y < bp then c0 else c1) =ᵐ[volume.restrict (Ioo 0 bp)]
            fun _ ↦ c0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hbp0.le]
        ring
      have hright : (∫ y in bp..lam, if y < bp then c0 else c1) = c1 * (lam - bp) := by
        rw [intervalIntegral.integral_of_le hbplam.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hae : (fun y : ℝ ↦ if y < bp then c0 else c1) =ᵐ[volume.restrict (Ioo bp lam)]
            fun _ ↦ c1 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.1.le)]
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hbplam.le)]
        ring
      linarith
    have hjump_set : jumpSet lam (H : ℝ → ℝ) = {bp} := by
      refine Subset.antisymm ?_ ?_
      · refine (jumpSet_subset_interior_breakpoints ht2 rfl rfl hu2).trans ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i; simp [t2]
      · rw [Set.singleton_subset_iff]
        exact mem_jumpSet_of_adjacent_ne ht2 rfl rfl hu2 0 hne
    have hjump1 : jumpCount lam (H : ℝ → ℝ) = 1 := by
      rw [jumpCount_def, hjump_set, Set.ncard_singleton]
    refine ⟨hjump1, ?_⟩
    rw [sharpFreeBarEnergy_def]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hPC, h01, hmean⟩ h, hjump1]
    simp
  refine ⟨hfin_prop, ?_, ?_, ?_, ?_⟩
  · intro H
    by_cases hlt : sharpFreeBarEnergy W lam H < ⊤
    · obtain ⟨_, hjump1⟩ := hfin_prop H hlt
      rw [sharpFreeBarEnergy_def] at hlt ⊢
      split_ifs at hlt ⊢ with hfin
      · exact EReal.coe_le_coe_iff.mpr (by
          have h1 : (1 : ℝ) ≤ (jumpCount lam (H : ℝ → ℝ) : ℝ) := Nat.one_le_cast.mpr hjump1
          nlinarith [hCW_pos])
      · exact le_top
    · rw [not_lt, top_le_iff] at hlt
      rw [hlt]; exact le_top
  · refine htwo_cell (rightCrackField lam hlam) 1 1 0 zero_lt_one hlam
      (Or.inr rfl) (Or.inl rfl) one_ne_zero (by ring) (rightCrackField_ae lam hlam)
  · refine htwo_cell (leftCrackField lam) (lam - 1) 0 1 (sub_pos.mpr hlam) (by linarith)
      (Or.inl rfl) (Or.inr rfl) zero_ne_one (by ring) ?_
    have hae_l := leftCrackField_ae lam
    have hne_pt : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ≠ lam - 1 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [hae_l, hne_pt] with y hy hne_y
    rw [hy]; split_ifs with h1 h2 h3
    · linarith
    · rfl
    · rfl
    · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h3)) hne_y
  · intro H hjump2
    rw [sharpFreeBarEnergy_def]
    split_ifs
    · exact EReal.coe_le_coe_iff.mpr (by
        have h2 : (2 : ℝ) ≤ (jumpCount lam (H : ℝ → ℝ) : ℝ) := Nat.ofNat_le_cast.mpr hjump2
        nlinarith [hCW_pos])
    · exact le_top

end Papers.arxiv_2403_00838
