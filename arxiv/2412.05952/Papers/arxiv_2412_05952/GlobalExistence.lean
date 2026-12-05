module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.ExistenceProof

import Papers.arxiv_2412_05952.Asymptotics
import PaperLib.Analysis.Variational.HilbertCurveCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Global Energetic Existence (Claim 8 of Theorem `main_theorem_prox_reg`, `arXiv:2412.05952`)

Proves global existence of a `ρ`-energetic solution on `[0, ∞)` and local absolute continuity
of `t ↦ (objFun φ₁ φ₂ (x t)).toReal` under `StandingAssumptions`, `ρ`-lower-definiteness of `DF`,
and linear lower growth on `Ω` (`exists_global_energetic_of_standing`), together with reusable
piecewise-gluing helpers (`memLp_piecewise_aux`, `isAbsCont_piecewise_aux`).
-/

public section

open Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section GlobalExistenceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma extSol_energy_antitone_aux {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {ρ : ℝ} {e : ExtSol E}
    (he : e ∈ extSolSet φ₁ φ₂ F Ω x₀ ρ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : (t : EReal) < e.tau) :
    ρ * ∫ r in s..t, ‖deriv e.x r‖ ^ 2 ≤
      (objFun φ₁ φ₂ (e.x s)).toReal - (objFun φ₁ φ₂ (e.x t)).toReal := by
  have hmem := mem_extSolSet_iff.1 he
  have hs_lt : (s : EReal) < e.tau := (EReal.coe_le_coe_iff.2 hst).trans_lt ht
  have hs_fin := hmem.2.2.2.2.1 s hs hs_lt
  have ht_fin := hmem.2.2.2.2.1 t (hs.trans hst) ht
  have hd := hmem.2.2.2.2.2.2.2.2.2 s t hs hst ht
  rw [← EReal.coe_toReal ht_fin.2 ht_fin.1, ← EReal.coe_toReal hs_fin.2 hs_fin.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
  linarith

private lemma extSol_obj_le_init_aux {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {ρ : ℝ} {e : ExtSol E}
    (hρ : 0 < ρ) (he : e ∈ extSolSet φ₁ φ₂ F Ω x₀ ρ)
    {t : ℝ} (ht : 0 ≤ t) (ht_lt : (t : EReal) < e.tau) :
    objFun φ₁ φ₂ (e.x t) ≤ objFun φ₁ φ₂ x₀ := by
  have hmem := mem_extSolSet_iff.1 he
  have h0 := hmem.2.2.2.2.2.2.2.2.2 0 t le_rfl ht ht_lt
  rw [hmem.2.2.1] at h0
  have hnn : 0 ≤ ρ * ∫ r in (0 : ℝ)..t, ‖deriv e.x r‖ ^ 2 :=
    mul_nonneg hρ.le (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
  exact (le_add_of_nonneg_left (EReal.coe_nonneg.2 hnn)).trans h0

omit [InnerProductSpace ℝ E] in
/-- Glues two `L²` functions along `[a, τ]` and `[0, b - τ]` into an `L²` function on `[a, b]`. -/
lemma memLp_piecewise_aux {F : Type*} [NormedAddCommGroup F]
    {a τ b : ℝ} {f g f' : ℝ → F}
    (hf : MemLp f 2 (volume.restrict (Icc a τ)))
    (hg : MemLp g 2 (volume.restrict (Icc 0 (b - τ))))
    (hl : ∀ t ∈ Ico a τ, f' t = f t)
    (hr : ∀ t ∈ Icc τ b, f' t = g (t - τ)) :
    MemLp f' 2 (volume.restrict (Icc a b)) := by
  have hg_shift : MemLp (fun t ↦ g (t - τ)) 2 (volume.restrict (Icc τ b)) := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - τ)
        (volume.restrict ((fun t : ℝ ↦ t - τ) ⁻¹' Icc 0 (b - τ)))
        (volume.restrict (Icc 0 (b - τ))) :=
      (measurePreserving_sub_right volume τ).restrict_preimage measurableSet_Icc
    have hpre : (fun t : ℝ ↦ t - τ) ⁻¹' Icc 0 (b - τ) = Icc τ b := by
      ext t; simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hmp
    exact hg.comp_measurePreserving hmp
  have h_sum : MemLp f' 2 (volume.restrict (Ico a τ) + volume.restrict (Icc τ b)) := by
    have hf1 : MemLp f' 2 (volume.restrict (Ico a τ)) :=
      (hf.mono_measure (Measure.restrict_mono Ico_subset_Icc_self le_rfl)).ae_eq
        (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ (hl t ht).symm)
    have hg1 : MemLp f' 2 (volume.restrict (Icc τ b)) :=
      hg_shift.ae_eq (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hr t ht).symm)
    exact hf1.add_measure hg1
  have hsub : Icc a b ⊆ Ico a τ ∪ Icc τ b := fun t ht ↦ by
    rcases lt_or_ge t τ with hlt | hge
    · exact Or.inl ⟨ht.1, hlt⟩
    · exact Or.inr ⟨hge, ht.2⟩
  exact h_sum.mono_measure ((Measure.restrict_mono hsub le_rfl).trans
    (Measure.restrict_union_le (Ico a τ) (Icc τ b)))

omit [InnerProductSpace ℝ E] in
private lemma memLp_Icc_of_exhaustion_sq_le {F : Type*} [NormedAddCommGroup F]
    {a τ C : ℝ} (haτ : a < τ) {u : ℝ → F}
    (hu_lp : ∀ b ∈ Ico a τ, MemLp u 2 (volume.restrict (Icc a b)))
    (hu_bd : ∀ b ∈ Ico a τ, ∫ r in a..b, ‖u r‖ ^ 2 ≤ C) :
    MemLp u 2 (volume.restrict (Icc a τ)) := by
  let seq : ℕ → ℝ := fun n ↦ a + (τ - a) * (1 - 1 / ((n : ℝ) + 2))
  have hτa : 0 < τ - a := sub_pos.2 haτ
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico a τ := fun n ↦ by
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one h2).2 (by linarith)
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.2 h2
    dsimp [seq]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hτa.le (by linarith)), by nlinarith⟩
  have hseq_lim : Tendsto seq atTop (𝓝 τ) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine h'.congr fun n ↦ by simp [Nat.cast_add]; ring
    have h1 : Tendsto (fun n : ℕ ↦ a + (τ - a) * (1 - 1 / ((n : ℝ) + 2))) atTop
        (𝓝 (a + (τ - a) * (1 - 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub h0))
    simpa [seq] using h1
  have hIoo_u : Ioo a τ = ⋃ n : ℕ, Ioo a (seq n) := by
    ext t; simp only [mem_Ioo, mem_iUnion]
    refine ⟨fun ⟨ht1, ht2⟩ ↦ ?_, fun ⟨n, ht1, ht2⟩ ↦ ⟨ht1, ht2.trans (hseq_mem n).2⟩⟩
    obtain ⟨n, hn⟩ := (hseq_lim.eventually (Ioi_mem_nhds ht2)).exists
    exact ⟨n, ht1, hn⟩
  have haes : AEStronglyMeasurable u (volume.restrict (Icc a τ)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, hIoo_u, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hu_lp (seq n) (hseq_mem n)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hint_sq : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioc a τ) volume := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := max C 0) (fun n ↦ ?_)
      tendsto_const_nhds hseq_lim (Eventually.of_forall fun n ↦ ?_)
    · exact ((hu_lp (seq n) (hseq_mem n)).integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun _ ↦ by simp) |>.mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · have h1 := (hu_bd (seq n) (hseq_mem n)).trans (le_max_left C 0)
      rw [intervalIntegral.integral_of_le (hseq_mem n).1] at h1
      calc ∫ x in Ioc a (seq n), ‖‖u x‖ ^ 2‖
          = ∫ x in Ioc a (seq n), ‖u x‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ Real.norm_of_nonneg (sq_nonneg _)
        _ ≤ max C 0 := h1
  have hmem_ioc : MemLp u 2 (volume.restrict (Ioc a τ)) := by
    have haes_ioc := haes.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) haes_ioc]
    have heq : (∫⁻ x in Ioc a τ, ‖u x‖ₑ ^ (2 : ENNReal).toReal) =
        ∫⁻ x in Ioc a τ, ENNReal.ofReal (‖u x‖ ^ 2) :=
      lintegral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, eNorm_eq_nnNorm,
          ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_pow (norm_nonneg _)])
    exact heq ▸ hint_sq.lintegral_lt_top
  exact hmem_ioc.mono_measure (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc])

omit [InnerProductSpace ℝ E] in
private lemma isAbsCont_of_exhaustion_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a τ : ℝ} (haτ : a < τ) {x : ℝ → F} {C : ℝ}
    (hx_ac : ∀ b ∈ Ico a τ, ODE.IsAbsolutelyContinuousOn x a b)
    (hx_lp : ∀ b ∈ Ico a τ, MemLp (deriv x) 2 (volume.restrict (Icc a b)))
    (hx_bd : ∀ b ∈ Ico a τ, ∫ r in a..b, ‖deriv x r‖ ^ 2 ≤ C)
    (htend : Tendsto x (𝓝[<] τ) (𝓝 (x τ))) :
    ODE.IsAbsolutelyContinuousOn x a τ := by
  have hmem_lp := memLp_Icc_of_exhaustion_sq_le haτ hx_lp hx_bd
  have : Fact (volume (Icc a τ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hint_all : IntervalIntegrable (deriv x) volume a τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haτ.le).2 <|
      (hmem_lp.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine ⟨deriv x, hint_all, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) (b := t)
      (f := deriv x) (μ := volume)
      (by rw [uIcc_of_le haτ.le]; exact hmem_lp.integrable (by norm_num))
    rw [uIcc_of_le haτ.le] at hprim
    have htend_rhs : Tendsto (fun s ↦ x a + ∫ r in a..s, deriv x r) (𝓝[<] t)
        (𝓝 (x a + ∫ r in a..t, deriv x r)) := by
      refine tendsto_const_nhds.add ((hprim t ⟨haτ.le, le_rfl⟩).tendsto.mono_left ?_)
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT haτ)
        fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
    refine tendsto_nhds_unique htend (htend_rhs.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT haτ] with s hs
    have hsub := (hx_ac s ⟨hs.1.le, hs.2⟩).integral_deriv_eq_sub hs.1.le
    rw [hsub, add_sub_cancel]
  · have hsub := (hx_ac t ⟨ht.1, hlt⟩).integral_deriv_eq_sub ht.1
    rw [hsub, add_sub_cancel]

omit [InnerProductSpace ℝ E] in
/-- Glues two absolutely continuous curves along `[a, τ]` and `[0, b - τ]` matching at `τ`. -/
lemma isAbsCont_piecewise_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a τ b : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b) {x x₁ x₂ : ℝ → F}
    (h1 : ODE.IsAbsolutelyContinuousOn x₁ a τ)
    (h2 : ODE.IsAbsolutelyContinuousOn x₂ 0 (b - τ))
    (hmatch : x₂ 0 = x₁ τ)
    (hl : ∀ t ∈ Ico a τ, x t = x₁ t)
    (hr : ∀ t ∈ Icc τ b, x t = x₂ (t - τ)) :
    ODE.IsAbsolutelyContinuousOn x a b := by
  obtain ⟨u₁, hu₁_int, hu₁_rep⟩ := h1
  obtain ⟨u₂, hu₂_int, hu₂_rep⟩ := h2
  let u : ℝ → F := fun t ↦ if t < τ then u₁ t else u₂ (t - τ)
  have hu_l : ∀ {c : ℝ}, a ≤ c → c ≤ τ → ∀ᵐ t ∂(volume.restrict (uIoc a c)), u t = u₁ t :=
    fun hac hcτ ↦ by
      rw [uIoc_of_le hac, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ite_eq_left_iff.mpr fun h ↦ absurd (ht.2.trans_le hcτ) h
  have hi_l : IntervalIntegrable u volume a τ :=
    hu₁_int.congr_ae ((hu_l haτ le_rfl).mono fun _ h ↦ h.symm)
  have hi_r : IntervalIntegrable u volume τ b := by
    have hshift : IntervalIntegrable (fun t ↦ u₂ (t - τ)) volume τ b := by
      simpa [sub_self] using hu₂_int.comp_sub_right τ
    refine hshift.congr_ae ?_
    rw [uIoc_of_le hτb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht.1.le)).symm
  refine ⟨u, hi_l.trans hi_r, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le haτ with rfl | haτ_lt
  · have h_r : ∫ s in a..t, u s = ∫ s in a..t, u₂ (s - a) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hs.1.le))
    rw [hr t ⟨ht.1, ht.2⟩, hr a ⟨le_rfl, hτb⟩, sub_self, h_r,
      intervalIntegral.integral_comp_sub_right u₂ a, sub_self]
    exact hu₂_rep (t - a) ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have hx_a : x a = x₁ a := hl a ⟨le_rfl, haτ_lt⟩
  rcases lt_or_ge t τ with hlt | hge
  · rw [hl t ⟨ht.1, hlt⟩, hx_a,
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
        (hu_l ht.1 hlt.le))]
    exact hu₁_rep t ⟨ht.1, hlt.le⟩
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_l (hi_r.mono_set (by
      rw [uIcc_of_le hge, uIcc_of_le hτb]; exact Icc_subset_Icc_right ht.2))
    have hint_l : ∫ s in a..τ, u s = x₁ τ - x₁ a := by
      rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
        (hu_l haτ le_rfl)), hu₁_rep τ ⟨haτ, le_rfl⟩]; abel
    have hcongr : ∫ s in τ..t, u s = ∫ s in τ..t, u₂ (s - τ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le hge] at hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hs.1.le))
    have hint_r : ∫ s in τ..t, u s = x₂ (t - τ) - x₁ τ := by
      rw [hcongr, intervalIntegral.integral_comp_sub_right u₂ τ, sub_self,
        hu₂_rep (t - τ) ⟨sub_nonneg.2 hge, by linarith [ht.2]⟩, hmatch]; abel
    rw [hr t ⟨hge, ht.2⟩, hx_a, ← hsplit, hint_l, hint_r]; abel

private lemma tendsto_objFun_left_of_plr_L2_aux
    {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {Ω : Set E} {x₀ : E} {ρ τ E_sup : ℝ}
    {e : ExtSol E} (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (he : e ∈ extSolSet φ₁ φ₂ F Ω x₀ ρ)
    (htau_coe : (τ : EReal) = e.tau) (hτ_pos : 0 < τ) (hEsup_nn : 0 ≤ E_sup)
    {xHat : E} (hxHat_Ω : xHat ∈ Ω) (hxHat_top : objFun φ₁ φ₂ xHat ≠ ⊤)
    (hx_dist_xHat : ∀ t ∈ Ico (0 : ℝ) τ, ‖e.x t - xHat‖ ≤ Real.sqrt E_sup * Real.sqrt (τ - t))
    (hx_tend_left : Tendsto e.x (𝓝[<] τ) (𝓝 xHat))
    (he_v_lp_τ : MemLp e.v 2 (volume.restrict (Icc 0 τ)))
    {seq_t : ℕ → ℝ} (hseq_ico : ∀ n, seq_t n ∈ Ico (0 : ℝ) τ)
    (hseq_lim : Tendsto seq_t atTop (𝓝 τ))
    {V_L : ℝ → ℝ}
    (hVL_eq : ∀ t < τ, V_L t = (objFun φ₁ φ₂ (e.x t)).toReal)
    (hVL_tau : V_L τ = (objFun φ₁ φ₂ xHat).toReal)
    (hVL_anti : AntitoneOn V_L (Icc 0 τ)) :
    Tendsto V_L (𝓝[<] τ) (𝓝 (V_L τ)) := by
  have hmem := mem_extSolSet_iff.1 he
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨c, hplrAt⟩ := isPlrAt_iff.1 ((isPlrOn_iff.1 hstand.plr₁) xHat hxHat_Ω)
  obtain ⟨hc, r_p, hr_p, _, _, hplrB⟩ := isPlrAtWith_iff.1 hplrAt
  have hφ₂_cont : ContinuousAt φ₂ xHat := by
    obtain ⟨_, U, hU, hLip⟩ := isLocallyLipschitzOn_iff.1 hstand.lip₂ xHat hxHat_Ω
    exact hLip.continuousOn.continuousAt hU
  have hev_xy : ∀ᶠ t in 𝓝[<] τ,
      e.x t ∈ ball xHat r_p ∧ |φ₂ (e.x t) - φ₂ xHat| < eps / 2 :=
    (hx_tend_left.eventually (ball_mem_nhds xHat hr_p)).and
      ((hφ₂_cont.tendsto.comp hx_tend_left).eventually
        (Metric.ball_mem_nhds (φ₂ xHat) (half_pos heps)))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.1 hev_xy
  set a₁ : ℝ := τ - δ₁
  have ha₁_lt : a₁ < τ := by dsimp [a₁]; linarith
  have ha₁ : ∀ t ∈ Ioo a₁ τ,
      e.x t ∈ ball xHat r_p ∧ |φ₂ (e.x t) - φ₂ xHat| < eps / 2 := fun t ht ↦ by
    refine hδ₁_sub ⟨?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht.2)]
    dsimp [a₁] at ht
    linarith [ht.1]
  set r_aux : ℝ := (eps / 4) / (Real.sqrt E_sup + c * E_sup + 1)
  have hr_aux_pos : 0 < r_aux := by positivity
  have hv_sq_int_τ : Integrable (fun t ↦ ‖e.v t‖ ^ 2) (volume.restrict (Ioc 0 τ)) :=
    ((he_v_lp_τ.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun _ ↦ by simp)).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have h_int_tend : Tendsto (fun n : ℕ ↦ ∫ t in Ioc (seq_t n) τ, ‖e.v t‖ ^ 2) atTop (𝓝 0) := by
    have heq_ind : ∀ n,
        ∫ t in Ioc (seq_t n) τ, ‖e.v t‖ ^ 2 =
          ∫ t in Ioc 0 τ, (Ioc (seq_t n) τ).indicator (fun r ↦ ‖e.v r‖ ^ 2) t := fun n ↦ by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_left (hseq_ico n).1)]
    simp_rw [heq_ind]
    have hlim0 : Tendsto (fun n : ℕ ↦
        ∫ t in Ioc 0 τ, (Ioc (seq_t n) τ).indicator (fun r ↦ ‖e.v r‖ ^ 2) t)
        atTop (𝓝 (∫ _ in Ioc 0 τ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun t ↦ ‖e.v t‖ ^ 2) ?_ ?_ hv_sq_int_τ ?_
      · exact Eventually.of_forall fun n ↦
          hv_sq_int_τ.aestronglyMeasurable.indicator measurableSet_Ioc
      · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
          exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) t
      · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hseq_lim.eventually (Ioi_mem_nhds ht.2)] with n hn
        rw [indicator_of_notMem (show t ∉ Ioc (seq_t n) τ from fun h ↦ absurd h.1 (not_lt.2 hn.le))]
    simpa only [integral_zero] using hlim0
  have hev_n : ∀ᶠ n in atTop,
      seq_t n > max 0 a₁ ∧
      τ - seq_t n ≤ 1 ∧
      c * E_sup * (τ - seq_t n) < eps / 4 ∧
      ∫ t in Ioc (seq_t n) τ, ‖e.v t‖ ^ 2 < r_aux ^ 2 := by
    have hδ_tend : Tendsto (fun n : ℕ ↦ τ - seq_t n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := τ)).sub hseq_lim
    have hc_tend : Tendsto (fun n : ℕ ↦ c * E_sup * (τ - seq_t n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := c * E_sup)).mul hδ_tend
    exact (hseq_lim.eventually (Ioi_mem_nhds (max_lt hτ_pos ha₁_lt))).and
      ((hδ_tend.eventually (Iic_mem_nhds zero_lt_one)).and
      ((hc_tend.eventually (Iio_mem_nhds (by positivity : 0 < eps / 4))).and
      (h_int_tend.eventually (Iio_mem_nhds (sq_pos_of_pos hr_aux_pos)))))
  obtain ⟨N, hN_gt, hN_le1, hN_c, hN_int⟩ := hev_n.exists
  set sN : ℝ := seq_t N
  set δN : ℝ := τ - sN
  have hδN_pos : 0 < δN := sub_pos.2 (hseq_ico N).2
  have h_sub_N : ∀ᵐ t ∂(volume.restrict (Ioc sN τ)),
      t < τ ∧ e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) := by
    have hae_v_tau : ∀ᵐ t ∂(volume.restrict (Ico 0 τ)),
        e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) := by
      have hIco_u : Ico (0 : ℝ) τ = ⋃ m : ℕ, Icc (0 : ℝ) (seq_t m) := by
        ext t; simp only [mem_Ico, mem_iUnion, mem_Icc]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨m, h1, h2⟩ ↦ ⟨h1, h2.trans_lt (hseq_ico m).2⟩⟩
        obtain ⟨m, hm⟩ := (hseq_lim.eventually (Ioi_mem_nhds h2)).exists
        exact ⟨m, h1, hm.le⟩
      rw [hIco_u, ae_restrict_iUnion_iff]
      intro m
      exact (hmem.2.2.2.2.2.2.2.1 (seq_t m) (hseq_ico m).1
        (htau_coe ▸ EReal.coe_lt_coe_iff.2 (hseq_ico m).2)).mono fun _ h ↦ h.1
    have hae_v_ioc : ∀ᵐ t ∂(volume.restrict (Ioc sN τ)),
        e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left (hseq_ico N).1)) hae_v_tau
    have hae_lt : ∀ᵐ t ∂(volume.restrict (Ioc sN τ)), t < τ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ h.2
    exact hae_lt.and hae_v_ioc
  have h_exists_t : ∃ t ∈ Ioo sN τ,
      e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) ∧
      ‖e.v t‖ * Real.sqrt δN < r_aux := by
    by_contra! hnot
    have h_ae_ge : ∀ᵐ t ∂(volume.restrict (Ioc sN τ)),
        r_aux ≤ (δN / (2 * r_aux)) * ‖e.v t‖ ^ 2 + r_aux / 2 := by
      filter_upwards [h_sub_N, ae_restrict_mem measurableSet_Ioc] with t ⟨ht_lt, ht_sub⟩ ht_mem
      have ht_ioo : t ∈ Ioo sN τ := ⟨ht_mem.1, ht_lt⟩
      have h1 : r_aux ≤ ‖e.v t‖ * Real.sqrt δN := hnot t ht_ioo ht_sub
      have h2 : 2 * (‖e.v t‖ * Real.sqrt δN) ≤
          (δN / r_aux) * ‖e.v t‖ ^ 2 + r_aux := by
        have hsq : 0 ≤ (‖e.v t‖ * Real.sqrt (δN / r_aux) - Real.sqrt r_aux) ^ 2 := sq_nonneg _
        have hrw : (‖e.v t‖ * Real.sqrt (δN / r_aux) - Real.sqrt r_aux) ^ 2 =
            (δN / r_aux) * ‖e.v t‖ ^ 2 - 2 * (‖e.v t‖ * Real.sqrt δN) + r_aux := by
          have ha : (Real.sqrt (δN / r_aux)) ^ 2 = δN / r_aux :=
            Real.sq_sqrt (div_nonneg hδN_pos.le hr_aux_pos.le)
          have hb : (Real.sqrt r_aux) ^ 2 = r_aux := Real.sq_sqrt hr_aux_pos.le
          have hab : Real.sqrt (δN / r_aux) * Real.sqrt r_aux = Real.sqrt δN := by
            rw [← Real.sqrt_mul (div_nonneg hδN_pos.le hr_aux_pos.le),
              div_mul_cancel₀ _ hr_aux_pos.ne']
          calc (‖e.v t‖ * Real.sqrt (δN / r_aux) - Real.sqrt r_aux) ^ 2
              = ‖e.v t‖ ^ 2 * (Real.sqrt (δN / r_aux)) ^ 2 -
                2 * ‖e.v t‖ * (Real.sqrt (δN / r_aux) * Real.sqrt r_aux) +
                (Real.sqrt r_aux) ^ 2 := by ring
            _ = (δN / r_aux) * ‖e.v t‖ ^ 2 - 2 * (‖e.v t‖ * Real.sqrt δN) + r_aux := by
                rw [ha, hb, hab]; ring
        linarith
      have h3 : (δN / r_aux * ‖e.v t‖ ^ 2 + r_aux) / 2 =
          (δN / (2 * r_aux)) * ‖e.v t‖ ^ 2 + r_aux / 2 := by ring
      linarith
    have hv_sq_ioc : IntervalIntegrable (fun t ↦ ‖e.v t‖ ^ 2) volume sN τ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hseq_ico N).2.le).2
        (hv_sq_int_τ.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left (hseq_ico N).1)
          le_rfl))
    have hrhs_ioc : IntervalIntegrable
        (fun t ↦ (δN / (2 * r_aux)) * ‖e.v t‖ ^ 2 + r_aux / 2) volume sN τ :=
      (hv_sq_ioc.const_mul _).add intervalIntegrable_const
    have hconst_ioc : IntervalIntegrable (fun _ ↦ r_aux) volume sN τ := intervalIntegrable_const
    have hint_ge := setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hseq_ico N).2.le).1 hconst_ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hseq_ico N).2.le).1 hrhs_ioc)
      h_ae_ge
    rw [← intervalIntegral.integral_of_le (hseq_ico N).2.le,
      ← intervalIntegral.integral_of_le (hseq_ico N).2.le,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hv_sq_ioc.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_of_le (hseq_ico N).2.le] at hint_ge
    have hlt_rhs : (δN / (2 * r_aux)) * (∫ t in Ioc sN τ, ‖e.v t‖ ^ 2) <
        (δN / (2 * r_aux)) * r_aux ^ 2 :=
      mul_lt_mul_of_pos_left hN_int (by positivity)
    have heq_simp : (δN / (2 * r_aux)) * r_aux ^ 2 = δN * (r_aux / 2) := by
      field_simp [hr_aux_pos.ne']
    have hrhs_lt : (δN / (2 * r_aux)) * (∫ t in Ioc sN τ, ‖e.v t‖ ^ 2) +
        (τ - sN) * (r_aux / 2) < (τ - sN) * r_aux := by
      change _ + δN * (r_aux / 2) < δN * r_aux
      linarith
    linarith
  obtain ⟨t₀, ht₀_mem, ht₀_sub, ht₀_bd⟩ := h_exists_t
  have ht₀_a₁ : t₀ ∈ Ioo a₁ τ := ⟨lt_trans (lt_of_le_of_lt (le_max_right 0 a₁) hN_gt)
    ht₀_mem.1, ht₀_mem.2⟩
  have ht₀_nn : 0 ≤ t₀ := (le_trans (le_max_left 0 a₁) hN_gt.le).trans ht₀_mem.1.le
  have ht₀_ball : e.x t₀ ∈ ball xHat r_p := (ha₁ t₀ ht₀_a₁).1
  have ht₀_φ₂ : |φ₂ (e.x t₀) - φ₂ xHat| < eps / 2 := by
    simpa [Real.dist_eq] using (ha₁ t₀ ht₀_a₁).2
  have hplr_t₀ := hplrB (e.x t₀) ht₀_ball (e.v t₀) ht₀_sub xHat (Metric.mem_ball_self hr_p)
  have hfin₁_t₀ : φ₁ (e.x t₀) ≠ ⊤ := innerErealClarkeSubdiff_ne_top ht₀_sub
  have hfin₁_hat : φ₁ xHat ≠ ⊤ := objFun_ne_top_iff.1 hxHat_top
  rw [← EReal.coe_toReal hfin₁_hat (hstand.ne_bot xHat), EReal.coe_le_coe_iff] at hplr_t₀
  have hdist_t₀ : ‖xHat - e.x t₀‖ ≤ Real.sqrt E_sup * Real.sqrt δN := by
    rw [norm_sub_rev]
    have h1 := hx_dist_xHat t₀ ⟨ht₀_nn, ht₀_mem.2⟩
    have h2 : Real.sqrt (τ - t₀) ≤ Real.sqrt δN :=
      Real.sqrt_le_sqrt (by dsimp [δN]; linarith [ht₀_mem.1])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hsq_t₀ : ‖xHat - e.x t₀‖ ^ 2 ≤ E_sup * δN := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdist_t₀ 2
    rwa [mul_pow, Real.sq_sqrt hEsup_nn, Real.sq_sqrt hδN_pos.le] at h1
  have h_cs_t₀ : -⟪e.v t₀, xHat - e.x t₀⟫_ℝ ≤ ‖e.v t₀‖ * (Real.sqrt E_sup * Real.sqrt δN) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm (e.v t₀) (xHat - e.x t₀)).trans
      (mul_le_mul_of_nonneg_left hdist_t₀ (norm_nonneg _)))
  have h_term1 : ‖e.v t₀‖ * (Real.sqrt E_sup * Real.sqrt δN) ≤ Real.sqrt E_sup * r_aux := by
    rw [show ‖e.v t₀‖ * (Real.sqrt E_sup * Real.sqrt δN) =
        Real.sqrt E_sup * (‖e.v t₀‖ * Real.sqrt δN) by ring]
    exact mul_le_mul_of_nonneg_left ht₀_bd.le (Real.sqrt_nonneg _)
  have h_term2 : c * ‖e.v t₀‖ * ‖xHat - e.x t₀‖ ^ 2 ≤ c * E_sup * r_aux := by
    have hsq_r : Real.sqrt δN ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_le1
    have hv_sq_le : ‖e.v t₀‖ * δN ≤ ‖e.v t₀‖ * Real.sqrt δN := by
      have : δN ≤ Real.sqrt δN := by nlinarith [Real.sq_sqrt hδN_pos.le, Real.sqrt_nonneg δN]
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    calc c * ‖e.v t₀‖ * ‖xHat - e.x t₀‖ ^ 2
        ≤ c * ‖e.v t₀‖ * (E_sup * δN) := mul_le_mul_of_nonneg_left hsq_t₀ (by positivity)
      _ = c * E_sup * (‖e.v t₀‖ * δN) := by ring
      _ ≤ c * E_sup * (‖e.v t₀‖ * Real.sqrt δN) :=
          mul_le_mul_of_nonneg_left hv_sq_le (by positivity)
      _ ≤ c * E_sup * r_aux := mul_le_mul_of_nonneg_left ht₀_bd.le (by positivity)
  have h_term3 : c * ‖xHat - e.x t₀‖ ^ 2 < eps / 4 :=
    (mul_le_mul_of_nonneg_left hsq_t₀ hc).trans_lt (by simpa [mul_assoc] using hN_c)
  have h_sum_r : Real.sqrt E_sup * r_aux + c * E_sup * r_aux ≤ eps / 4 := by
    have hpos : 0 < Real.sqrt E_sup + c * E_sup + 1 := by positivity
    have h1 : Real.sqrt E_sup * r_aux + c * E_sup * r_aux ≤
        (Real.sqrt E_sup + c * E_sup + 1) * r_aux := by nlinarith [hr_aux_pos.le]
    have h2 : (Real.sqrt E_sup + c * E_sup + 1) * r_aux = eps / 4 := by
      dsimp [r_aux]; field_simp [hpos.ne']
    linarith
  have hφ₁_diff : (φ₁ (e.x t₀)).toReal - (φ₁ xHat).toReal < eps / 2 := by
    have hrew : c * (1 + ‖e.v t₀‖) * ‖xHat - e.x t₀‖ ^ 2 =
        c * ‖xHat - e.x t₀‖ ^ 2 + c * ‖e.v t₀‖ * ‖xHat - e.x t₀‖ ^ 2 := by ring
    linarith
  have hV_t₀ : V_L t₀ = (φ₁ (e.x t₀)).toReal + φ₂ (e.x t₀) := by
    rw [hVL_eq t₀ ht₀_mem.2, toReal_objFun (hstand.ne_bot (e.x t₀)) hfin₁_t₀]
  have hV_hat : V_L τ = (φ₁ xHat).toReal + φ₂ xHat := by
    rw [hVL_tau, toReal_objFun (hstand.ne_bot xHat) hfin₁_hat]
  have hV_close : V_L t₀ < V_L τ + eps := by
    have h2 := (abs_lt.1 ht₀_φ₂).2
    linarith
  refine Metric.mem_nhdsWithin_iff.2 ⟨τ - t₀, sub_pos.2 ht₀_mem.2, fun t ⟨ht_ball, ht_lt⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt)] at ht_ball
  have ht_gt : t₀ < t := by linarith
  have ht_nn : 0 ≤ t := ht₀_nn.trans ht_gt.le
  have h_anti_1 : V_L t ≤ V_L t₀ := hVL_anti ⟨ht₀_nn, ht₀_mem.2.le⟩ ⟨ht_nn, ht_lt.le⟩ ht_gt.le
  have h_anti_2 : V_L τ ≤ V_L t := hVL_anti ⟨ht_nn, ht_lt.le⟩ ⟨hτ_pos.le, le_rfl⟩ ht_lt.le
  rw [Set.mem_ofPred_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Claim 8: global existence of a `ρ`-energetic solution on `[0, ∞)` and local absolute
continuity of `t ↦ (objFun φ₁ φ₂ (x t)).toReal` under `StandingAssumptions`, `ρ`-lower-definiteness
of `DF`, and linear lower growth on `Ω`. -/
theorem exists_global_energetic_of_standing [FiniteDimensional ℝ E]
    {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {ρ : ℝ}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω) (hρ : 0 < ρ)
    (hld : IsLowerDefiniteOn F Ω ρ)
    (hgrowth : ∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x) :
    ∃ x : ℝ → E, IsEnergeticWith φ₁ φ₂ F x₀ ρ x ∧
      ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) 0 b := by
  obtain ⟨α, hα, hα_lb⟩ := hgrowth
  have hlow₀ : ∃ U ∈ 𝓝 x₀, ∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ objFun φ₁ φ₂ z := by
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 (hstand.isOpen_Ω.mem_nhds hstand.x₀_mem)
    refine ⟨ball x₀ r₁, ball_mem_nhds x₀ hr₁, -α * (‖x₀‖ + r₁ + 1), fun z hz ↦ ?_⟩
    have hnorm : ‖z‖ ≤ ‖x₀‖ + r₁ := by
      have htri : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x₀) x₀
      have hball : ‖z - x₀‖ < r₁ := by simpa [dist_eq_norm] using mem_ball.1 hz
      linarith
    have hle : ((-α * (‖x₀‖ + r₁ + 1) : ℝ) : EReal) ≤ ((-α * (‖z‖ + 1) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by nlinarith)
    exact hle.trans (hα_lb z (hr₁_sub hz))
  obtain ⟨e₀, he₀, _, _⟩ := exists_local_energetic_extSol hstand.ne_bot hstand.lsc₁ hstand.lsc₂
    hstand.isOpen_Ω hstand.x₀_mem hstand.dom_x₀ hstand.plr₁ hstand.lip₂ hstand.lipF hρ hld hlow₀
  obtain ⟨e, he, he_max⟩ := prop_maximal ⟨e₀, he₀⟩
  have hmem := mem_extSolSet_iff.1 he
  have htau_top : e.tau = ⊤ := by
    by_contra hntop
    have hnbot : e.tau ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans hmem.1)
    set τ : ℝ := e.tau.toReal
    have htau_coe : (τ : EReal) = e.tau := EReal.coe_toReal hntop hnbot
    have hτ_pos : 0 < τ := EReal.coe_pos.1 (htau_coe.symm ▸ hmem.1)
    have hfin₀ : objFun φ₁ φ₂ x₀ ≠ ⊥ := objFun_ne_bot (hstand.ne_bot x₀)
    have hV₀_coe : ((objFun φ₁ φ₂ x₀).toReal : EReal) = objFun φ₁ φ₂ x₀ :=
      EReal.coe_toReal hstand.dom_x₀ hfin₀
    set V₀ : ℝ := (objFun φ₁ φ₂ x₀).toReal
    have hbound_x : ∀ t : ℝ, 0 ≤ t → t < τ →
        ‖e.x t - x₀‖ ^ 2 ≤ (τ / ρ) * (V₀ + α * (‖e.x t‖ + 1)) := fun t ht hlt ↦ by
      have ht_lt : (t : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hlt
      have hdesc := extSol_energy_antitone_aux he le_rfl ht ht_lt
      rw [hmem.2.2.1] at hdesc
      have h_lb : -α * (‖e.x t‖ + 1) ≤ (objFun φ₁ φ₂ (e.x t)).toReal := by
        have hfin_t := hmem.2.2.2.2.1 t ht ht_lt
        have h1 := hα_lb (e.x t) (hmem.2.1 t ht ht_lt)
        rwa [← EReal.coe_toReal hfin_t.2 hfin_t.1, EReal.coe_le_coe_iff] at h1
      have h_ac : ODE.IsAbsolutelyContinuousOn e.x 0 t := hmem.2.2.2.1 t ht ht_lt
      have h_lp := (hmem.2.2.2.2.2.2.1 t ht ht_lt).2.2
      have h_cs : ‖e.x t - x₀‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖ ^ 2 := by
        have hx_der : ‖e.x t - e.x 0‖ ≤ ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖ :=
          (h_ac.integral_deriv_eq_sub ht) ▸ intervalIntegral.norm_integral_le_integral_norm ht
        rw [hmem.2.2.1] at hx_der
        have hd_int := h_ac.intervalIntegrable_deriv ht
        have hdsq_int : IntervalIntegrable (fun s ↦ ‖deriv e.x s‖ ^ 2) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 <|
            ((h_lp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun _ ↦ by simp)).mono_measure
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        set I₁ := ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖
        set I₂ := ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖ ^ 2
        have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp [hmem.2.2.1]
        set c := I₁ / t
        have hnn := intervalIntegral.integral_nonneg (μ := volume) ht
          fun s _ ↦ sq_nonneg (c - ‖deriv e.x s‖)
        rw [show (fun s ↦ (c - ‖deriv e.x s‖) ^ 2) =
            fun s ↦ (c ^ 2 - (2 * c) * ‖deriv e.x s‖) + ‖deriv e.x s‖ ^ 2 by ext s; ring,
          intervalIntegral.integral_add
            (intervalIntegrable_const.sub (hd_int.norm.const_mul _)) hdsq_int,
          intervalIntegral.integral_sub intervalIntegrable_const (hd_int.norm.const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
          sub_zero] at hnn
        have hc_sq : I₁ ^ 2 ≤ t * I₂ := by
          have : c ^ 2 * t - 2 * c * I₁ = -(I₁ ^ 2 / t) := by
            dsimp [c]; field_simp [ht_pos.ne']; ring
          exact (div_le_iff₀ ht_pos).1 (by linarith) |>.trans_eq (mul_comm I₂ t)
        exact (pow_le_pow_left₀ (norm_nonneg _) hx_der 2).trans hc_sq
      have h_int_le : ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖ ^ 2 ≤ (V₀ + α * (‖e.x t‖ + 1)) / ρ := by
        rw [le_div_iff₀ hρ, mul_comm]; linarith
      have h_mul_le : t * ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖ ^ 2 ≤
          τ * ((V₀ + α * (‖e.x t‖ + 1)) / ρ) := by
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖deriv e.x s‖ ^ 2 :=
          intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
        exact mul_le_mul hlt.le h_int_le hint_nn hτ_pos.le
      calc ‖e.x t - x₀‖ ^ 2 ≤ τ * ((V₀ + α * (‖e.x t‖ + 1)) / ρ) := h_cs.trans h_mul_le
        _ = (τ / ρ) * (V₀ + α * (‖e.x t‖ + 1)) := by ring
    set A₁ : ℝ := 2 * ‖x₀‖ + (τ / ρ) * α
    set C₁ : ℝ := (τ / ρ) * max (V₀ + α * (‖x₀‖ + 1)) 0 + 1
    have hA₁_nn : 0 ≤ A₁ := by positivity
    have hC₁_pos : 0 < C₁ := by positivity
    set R : ℝ := A₁ + Real.sqrt C₁ + ‖x₀‖ + 1
    have hx_bdd : ∀ t : ℝ, 0 ≤ t → t < τ → ‖e.x t‖ ≤ R := fun t ht hlt ↦ by
      have hq := hbound_x t ht hlt
      have htri1 : ‖e.x t‖ - ‖x₀‖ ≤ ‖e.x t - x₀‖ := norm_sub_norm_le _ _
      have htri2 : ‖e.x t‖ ≤ ‖e.x t - x₀‖ + ‖x₀‖ := by linarith
      have h1 : ‖e.x t - x₀‖ ^ 2 ≤ A₁ * ‖e.x t - x₀‖ + C₁ := by
        have h_v : V₀ + α * (‖e.x t‖ + 1) ≤ α * ‖e.x t - x₀‖ + (V₀ + α * (‖x₀‖ + 1)) := by
          nlinarith [hα.le]
        have htr_nn : 0 ≤ τ / ρ := div_nonneg hτ_pos.le hρ.le
        have h_p : (τ / ρ) * (V₀ + α * (‖e.x t‖ + 1)) ≤
            ((τ / ρ) * α) * ‖e.x t - x₀‖ + (τ / ρ) * (V₀ + α * (‖x₀‖ + 1)) := by nlinarith
        have ha : ((τ / ρ) * α) * ‖e.x t - x₀‖ ≤ A₁ * ‖e.x t - x₀‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [A₁]; linarith [norm_nonneg x₀]) (norm_nonneg _)
        have hc : (τ / ρ) * (V₀ + α * (‖x₀‖ + 1)) ≤ C₁ := by
          dsimp [C₁]; nlinarith [le_max_left (V₀ + α * (‖x₀‖ + 1)) 0]
        linarith
      have hnum := numbers_lemma one_pos hA₁_nn hC₁_pos.le (by simpa using h1)
      rw [abs_of_nonneg (norm_nonneg _), div_one, div_one] at hnum
      dsimp [R]; linarith
    set E_sup : ℝ := (V₀ + α * (R + 1)) / ρ
    have hEsup_nn : 0 ≤ E_sup := by
      have hV₀_lb : -α * (‖x₀‖ + 1) ≤ V₀ := by
        have h1 := hα_lb x₀ hstand.x₀_mem
        rwa [← hV₀_coe, EReal.coe_le_coe_iff] at h1
      have hR_ge : ‖x₀‖ ≤ R := by
        dsimp [R]; linarith [Real.sqrt_nonneg C₁]
      dsimp [E_sup]
      exact div_nonneg (by nlinarith [hα.le]) hρ.le
    have hx_int_bd : ∀ b ∈ Ico (0 : ℝ) τ, ∫ r in (0 : ℝ)..b, ‖deriv e.x r‖ ^ 2 ≤ E_sup :=
      fun b hb ↦ by
        have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
        have hdesc := extSol_energy_antitone_aux he le_rfl hb.1 hb_lt
        rw [hmem.2.2.1] at hdesc
        have hfin_b := hmem.2.2.2.2.1 b hb.1 hb_lt
        have h_lbb := hα_lb (e.x b) (hmem.2.1 b hb.1 hb_lt)
        rw [← EReal.coe_toReal hfin_b.2 hfin_b.1, EReal.coe_le_coe_iff] at h_lbb
        have hxb : ‖e.x b‖ ≤ R := hx_bdd b hb.1 hb.2
        have h1 : α * (‖e.x b‖ + 1) ≤ α * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
        have h2 : ρ * ∫ r in (0 : ℝ)..b, ‖deriv e.x r‖ ^ 2 ≤ V₀ + α * (R + 1) := by
          change _ ≤ (objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ (e.x b)).toReal at hdesc
          linarith
        dsimp [E_sup]
        exact (le_div_iff₀ hρ).2 (by linarith)
    have hx_holder : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < τ →
        ‖e.x t - e.x s‖ ≤ Real.sqrt E_sup * Real.sqrt (t - s) := fun s t hs hst hlt ↦ by
      have ht_lt : (t : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hlt
      have h_int_0t := hx_int_bd t ⟨hs.trans hst, hlt⟩
      have h_lp := (hmem.2.2.2.2.2.2.1 t (hs.trans hst) ht_lt).2.2
      have hint_0t : IntervalIntegrable (fun r ↦ ‖deriv e.x r‖ ^ 2) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2 <|
          ((h_lp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ by simp)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have h_int_st : ∫ r in s..t, ‖deriv e.x r‖ ^ 2 ≤ E_sup := by
        have hle : ∫ r in s..t, ‖deriv e.x r‖ ^ 2 ≤ ∫ r in (0 : ℝ)..t, ‖deriv e.x r‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le (hs.trans hst)]
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).1 hint_0t)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun r hr ↦ ⟨hs.trans_lt hr.1, hr.2⟩)
        exact hle.trans h_int_0t
      have h_ac_st := (hmem.2.2.2.1 t (hs.trans hst) ht_lt).mono hs hst le_rfl
      have h_lp_st := (hmem.2.2.2.2.2.2.1 t (hs.trans hst) ht_lt).2.2.mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_left hs) le_rfl)
      rcases eq_or_lt_of_le hst with rfl | hst_lt
      · simp
      have h_cs : ‖e.x t - e.x s‖ ≤
          Real.sqrt (t - s) * Real.sqrt (∫ r in s..t, ‖deriv e.x r‖ ^ 2) := by
        have h_der := h_ac_st.integral_deriv_eq_sub hst
        have h_nint : ‖e.x t - e.x s‖ ≤ ∫ r in s..t, ‖deriv e.x r‖ :=
          h_der ▸ intervalIntegral.norm_integral_le_integral_norm hst
        set J₁ := ∫ r in s..t, ‖deriv e.x r‖
        set J₂ := ∫ r in s..t, ‖deriv e.x r‖ ^ 2
        have hJ₁_nn : 0 ≤ J₁ := intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
        have hts_pos : 0 < t - s := sub_pos.2 hst_lt
        set d := J₁ / (t - s)
        have hnn := intervalIntegral.integral_nonneg (μ := volume) hst
          fun r _ ↦ sq_nonneg (d - ‖deriv e.x r‖)
        have hd_int := h_ac_st.intervalIntegrable_deriv hst
        have hdsq_int : IntervalIntegrable (fun r ↦ ‖deriv e.x r‖ ^ 2) volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 <|
            ((h_lp_st.integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun _ ↦ by simp)).mono_measure
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        rw [show (fun r ↦ (d - ‖deriv e.x r‖) ^ 2) =
            fun r ↦ (d ^ 2 - (2 * d) * ‖deriv e.x r‖) + ‖deriv e.x r‖ ^ 2 by ext r; ring,
          intervalIntegral.integral_add
            (intervalIntegrable_const.sub (hd_int.norm.const_mul _)) hdsq_int,
          intervalIntegral.integral_sub intervalIntegrable_const (hd_int.norm.const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hnn
        have hJ₁_sq : J₁ ^ 2 ≤ (t - s) * J₂ := by
          have : d ^ 2 * (t - s) - 2 * d * J₁ = -(J₁ ^ 2 / (t - s)) := by
            dsimp [d]; field_simp [hts_pos.ne']; ring
          exact (div_le_iff₀ hts_pos).1 (by linarith) |>.trans_eq (mul_comm J₂ (t - s))
        rw [← Real.sqrt_mul hts_pos.le]
        have h_nint' : ‖e.x t - e.x s‖ ≤ Real.sqrt (J₁ ^ 2) := by
          rwa [Real.sqrt_sq hJ₁_nn]
        exact h_nint'.trans (Real.sqrt_le_sqrt hJ₁_sq)
      exact h_cs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_int_st)
        (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
    let seq_t : ℕ → ℝ := fun n ↦ τ * (1 - 1 / ((n : ℝ) + 2))
    have hseq_ico : ∀ n, seq_t n ∈ Ico (0 : ℝ) τ := fun n ↦ by
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one h2).2 (by linarith)
      have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.2 h2
      exact ⟨mul_nonneg hτ_pos.le (by linarith), by nlinarith⟩
    have hseq_lim : Tendsto seq_t atTop (𝓝 τ) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [Nat.cast_add]; ring
      have h1 : Tendsto (fun n : ℕ ↦ τ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (τ * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
      simpa [seq_t] using h1
    have hx_lip_abs : ∀ s ∈ Ico (0 : ℝ) τ, ∀ t ∈ Ico (0 : ℝ) τ,
        ‖e.x s - e.x t‖ ≤ Real.sqrt E_sup * Real.sqrt |s - t| := fun s hs t ht ↦ by
      rcases le_total s t with hst | hts
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
        exact hx_holder s t hs.1 hst ht.2
      · rw [abs_of_nonneg (sub_nonneg.2 hts)]
        exact hx_holder t s ht.1 hts hs.2
    obtain ⟨xHat, hxHat_lim⟩ := cauchySeq_tendsto_of_complete <|
      Metric.cauchySeq_iff.2 fun eps heps ↦ by
        set δ : ℝ := (eps / (Real.sqrt E_sup + 1)) ^ 2
        have hδ : 0 < δ := by positivity
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hseq_lim.cauchySeq δ hδ
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm (e.x (seq_t m)) (e.x (seq_t n))]
        have hmn : |seq_t m - seq_t n| < δ := by simpa [Real.dist_eq] using hN m hm n hn
        have hsq : Real.sqrt |seq_t m - seq_t n| ≤ eps / (Real.sqrt E_sup + 1) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ eps / (Real.sqrt E_sup + 1))]
          exact Real.sqrt_le_sqrt hmn.le
        have h1 : Real.sqrt E_sup * Real.sqrt |seq_t m - seq_t n| ≤
            Real.sqrt E_sup * (eps / (Real.sqrt E_sup + 1)) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        have h2 : Real.sqrt E_sup / (Real.sqrt E_sup + 1) < 1 :=
          (div_lt_one (by positivity)).2 (by linarith)
        have h3 : Real.sqrt E_sup * (eps / (Real.sqrt E_sup + 1)) =
            eps * (Real.sqrt E_sup / (Real.sqrt E_sup + 1)) := by ring
        nlinarith [hx_lip_abs _ (hseq_ico m) _ (hseq_ico n)]
    have hxHat_obj_le : objFun φ₁ φ₂ xHat ≤ objFun φ₁ φ₂ x₀ := by
      have hlsc_obj := hstand.lsc_objFun xHat
      refine le_of_not_gt fun hlt ↦ ?_
      have hev := hlsc_obj (objFun φ₁ φ₂ x₀) hlt
      obtain ⟨N, hN⟩ := (hxHat_lim.eventually hev).exists
      exact (not_le_of_gt hN) (extSol_obj_le_init_aux hρ he (hseq_ico N).1
        (htau_coe ▸ EReal.coe_lt_coe_iff.2 (hseq_ico N).2))
    have hxHat_Ω : xHat ∈ Ω := hstand.h1 hxHat_obj_le
    have hxHat_top : objFun φ₁ φ₂ xHat ≠ ⊤ := ne_top_of_le_ne_top hstand.dom_x₀ hxHat_obj_le
    have hxHat_bot : objFun φ₁ φ₂ xHat ≠ ⊥ := objFun_ne_bot (hstand.ne_bot xHat)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 (hstand.isOpen_Ω.mem_nhds hxHat_Ω)
    obtain ⟨e₁, he₁, he₁_top, _⟩ := exists_local_energetic_extSol hstand.ne_bot hstand.lsc₁
      hstand.lsc₂ hstand.isOpen_Ω hxHat_Ω hxHat_top hstand.plr₁ hstand.lip₂ hstand.lipF hρ hld
      ⟨ball xHat r₁, ball_mem_nhds xHat hr₁, -α * (‖xHat‖ + r₁ + 1), fun z hz ↦ by
        have hnorm : ‖z‖ ≤ ‖xHat‖ + r₁ := by
          have htri : ‖z‖ ≤ ‖z - xHat‖ + ‖xHat‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - xHat) xHat
          have hball : ‖z - xHat‖ < r₁ := by simpa [dist_eq_norm] using mem_ball.1 hz
          linarith
        have hle : ((-α * (‖xHat‖ + r₁ + 1) : ℝ) : EReal) ≤ ((-α * (‖z‖ + 1) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 (by nlinarith)
        exact hle.trans (hα_lb z (hr₁_sub hz))⟩
    have hmem₁ := mem_extSolSet_iff.1 he₁
    have he₁_nbot : e₁.tau ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans hmem₁.1)
    set T₁ : ℝ := e₁.tau.toReal
    have hT₁_coe : (T₁ : EReal) = e₁.tau := EReal.coe_toReal he₁_top.ne he₁_nbot
    have hT₁_pos : 0 < T₁ := EReal.coe_pos.1 (hT₁_coe.symm ▸ hmem₁.1)
    have hx_dist_xHat : ∀ t ∈ Ico (0 : ℝ) τ,
        ‖e.x t - xHat‖ ≤ Real.sqrt E_sup * Real.sqrt (τ - t) := fun t ht ↦ by
      have habs : |t - τ| = τ - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
      have hlim_rhs : Tendsto (fun n ↦ Real.sqrt E_sup * Real.sqrt |t - seq_t n|) atTop
          (𝓝 (Real.sqrt E_sup * Real.sqrt (τ - t))) := by
        have hc : Continuous (fun r : ℝ ↦ Real.sqrt E_sup * Real.sqrt |t - r|) :=
          continuous_const.mul ((continuous_const.sub continuous_id).abs.sqrt)
        have hc' := (hc.continuousAt (x := τ)).tendsto.comp hseq_lim
        simpa [Function.comp_def, habs] using hc'
      exact le_of_tendsto_of_tendsto
        (((continuous_const.sub continuous_id).norm.continuousAt.tendsto).comp hxHat_lim)
        hlim_rhs (Eventually.of_forall fun n ↦ hx_lip_abs t ht (seq_t n) (hseq_ico n))
    have hx_tend_left : Tendsto e.x (𝓝[<] τ) (𝓝 xHat) := tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_of_mem (Ioo_mem_nhdsLT hτ_pos) fun t ht ↦ hx_dist_xHat t ⟨ht.1.le, ht.2⟩)
        (by
          have hc : Continuous (fun t : ℝ ↦ Real.sqrt E_sup * Real.sqrt (τ - t)) :=
            continuous_const.mul (continuous_const.sub continuous_id).sqrt
          simpa using (hc.continuousAt (x := τ)).tendsto.mono_left nhdsWithin_le_nhds)
    set T₂ : ℝ := T₁ / 2
    have hT₂_pos : 0 < T₂ := half_pos hT₁_pos
    have hT₂_lt : (T₂ : EReal) < e₁.tau := hT₁_coe ▸ EReal.coe_lt_coe_iff.2 (half_lt_self hT₁_pos)
    let x' : ℝ → E := fun t ↦ if t < τ then e.x t else e₁.x (t - τ)
    let v' : ℝ → E := fun t ↦ if t < τ then e.v t else e₁.v (t - τ)
    let w' : ℝ → E := fun t ↦ if t < τ then e.w t else e₁.w (t - τ)
    have hl (t) (h : t < τ) : x' t = e.x t ∧ v' t = e.v t ∧ w' t = e.w t := by simp [x', v', w', h]
    have hr (t) (h : t ≥ τ) : x' t = e₁.x (t - τ) ∧ v' t = e₁.v (t - τ) ∧ w' t = e₁.w (t - τ) := by
      simp [x', v', w', not_lt.2 h]
    have hx'_τ : x' τ = xHat := by rw [(hr τ le_rfl).1, sub_self, hmem₁.2.2.1]
    have hx'_mem_Ω : ∀ t ∈ Icc (0 : ℝ) (τ + T₂), x' t ∈ Ω := fun t ht ↦ by
      rcases lt_or_ge t τ with hlt | hge
      · rw [(hl t hlt).1]; exact hmem.2.1 t ht.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 hlt)
      · rw [(hr t hge).1]
        have ht_lt_T1 : t - τ < T₁ := by
          have ht2 : t - τ ≤ T₂ := by linarith [ht.2]
          have hhalf : T₂ < T₁ := by dsimp [T₂]; linarith
          exact ht2.trans_lt hhalf
        exact hmem₁.2.1 (t - τ) (sub_nonneg.2 hge) (hT₁_coe ▸ EReal.coe_lt_coe_iff.2 ht_lt_T1)
    have hx'_fin : ∀ t ∈ Icc (0 : ℝ) (τ + T₂),
        objFun φ₁ φ₂ (x' t) ≠ ⊥ ∧ objFun φ₁ φ₂ (x' t) ≠ ⊤ := fun t ht ↦ by
      rcases lt_or_ge t τ with hlt | hge
      · rw [(hl t hlt).1]
        exact hmem.2.2.2.2.1 t ht.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 hlt)
      · rw [(hr t hge).1]
        have ht_lt_T1 : t - τ < T₁ := by
          have ht2 : t - τ ≤ T₂ := by linarith [ht.2]
          have hhalf : T₂ < T₁ := by dsimp [T₂]; linarith
          exact ht2.trans_lt hhalf
        exact hmem₁.2.2.2.2.1 (t - τ) (sub_nonneg.2 hge)
          (hT₁_coe ▸ EReal.coe_lt_coe_iff.2 ht_lt_T1)
    let xL : ℝ → E := fun t ↦ if t < τ then e.x t else xHat
    have hxL_τ : xL τ = xHat := by simp [xL]
    have hxL_ac : ODE.IsAbsolutelyContinuousOn xL 0 τ := by
      refine isAbsCont_of_exhaustion_left (C := E_sup) hτ_pos ?_ ?_ ?_ ?_
      · intro b hb
        have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
        have hb_ac := hmem.2.2.2.1 b hb.1 hb_lt
        have hagree : ∀ t ∈ Ico (0 : ℝ) τ, xL t = e.x t := fun t ht ↦ by simp [xL, ht.2]
        obtain ⟨u, hu_int, hu_rep⟩ := hb_ac
        refine ⟨u, hu_int, fun t ht ↦ ?_⟩
        rw [hagree t ⟨ht.1, ht.2.trans_lt hb.2⟩, hagree 0 ⟨le_rfl, hτ_pos⟩]
        exact hu_rep t ht
      · intro b hb
        have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
        have hae : deriv xL =ᵐ[volume.restrict (Icc 0 b)] deriv e.x := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_lt : t < τ := lt_trans ht.2 hb.2
          have hev : xL =ᶠ[𝓝 t] e.x :=
            Filter.eventually_of_mem (Iio_mem_nhds ht_lt) fun s hs ↦ by
              simp [xL, mem_Iio.1 hs]
          exact hev.deriv_eq
        exact (hmem.2.2.2.2.2.2.1 b hb.1 hb_lt).2.2.ae_eq hae.symm
      · intro b hb
        have hcongr : ∫ r in (0 : ℝ)..b, ‖deriv xL r‖ ^ 2 =
            ∫ r in (0 : ℝ)..b, ‖deriv e.x r‖ ^ 2 := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne_b : ∀ᵐ r : ℝ, r ≠ b := by simp [ae_iff, measure_singleton]
          filter_upwards [hne_b] with t htb ht_uIoc
          rw [uIoc_of_le hb.1] at ht_uIoc
          have ht_lt : t < τ := lt_trans (lt_of_le_of_ne ht_uIoc.2 htb) hb.2
          have hev : xL =ᶠ[𝓝 t] e.x :=
            Filter.eventually_of_mem (Iio_mem_nhds ht_lt) fun s hs ↦ by
              simp [xL, mem_Iio.1 hs]
          rw [hev.deriv_eq]
        rw [hcongr]
        exact hx_int_bd b hb
      · rw [hxL_τ]
        refine hx_tend_left.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hτ_pos] with t ht
        simp [xL, ht.2]
    have hx'_ac_all : ODE.IsAbsolutelyContinuousOn x' 0 (τ + T₂) := by
      refine isAbsCont_piecewise_aux hτ_pos.le (by linarith) hxL_ac
        (by simpa [sub_self] using hmem₁.2.2.2.1 T₂ hT₂_pos.le hT₂_lt)
        (by rw [hxL_τ, hmem₁.2.2.1])
        (fun t ht ↦ by simp [x', xL, ht.2])
        (fun t ht ↦ by simp [x', not_lt.2 ht.1])
    have hxL_dx_lp : MemLp (deriv xL) 2 (volume.restrict (Icc 0 τ)) := by
      exact memLp_Icc_of_exhaustion_sq_le hτ_pos (fun b hb ↦ by
        have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
        have hae : deriv xL =ᵐ[volume.restrict (Icc 0 b)] deriv e.x := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_lt : t < τ := lt_trans ht.2 hb.2
          have hev : xL =ᶠ[𝓝 t] e.x := Filter.eventually_of_mem
            (Iio_mem_nhds ht_lt) fun s hs ↦ by simp [xL, mem_Iio.1 hs]
          exact hev.deriv_eq
        exact (hmem.2.2.2.2.2.2.1 b hb.1 hb_lt).2.2.ae_eq hae.symm) fun b hb ↦ by
          have hcongr : ∫ r in (0 : ℝ)..b, ‖deriv xL r‖ ^ 2 =
              ∫ r in (0 : ℝ)..b, ‖deriv e.x r‖ ^ 2 := by
            refine intervalIntegral.integral_congr_ae ?_
            have hne_b : ∀ᵐ r : ℝ, r ≠ b := by simp [ae_iff, measure_singleton]
            filter_upwards [hne_b] with t htb ht_uIoc
            rw [uIoc_of_le hb.1] at ht_uIoc
            have ht_lt : t < τ := lt_trans (lt_of_le_of_ne ht_uIoc.2 htb) hb.2
            have hev : xL =ᶠ[𝓝 t] e.x := Filter.eventually_of_mem
              (Iio_mem_nhds ht_lt) fun s hs ↦ by simp [xL, mem_Iio.1 hs]
            rw [hev.deriv_eq]
          rw [hcongr]; exact hx_int_bd b hb
    have hx'_dx_lp : MemLp (deriv x') 2 (volume.restrict (Icc 0 (τ + T₂))) := by
      have he₁_dx_lp : MemLp (deriv e₁.x) 2 (volume.restrict (Icc 0 T₂)) :=
        (hmem₁.2.2.2.2.2.2.1 T₂ hT₂_pos.le hT₂_lt).2.2
      have hx'_l_ae : ∀ᵐ t ∂(volume.restrict (Ico 0 τ)), deriv x' t = deriv xL t := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hev : x' =ᶠ[𝓝 t] xL :=
          Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ by
            simp [x', xL, mem_Iio.1 hs]
        exact hev.deriv_eq
      have hx'_r_ae : ∀ᵐ t ∂(volume.restrict (Icc τ (τ + T₂))),
          deriv x' t = deriv e₁.x (t - τ) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hev : x' =ᶠ[𝓝 t] fun s ↦ e₁.x (s - τ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by simp [x', not_lt.2 hs.le]
        rw [hev.deriv_eq]
        simpa using (deriv_comp_sub_const (f := e₁.x) τ t)
      have hm_sub := memLp_piecewise_aux (a := 0) (τ := τ) (b := τ + T₂)
        (f := deriv xL) (g := deriv e₁.x)
        (f' := fun t ↦ if t < τ then deriv xL t else deriv e₁.x (t - τ))
        hxL_dx_lp (by simpa [add_sub_cancel_left] using he₁_dx_lp)
        (fun t ht ↦ by simp [ht.2]) (fun t ht ↦ by simp [not_lt.2 ht.1])
      refine hm_sub.ae_eq ?_
      have hu_eq : Ico (0 : ℝ) τ ∪ Icc τ (τ + T₂) = Icc (0 : ℝ) (τ + T₂) :=
        Ico_union_Icc_eq_Icc hτ_pos.le (by linarith)
      rw [← hu_eq]
      have hae_u : ∀ᵐ t ∂(volume.restrict (Ico 0 τ ∪ Icc τ (τ + T₂))),
          (if t < τ then deriv xL t else deriv e₁.x (t - τ)) = deriv x' t := by
        rw [ae_restrict_union_iff]
        refine ⟨?_, ?_⟩
        · filter_upwards [hx'_l_ae, ae_restrict_mem measurableSet_Ico] with t h1 ht
          simp [ht.2, h1.symm]
        · filter_upwards [hx'_r_ae, ae_restrict_mem measurableSet_Icc] with t h1 ht
          simp [not_lt.2 ht.1, h1.symm]
      exact hae_u
    have hx'_cont : ContinuousOn x' (Icc 0 (τ + T₂)) := hx'_ac_all.continuousOn (by linarith)
    set K : Set E := x' '' Icc 0 (τ + T₂)
    have hK_cp : IsCompact K := isCompact_Icc.image_of_continuousOn hx'_cont
    have hK_sub : K ⊆ Ω := by
      rintro z ⟨t, ht, rfl⟩; exact hx'_mem_Ω t ht
    have h_bdd_K : ∃ (M₂ : ℝ) (L_F' : ℝ≥0), 0 ≤ M₂ ∧
        (∀ z ∈ K, ∀ w ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ z, ‖w‖ ≤ M₂) ∧
        (∀ z ∈ K, ∃ U ∈ 𝓝 z, LipschitzOnWith L_F' F U) := by
      have hcov : ∀ z ∈ K, ∃ U ∈ 𝓝 z, IsOpen U ∧
          ∃ (M : ℝ) (L : ℝ≥0), 0 ≤ M ∧
            (∀ y ∈ U, ∀ w ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, ‖w‖ ≤ M) ∧
            LipschitzOnWith L F U := fun z hz ↦ by
        obtain ⟨L₂, U₂, hU₂, hLip₂⟩ := isLocallyLipschitzOn_iff.1 hstand.lip₂ z (hK_sub hz)
        obtain ⟨L_F, U_F, hUF, hLipF⟩ := isLocallyLipschitzOn_iff.1 hstand.lipF z (hK_sub hz)
        obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem hU₂ hUF)
        refine ⟨ball z r, ball_mem_nhds z hr, isOpen_ball, (L₂ : ℝ), L_F, L₂.coe_nonneg,
          fun y hy w hw ↦ ?_, hLipF.mono (hr_sub.trans inter_subset_right)⟩
        have hloc_y : VariationalAnalysis.IsLocallyLipschitzWithAt (L₂ : ℝ) φ₂ y :=
          VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
            ⟨ball z r, isOpen_ball.mem_nhds hy, hLip₂.mono (hr_sub.trans inter_subset_left)⟩
        exact hloc_y.norm_le_of_mem_clarkeGradSubdiff hw
      choose U_z hUz hU_open M_z L_z hM_nn hM_bd hLF_lip using
        fun z (hz : z ∈ K) ↦ hcov z hz
      have hopen_cov : K ⊆ ⋃ (p : {z : E // z ∈ K}), U_z p.1 p.2 := fun z hz ↦
        mem_iUnion.2 ⟨⟨z, hz⟩, mem_of_mem_nhds (hUz z hz)⟩
      obtain ⟨s_fin, hs_cov⟩ := hK_cp.elim_finite_subcover
        (fun p : {z : E // z ∈ K} ↦ U_z p.1 p.2) (fun p ↦ hU_open p.1 p.2) hopen_cov
      classical
      let M_nn : ℝ≥0 := s_fin.sup fun p ↦ (M_z p.1 p.2).toNNReal
      set M₂_tot : ℝ := (M_nn : ℝ)
      set L_tot : ℝ≥0 := s_fin.sup fun p ↦ L_z p.1 p.2
      refine ⟨M₂_tot, L_tot, M_nn.coe_nonneg, fun y hy w hw ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨p, hp_mem, hy_U⟩ := mem_iUnion₂.1 (hs_cov hy)
        have hbd1 : ‖w‖ ≤ M_z p.1 p.2 := hM_bd p.1 p.2 y hy_U w hw
        have hbd2 : M_z p.1 p.2 ≤ M₂_tot := by
          have h1 : (M_z p.1 p.2).toNNReal ≤ M_nn :=
            Finset.le_sup (f := fun q : {z : E // z ∈ K} ↦ (M_z q.1 q.2).toNNReal) hp_mem
          have h2 : M_z p.1 p.2 = (((M_z p.1 p.2).toNNReal : ℝ≥0) : ℝ) :=
            (Real.coe_toNNReal _ (hM_nn p.1 p.2)).symm
          exact h2.symm ▸ (NNReal.coe_le_coe.2 h1)
        exact hbd1.trans hbd2
      · obtain ⟨p, hp_mem, hy_U⟩ := mem_iUnion₂.1 (hs_cov hy)
        exact ⟨U_z p.1 p.2, (hU_open p.1 p.2).mem_nhds hy_U,
          (hLF_lip p.1 p.2).weaken (Finset.le_sup (f := fun q ↦ L_z q.1 q.2) hp_mem)⟩
    obtain ⟨M₂, L_F', hM₂_nn, hM₂_bd, hLF'_loc⟩ := h_bdd_K
    have he_w_bd : ∀ b ∈ Ico (0 : ℝ) τ, ∫ r in (0 : ℝ)..b, ‖e.w r‖ ^ 2 ≤ τ * M₂ ^ 2 := by
      intro b hb
      have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
      have h_sub_b := hmem.2.2.2.2.2.2.2.1 b hb.1 hb_lt
      have h_lp_w := (hmem.2.2.2.2.2.2.1 b hb.1 hb_lt).2.1
      have hw_sq_int : IntervalIntegrable (fun r ↦ ‖e.w r‖ ^ 2) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2 <|
          ((h_lp_w.integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ by simp)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc 0 b)), ‖e.w r‖ ^ 2 ≤ M₂ ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h_sub_b,
          ae_restrict_mem measurableSet_Ioc] with r hr_sub hr_mem
        have hr_lt : r < τ := hr_mem.2.trans_lt hb.2
        have hxr_K : e.x r ∈ K :=
          ⟨r, ⟨hr_mem.1.le, hr_lt.le.trans (by linarith [hT₂_pos])⟩, (hl r hr_lt).1⟩
        exact pow_le_pow_left₀ (norm_nonneg _) (hM₂_bd (e.x r) hxr_K (e.w r) hr_sub.2) 2
      have h_int_le : ∫ r in (0 : ℝ)..b, ‖e.w r‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..b, M₂ ^ 2 := by
        rw [intervalIntegral.integral_of_le hb.1, intervalIntegral.integral_of_le hb.1]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).1 hw_sq_int)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).1 intervalIntegrable_const) hae_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int_le
      exact h_int_le.trans (mul_le_mul_of_nonneg_right hb.2.le (sq_nonneg M₂))
    have he_v_bd : ∀ b ∈ Ico (0 : ℝ) τ,
        ∫ r in (0 : ℝ)..b, ‖e.v r‖ ^ 2 ≤ 2 * ((L_F' : ℝ) ^ 2 * E_sup + τ * M₂ ^ 2) := by
      intro b hb
      have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
      have h_ac_b := hmem.2.2.2.1 b hb.1 hb_lt
      have h_mem_b : ∀ r ∈ Icc (0 : ℝ) b, e.x r ∈ Ω := fun r hr ↦
        hmem.2.1 r hr.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 (hr.2.trans_lt hb.2))
      have h_lp := hmem.2.2.2.2.2.2.1 b hb.1 hb_lt
      have hcot_b := lemma_cotingent_lips_Icc hstand.lipF hb.1 h_ac_b h_mem_b
      have hF_ae : ∀ᵐ r ∂(volume.restrict (Icc 0 b)),
          deriv (F ∘ e.x) r = -(e.v r + e.w r) := by
        have hF_eq : ∀ r ∈ Icc (0 : ℝ) b, (F ∘ e.x) r = F x₀ - ∫ s in (0 : ℝ)..r, (e.v s + e.w s) :=
          fun r hr ↦ hmem.2.2.2.2.2.2.2.2.1 r hr.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2
            (hr.2.trans_lt hb.2))
        have h_sum_int : IntervalIntegrable (fun s ↦ -(e.v s + e.w s)) volume 0 b := by
          have : Fact (volume (Icc (0 : ℝ) b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1]
          exact ((h_lp.1.integrable (by norm_num)).add
            (h_lp.2.1.integrable (by norm_num))).neg.mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        have hrep : ∀ r ∈ Icc (0 : ℝ) b,
            (F ∘ e.x) r = (F ∘ e.x) 0 + ∫ s in (0 : ℝ)..r, -(e.v s + e.w s) := fun r hr ↦ by
          have hFr := hF_eq r hr
          have hF0 := hF_eq 0 ⟨le_rfl, hb.1⟩
          rw [intervalIntegral.integral_same, sub_zero] at hF0
          dsimp only [Function.comp_apply] at hFr hF0 ⊢
          rw [hFr, hF0, intervalIntegral.integral_neg]
          abel
        have h_has := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hb.1 h_sum_int hrep
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_has).mono fun _ h ↦
          h.deriv
      have hv_ae_bd : ∀ᵐ r ∂(volume.restrict (Ioc 0 b)),
          ‖e.v r‖ ^ 2 ≤ 2 * ((L_F' : ℝ) ^ 2 * ‖deriv e.x r‖ ^ 2 + ‖e.w r‖ ^ 2) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hcot_b,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hF_ae,
          ae_restrict_mem measurableSet_Ioc] with r hr_cot hr_F hr_mem
        have hr_lt : r < τ := hr_mem.2.trans_lt hb.2
        have hr_K : e.x r ∈ K :=
          ⟨r, ⟨hr_mem.1.le, hr_lt.le.trans (by linarith [hT₂_pos])⟩, (hl r hr_lt).1⟩
        have hgd_mem : -(e.v r + e.w r) ∈ graphicalDerivSingle F (e.x r) (deriv e.x r) := by
          rw [graphicalDerivSingle_def, hr_cot, hr_F]; exact mem_singleton _
        have hgd_bd := graphicalDerivSingle_norm_le_of_lipschitzOn (hLF'_loc (e.x r) hr_K) hgd_mem
        rw [norm_neg] at hgd_bd
        have hv_tri : ‖e.v r‖ ≤ ‖e.v r + e.w r‖ + ‖e.w r‖ := by
          simpa [add_sub_cancel_right] using norm_add_le (e.v r + e.w r) (-e.w r)
        have h_s1 : ‖e.v r‖ ≤ (L_F' : ℝ) * ‖deriv e.x r‖ + ‖e.w r‖ := by linarith
        have h_s2 : ‖e.v r‖ ^ 2 ≤ ((L_F' : ℝ) * ‖deriv e.x r‖ + ‖e.w r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h_s1 2
        have h_am : ((L_F' : ℝ) * ‖deriv e.x r‖ + ‖e.w r‖) ^ 2 ≤
            2 * (((L_F' : ℝ) * ‖deriv e.x r‖) ^ 2 + ‖e.w r‖ ^ 2) := by
          nlinarith [sq_nonneg ((L_F' : ℝ) * ‖deriv e.x r‖ - ‖e.w r‖)]
        linarith [show ((L_F' : ℝ) * ‖deriv e.x r‖) ^ 2 =
          (L_F' : ℝ) ^ 2 * ‖deriv e.x r‖ ^ 2 by ring]
      have hv_sq_int : IntervalIntegrable (fun r ↦ ‖e.v r‖ ^ 2) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2 <|
          ((h_lp.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ by simp)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hdx_sq_int : IntervalIntegrable (fun r ↦ ‖deriv e.x r‖ ^ 2) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2 <|
          ((h_lp.2.2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ by simp)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hw_sq_int : IntervalIntegrable (fun r ↦ ‖e.w r‖ ^ 2) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2 <|
          ((h_lp.2.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ by simp)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hrhs_int : IntervalIntegrable
          (fun r ↦ 2 * ((L_F' : ℝ) ^ 2 * ‖deriv e.x r‖ ^ 2 + ‖e.w r‖ ^ 2)) volume 0 b :=
        ((hdx_sq_int.const_mul _).add hw_sq_int).const_mul 2
      have h_int_le : ∫ r in (0 : ℝ)..b, ‖e.v r‖ ^ 2 ≤
          ∫ r in (0 : ℝ)..b, 2 * ((L_F' : ℝ) ^ 2 * ‖deriv e.x r‖ ^ 2 + ‖e.w r‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le hb.1, intervalIntegral.integral_of_le hb.1]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).1 hv_sq_int)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).1 hrhs_int) hv_ae_bd
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hdx_sq_int.const_mul _) hw_sq_int,
        intervalIntegral.integral_const_mul] at h_int_le
      have hdx_bd := hx_int_bd b hb
      have hw_bd := he_w_bd b hb
      nlinarith [sq_nonneg (L_F' : ℝ)]
    have he_v_lp_τ : MemLp e.v 2 (volume.restrict (Icc 0 τ)) :=
      memLp_Icc_of_exhaustion_sq_le hτ_pos (fun b hb ↦
        (hmem.2.2.2.2.2.2.1 b hb.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2)).1) he_v_bd
    have he_w_lp_τ : MemLp e.w 2 (volume.restrict (Icc 0 τ)) :=
      memLp_Icc_of_exhaustion_sq_le hτ_pos (fun b hb ↦
        (hmem.2.2.2.2.2.2.1 b hb.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2)).2.1) he_w_bd
    have hv'_lp : MemLp v' 2 (volume.restrict (Icc 0 (τ + T₂))) :=
      memLp_piecewise_aux he_v_lp_τ (by
        simpa [add_sub_cancel_left] using (hmem₁.2.2.2.2.2.2.1 T₂ hT₂_pos.le hT₂_lt).1)
        (fun t ht ↦ (hl t ht.2).2.1) (fun t ht ↦ (hr t ht.1).2.1)
    have hw'_lp : MemLp w' 2 (volume.restrict (Icc 0 (τ + T₂))) :=
      memLp_piecewise_aux he_w_lp_τ (by
        simpa [add_sub_cancel_left] using (hmem₁.2.2.2.2.2.2.1 T₂ hT₂_pos.le hT₂_lt).2.1)
        (fun t ht ↦ (hl t ht.2).2.2) (fun t ht ↦ (hr t ht.1).2.2)
    have hx'_sub_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 (τ + T₂))),
        v' t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x' t) ∧
        w' t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x' t) := by
      have hu_eq : Ico (0 : ℝ) τ ∪ Icc τ (τ + T₂) = Icc (0 : ℝ) (τ + T₂) :=
        Ico_union_Icc_eq_Icc hτ_pos.le (by linarith)
      rw [← hu_eq, ae_restrict_union_iff]
      refine ⟨?_, ?_⟩
      · have hIco_u : Ico (0 : ℝ) τ = ⋃ n : ℕ, Icc (0 : ℝ) (seq_t n) := by
          ext t; simp only [mem_Ico, mem_iUnion, mem_Icc]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans_lt (hseq_ico n).2⟩⟩
          obtain ⟨n, hn⟩ := (hseq_lim.eventually (Ioi_mem_nhds h2)).exists
          exact ⟨n, h1, hn.le⟩
        rw [hIco_u, ae_restrict_iUnion_iff]
        intro n
        have hn_lt : (seq_t n : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 (hseq_ico n).2
        filter_upwards [hmem.2.2.2.2.2.2.2.1 (seq_t n) (hseq_ico n).1 hn_lt,
          ae_restrict_mem measurableSet_Icc] with t ht_sub ht_mem
        have ht_lt : t < τ := ht_mem.2.trans_lt (hseq_ico n).2
        rw [(hl t ht_lt).1, (hl t ht_lt).2.1, (hl t ht_lt).2.2]
        exact ht_sub
      · have he₁_sub := hmem₁.2.2.2.2.2.2.2.1 T₂ hT₂_pos.le hT₂_lt
        have hpre : (fun t : ℝ ↦ t - τ) ⁻¹' Icc 0 T₂ = Icc τ (τ + T₂) := by
          ext t; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
            constructor <;> linarith
        have hmp : MeasurePreserving (fun t : ℝ ↦ t - τ)
            (volume.restrict (Icc τ (τ + T₂))) (volume.restrict (Icc 0 T₂)) := by
          have h := (measurePreserving_sub_right volume τ).restrict_preimage
            (measurableSet_Icc (a := (0 : ℝ)) (b := T₂))
          rwa [hpre] at h
        have h_ae_shift := hmp.quasiMeasurePreserving.ae he₁_sub
        filter_upwards [h_ae_shift, ae_restrict_mem measurableSet_Icc] with t ht_sub ht_mem
        rw [(hr t ht_mem.1).1, (hr t ht_mem.1).2.1, (hr t ht_mem.1).2.2]
        exact ht_sub
    have h_int_sum_all : IntervalIntegrable (fun s ↦ v' s + w' s) volume 0 (τ + T₂) := by
      have : Fact (volume (Icc (0 : ℝ) (τ + T₂)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact ((hv'_lp.integrable (by norm_num)).add (hw'_lp.integrable (by norm_num))).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hF_tau : F xHat = F x₀ - ∫ s in (0 : ℝ)..τ, (v' s + w' s) := by
      have h_int_0τ : IntervalIntegrable (fun s ↦ v' s + w' s) volume 0 τ :=
        h_int_sum_all.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2
          (Or.inl ⟨hτ_pos.le, by linarith⟩)))
      have h_icc_0τ : IntegrableOn (fun s ↦ v' s + w' s) (Icc 0 τ) volume := by
        have : Fact (volume (Icc (0 : ℝ) (τ + T₂)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
        exact ((hv'_lp.integrable (by norm_num)).add (hw'_lp.integrable (by norm_num))).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right (by linarith)) le_rfl)
      have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := τ)
        (f := fun s ↦ v' s + w' s) (μ := volume) (by rwa [uIcc_of_le hτ_pos.le])
      rw [uIcc_of_le hτ_pos.le] at hprim
      have hF_cont : ContinuousAt F xHat := by
        obtain ⟨_, U, hU, hLip⟩ := isLocallyLipschitzOn_iff.1 hstand.lipF xHat hxHat_Ω
        exact hLip.continuousOn.continuousAt hU
      have hlhs_tend : Tendsto (fun t ↦ F (e.x t)) (𝓝[<] τ) (𝓝 (F xHat)) :=
        hF_cont.tendsto.comp hx_tend_left
      have hrhs_tend : Tendsto (fun t ↦ F x₀ - ∫ s in (0 : ℝ)..t, (v' s + w' s)) (𝓝[<] τ)
          (𝓝 (F x₀ - ∫ s in (0 : ℝ)..τ, (v' s + w' s))) := by
        refine tendsto_const_nhds.sub ((hprim τ ⟨hτ_pos.le, le_rfl⟩).tendsto.mono_left ?_)
        exact le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hτ_pos)
          fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
      refine tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT hτ_pos] with t ht
      have ht_lt : (t : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 ht.2
      have hFt := hmem.2.2.2.2.2.2.2.2.1 t ht.1.le ht_lt
      have hint_eq : ∫ s in (0 : ℝ)..t, (e.v s + e.w s) = ∫ s in (0 : ℝ)..t, (v' s + w' s) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne_t] with s hst hs_uIoc
        rw [uIoc_of_le ht.1.le] at hs_uIoc
        have hs_lt : s < τ := (lt_of_le_of_ne hs_uIoc.2 hst).trans ht.2
        rw [(hl s hs_lt).2.1, (hl s hs_lt).2.2]
      rw [hFt, hint_eq]
    have hx'_F_eq : ∀ t ∈ Icc (0 : ℝ) (τ + T₂),
        F (x' t) = F x₀ - ∫ s in (0 : ℝ)..t, (v' s + w' s) := fun t ht ↦ by
      rcases lt_or_ge t τ with hlt | hge
      · rw [(hl t hlt).1, hmem.2.2.2.2.2.2.2.2.1 t ht.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 hlt)]
        congr 1
        refine intervalIntegral.integral_congr_ae ?_
        have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne_t] with s hst hs_uIoc
        rw [uIoc_of_le ht.1] at hs_uIoc
        have hs_lt : s < τ := (lt_of_le_of_ne hs_uIoc.2 hst).trans hlt
        rw [(hl s hs_lt).2.1, (hl s hs_lt).2.2]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := τ)
          (c := t)
          (h_int_sum_all.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2
            (Or.inl ⟨hτ_pos.le, by linarith⟩))))
          (h_int_sum_all.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.2 (Or.inl ⟨hτ_pos.le, by linarith⟩))
            (Set.mem_uIcc.2 (Or.inl ⟨hτ_pos.le.trans hge, ht.2⟩))))
        have hr_eq : ∫ s in τ..t, (v' s + w' s) = ∫ s in (0 : ℝ)..(t - τ), (e₁.v s + e₁.w s) := by
          have hcongr : ∫ s in τ..t, (v' s + w' s) =
              ∫ s in τ..t, (e₁.v (s - τ) + e₁.w (s - τ)) := by
            refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
            rw [uIoc_of_le hge] at hs
            rw [(hr s hs.1.le).2.1, (hr s hs.1.le).2.2]
          rw [hcongr, intervalIntegral.integral_comp_sub_right (fun s ↦ e₁.v s + e₁.w s) τ,
            sub_self]
        have ht_lt_T1 : t - τ < T₁ := by
          have ht2 : t - τ ≤ T₂ := by linarith [ht.2]
          have hhalf : T₂ < T₁ := by dsimp [T₂]; linarith
          exact ht2.trans_lt hhalf
        have hF₁ := hmem₁.2.2.2.2.2.2.2.2.1 (t - τ) (sub_nonneg.2 hge)
          (hT₁_coe ▸ EReal.coe_lt_coe_iff.2 ht_lt_T1)
        rw [(hr t hge).1, hF₁, hF_tau, ← hsplit, hr_eq]; abel
    let V' : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x' t)).toReal
    let V_L : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (xL t)).toReal
    have hVL_anti : AntitoneOn V_L (Icc 0 τ) := by
      have hVL_lt : ∀ s t, 0 ≤ s → s ≤ t → t < τ → V_L t ≤ V_L s := fun s t hs hst ht ↦ by
        have ht_lt : (t : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 ht
        have hs_lt : s < τ := hst.trans_lt ht
        have hdesc := extSol_energy_antitone_aux he hs hst ht_lt
        have hnn : 0 ≤ ρ * ∫ r in s..t, ‖deriv e.x r‖ ^ 2 :=
          mul_nonneg hρ.le (intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _)
        dsimp [V_L]
        rw [show xL s = e.x s by simp [xL, hs_lt], show xL t = e.x t by simp [xL, ht]]
        linarith
      have hVL_tau : ∀ s ∈ Ico (0 : ℝ) τ, V_L τ ≤ V_L s := fun s hs ↦ by
        refine le_of_forall_pos_le_add fun eps heps ↦ ?_
        have hlt_obj : (((objFun φ₁ φ₂ xHat).toReal - eps : ℝ) : EReal) < objFun φ₁ φ₂ xHat := by
          conv_rhs => rw [← EReal.coe_toReal hxHat_top hxHat_bot]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        obtain ⟨t, htl, hts, ht_lt⟩ :=
          ((hx_tend_left.eventually (hstand.lsc_objFun xHat _ hlt_obj)).and
          (Ico_mem_nhdsLT hs.2)).exists
        have ht_fin := hmem.2.2.2.2.1 t (hs.1.trans hts)
          (htau_coe ▸ EReal.coe_lt_coe_iff.2 ht_lt)
        rw [gt_iff_lt, ← EReal.coe_toReal ht_fin.2 ht_fin.1, EReal.coe_lt_coe_iff] at htl
        have hst : V_L t ≤ V_L s := hVL_lt s t hs.1 hts ht_lt
        have hVt : V_L t = (objFun φ₁ φ₂ (e.x t)).toReal := by simp [V_L, xL, ht_lt]
        have hVtau : V_L τ = (objFun φ₁ φ₂ xHat).toReal := by simp [V_L, xL]
        linarith
      intro s hs t ht hst
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rcases eq_or_lt_of_le hst with rfl | hs_lt
        · exact le_rfl
        · exact hVL_tau s ⟨hs.1, hs_lt⟩
      · exact hVL_lt s t hs.1 hst ht_lt
    have hVL_tend : Tendsto V_L (𝓝[<] τ) (𝓝 (V_L τ)) :=
      tendsto_objFun_left_of_plr_L2_aux hstand he htau_coe hτ_pos hEsup_nn hxHat_Ω hxHat_top
        hx_dist_xHat hx_tend_left he_v_lp_τ hseq_ico hseq_lim
        (fun t ht ↦ by simp [V_L, xL, ht]) (by simp [V_L, hxL_τ]) hVL_anti
    have hVL_ac : ODE.IsAbsolutelyContinuousOn V_L 0 τ := by
      have hint_V : IntervalIntegrable (deriv V_L) volume 0 τ :=
        antitoneOn_intervalIntegrable_deriv hτ_pos.le hVL_anti
      have hVL_ac_b : ∀ b ∈ Ico (0 : ℝ) τ, ODE.IsAbsolutelyContinuousOn V_L 0 b := fun b hb ↦ by
        have hb_lt : (b : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 hb.2
        obtain ⟨u, hu_int, hu_rep⟩ := hmem.2.2.2.2.2.1 b hb.1 hb_lt
        refine ⟨u, hu_int, fun t ht ↦ ?_⟩
        have ht_lt : t < τ := ht.2.trans_lt hb.2
        have h0 : V_L 0 = (objFun φ₁ φ₂ (e.x 0)).toReal := by simp [V_L, xL, hτ_pos]
        have htb : V_L t = (objFun φ₁ φ₂ (e.x t)).toReal := by simp [V_L, xL, ht_lt]
        rw [h0, htb]
        exact hu_rep t ht
      refine ⟨deriv V_L, hint_V, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hint_icc : IntegrableOn (deriv V_L) (Icc 0 τ) volume := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_pos.le).1 hint_V
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := τ)
          (f := deriv V_L) (μ := volume) (by rwa [uIcc_of_le hτ_pos.le])
        rw [uIcc_of_le hτ_pos.le] at hprim
        have htend_rhs : Tendsto (fun s ↦ V_L 0 + ∫ r in (0 : ℝ)..s, deriv V_L r) (𝓝[<] τ)
            (𝓝 (V_L 0 + ∫ r in (0 : ℝ)..τ, deriv V_L r)) := by
          refine tendsto_const_nhds.add ((hprim τ ⟨hτ_pos.le, le_rfl⟩).tendsto.mono_left ?_)
          exact le_inf nhdsWithin_le_nhds
            (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hτ_pos)
            fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
        refine tendsto_nhds_unique hVL_tend (htend_rhs.congr' ?_)
        filter_upwards [Ioo_mem_nhdsLT hτ_pos] with s hs
        have hsub := (hVL_ac_b s ⟨hs.1.le, hs.2⟩).integral_deriv_eq_sub hs.1.le
        rw [hsub, add_sub_cancel]
      · have hsub := (hVL_ac_b t ⟨ht.1, hlt⟩).integral_deriv_eq_sub ht.1
        rw [hsub, add_sub_cancel]
    have hV'_ac : ODE.IsAbsolutelyContinuousOn V' 0 (τ + T₂) := by
      refine isAbsCont_piecewise_aux hτ_pos.le (by linarith) hVL_ac
        (by simpa [sub_self] using hmem₁.2.2.2.2.2.1 T₂ hT₂_pos.le hT₂_lt)
        (by simp [V_L, hxL_τ, hmem₁.2.2.1])
        (fun t ht ↦ by simp [V', V_L, x', xL, ht.2])
        (fun t ht ↦ by simp [V', x', not_lt.2 ht.1])
    have hx'_energy : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ τ + T₂ →
        ((ρ * ∫ r in s..t, ‖deriv x' r‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x' t) ≤
          objFun φ₁ φ₂ (x' s) := by
      have h_desc_real : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ τ + T₂ →
          ρ * ∫ r in s..t, ‖deriv x' r‖ ^ 2 ≤ V' s - V' t := by
        have h_left : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < τ →
            ρ * ∫ r in s..t, ‖deriv x' r‖ ^ 2 ≤ V' s - V' t := fun s t hs hst ht ↦ by
          have hdesc := extSol_energy_antitone_aux he hs hst (htau_coe ▸ EReal.coe_lt_coe_iff.2 ht)
          have hint_eq : ∫ r in s..t, ‖deriv x' r‖ ^ 2 = ∫ r in s..t, ‖deriv e.x r‖ ^ 2 := by
            refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr_uIoc ↦ ?_)
            rw [uIoc_of_le hst] at hr_uIoc
            have hr_lt : r < τ := hr_uIoc.2.trans_lt ht
            have hev : x' =ᶠ[𝓝 r] e.x :=
              Filter.eventually_of_mem (Iio_mem_nhds hr_lt) fun u hu ↦ (hl u (mem_Iio.1 hu)).1
            rw [hev.deriv_eq]
          have hVs : V' s = (objFun φ₁ φ₂ (e.x s)).toReal := by
            dsimp [V']; rw [(hl s (hst.trans_lt ht)).1]
          have hVt : V' t = (objFun φ₁ φ₂ (e.x t)).toReal := by
            dsimp [V']; rw [(hl t ht).1]
          calc ρ * ∫ r in s..t, ‖deriv x' r‖ ^ 2
              = ρ * ∫ r in s..t, ‖deriv e.x r‖ ^ 2 := by rw [hint_eq]
            _ ≤ (objFun φ₁ φ₂ (e.x s)).toReal - (objFun φ₁ φ₂ (e.x t)).toReal := hdesc
            _ = V' s - V' t := by rw [hVs, hVt]
        have h_right : ∀ s t : ℝ, τ ≤ s → s ≤ t → t ≤ τ + T₂ →
            ρ * ∫ r in s..t, ‖deriv x' r‖ ^ 2 ≤ V' s - V' t := fun s t hs hst ht ↦ by
          have ht_lt_T1 : t - τ < T₁ := by
            have ht2 : t - τ ≤ T₂ := by linarith
            have hhalf : T₂ < T₁ := by dsimp [T₂]; linarith
            exact ht2.trans_lt hhalf
          have hdesc := extSol_energy_antitone_aux he₁ (sub_nonneg.2 hs) (sub_le_sub_right hst τ)
            (hT₁_coe ▸ EReal.coe_lt_coe_iff.2 ht_lt_T1)
          have hint_eq : ∫ r in s..t, ‖deriv x' r‖ ^ 2 =
              ∫ r in (s - τ)..(t - τ), ‖deriv e₁.x r‖ ^ 2 := by
            have hcongr : ∫ r in s..t, ‖deriv x' r‖ ^ 2 =
                ∫ r in s..t, ‖deriv e₁.x (r - τ)‖ ^ 2 := by
              refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr_uIoc ↦ ?_)
              rw [uIoc_of_le hst] at hr_uIoc
              have hr_gt : τ < r := hs.trans_lt hr_uIoc.1
              have hev : x' =ᶠ[𝓝 r] fun u ↦ e₁.x (u - τ) :=
                Filter.eventually_of_mem (Ioi_mem_nhds hr_gt) fun u hu ↦
                  (hr u (mem_Ioi.1 hu).le).1
              rw [hev.deriv_eq]
              congr 2
              simpa using (deriv_comp_sub_const (f := e₁.x) τ r)
            rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ‖deriv e₁.x r‖ ^ 2) τ]
          have hVs : V' s = (objFun φ₁ φ₂ (e₁.x (s - τ))).toReal := by
            dsimp [V']; rw [(hr s hs).1]
          have hVt : V' t = (objFun φ₁ φ₂ (e₁.x (t - τ))).toReal := by
            dsimp [V']; rw [(hr t (hs.trans hst)).1]
          calc ρ * ∫ r in s..t, ‖deriv x' r‖ ^ 2
              = ρ * ∫ r in (s - τ)..(t - τ), ‖deriv e₁.x r‖ ^ 2 := by rw [hint_eq]
            _ ≤ (objFun φ₁ φ₂ (e₁.x (s - τ))).toReal - (objFun φ₁ φ₂ (e₁.x (t - τ))).toReal :=
                hdesc
            _ = V' s - V' t := by rw [hVs, hVt]
        have h_to_tau : ∀ s : ℝ, 0 ≤ s → s ≤ τ →
            ρ * ∫ r in s..τ, ‖deriv x' r‖ ^ 2 ≤ V' s - V' τ := fun s hs hst ↦ by
          rcases eq_or_lt_of_le hst with rfl | hs_lt
          · simp
          have hdx_icc : IntegrableOn (fun r ↦ ‖deriv x' r‖ ^ 2) (Icc 0 (τ + T₂)) volume :=
            ((hx'_dx_lp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun _ ↦ by simp))
          have hdx_sτ : IntegrableOn (fun r ↦ ‖deriv x' r‖ ^ 2) (uIcc s τ) volume := by
            rw [uIcc_of_le hs_lt.le]
            exact hdx_icc.mono_set (Icc_subset_Icc hs (by linarith))
          have hprim := intervalIntegral.continuousOn_primitive_interval (a := s) (b := τ)
            (f := fun r ↦ ‖deriv x' r‖ ^ 2) (μ := volume) hdx_sτ
          rw [uIcc_of_le hs_lt.le] at hprim
          have hlhs_tend : Tendsto (fun b ↦ ρ * ∫ r in s..b, ‖deriv x' r‖ ^ 2) (𝓝[<] τ)
              (𝓝 (ρ * ∫ r in s..τ, ‖deriv x' r‖ ^ 2)) := by
            refine tendsto_const_nhds.mul ((hprim τ ⟨hs_lt.le, le_rfl⟩).tendsto.mono_left ?_)
            exact le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
              (Ioo_mem_nhdsLT hs_lt) fun b hb ↦ ⟨hb.1.le, hb.2.le⟩))
          have hrhs_tend : Tendsto (fun b ↦ V' s - V' b) (𝓝[<] τ) (𝓝 (V' s - V' τ)) := by
            have hV_τ : V' τ = V_L τ := by simp [V', V_L, hx'_τ, hxL_τ]
            rw [hV_τ]
            refine tendsto_const_nhds.sub (hVL_tend.congr' ?_)
            filter_upwards [Ioo_mem_nhdsLT hτ_pos] with b hb
            simp [V', V_L, x', xL, hb.2]
          refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
          filter_upwards [Ioo_mem_nhdsLT hs_lt] with b hb
          exact h_left s b hs hb.1.le hb.2
        intro s t hs hst ht
        rcases lt_or_ge t τ with hlt | hge_t
        · exact h_left s t hs hst hlt
        · rcases lt_or_ge s τ with hlt_s | hge_s
          · have hdx_icc : IntegrableOn (fun r ↦ ‖deriv x' r‖ ^ 2) (Icc 0 (τ + T₂)) volume :=
              ((hx'_dx_lp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
                (Eventually.of_forall fun _ ↦ by simp))
            have hdx_all : IntervalIntegrable (fun r ↦ ‖deriv x' r‖ ^ 2) volume 0 (τ + T₂) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
                (hdx_icc.mono_set Ioc_subset_Icc_self)
            have h1_int : IntervalIntegrable (fun r ↦ ‖deriv x' r‖ ^ 2) volume s τ :=
              hdx_all.mono_set (by
                rw [uIcc_of_le hlt_s.le, uIcc_of_le (by linarith)]
                exact Icc_subset_Icc hs (by linarith))
            have h2_int : IntervalIntegrable (fun r ↦ ‖deriv x' r‖ ^ 2) volume τ t :=
              hdx_all.mono_set (by
                rw [uIcc_of_le hge_t, uIcc_of_le (by linarith)]
                exact Icc_subset_Icc hτ_pos.le ht)
            have hsplit := intervalIntegral.integral_add_adjacent_intervals h1_int h2_int
            have h1 := h_to_tau s hs hlt_s.le
            have h2 := h_right τ t le_rfl hge_t ht
            rw [← hsplit]; linarith
          · exact h_right s t hge_s hst ht
      intro s t hs hst ht
      have hs_fin := hx'_fin s ⟨hs, hst.trans ht⟩
      have ht_fin := hx'_fin t ⟨hs.trans hst, ht⟩
      have hreal := h_desc_real s t hs hst ht
      dsimp only [V'] at hreal
      rw [← EReal.coe_toReal ht_fin.2 ht_fin.1, ← EReal.coe_toReal hs_fin.2 hs_fin.1,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    let e' : ExtSol E := ⟨x', v', w', ((τ + T₂ : ℝ) : EReal)⟩
    have he'_mem : e' ∈ extSolSet φ₁ φ₂ F Ω x₀ ρ := by
      refine mem_extSolSet_iff.2 ⟨EReal.coe_pos.2 (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht hlt
        exact hx'_mem_Ω t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩
      · dsimp [e']
        rw [(hl 0 hτ_pos).1, hmem.2.2.1]
      · intro b hb hlt
        exact hx'_ac_all.mono le_rfl hb (EReal.coe_lt_coe_iff.1 hlt).le
      · intro t ht hlt
        exact hx'_fin t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩
      · intro b hb hlt
        exact hV'_ac.mono le_rfl hb (EReal.coe_lt_coe_iff.1 hlt).le
      · intro b _ hlt
        have hsub : Icc 0 b ⊆ Icc 0 (τ + T₂) := Icc_subset_Icc_right (EReal.coe_lt_coe_iff.1 hlt).le
        exact ⟨hv'_lp.mono_measure (Measure.restrict_mono hsub le_rfl),
          hw'_lp.mono_measure (Measure.restrict_mono hsub le_rfl),
          hx'_dx_lp.mono_measure (Measure.restrict_mono hsub le_rfl)⟩
      · intro b _ hlt
        have hsub : Icc 0 b ⊆ Icc 0 (τ + T₂) := Icc_subset_Icc_right (EReal.coe_lt_coe_iff.1 hlt).le
        exact ae_restrict_of_ae_restrict_of_subset hsub hx'_sub_ae
      · intro t ht hlt
        exact hx'_F_eq t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩
      · intro s t hs hst hlt
        exact hx'_energy s t hs hst (EReal.coe_lt_coe_iff.1 hlt).le
    have he'_rel : extSolRel e e' := by
      refine extSolRel_iff.2 ⟨htau_coe ▸ EReal.coe_le_coe_iff.2 (by linarith), fun t _ hlt ↦ ?_⟩
      have hlt' : t < τ := EReal.coe_lt_coe_iff.1 (htau_coe.symm ▸ hlt)
      exact hl t hlt'
    have hmax_le := he_max e' he'_mem he'_rel
    rw [← htau_coe, EReal.coe_le_coe_iff] at hmax_le
    linarith
  have hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn e.x 0 b := fun b hb ↦
    hmem.2.2.2.1 b hb (htau_top ▸ EReal.coe_lt_top b)
  have hx_mem : ∀ t ≥ (0 : ℝ), e.x t ∈ Ω := fun t ht ↦
    hmem.2.1 t ht (htau_top ▸ EReal.coe_lt_top t)
  have hv_lp : ∀ b ≥ (0 : ℝ), MemLp e.v 2 (volume.restrict (Icc 0 b)) ∧
      MemLp e.w 2 (volume.restrict (Icc 0 b)) := fun b hb ↦
    ⟨(hmem.2.2.2.2.2.2.1 b hb (htau_top ▸ EReal.coe_lt_top b)).1,
      (hmem.2.2.2.2.2.2.1 b hb (htau_top ▸ EReal.coe_lt_top b)).2.1⟩
  have hv_sub : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) ∧
      e.w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (e.x t) := by
    have hIci_u : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ ⟨Nat.floor t, ht, (Nat.lt_floor_add_one t).le⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hIci_u, ae_restrict_iUnion_iff]
    intro n
    exact hmem.2.2.2.2.2.2.2.1 ((n : ℝ) + 1) (by positivity)
      (htau_top ▸ EReal.coe_lt_top ((n : ℝ) + 1))
  have hsol : IsNewtonSolution φ₁ φ₂ F x₀ e.x :=
    equivalence_prop_of_integral hstand.lipF hmem.2.2.1 hx_ac hx_mem hv_lp hv_sub
      fun t ht ↦ hmem.2.2.2.2.2.2.2.2.1 t ht (htau_top ▸ EReal.coe_lt_top t)
  refine ⟨e.x, isEnergeticWith_iff.2 ⟨hsol, hρ, fun b hb ↦
    (hmem.2.2.2.2.2.2.1 b hb (htau_top ▸ EReal.coe_lt_top b)).2.2,
    fun s t hs hst ↦ hmem.2.2.2.2.2.2.2.2.2 s t hs hst (htau_top ▸ EReal.coe_lt_top t)⟩,
    fun b hb ↦ hmem.2.2.2.2.2.1 b hb (htau_top ▸ EReal.coe_lt_top b)⟩

end GlobalExistenceHelpers

end Papers.arxiv_2412_05952
