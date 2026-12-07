module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2412_11554.BregmanTruncation
public import Papers.arxiv_2412_11554.Defs

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2412_11554.EmpiricalProcessTools
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Restricted Strong Convexity for ACCORD

This module formalizes the Rademacher complexity bound, the fixed-radius peeling concentration
event, and the uniform restricted strong convexity theorem for the empirical ACCORD Bregman
remainder from Section 4.1 and Supplement A.4 of arXiv:2412.11554v4, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Matrix

section RestrictedStrongConvexity

private lemma rsc_expect_sup_rademacher_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} (hindep : iIndepFun X μ) (hX_aem : ∀ k, AEMeasurable (X k) μ)
    {K ν_sg r : ℝ} (hK_pos : 0 < K) (hν_nn : 0 ≤ ν_sg) (hr : 0 ≤ r)
    (hX_subG : ∀ (k : Fin n) (j : Fin p),
      HasSubgaussianMGF (fun ω ↦ X k ω j) (ν_sg ^ 2).toNNReal μ)
    {D : Set (Fin p → ℝ)} (hD_ne : D.Nonempty) (hD_count : D.Countable)
    (hD_sub : D ⊆ {y : Fin p → ℝ | (∑ j : Fin p, y j ^ 2 = 1) ∧ ∑ j : Fin p, |y j| ≤ r}) :
    let με : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
    let f_quad : (Fin p → ℝ) → (Fin p → ℝ) → ℝ :=
      fun y x ↦ -quadTrunc K (∑ j : Fin p, x j * y j)
    ∫ q : Ω × (Fin n → ℝ),
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, q.2 k * f (X k q.1)) ''
        (f_quad '' D)) ∂(μ.prod με) ≤
      2 * Real.sqrt 2 * K * ν_sg * r * Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) := by
  intro με f_quad
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hquad_cont : Continuous (quadTrunc K) := by
    rw [quadTrunc_def]; exact (continuous_pow 2).min continuous_const
  let f_lin : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun y x ↦ ∑ j : Fin p, x j * y j
  let ℱ_lin : Set ((Fin p → ℝ) → ℝ) := f_lin '' D
  have hℱl_meas : ∀ f ∈ ℱ_lin, Measurable f := by
    rintro _ ⟨y, _, rfl⟩; exact (by fun_prop : Continuous (f_lin y)).measurable
  let ε : Fin n → (Fin n → ℝ) → ℝ := fun k z ↦ z k
  have hindep_ε : iIndepFun ε με := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw_ε : ∀ k : Fin n, HasLaw (ε k) TauCeti.Probability.rademacherMeasure με := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
     (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) k).map_eq⟩
  have hpull : ∀ q : Ω × (Fin n → ℝ),
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, q.2 k * f (X k q.1)) ''
        (f_quad '' D)) =
      (1 / (n : ℝ)) * sSup ((fun f : (Fin p → ℝ) → ℝ ↦
        ∑ k : Fin n, ε k q.2 * (-quadTrunc K (f (X k q.1)))) '' ℱ_lin) := fun q ↦ by
    have himg1 : ((fun f : (Fin p → ℝ) → ℝ ↦
        (1 / (n : ℝ)) * ∑ k : Fin n, q.2 k * f (X k q.1)) '' (f_quad '' D)) =
        (fun y : Fin p → ℝ ↦ (1 / (n : ℝ)) *
          ∑ k : Fin n, ε k q.2 * (-quadTrunc K (f_lin y (X k q.1)))) '' D := by
      simp only [Set.image_image]; rfl
    have himg2 : ((fun f : (Fin p → ℝ) → ℝ ↦
        ∑ k : Fin n, ε k q.2 * (-quadTrunc K (f (X k q.1)))) '' ℱ_lin) =
        (fun y : Fin p → ℝ ↦
          ∑ k : Fin n, ε k q.2 * (-quadTrunc K (f_lin y (X k q.1)))) '' D := by
      simp only [ℱ_lin, Set.image_image]
    have hbdd_D : BddAbove ((fun y : Fin p → ℝ ↦
        ∑ k : Fin n, ε k q.2 * (-quadTrunc K (f_lin y (X k q.1)))) '' D) := by
      refine ⟨∑ k : Fin n, |ε k q.2| * K ^ 2, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_))
      rw [abs_mul, abs_neg, abs_of_nonneg (quadTrunc_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (quadTrunc_le_sq_right _ _) (abs_nonneg _)
    rw [himg1, himg2, csSup_const_mul_image hD_ne hbdd_D (by positivity)]
  have hG_int : ∀ k : Fin n, Integrable (fun ω ↦ ∑ j : Fin p, |X k ω j|) μ :=
    fun k ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hX_subG k j).integrable.norm
  have hy_abs_le1 : ∀ y ∈ D, ∀ j : Fin p, |y j| ≤ 1 := fun y hyD j ↦ by
    have hj2 : y j ^ 2 ≤ 1 := by
      rw [← (hD_sub hyD).1]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (y j)]
  have hcont_ineq := ledoux_talagrand_contraction_le hX_aem hindep_ε hlaw_ε
    (hD_ne.image f_lin) (hD_count.image f_lin) hℱl_meas hG_int
    (fun f hf x ↦ by
      rcases hf with ⟨y, hyD, rfl⟩
      calc |∑ j : Fin p, x j * y j|
          ≤ ∑ j : Fin p, |x j * y j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin p, |x j| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hy_abs_le1 y hyD j))
    (show 0 ≤ 2 * K by positivity) (fun _ u ↦ -quadTrunc K u)
    (fun _ u v ↦ by rw [neg_sub_neg, abs_sub_comm]; exact abs_quadTrunc_sub_le hK_pos.le u v)
  let hne_p : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let M_sup : Ω × (Fin n → ℝ) → ℝ := fun q ↦
    Finset.univ.sup' hne_p fun j ↦ |(1 / (n : ℝ)) * ∑ k : Fin n, ε k q.2 * X k q.1 j|
  have hholder_pt : ∀ q : Ω × (Fin n → ℝ),
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦ ∑ k : Fin n, ε k q.2 * f (X k q.1)) '' ℱ_lin) ≤
        (n : ℝ) * r * M_sup q := fun q ↦ by
    refine csSup_le ((hD_ne.image f_lin).image _) ?_
    rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
    dsimp only [f_lin]
    have hswap : (∑ k : Fin n, ε k q.2 * ∑ j : Fin p, X k q.1 j * y j) =
        (n : ℝ) * ∑ j : Fin p, ((1 / (n : ℝ)) * ∑ k : Fin n, ε k q.2 * X k q.1 j) * y j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp
    rw [hswap]
    have hM_nn : 0 ≤ M_sup q := (abs_nonneg _).trans
      (Finset.le_sup' (fun l ↦ |(1 / (n : ℝ)) * ∑ k, ε k q.2 * X k q.1 l|)
        (Finset.mem_univ ⟨0, hp⟩))
    have h1 : ∑ j : Fin p, ((1 / (n : ℝ)) * ∑ k : Fin n, ε k q.2 * X k q.1 j) * y j ≤
        r * M_sup q := by
      calc ∑ j : Fin p, ((1 / (n : ℝ)) * ∑ k : Fin n, ε k q.2 * X k q.1 j) * y j
          ≤ ∑ j : Fin p, |((1 / (n : ℝ)) * ∑ k : Fin n, ε k q.2 * X k q.1 j) * y j| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ j : Fin p, M_sup q * |y j| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (Finset.le_sup'
              (fun l ↦ |(1 / (n : ℝ)) * ∑ k, ε k q.2 * X k q.1 l|) (Finset.mem_univ j))
              (abs_nonneg _)
        _ = M_sup q * ∑ j : Fin p, |y j| := (Finset.mul_sum _ _ _).symm
        _ ≤ r * M_sup q := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hD_sub hyD).2 hM_nn
    nlinarith
  have haem1 : AEMeasurable (fun q : Ω × (Fin n → ℝ) ↦ fun k ↦ X k q.1) (μ.prod με) :=
    (aemeasurable_pi_iff.mpr hX_aem).comp_fst
  have hMsup_int : Integrable M_sup (μ.prod με) := by
    have hcont_M : Continuous (fun x : (Fin n → Fin p → ℝ) × (Fin n → ℝ) ↦
        Finset.univ.sup' hne_p fun j ↦ |(1 / (n : ℝ)) * ∑ k : Fin n, ε k x.2 * x.1 k j|) :=
      Continuous.finset_sup'_apply _ fun j _ ↦ by dsimp only [ε]; fun_prop
    have hdom : Integrable
        (fun q : Ω × (Fin n → ℝ) ↦ (1 / (n : ℝ)) * ∑ k : Fin n, ∑ j : Fin p, |X k q.1 j|)
        (μ.prod με) := by
      have h1 : Integrable (fun ω : Ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, ∑ j : Fin p, |X k ω j|) μ :=
        (integrable_finsetSum _ fun k _ ↦ hG_int k).const_mul _
      simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono'
      (hcont_M.measurable.comp_aemeasurable
        (haem1.prodMk measurable_snd.aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_eq_one_rademacherPi n)]
      with q hq
    have hnn : 0 ≤ M_sup q := (abs_nonneg _).trans
      (Finset.le_sup' (fun l ↦ |(1 / (n : ℝ)) * ∑ k, ε k q.2 * X k q.1 l|)
        (Finset.mem_univ ⟨0, hp⟩))
    rw [Real.norm_of_nonneg hnn]
    refine (Finset.sup'_le_iff hne_p _).mpr fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    refine Finset.sum_le_sum (g := fun k : Fin n ↦ ∑ l : Fin p, |X k q.1 l|) fun k _ ↦ ?_
    have hk : |ε k q.2 * X k q.1 j| = |X k q.1 j| := by
      rcases hq k with h1 | h1 <;> simp [ε, h1]
    rw [hk]
    exact Finset.single_le_sum (fun (l : Fin p) _ ↦ abs_nonneg (X k q.1 l)) (Finset.mem_univ j)
  have hMsup_bound : ∫ q : Ω × (Fin n → ℝ), M_sup q ∂(μ.prod με) ≤
      (ν_sg / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (p : ℝ))) := by
    rw [integral_prod_symm _ hMsup_int]
    refine (integral_mono_ae hMsup_int.integral_prod_right (integrable_const _) ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    filter_upwards [ae_abs_eq_one_rademacherPi n] with z hz
    refine expect_max_abs_le_sqrt_two_log_two_mul hp (div_nonneg hν_nn (Real.sqrt_nonneg _))
      fun j ↦ ?_
    have hind_z : iIndepFun (fun k ω ↦ z k * X k ω j) μ :=
      hindep.comp (fun k x ↦ z k * x j) fun k ↦ measurable_const.mul (measurable_pi_apply j)
    have hsg_k : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun ω ↦ z k * X k ω j) (ν_sg ^ 2).toNNReal μ := fun k _ ↦
      hasSubgaussianMGF_const_mul_sq (hX_subG k j) (by rcases hz k with hk | hk <;> simp [hk])
    have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hind_z hsg_k
    have hbd : (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * ν_sg ^ 2) ≤ (ν_sg / Real.sqrt (n : ℝ)) ^ 2 := by
      simp_rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
      field_simp; rfl
    have hmul_sg : HasSubgaussianMGF (fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin n, z k * X k ω j)
        ((ν_sg / Real.sqrt (n : ℝ)) ^ 2).toNNReal μ := by
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · simpa [mul_assoc] using hsum_sg.integrable_exp_mul (t * (1 / (n : ℝ)))
      · rw [mgf_const_mul (1 / (n : ℝ))]
        refine (hsum_sg.mgf_le ((1 / (n : ℝ)) * t)).trans (Real.exp_le_exp.mpr ?_)
        rw [NNReal.coe_sum]
        simp_rw [Real.coe_toNNReal _ (sq_nonneg _), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        have hbd2 : ((n : ℝ) * ν_sg ^ 2) * ((1 / (n : ℝ)) * t) ^ 2 ≤
            (ν_sg / Real.sqrt (n : ℝ)) ^ 2 * t ^ 2 := by
          calc ((n : ℝ) * ν_sg ^ 2) * ((1 / (n : ℝ)) * t) ^ 2
              = ((1 / (n : ℝ)) ^ 2 * ((n : ℝ) * ν_sg ^ 2)) * t ^ 2 := by ring
            _ ≤ (ν_sg / Real.sqrt (n : ℝ)) ^ 2 * t ^ 2 :=
                mul_le_mul_of_nonneg_right hbd (sq_nonneg t)
        linarith
    simpa [ε] using hmul_sg
  have hHid_int : Integrable (fun q : Ω × (Fin n → ℝ) ↦
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦ ∑ k : Fin n, ε k q.2 * f (X k q.1)) '' ℱ_lin))
      (μ.prod με) := by
    have hm : Measurable (fun x : (Fin n → Fin p → ℝ) × (Fin n → ℝ) ↦
        sSup ((fun f : (Fin p → ℝ) → ℝ ↦ ∑ k : Fin n, ε k x.2 * f (x.1 k)) '' ℱ_lin)) :=
      Measurable.sSup (hD_count.image f_lin) fun f hf ↦ Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_snd).mul
          ((hℱl_meas f hf).comp ((measurable_pi_apply k).comp measurable_fst))
    have hdom : Integrable (fun q : Ω × (Fin n → ℝ) ↦ ∑ k : Fin n, ∑ j : Fin p, |X k q.1 j|)
        (μ.prod με) := by
      simpa [mul_one] using
        (integrable_finsetSum _ fun k _ ↦ hG_int k).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono'
      (hm.comp_aemeasurable (haem1.prodMk measurable_snd.aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_eq_one_rademacherPi n)]
      with q hq
    obtain ⟨f₀, hf₀⟩ := id (hD_ne.image f_lin)
    have hpt : ∀ f ∈ ℱ_lin, |∑ k : Fin n, ε k q.2 * f (X k q.1)| ≤
        ∑ k : Fin n, ∑ j : Fin p, |X k q.1 j| := by
      rintro _ ⟨y, hyD, rfl⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hk : |ε k q.2 * f_lin y (X k q.1)| = |f_lin y (X k q.1)| := by
        rcases hq k with h1 | h1 <;> simp [ε, h1]
      rw [hk]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hy_abs_le1 y hyD j))
    have hup : BddAbove ((fun f : (Fin p → ℝ) → ℝ ↦ ∑ k : Fin n, ε k q.2 * f (X k q.1)) ''
        ℱ_lin) := ⟨_, by rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hpt f hf)⟩
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, csSup_le ((hD_ne.image f_lin).image _) ?_⟩
    · have hlow := (neg_le_abs _).trans (hpt f₀ hf₀)
      exact (by linarith : -(∑ k, ∑ j, |X k q.1 j|) ≤ ∑ k, ε k q.2 * f₀ (X k q.1)).trans
        (le_csSup hup ⟨f₀, hf₀, rfl⟩)
    · rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hpt f hf)
  simp only [hpull]
  rw [integral_const_mul]
  have h3 : ∫ q : Ω × (Fin n → ℝ),
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦ ∑ k : Fin n, ε k q.2 * f (X k q.1)) '' ℱ_lin)
        ∂(μ.prod με) ≤
      (n : ℝ) * r * ((ν_sg / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (2 * (p : ℝ)))) :=
    (integral_mono hHid_int (hMsup_int.const_mul _) hholder_pt).trans <| by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hMsup_bound (by positivity)
  have h4 := hcont_ineq.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / (n : ℝ) by positivity)
  refine h5.trans_eq ?_
  have hlog_nn : 0 ≤ Real.log (2 * (p : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith)
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hlog_nn]
  have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp

private lemma rsc_fixed_radius_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {ν : Measure (Fin p → ℝ)} [IsProbabilityMeasure ν]
    {X : Fin n → Ω → Fin p → ℝ} (hindep : iIndepFun X μ)
    (hlaw : ∀ k : Fin n, HasLaw (X k) ν μ)
    {α K ν_sg : ℝ} (hα : 0 < α) (hK_pos : 0 < K) (hν_nn : 0 ≤ ν_sg)
    (hX_subG : ∀ (k : Fin n) (j : Fin p),
      HasSubgaussianMGF (fun ω ↦ X k ω j) (ν_sg ^ 2).toNNReal μ)
    (htrunc_ge : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      (3 / 4 : ℝ) * α ≤ ∫ x, quadTrunc K (∑ j : Fin p, x j * y j) ∂ν)
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ Bad : Set Ω, NullMeasurableSet Bad μ ∧
      μ.real Bad ≤
        Real.exp (-r ^ 2 * Real.log (2 * (p : ℝ)) / (16 * K ^ 4)) *
          Real.exp (-(α ^ 2 / (64 * K ^ 4)) * (n : ℝ)) ∧
      ∀ ω ∈ Badᶜ, ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) → (∑ j : Fin p, |y j| ≤ r) →
        α / 4 - (1 + 4 * Real.sqrt 2 * K * ν_sg) * r *
            Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) ≤
          (1 / (n : ℝ)) * ∑ k : Fin n, quadTrunc K (∑ j : Fin p, X k ω j * y j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hX_aem : ∀ k : Fin n, AEMeasurable (X k) μ := fun k ↦ (hlaw k).aemeasurable
  have hquad_cont : Continuous (quadTrunc K) := by
    rw [quadTrunc_def]; exact (continuous_pow 2).min continuous_const
  let Sr : Set (Fin p → ℝ) := {y | (∑ j : Fin p, y j ^ 2 = 1) ∧ ∑ j : Fin p, |y j| ≤ r}
  have hSr_ne : Sr.Nonempty := by
    refine ⟨Pi.single ⟨0, hp⟩ 1, ?_, ?_⟩
    · rw [Finset.sum_eq_single ⟨0, hp⟩ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    · rw [Finset.sum_eq_single ⟨0, hp⟩ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simpa using hr
  have : Nonempty ↥Sr := hSr_ne.to_subtype
  obtain ⟨D_sub, hD_count_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥Sr
  let D : Set (Fin p → ℝ) := Subtype.val '' D_sub
  have hD_ne : D.Nonempty := hD_dense.nonempty.image Subtype.val
  have hD_count : D.Countable := hD_count_sub.image Subtype.val
  have hD_sub : D ⊆ Sr := by rintro _ ⟨u, _, rfl⟩; exact u.2
  let μy : (Fin p → ℝ) → ℝ := fun y ↦ ∫ x, quadTrunc K (∑ j : Fin p, x j * y j) ∂ν
  have hμy_int : ∀ y : Fin p → ℝ,
      Integrable (fun x : Fin p → ℝ ↦ quadTrunc K (∑ j : Fin p, x j * y j)) ν := fun y ↦ by
    refine Integrable.of_bound (hquad_cont.comp (by fun_prop)).measurable.aestronglyMeasurable
      (K ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (quadTrunc_nonneg _ _)]; exact quadTrunc_le_sq_right _ _
  have hμy_bdd : ∀ y : Fin p → ℝ, 0 ≤ μy y ∧ μy y ≤ K ^ 2 := fun y ↦
    ⟨integral_nonneg fun _ ↦ quadTrunc_nonneg _ _,
     (integral_mono (hμy_int y) (integrable_const (K ^ 2)) fun _ ↦
       quadTrunc_le_sq_right _ _).trans_eq (by simp)⟩
  let f_quad : (Fin p → ℝ) → (Fin p → ℝ) → ℝ :=
    fun y x ↦ -quadTrunc K (∑ j : Fin p, x j * y j)
  let f_cent : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun y x ↦ f_quad y x + μy y
  let ℱ_cent : Set ((Fin p → ℝ) → ℝ) := f_cent '' D
  let ℱ_quad : Set ((Fin p → ℝ) → ℝ) := f_quad '' D
  have hℱc_meas : ∀ f ∈ ℱ_cent, Measurable f := by
    rintro _ ⟨y, _, rfl⟩
    exact ((hquad_cont.comp (by fun_prop)).neg.add continuous_const).measurable
  have hℱq_meas : ∀ f ∈ ℱ_quad, Measurable f := by
    rintro _ ⟨y, _, rfl⟩; exact ((hquad_cont.comp (by fun_prop)).neg).measurable
  have hℱc_bdd : ∀ f ∈ ℱ_cent, ∀ x : Fin p → ℝ, f x ∈ Set.Icc (-(K ^ 2)) (K ^ 2) := by
    rintro _ ⟨y, _, rfl⟩ x
    exact ⟨by linarith [quadTrunc_le_sq_right K (∑ j, x j * y j), (hμy_bdd y).1],
           by linarith [quadTrunc_nonneg K (∑ j, x j * y j), (hμy_bdd y).2]⟩
  let ZD : Ω → ℝ :=
    fun ω ↦ -sSup ((fun f : (Fin p → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (X k ω)) '' ℱ_cent)
  have hZD_aem : AEMeasurable ZD μ := by
    let gZ : (Fin n → Fin p → ℝ) → ℝ :=
      fun x ↦ -sSup ((fun f : (Fin p → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (x k)) '' ℱ_cent)
    have hgZ : Measurable gZ :=
      (Measurable.sSup (hD_count.image _) fun f hf ↦ measurable_const.mul
        (Finset.measurable_sum _ fun k _ ↦ (hℱc_meas f hf).comp (measurable_pi_apply k))).neg
    exact hgZ.comp_aemeasurable (aemeasurable_pi_iff.mpr hX_aem)
  set c4' : ℝ := 1 + 4 * Real.sqrt 2 * K * ν_sg
  set rad_term : ℝ := r * Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ))
  have hrad_nn : 0 ≤ rad_term := by positivity
  let Bad : Set Ω := {ω | ZD ω ≤ -(α / 2) - c4' * rad_term}
  let με : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let ε : Fin n → (Fin n → ℝ) → ℝ := fun k z ↦ z k
  have hindep_ε : iIndepFun ε με := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw_ε : ∀ k : Fin n, HasLaw (ε k) TauCeti.Probability.rademacherMeasure με := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
     (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) k).map_eq⟩
  have hsup_eq : ∀ ω : Ω,
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (X k ω)) '' ℱ_cent) =
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦
        (1 / (n : ℝ)) * (∑ k : Fin n, f (X k ω)) - ∫ x, f x ∂ν) '' ℱ_quad) := fun ω ↦ by
    congr 1; simp only [ℱ_cent, ℱ_quad, Set.image_image]
    refine Set.image_congr fun y _ ↦ ?_
    dsimp only [f_cent, f_quad, μy]
    rw [integral_neg, sub_neg_eq_add]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hsym := rademacher_symmetrization_sup_le hn hindep hlaw hindep_ε hlaw_ε
    (hD_count.image f_quad) hℱq_meas (sq_nonneg K) fun f hf x ↦ by
      rcases hf with ⟨y, _, rfl⟩
      simp only [f_quad, abs_neg, abs_of_nonneg (quadTrunc_nonneg _ _), quadTrunc_le_sq_right]
  have hrad := rsc_expect_sup_rademacher_le hn hp hindep hX_aem hK_pos hν_nn
    (zero_le_one.trans hr) hX_subG hD_ne hD_count hD_sub
  have hEZD : -(4 * Real.sqrt 2 * K * ν_sg * rad_term) ≤ ∫ ω, ZD ω ∂μ := by
    have h1 : -(∫ ω, ZD ω ∂μ) =
        ∫ ω, sSup ((fun f : (Fin p → ℝ) → ℝ ↦
          (1 / (n : ℝ)) * (∑ k : Fin n, f (X k ω)) - ∫ x, f x ∂ν) '' ℱ_quad) ∂μ := by
      dsimp only [ZD]; rw [integral_neg, neg_neg]; simp_rw [hsup_eq]
    have h2 : 2 * ∫ q : Ω × (Fin n → ℝ), sSup ((fun f : (Fin p → ℝ) → ℝ ↦
        (1 / (n : ℝ)) * ∑ k : Fin n, ε k q.2 * f (X k q.1)) '' ℱ_quad) ∂(μ.prod με) ≤
        4 * Real.sqrt 2 * K * ν_sg * rad_term := by
      have hmul := mul_le_mul_of_nonneg_left hrad zero_le_two
      dsimp only [rad_term]
      linarith
    linarith [hsym.trans h2]
  let δ_r : ℝ := α / 2 + rad_term
  have hBad_sub : Bad ⊆ {ω | ZD ω ≤ (∫ ω', ZD ω' ∂μ) - δ_r} := fun ω hω ↦ by
    change ZD ω ≤ _ at hω ⊢
    dsimp only [c4', δ_r] at hω ⊢; linarith
  have hfhoeff := functional_hoeffding_inf_le hn hX_aem hindep (hD_ne.image f_cent)
    (hD_count.image f_cent) hℱc_meas (show -(K ^ 2) ≤ K ^ 2 by nlinarith) hℱc_bdd
    (show 0 ≤ δ_r by positivity)
  have hBad_prob : μ.real Bad ≤
      Real.exp (-r ^ 2 * Real.log (2 * (p : ℝ)) / (16 * K ^ 4)) *
        Real.exp (-(α ^ 2 / (64 * K ^ 4)) * (n : ℝ)) := by
    refine (measureReal_mono hBad_sub).trans (hfhoeff.trans ?_)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog_nn : 0 ≤ Real.log (2 * (p : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith)
    have hrad_sq : rad_term ^ 2 = r ^ 2 * (Real.log (2 * (p : ℝ)) / (n : ℝ)) := by
      dsimp only [rad_term]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hn_pos.le)]
    have hδ_sq : (α / 2) ^ 2 + rad_term ^ 2 ≤ δ_r ^ 2 := by
      dsimp only [δ_r]; nlinarith [mul_nonneg hα.le hrad_nn]
    calc -(n : ℝ) * δ_r ^ 2 / (4 * (K ^ 2 - -(K ^ 2)) ^ 2)
        ≤ -(n : ℝ) * ((α / 2) ^ 2 + rad_term ^ 2) / (4 * (K ^ 2 - -(K ^ 2)) ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ = -r ^ 2 * Real.log (2 * (p : ℝ)) / (16 * K ^ 4) + -(α ^ 2 / (64 * K ^ 4)) * (n : ℝ) := by
          rw [hrad_sq]; field_simp; ring
  refine ⟨Bad, nullMeasurableSet_le hZD_aem aemeasurable_const, hBad_prob,
    fun ω hω y hy2 hy1 ↦ ?_⟩
  have hZD_gt : -(α / 2) - c4' * rad_term < ZD ω := not_le.mp hω
  let C_low : ℝ := α / 4 - c4' * rad_term
  let g_ω : (Fin p → ℝ) → ℝ :=
    fun v ↦ (1 / (n : ℝ)) * ∑ k : Fin n, quadTrunc K (∑ j : Fin p, X k ω j * v j)
  have hg_cont : Continuous (fun u : ↥Sr ↦ g_ω u.1) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      hquad_cont.comp (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)))
  have hD_le : D_sub ⊆ {u : ↥Sr | C_low ≤ g_ω u.1} := fun u hu ↦ by
    have hup : BddAbove ((fun f : (Fin p → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (X k ω)) ''
        ℱ_cent) := ⟨K ^ 2, by
      rintro _ ⟨f, hf, rfl⟩
      have hs : ∑ k : Fin n, f (X k ω) ≤ (n : ℝ) * K ^ 2 :=
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ K ^ 2) fun k _ ↦
          (hℱc_bdd f hf (X k ω)).2).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp)⟩
    have hle_sup : (1 / (n : ℝ)) * (∑ k : Fin n, f_cent u.1 (X k ω)) ≤ -ZD ω := by
      dsimp only [ZD]; rw [neg_neg]
      exact le_csSup hup ⟨f_cent u.1, ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    have hval : (1 / (n : ℝ)) * (∑ k : Fin n, f_cent u.1 (X k ω)) = -g_ω u.1 + μy u.1 := by
      dsimp only [f_cent, f_quad, g_ω]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      field_simp
    have h34 : (3 / 4 : ℝ) * α ≤ μy u.1 := htrunc_ge u.1 u.2.1
    change C_low ≤ g_ω u.1
    dsimp only [C_low]
    linarith
  have hclosed : IsClosed {u : ↥Sr | C_low ≤ g_ω u.1} := isClosed_le continuous_const hg_cont
  have hall := hD_dense.closure_eq ▸ hclosed.closure_subset_iff.mpr hD_le
  have hmem := hall (Set.mem_univ (⟨y, hy2, hy1⟩ : ↥Sr))
  change C_low ≤ g_ω y at hmem
  dsimp only [C_low, g_ω, rad_term] at hmem
  simpa only [mul_assoc] using hmem

/-- Restricted strong convexity of the empirical ACCORD Bregman remainder over `accordDom p`
under i.i.d. observations with standardized sub-Gaussian coordinates and uniform `(2, 2 + η)`
directional moment bounds. -/
theorem accord_restricted_strong_convexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {ν : Measure (Fin p → ℝ)}
    {X : Fin n → Ω → Fin p → ℝ} (hindep : iIndepFun X μ)
    (hlaw : ∀ k : Fin n, HasLaw (X k) ν μ)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hSigma : SigmaStar = ΘStar⁻¹)
    {σ α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hmom : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      α ≤ ∫ x, (∑ j : Fin p, x j * y j) ^ 2 ∂ν ∧
        ∫ x, |∑ j : Fin p, x j * y j| ^ (2 + η) ∂ν ≤ β ^ (2 + η)) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    1 - rscC1 α β η * Real.exp (-rscC2 α β η * (n : ℝ)) ≤
      μ.real {ω | ∀ Δ : Matrix (Fin p) (Fin p) ℝ,
        trueAccordParam ΘStar + Δ ∈ accordDom p →
          rscKappa α * Δ.frobNorm ^ 2 -
              rscC0 α β η σ M * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) *
                Δ.frobNorm * Δ.entryL1Norm ≤
            accordBregmanError (TauCeti.sampleSecondMoment fun k j ↦ X k ω j)
              (trueAccordParam ΘStar) Δ} := by
  intro M
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hdiag_ge, _, _, hΘ_pd, _⟩ := posDef_cov_and_prec_of_second_moment hn hp hlaw hcov
    hSigma hα hsubG fun y hy ↦ (hmom y hy).1
  have hΩStar : trueAccordParam ΘStar ∈ accordDom p :=
    trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ_pd)
  have hdiag_pos : ∀ j : Fin p, 0 < SigmaStar j j := fun j ↦ hα.trans_le (hdiag_ge j)
  have hdiag_le : ∀ j : Fin p, SigmaStar j j ≤ M := fun j ↦
    Finset.le_sup' (fun i ↦ SigmaStar i i) (Finset.mem_univ j)
  set ν_sg : ℝ := |σ| * Real.sqrt M
  have hν_nn : 0 ≤ ν_sg := by positivity
  have hX_subG : ∀ (k : Fin n) (j : Fin p),
      HasSubgaussianMGF (fun ω ↦ X k ω j) (ν_sg ^ 2).toNNReal μ :=
    fun k j ↦ hasSubgaussianMGF_coord_of_std hdiag_pos hdiag_le hsubG k j
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← (hlaw ⟨0, hn⟩).map_eq,
          Measure.map_apply_of_aemeasurable (hlaw ⟨0, hn⟩).aemeasurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  set K : ℝ := rscTruncLevel α β η
  have hK_pos : 0 < K := rscTruncLevel_pos hα hβ
  have htrunc_ge : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      (3 / 4 : ℝ) * α ≤ ∫ x, quadTrunc K (∑ j : Fin p, x j * y j) ∂ν := fun y hy ↦ by
    dsimp only [K]; rw [rscTruncLevel_apply]
    exact integral_quadTrunc_ge_three_fourths_mul
      (fun j ↦ (measurable_pi_apply j).aemeasurable) hα hβ hη (hmom y hy).1
      (integrable_rpow_two_add_of_subgaussian hn hlaw (hX_subG ⟨0, hn⟩) hη y) (hmom y hy).2
  rcases eq_or_lt_of_le hp with hp1 | hp2
  · have hp_eq : p = 1 := hp1.symm
    subst hp_eq
    have hX_aem : ∀ k : Fin n, AEMeasurable (X k) μ := fun k ↦ (hlaw k).aemeasurable
    have hquad_cont : Continuous (quadTrunc K) := by
      rw [quadTrunc_def]; exact (continuous_pow 2).min continuous_const
    let q0 : (Fin 1 → ℝ) → ℝ := fun x ↦ quadTrunc K (x 0)
    have hq0_cont : Continuous q0 := hquad_cont.comp (continuous_apply 0)
    let μ₀ : ℝ := ∫ x, q0 x ∂ν
    have hμ₀_ge : (3 / 4 : ℝ) * α ≤ μ₀ := by
      simpa [μ₀, q0] using htrunc_ge (fun _ ↦ 1) (by simp)
    have hμ₀_nn : 0 ≤ μ₀ := integral_nonneg fun z ↦ quadTrunc_nonneg K (z 0)
    let f₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ -q0 x + μ₀
    have hf₀_meas : Measurable f₀ := (hq0_cont.neg.add continuous_const).measurable
    have hf₀_bdd : ∀ x : Fin 1 → ℝ, f₀ x ∈ Set.Icc (-(K ^ 2)) (K ^ 2) := fun x ↦
      ⟨by linarith [quadTrunc_le_sq_right K (x 0)],
       by
         have hμ₀_le : μ₀ ≤ K ^ 2 := by
           have hint0 : Integrable q0 ν := Integrable.of_bound
             hq0_cont.measurable.aestronglyMeasurable (K ^ 2)
             (Filter.Eventually.of_forall fun z ↦ by
               change |quadTrunc K (z 0)| ≤ K ^ 2
               rw [abs_of_nonneg (quadTrunc_nonneg _ _)]; exact quadTrunc_le_sq_right _ _)
           exact (integral_mono hint0 (integrable_const (K ^ 2)) fun z ↦
             quadTrunc_le_sq_right K (z 0)).trans_eq (by simp)
         linarith [quadTrunc_nonneg K (x 0)]⟩
    let Z₀ : Ω → ℝ :=
      fun ω ↦ -sSup ((fun f : (Fin 1 → ℝ) → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (X k ω)) '' {f₀})
    have hZ₀_eq : ∀ ω, Z₀ ω = (1 / (n : ℝ)) * (∑ k : Fin n, q0 (X k ω)) - μ₀ := fun ω ↦ by
      simp only [Z₀, Set.image_singleton, csSup_singleton, f₀, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp; ring
    have hint_Z₀ : ∫ ω, Z₀ ω ∂μ = 0 := by
      have hk_int : ∀ k : Fin n, ∫ ω, q0 (X k ω) ∂μ = μ₀ := fun k ↦
        (hlaw k).integral_comp hq0_cont.measurable.aestronglyMeasurable
      have hk_intble : ∀ k : Fin n, Integrable (fun ω ↦ q0 (X k ω)) μ := fun k ↦
        Integrable.of_bound
          (hq0_cont.measurable.comp_aemeasurable (hX_aem k)).aestronglyMeasurable (K ^ 2)
          (Filter.Eventually.of_forall fun ω ↦ by
            change |quadTrunc K (X k ω 0)| ≤ K ^ 2
            rw [abs_of_nonneg (quadTrunc_nonneg _ _)]; exact quadTrunc_le_sq_right _ _)
      simp_rw [hZ₀_eq]
      rw [integral_sub ((integrable_finsetSum _ fun k _ ↦ hk_intble k).const_mul _)
        (integrable_const _), integral_const_mul, integral_finsetSum _ fun k _ ↦ hk_intble k]
      simp_rw [hk_int]; simp [hn_pos.ne']
    have htail := functional_hoeffding_inf_le hn hX_aem hindep (Set.singleton_nonempty f₀)
      (Set.countable_singleton f₀) (fun f hf ↦ (Set.mem_singleton_iff.mp hf) ▸ hf₀_meas)
      (show -(K ^ 2) ≤ K ^ 2 by nlinarith)
      (fun f hf x ↦ (Set.mem_singleton_iff.mp hf) ▸ hf₀_bdd x) (show 0 ≤ α / 2 by positivity)
    dsimp only at htail; rw [hint_Z₀, zero_sub] at htail
    have hexp_eq : -(n : ℝ) * (α / 2) ^ 2 / (4 * (K ^ 2 - -(K ^ 2)) ^ 2) =
        -rscC2 α β η * (n : ℝ) := by
      rw [rscC2_apply]; dsimp only [K]; field_simp; ring
    rw [hexp_eq] at htail
    let Bad₀ : Set Ω := {ω | Z₀ ω ≤ -(α / 2)}
    have hBad₀_nm : NullMeasurableSet Bad₀ μ := by
      have hZ₀_aem : AEMeasurable Z₀ μ := by
        rw [funext hZ₀_eq]
        exact ((Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          hq0_cont.measurable.comp_aemeasurable (hX_aem k)).const_mul _).sub
          aemeasurable_const
      exact nullMeasurableSet_le hZ₀_aem aemeasurable_const
    have hBad₀_le : μ.real Bad₀ ≤ rscC1 α β η * Real.exp (-rscC2 α β η * (n : ℝ)) :=
      htail.trans (by
        simpa [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_rscC1 α β η) (Real.exp_nonneg _))
    refine (by linarith [probReal_compl_eq_one_sub₀ hBad₀_nm] :
        1 - rscC1 α β η * Real.exp (-rscC2 α β η * (n : ℝ)) ≤ μ.real Bad₀ᶜ).trans
      (measureReal_mono fun ω hω Δ hΩΔ ↦ ?_)
    have hZ₀_gt : -(α / 2) < Z₀ ω := not_le.mp hω
    rw [hZ₀_eq ω] at hZ₀_gt
    refine bregman_ge_of_unit_quadTrunc_ge hn (fun k j ↦ X k ω j) hΩStar hΩΔ hK_pos le_rfl
      (by simp) fun y hy ↦ ?_
    have hy0 : y 0 ^ 2 = 1 := by simpa using hy
    have hquad_y : ∀ k : Fin n,
        quadTrunc K (∑ j : Fin 1, X k ω j * y j) = quadTrunc K (X k ω 0) := fun k ↦ by
      simp [quadTrunc_apply, mul_pow, hy0]
    simp_rw [hquad_y]; linarith
  · have hp2_nat : 2 ≤ p := hp2
    have h1pow : ∀ m : Fin p, (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℕ) + 1) := fun m ↦
      one_le_pow₀ (by norm_num)
    choose Bad_m hBad_nm hBad_prob hBad_good using fun m : Fin p ↦
      rsc_fixed_radius_event hn hp hindep hlaw hα hK_pos hν_nn hX_subG htrunc_ge (h1pow m)
    let Bad : Set Ω := ⋃ m : Fin p, Bad_m m
    have hBad_all_nm : NullMeasurableSet Bad μ := NullMeasurableSet.iUnion hBad_nm
    have hlog2p_ge1 : 1 ≤ Real.log (2 * (p : ℝ)) := by
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
        have hmul : Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have he1 : Real.exp 1 ≤ 2 * (p : ℝ) := by
        have h2p : (4 : ℝ) ≤ 2 * (p : ℝ) := by
          have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp2_nat
          linarith
        have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      simpa using Real.log_le_log (Real.exp_pos 1) he1
    have hBad_prob_sum : μ.real Bad ≤ rscC1 α β η * Real.exp (-rscC2 α β η * (n : ℝ)) := by
      let term : ℕ → ℝ := fun m ↦ Real.exp (-(4 : ℝ) ^ m / (16 * K ^ 4))
      have hterm_le : ∀ m : Fin p,
          μ.real (Bad_m m) ≤ term (m : ℕ) * Real.exp (-rscC2 α β η * (n : ℝ)) := fun m ↦ by
        refine (hBad_prob m).trans ?_
        rw [show -(α ^ 2 / (64 * K ^ 4)) * (n : ℝ) = -rscC2 α β η * (n : ℝ) by rw [rscC2_apply]]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
        have hpow4 : ((2 : ℝ) ^ ((m : ℕ) + 1)) ^ 2 = 4 * (4 : ℝ) ^ (m : ℕ) := by
          calc ((2 : ℝ) ^ ((m : ℕ) + 1)) ^ 2
              = (2 : ℝ) ^ (((m : ℕ) + 1) * 2) := (pow_mul (2 : ℝ) _ 2).symm
            _ = ((2 : ℝ) ^ 2) ^ ((m : ℕ) + 1) := by rw [mul_comm, pow_mul]
            _ = 4 * (4 : ℝ) ^ (m : ℕ) := by
                rw [show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ, mul_comm]
        have hge :
            (4 : ℝ) ^ (m : ℕ) ≤ ((2 : ℝ) ^ ((m : ℕ) + 1)) ^ 2 * Real.log (2 * (p : ℝ)) := by
          rw [hpow4]
          have h4m_nn : 0 ≤ (4 : ℝ) ^ (m : ℕ) := by positivity
          nlinarith
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc μ.real Bad ≤ ∑ m : Fin p, μ.real (Bad_m m) := measureReal_iUnion_fintype_le Bad_m
        _ ≤ ∑ m : Fin p, term (m : ℕ) * Real.exp (-rscC2 α β η * (n : ℝ)) :=
            Finset.sum_le_sum fun m _ ↦ hterm_le m
        _ = (∑ m ∈ Finset.range p, term m) * Real.exp (-rscC2 α β η * (n : ℝ)) := by
            rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
        _ ≤ rscC1 α β η * Real.exp (-rscC2 α β η * (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            have htsum := (summable_rscC1_term hK_pos).sum_le_tsum (Finset.range p)
              fun _ _ ↦ Real.exp_nonneg _
            rw [rscC1_apply]; dsimp only [K, term] at htsum ⊢; linarith
    refine (by linarith [probReal_compl_eq_one_sub₀ hBad_all_nm] :
        1 - rscC1 α β η * Real.exp (-rscC2 α β η * (n : ℝ)) ≤ μ.real Badᶜ).trans
      (measureReal_mono fun ω hω Δ hΩΔ ↦ ?_)
    set c4' : ℝ := 1 + 4 * Real.sqrt 2 * K * ν_sg
    set coeff : ℝ := 2 * c4' * Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ))
    have hcoeff_nn : 0 ≤ coeff := by
      have : 0 ≤ Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) := Real.sqrt_nonneg _
      positivity
    have hcoeff_le : coeff ≤
        2 * rscC0 α β η σ M * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
      have hp_cast : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2_nat
      have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * (p : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
        have h2p_sq : 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        calc Real.log (2 * (p : ℝ)) ≤ Real.log ((p : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) h2p_sq
          _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
      have hsqrt_le : Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) ≤
          2 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
        calc Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ))
            ≤ Real.sqrt ((2 * Real.log (p : ℝ)) / (n : ℝ)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_le hn_pos.le)
          _ ≤ Real.sqrt (4 * (Real.log (p : ℝ) / (n : ℝ))) :=
              Real.sqrt_le_sqrt (by
                have : 0 ≤ Real.log (p : ℝ) / (n : ℝ) := div_nonneg hlog_p_nn hn_pos.le
                linarith [show (2 * Real.log (p : ℝ)) / (n : ℝ) =
                  2 * (Real.log (p : ℝ) / (n : ℝ)) by ring])
          _ = 2 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
                Real.sqrt_sq zero_le_two]
      have hc0_eq : 2 * rscC0 α β η σ M = 4 * c4' := by
        rw [rscC0_apply]; dsimp only [c4', K, ν_sg]; ring
      rw [hc0_eq]; dsimp only [coeff]; nlinarith [show 0 < c4' by positivity]
    refine bregman_ge_of_unit_quadTrunc_ge hn (fun k j ↦ X k ω j) hΩStar hΩΔ hK_pos hcoeff_nn
      hcoeff_le fun y hy ↦ ?_
    classical
    let L1 : ℝ := ∑ j : Fin p, |y j|
    have hy_abs_le1 : ∀ j : Fin p, |y j| ≤ 1 := fun j ↦ by
      have hj2 : y j ^ 2 ≤ 1 := by
        rw [← hy]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_abs (y j)]
    have hL1_ge1 : 1 ≤ L1 := by
      rw [← hy]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← sq_abs (y j), sq]; exact mul_le_of_le_one_right (abs_nonneg _) (hy_abs_le1 j)
    have hL1_le_pow : L1 ≤ (2 : ℝ) ^ ((p - 1) + 1) := by
      have h1 : L1 ≤ (p : ℝ) :=
        (Finset.sum_le_sum (g := fun _ : Fin p ↦ (1 : ℝ)) fun j _ ↦ hy_abs_le1 j).trans_eq
          (by simp)
      have h2 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
      have hp_sub : (p - 1) + 1 = p := by omega
      rw [hp_sub]; exact h1.trans h2
    have hex_m : ∃ m : ℕ, L1 ≤ (2 : ℝ) ^ (m + 1) := ⟨p - 1, hL1_le_pow⟩
    let m₀ : ℕ := Nat.find hex_m
    have hm₀_spec : L1 ≤ (2 : ℝ) ^ (m₀ + 1) := Nat.find_spec hex_m
    have hm₀_le : m₀ ≤ p - 1 := Nat.find_min' hex_m hL1_le_pow
    have hm₀_lt : m₀ < p := by omega
    have hm₀_low : (2 : ℝ) ^ m₀ ≤ L1 := by
      by_cases hm0 : m₀ = 0
      · rw [hm0, pow_zero]; exact hL1_ge1
      · have hlt : m₀ - 1 < m₀ := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos
        have hnot := not_le.mp (Nat.find_min hex_m hlt)
        have hsub : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
        rw [hsub] at hnot
        exact hnot.le
    have hω_m : ω ∈ (Bad_m ⟨m₀, hm₀_lt⟩)ᶜ := fun hbad ↦
      hω (Set.mem_iUnion.mpr ⟨⟨m₀, hm₀_lt⟩, hbad⟩)
    have hg := hBad_good ⟨m₀, hm₀_lt⟩ ω hω_m y hy hm₀_spec
    have hpen_le : c4' * (2 : ℝ) ^ (m₀ + 1) * Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) ≤
        coeff * L1 := by
      dsimp only [coeff]
      have hpow_le : (2 : ℝ) ^ (m₀ + 1) ≤ 2 * L1 := by rw [pow_succ]; linarith
      have hc4_nn : 0 ≤ c4' * Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) := by
        have : 0 ≤ Real.sqrt (Real.log (2 * (p : ℝ)) / (n : ℝ)) := Real.sqrt_nonneg _
        positivity
      nlinarith
    linarith

end RestrictedStrongConvexity

end Papers.arxiv_2412_11554
