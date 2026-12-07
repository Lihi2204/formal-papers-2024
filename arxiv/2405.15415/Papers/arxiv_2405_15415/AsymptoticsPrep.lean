module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v2), https://arxiv.org/abs/2405.15415v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_15415.CrossFitting

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Asymptotic Normality Preparation Helpers for Tuned CPPI

Helper lemmas supporting the asymptotic normality theorem (`Theorem 1`) in
`Papers/arxiv_2405_15415/Asymptotics.lean` for Sifaou and Simeone, *Semi-Supervised Learning via
Cross-Prediction-Powered Inference for Wireless Systems* (`arXiv:2405.15415v2`), under standard
Lean axioms.

## Main declarations

* `score_integral_eq_zero_of_isPopulationMinimizer`: first-order optimality condition
  `∫ gradLoss θstar = 0` from `IsPopulationMinimizer` and local Taylor bounds.
* `tendsto_measureReal_empiricalHessian_const_entry_ge`,
  `tendsto_measureReal_rectifierHessian_entry_ge`,
  `tendsto_measureReal_tunedHessian_opNorm_ge`: convergence in probability of the empirical,
  cross-fitted rectifier, and combined Hessians.
* `eventually_measureReal_taylorRemainder_le`,
  `tendsto_measureReal_tunedCppi_equicontinuity`: quadratic Taylor remainder control and uniform
  stochastic equicontinuity for the tuned CPPI estimating equation.
* `integral_norm_inv_sqrt_smul_sum_sq_eq`,
  `exists_tight_bound_rectifier_fbar`: $L^2$ second-moment evaluation and uniform tightness for the
  average-predictor rectifier difference.

## Source correspondence

Internal decomposition supporting Section IV-B (`\label{thm1}`, lines 529–543) of
`arxiv_version.tex` (`arXiv:2405.15415v2`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15415

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- Operator-norm convergence in probability from entrywise convergence in probability of
`Matrix.toEuclideanCLM`. -/
lemma tendsto_measureReal_opNorm_toEuclideanCLM_of_entrywise
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsFiniteMeasure (P m)] {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : (m : ℕ) → Ω m → Matrix I₀ I₀ ℝ}
    (hA : ∀ (a b : I₀) (ε : ℝ), 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |A m ω a b|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A m ω)‖}) atTop (𝓝 0) := by
  have hsum := tendsto_measureReal_finsetSum_norm_ge (s := (Finset.univ : Finset (I₀ × I₀)))
    (A := fun p m ω ↦ |A m ω p.1 p.2|) (fun p _ η hη ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hA p.1 p.2 η hη) ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_) hsum
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← Finset.univ_product_univ,
    Finset.sum_product]
  exact hω.trans (opNorm_toEuclideanCLM_le_sum_abs (A m ω))

/-- Constant deterministic sequence convergence implies convergence in probability under `P m`. -/
lemma tendsto_measureReal_const_seq_sub
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (P : (m : ℕ) → Measure (Ω m))
    {c_seq : ℕ → ℝ} {c : ℝ} (hc : Tendsto c_seq atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real { _ω | ε ≤ |c_seq m - c| }) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [hc.eventually (Metric.ball_mem_nhds c hε)] with m hm
  rw [Real.dist_eq] at hm
  have hemp : { _ω : Ω m | ε ≤ |c_seq m - c| } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hmem ↦ not_le_of_gt hm hmem
  have h0 : (P m).real { _ω : Ω m | ε ≤ |c_seq m - c| } = 0 := by rw [hemp, measureReal_empty]
  exact h0.symm

/-- Exact $L^2$ second-moment identity for the `(√k)⁻¹`-scaled centered sum of `k > 0` i.i.d.
random vectors in `EuclideanSpace ℝ I₀`. -/
lemma integral_norm_inv_sqrt_smul_sum_sq_eq {Ω₀ 𝒳 I₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace 𝒳] [Fintype I₀] {P₀ : Measure Ω₀}
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] {k : ℕ} (hk : 0 < k)
    {g : 𝒳 → EuclideanSpace ℝ I₀} (hg_meas : Measurable g) (hg_Lp : MemLp g 2 P_X)
    {Xarr : Ω₀ → Fin k → 𝒳} (hX_iid : iIndepFun (fun j ω ↦ Xarr ω j) P₀)
    (hX_law : ∀ j : Fin k, HasLaw (fun ω ↦ Xarr ω j) P_X P₀) :
    Integrable (fun ω ↦ ‖(√(k : ℝ))⁻¹ • (∑ j : Fin k, g (Xarr ω j) -
        (k : ℝ) • ∫ x, g x ∂P_X)‖ ^ 2) P₀ ∧
      ∫ ω, ‖(√(k : ℝ))⁻¹ • (∑ j : Fin k, g (Xarr ω j) -
        (k : ℝ) • ∫ x, g x ∂P_X)‖ ^ 2 ∂P₀ = ∑ a : I₀, Var[fun x ↦ g x a; P_X] := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let μ_g : EuclideanSpace ℝ I₀ := ∫ x, g x ∂P_X
  let U (ω : Ω₀) : EuclideanSpace ℝ I₀ :=
    (√(k : ℝ))⁻¹ • (∑ j : Fin k, g (Xarr ω j) - (k : ℝ) • μ_g)
  have hcoord (a : I₀) :
      Integrable (fun ω ↦ ‖U ω a‖ ^ 2) P₀ ∧
        ∫ ω, ‖U ω a‖ ^ 2 ∂P₀ = Var[fun x ↦ g x a; P_X] := by
    have hg_a : MemLp (fun x ↦ g x a) 2 P_X := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hg_Lp
    have hm_a : μ_g a = ∫ x, g x a ∂P_X :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hg_Lp.integrable one_le_two)).symm
    let f_a (x : 𝒳) : ℝ := g x a - μ_g a
    have hf_a_Lp : MemLp f_a 2 P_X := hg_a.sub (memLp_const _)
    have hf_a_int0 : ∫ x, f_a x ∂P_X = 0 := by
      simp [f_a, integral_sub (hg_a.integrable one_le_two) (integrable_const _), hm_a]
    let S_a (ω : Ω₀) : ℝ := (√(k : ℝ))⁻¹ * ∑ j : Fin k, f_a (Xarr ω j)
    have hS_a_eq (ω : Ω₀) : U ω a = S_a ω := by
      simp only [U, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, WithLp.ofLp_sum,
        Finset.sum_apply, f_a, S_a, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLaw_X : HasLaw Xarr (Measure.pi fun _ ↦ P_X) P₀ := hX_iid.hasLaw_pi hX_law
    let avg_a : (Fin k → 𝒳) → ℝ := fun xvec ↦ (√(k : ℝ))⁻¹ * ∑ j : Fin k, f_a (xvec j)
    have havg_meas : Measurable avg_a :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp hg_meas).sub_const
          (μ_g a)).comp (measurable_pi_apply j)).const_mul _
    have havg_Lp : MemLp avg_a 2 (Measure.pi fun _ ↦ P_X) :=
      (memLp_finsetSum Finset.univ fun j _ ↦
        hf_a_Lp.comp_measurePreserving (measurePreserving_eval (fun _ ↦ P_X) j)).const_mul _
    have hS_Lp : MemLp S_a 2 P₀ := by
      change MemLp (avg_a ∘ Xarr) 2 P₀
      exact hLaw_X.memLp_comp havg_Lp
    have hS_int : Integrable (fun ω ↦ ‖U ω a‖ ^ 2) P₀ := by
      simp_rw [hS_a_eq, Real.norm_eq_abs, sq_abs]; exact hS_Lp.integrable_sq
    refine ⟨hS_int, ?_⟩
    have hS_mean : ∫ ω, S_a ω ∂P₀ = 0 := by
      have hcomp := hLaw_X.integral_comp havg_Lp.aestronglyMeasurable
      change ∫ ω, S_a ω ∂P₀ = ∫ xvec, avg_a xvec ∂(Measure.pi fun _ ↦ P_X) at hcomp
      rw [hcomp]
      dsimp only [avg_a]
      have hsum_int : ∫ xvec : Fin k → 𝒳, ∑ j : Fin k, f_a (xvec j) ∂(Measure.pi fun _ ↦ P_X) =
          ∑ j : Fin k, ∫ xvec : Fin k → 𝒳, f_a (xvec j) ∂(Measure.pi fun _ ↦ P_X) := by
        simpa only [Finset.sum_apply] using
          integral_finsetSum (μ := Measure.pi fun _ : Fin k ↦ P_X) Finset.univ
            (f := fun j xvec ↦ f_a (xvec j))
            fun j _ ↦ (hf_a_Lp.comp_measurePreserving
              (measurePreserving_eval (fun _ ↦ P_X) j)).integrable one_le_two
      rw [integral_const_mul, hsum_int]
      have hj0 (j : Fin k) :
          ∫ xvec : Fin k → 𝒳, f_a (xvec j) ∂(Measure.pi fun _ ↦ P_X) = 0 := by
        have heval := (measurePreserving_eval (fun _ : Fin k ↦ P_X) j).hasLaw
        have hint_eq := heval.integral_comp hf_a_Lp.aestronglyMeasurable
        change ∫ xvec : Fin k → 𝒳, f_a (xvec j) ∂(Measure.pi fun _ ↦ P_X) =
          ∫ x, f_a x ∂P_X at hint_eq
        rw [hint_eq, hf_a_int0]
      simp [hj0]
    have hS_var : Var[S_a; P₀] = Var[fun x ↦ g x a; P_X] := by
      have hv_map : Var[S_a; P₀] = Var[avg_a; Measure.pi fun _ ↦ P_X] := by
        rw [← hLaw_X.map_eq]
        exact (variance_map havg_meas.aemeasurable hLaw_X.aemeasurable).symm
      rw [hv_map]
      have hsmul : avg_a = (√(k : ℝ))⁻¹ • ∑ j : Fin k, fun xvec ↦ f_a (xvec j) := by
        ext xvec; simp [avg_a]
      have hvar_f : Var[f_a; P_X] = Var[fun x ↦ g x a; P_X] :=
        variance_sub_const hg_a.aestronglyMeasurable _
      rw [hsmul, variance_smul, variance_sum_pi (fun _ ↦ hf_a_Lp), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), hvar_f]
      field_simp [hk0]
    rw [← hS_var, variance_of_integral_eq_zero hS_Lp.aestronglyMeasurable.aemeasurable hS_mean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have heq : ‖U ω a‖ ^ 2 = S_a ω ^ 2 := by rw [hS_a_eq, Real.norm_eq_abs, sq_abs]
    exact heq
  have hnorm_sq : (fun ω ↦ ‖U ω‖ ^ 2) = fun ω ↦ ∑ a : I₀, ‖U ω a‖ ^ 2 := by
    ext ω; exact EuclideanSpace.norm_sq_eq (U ω)
  refine ⟨?_, ?_⟩
  · rw [hnorm_sq]; exact integrable_finsetSum _ fun a _ ↦ (hcoord a).1
  · rw [hnorm_sq, integral_finsetSum _ fun a _ ↦ (hcoord a).1]
    exact Finset.sum_congr rfl fun a _ ↦ (hcoord a).2

/-- Uniform tightness of the scaled average-predictor unlabeled-minus-labeled difference
`√((n m : ℝ) / (N m : ℝ)) • U_raw m ω - V_fbar_raw m ω`. -/
lemma exists_tight_bound_rectifier_fbar
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {𝒳 I₀ : Type*} [MeasurableSpace 𝒳] [Fintype I₀]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] {n N : ℕ → ℕ} {r : ℝ}
    (hn_top : Tendsto n atTop atTop) (hN_top : Tendsto N atTop atTop)
    (hr_lim : Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) atTop (𝓝 r))
    {g_fbar : 𝒳 → EuclideanSpace ℝ I₀} (hg_fbar_meas : Measurable g_fbar)
    (hg_fbar_Lp : MemLp g_fbar 2 P_X)
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {Xtilde : (m : ℕ) → Ω m → Fin (N m) → 𝒳}
    (hX_iid : ∀ m, iIndepFun (fun i ω ↦ X m ω i) (P m))
    (hX_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ X m ω i) P_X (P m))
    (hXtilde_iid : ∀ m, iIndepFun (fun j ω ↦ Xtilde m ω j) (P m))
    (hXtilde_law : ∀ m (j : Fin (N m)), HasLaw (fun ω ↦ Xtilde m ω j) P_X (P m))
    {η : ℝ} (hη : 0 < η) :
    ∃ K_f : ℝ, 1 ≤ K_f ∧ ∀ᶠ m in atTop,
      (P m).real {ω | K_f ≤
        ‖√((n m : ℝ) / (N m : ℝ)) • ((√(N m : ℝ))⁻¹ •
            (∑ j : Fin (N m), g_fbar (Xtilde m ω j) - (N m : ℝ) • ∫ x, g_fbar x ∂P_X)) -
          (√(n m : ℝ))⁻¹ •
            (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • ∫ x, g_fbar x ∂P_X)‖} < η := by
  let S_var : ℝ := ∑ a : I₀, Var[fun x ↦ g_fbar x a; P_X]
  have hS_nn : 0 ≤ S_var := Finset.sum_nonneg fun a _ ↦ variance_nonneg _ _
  let C_bnd : ℝ := 2 * (max 0 (r + 1) + 1) * S_var + 1
  have hC_pos : 0 < C_bnd := by positivity
  let K_f : ℝ := max 1 (√(2 * C_bnd / η))
  have hKf_pos : 0 < K_f := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨K_f, le_max_left 1 _, ?_⟩
  have hdiv_ev : ∀ᶠ m in atTop, (n m : ℝ) / (N m : ℝ) ≤ max 0 (r + 1) := by
    have ht := hr_lim.eventually (gt_mem_nhds (by linarith [le_max_right 0 (r + 1)] :
      r < max 0 (r + 1)))
    filter_upwards [ht] with m hm
    exact hm.le
  filter_upwards [hn_top.eventually_gt_atTop 0, hN_top.eventually_gt_atTop 0, hdiv_ev]
    with m hm hNm hdiv
  let m_fbar := ∫ x, g_fbar x ∂P_X
  let U_m (ω : Ω m) :=
    (√(N m : ℝ))⁻¹ • (∑ j : Fin (N m), g_fbar (Xtilde m ω j) - (N m : ℝ) • m_fbar)
  let V_m (ω : Ω m) :=
    (√(n m : ℝ))⁻¹ • (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar)
  have hU_L2 := integral_norm_inv_sqrt_smul_sum_sq_eq hNm hg_fbar_meas hg_fbar_Lp
    (hXtilde_iid m) (hXtilde_law m)
  have hV_L2 := integral_norm_inv_sqrt_smul_sum_sq_eq hm hg_fbar_meas hg_fbar_Lp
    (hX_iid m) (hX_law m)
  let q := √((n m : ℝ) / (N m : ℝ))
  have hq_sq : q ^ 2 = (n m : ℝ) / (N m : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff_int : Integrable (fun ω ↦ ‖q • U_m ω - V_m ω‖ ^ 2) (P m) := by
    have hdom_int : Integrable (fun ω ↦ 2 * (q ^ 2 * ‖U_m ω‖ ^ 2 + ‖V_m ω‖ ^ 2)) (P m) :=
      ((hU_L2.1.const_mul (q ^ 2)).add hV_L2.1).const_mul 2
    refine Integrable.mono' hdom_int ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hmU : AEMeasurable U_m (P m) :=
        ((measurable_const_smul _).comp_aemeasurable
          ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
            hg_fbar_meas.comp_aemeasurable (hXtilde_law m j).aemeasurable).sub_const _))
      have hmV : AEMeasurable V_m (P m) :=
        ((measurable_const_smul _).comp_aemeasurable
          ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            hg_fbar_meas.comp_aemeasurable (hX_law m i).aemeasurable).sub_const _))
      exact (((hmU.const_smul q).sub hmV).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖q • U_m ω - V_m ω‖ ≤ ‖q • U_m ω‖ + ‖V_m ω‖ := norm_sub_le _ _
      have h2 : ‖q • U_m ω - V_m ω‖ ^ 2 ≤ (‖q • U_m ω‖ + ‖V_m ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖q • U_m ω‖ + ‖V_m ω‖) ^ 2 ≤ 2 * (‖q • U_m ω‖ ^ 2 + ‖V_m ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖q • U_m ω‖ - ‖V_m ω‖)]
      have h4 : ‖q • U_m ω‖ ^ 2 = q ^ 2 * ‖U_m ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
  have hdiff_le : ∫ ω, ‖q • U_m ω - V_m ω‖ ^ 2 ∂(P m) ≤ C_bnd := by
    have hdom_int : Integrable (fun ω ↦ 2 * (q ^ 2 * ‖U_m ω‖ ^ 2 + ‖V_m ω‖ ^ 2)) (P m) :=
      ((hU_L2.1.const_mul (q ^ 2)).add hV_L2.1).const_mul 2
    have hmono := integral_mono hdiff_int hdom_int fun ω ↦ by
      have h1 : ‖q • U_m ω - V_m ω‖ ≤ ‖q • U_m ω‖ + ‖V_m ω‖ := norm_sub_le _ _
      have h2 : ‖q • U_m ω - V_m ω‖ ^ 2 ≤ (‖q • U_m ω‖ + ‖V_m ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖q • U_m ω‖ + ‖V_m ω‖) ^ 2 ≤ 2 * (‖q • U_m ω‖ ^ 2 + ‖V_m ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖q • U_m ω‖ - ‖V_m ω‖)]
      have h4 : ‖q • U_m ω‖ ^ 2 = q ^ 2 * ‖U_m ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
    have hint_dom : ∫ ω, 2 * (q ^ 2 * ‖U_m ω‖ ^ 2 + ‖V_m ω‖ ^ 2) ∂(P m) =
        2 * (q ^ 2 * S_var + S_var) := by
      rw [integral_const_mul, integral_add (hU_L2.1.const_mul (q ^ 2)) hV_L2.1,
        integral_const_mul, hU_L2.2, hV_L2.2]
    have hq_le : q ^ 2 ≤ max 0 (r + 1) := by rw [hq_sq]; exact hdiv
    calc ∫ ω, ‖q • U_m ω - V_m ω‖ ^ 2 ∂(P m)
        ≤ 2 * (q ^ 2 * S_var + S_var) := hint_dom ▸ hmono
      _ ≤ 2 * (max 0 (r + 1) * S_var + S_var) := by gcongr
      _ ≤ C_bnd := by dsimp [C_bnd]; linarith
  have hsub : {ω : Ω m | K_f ≤ ‖q • U_m ω - V_m ω‖} ⊆
      {ω : Ω m | K_f ^ 2 ≤ ‖q • U_m ω - V_m ω‖ ^ 2} := fun ω hω ↦
    pow_le_pow_left₀ hKf_pos.le hω 2
  have hmark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hdiff_int (K_f ^ 2)
  have hKf2_pos : 0 < K_f ^ 2 := sq_pos_of_pos hKf_pos
  have hprob_le : (P m).real {ω | K_f ≤ ‖q • U_m ω - V_m ω‖} ≤ C_bnd / K_f ^ 2 :=
    (measureReal_mono hsub).trans ((le_div_iff₀' hKf2_pos).mpr (hmark.trans hdiff_le))
  have hKf_sq : 2 * C_bnd / η ≤ K_f ^ 2 := by
    have h1 : √(2 * C_bnd / η) ≤ K_f := le_max_right 1 _
    have h2 : (√(2 * C_bnd / η)) ^ 2 ≤ K_f ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hfrac_lt : C_bnd / K_f ^ 2 < η := by
    have hdiv2 : C_bnd / K_f ^ 2 ≤ η / 2 := by
      rw [div_le_iff₀ hKf2_pos]
      have hmul := mul_le_mul_of_nonneg_left hKf_sq (by positivity : 0 ≤ η / 2)
      have heq : (η / 2) * (2 * C_bnd / η) = C_bnd := by field_simp [hη.ne']
      linarith
    linarith
  exact hprob_le.trans_lt hfrac_lt

section TheoremOnePrep

variable {𝒳 𝒴 ℳ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace ℳ]

/-- Population score vanishes at any interior population minimizer satisfying second-order Taylor
regularity. -/
lemma score_integral_eq_zero_of_isPopulationMinimizer {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] {δ : ℝ} (hδ : 0 < δ)
    {loss : EuclideanSpace ℝ I₀ → 𝒳 → 𝒴 → ℝ}
    {gradLoss : EuclideanSpace ℝ I₀ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀}
    {hessLoss : 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ} {M_rem : 𝒳 → 𝒴 → ℝ}
    {θstar : EuclideanSpace ℝ I₀}
    (hgrad_meas : Measurable (Function.uncurry (gradLoss θstar)))
    (hloss_int : ∀ θ ∈ Metric.ball θstar δ, Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hloss_fderiv : ∀ θ ∈ Metric.ball θstar δ, ∀ x y,
      HasFDerivAt (fun t ↦ loss t x y) (innerSL ℝ (gradLoss θ x y)) θ)
    (hgrad_taylor : ∀ θ ∈ Metric.ball θstar δ, ∀ x y,
      ‖gradLoss θ x y - gradLoss θstar x y -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss x y) (θ - θstar)‖ ≤
        M_rem x y * ‖θ - θstar‖ ^ 2)
    (hM_nonneg : ∀ x y, 0 ≤ M_rem x y)
    (hM_int : Integrable (fun z : 𝒳 × 𝒴 ↦ M_rem z.1 z.2) P_XY)
    (hpop_min : IsPopulationMinimizer loss P_XY θstar)
    (hg_true_Lp : MemLp (fun z : 𝒳 × 𝒴 ↦ gradLoss θstar z.1 z.2) 2 P_XY)
    (hhess_Lp : ∀ a b : I₀, MemLp (fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b) 2 P_XY) :
    ∫ z : 𝒳 × 𝒴, gradLoss θstar z.1 z.2 ∂P_XY = 0 := by
  let E := EuclideanSpace ℝ I₀
  let g_true : 𝒳 × 𝒴 → E := fun z ↦ gradLoss θstar z.1 z.2
  let bound : 𝒳 × 𝒴 → ℝ := fun z ↦
    ‖g_true z‖ + (∑ a : I₀, ∑ b : I₀, |hessLoss z.1 z.2 a b|) * δ + M_rem z.1 z.2 * δ ^ 2
  have hbound_int : Integrable bound P_XY :=
    (((hg_true_Lp.integrable one_le_two).norm.add
      ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        ((hhess_Lp a b).integrable one_le_two).abs).mul_const δ)).add
      (hM_int.mul_const (δ ^ 2)))
  have hpop_deriv : HasFDerivAt (populationLoss loss P_XY)
      (innerSL ℝ (∫ z, g_true z ∂P_XY)) θstar := by
    have hdom := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun θ (z : 𝒳 × 𝒴) ↦ loss θ z.1 z.2)
      (F' := fun θ (z : 𝒳 × 𝒴) ↦ innerSL ℝ (gradLoss θ z.1 z.2))
      (bound := bound) (Metric.ball_mem_nhds θstar hδ)
      ((Filter.eventually_mem_set.mpr (Metric.ball_mem_nhds θstar hδ)).mono
        fun θ hθ ↦ (hloss_int θ hθ).aestronglyMeasurable)
      (hloss_int θstar (Metric.mem_ball_self hδ))
      ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).continuous.measurable.comp
        hgrad_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z θ hθ ↦ by
        have hdlt : ‖θ - θstar‖ ≤ δ := (Metric.mem_ball.mp hθ).le
        have hrem := hgrad_taylor θ hθ z.1 z.2
        let Lz := Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss z.1 z.2)
        have htri : ‖gradLoss θ z.1 z.2‖ ≤ ‖g_true z‖ + ‖Lz (θ - θstar)‖ +
            ‖gradLoss θ z.1 z.2 - g_true z - Lz (θ - θstar)‖ := by
          have h1 := norm_add_le (g_true z + Lz (θ - θstar))
            (gradLoss θ z.1 z.2 - g_true z - Lz (θ - θstar))
          have h2 := norm_add_le (g_true z) (Lz (θ - θstar))
          have hid : g_true z + Lz (θ - θstar) +
              (gradLoss θ z.1 z.2 - g_true z - Lz (θ - θstar)) = gradLoss θ z.1 z.2 := by abel
          rw [hid] at h1; linarith
        have hclm : ‖Lz (θ - θstar)‖ ≤
            (∑ a : I₀, ∑ b : I₀, |hessLoss z.1 z.2 a b|) * δ :=
          (Lz.le_opNorm (θ - θstar)).trans
            (mul_le_mul (opNorm_toEuclideanCLM_le_sum_abs _) hdlt (norm_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        have hsq : M_rem z.1 z.2 * ‖θ - θstar‖ ^ 2 ≤ M_rem z.1 z.2 * δ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdlt 2)
            (hM_nonneg z.1 z.2)
        rw [innerSL_apply_norm]
        exact htri.trans (by dsimp [bound, Lz]; linarith [hrem]))
      hbound_int
      (Filter.Eventually.of_forall fun z θ hθ ↦ hloss_fderiv θ hθ z.1 z.2)
    have comm := (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).integral_comp_comm
      (hg_true_Lp.integrable one_le_two)
    simpa only [populationLoss_def, Function.comp_def, comm] using hdom
  have hf0 : fderiv ℝ (populationLoss loss P_XY) θstar = 0 := by
    have hmin : IsMinOn (populationLoss loss P_XY) Set.univ θstar := by
      rwa [← isPopulationMinimizer_def]
    exact (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hsl0 : innerSL ℝ (∫ z, g_true z ∂P_XY) = 0 := hpop_deriv.fderiv.symm.trans hf0
  have hin0 : ⟪∫ z, g_true z ∂P_XY, ∫ z, g_true z ∂P_XY⟫ = 0 := by
    simpa using ContinuousLinearMap.ext_iff.mp hsl0 (∫ z, g_true z ∂P_XY)
  exact inner_self_eq_zero.mp hin0

/-- Entrywise WLLN for the empirical Hessian evaluated at a fixed `θstar`. -/
lemma tendsto_measureReal_empiricalHessian_const_entry_ge {I₀ : Type*}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {n : ℕ → ℕ} {hessLoss : 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ} {H_star : Matrix I₀ I₀ ℝ}
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {Y : (m : ℕ) → Ω m → Fin (n m) → 𝒴}
    (hn_top : Tendsto n atTop atTop)
    (hXY_iid : ∀ m, iIndepFun (fun i ω ↦ (X m ω i, Y m ω i)) (P m))
    (hXY_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ (X m ω i, Y m ω i)) P_XY (P m))
    (hhess_meas : ∀ a b : I₀, Measurable fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b)
    (hH_eq : H_star = Matrix.of fun a b ↦ ∫ z : 𝒳 × 𝒴, hessLoss z.1 z.2 a b ∂P_XY)
    (hhess_Lp : ∀ a b : I₀, MemLp (fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b) 2 P_XY)
    (a b : I₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ |((n m : ℝ)⁻¹ • ∑ i : Fin (n m), hessLoss (X m ω i) (Y m ω i)) a b -
        H_star a b|}) atTop (𝓝 0) := by
  let h_ab : 𝒳 × 𝒴 → ℝ := fun z ↦ hessLoss z.1 z.2 a b
  have hmean_ab : H_star a b = ∫ z, h_ab z ∂P_XY := by rw [hH_eq]; rfl
  have hvar_div : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ * Var[h_ab; P_XY]) / ε ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ (n m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
    simpa using (hinv.mul_const Var[h_ab; P_XY]).div_const (ε ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvar_div
  filter_upwards [hn_top.eventually_gt_atTop 0] with m hm
  have hm0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let νm : Measure (Fin (n m) → 𝒳 × 𝒴) := Measure.pi fun _ ↦ P_XY
  have hLawZ : HasLaw (fun ω (i : Fin (n m)) ↦ (X m ω i, Y m ω i)) νm (P m) :=
    (hXY_iid m).hasLaw_pi (hXY_law m)
  let avg : (Fin (n m) → 𝒳 × 𝒴) → ℝ := fun zvec ↦ (n m : ℝ)⁻¹ * ∑ i : Fin (n m), h_ab (zvec i)
  have havg_meas : Measurable avg :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (hhess_meas a b).comp (measurable_pi_apply i)).const_mul _
  have hcoord_Lp (i : Fin (n m)) : MemLp (fun zvec : Fin (n m) → 𝒳 × 𝒴 ↦ h_ab (zvec i)) 2 νm :=
    (hhess_Lp a b).comp_measurePreserving (measurePreserving_eval (fun _ ↦ P_XY) i)
  have havg_Lp : MemLp avg 2 νm :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hcoord_Lp i).const_mul _
  have hZ_Lp : MemLp (fun ω ↦ avg (fun i ↦ (X m ω i, Y m ω i))) 2 (P m) :=
    hLawZ.memLp_comp havg_Lp
  have hZ_mean : ∫ ω, avg (fun i ↦ (X m ω i, Y m ω i)) ∂(P m) = H_star a b := by
    have hi_comp := hLawZ.integral_comp havg_Lp.aestronglyMeasurable
    change ∫ ω, avg (fun i ↦ (X m ω i, Y m ω i)) ∂(P m) = ∫ zvec, avg zvec ∂νm at hi_comp
    rw [hi_comp, hmean_ab]
    dsimp [avg]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hcoord_Lp i).integrable one_le_two]
    have hi (i : Fin (n m)) : ∫ zvec, h_ab (zvec i) ∂νm = ∫ z, h_ab z ∂P_XY :=
      (measurePreserving_eval (fun _ : Fin (n m) ↦ P_XY) i).hasLaw.integral_comp
        (hhess_Lp a b).aestronglyMeasurable
    simp [hi, inv_mul_cancel_left₀ hm0]
  have hZ_var : Var[fun ω ↦ avg (fun i ↦ (X m ω i, Y m ω i)); P m] =
      (n m : ℝ)⁻¹ * Var[h_ab; P_XY] := by
    have hv_map : Var[fun ω ↦ avg (fun i ↦ (X m ω i, Y m ω i)); P m] = Var[avg; νm] := by
      rw [← hLawZ.map_eq]
      exact (variance_map havg_meas.aemeasurable hLawZ.aemeasurable).symm
    rw [hv_map]
    have hsmul : avg = (n m : ℝ)⁻¹ • ∑ i : Fin (n m), (fun zvec ↦ h_ab (zvec i)) := by
      ext zvec; simp [avg]
    rw [hsmul, variance_smul, variance_sum_pi (fun _ ↦ hhess_Lp a b), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow]
    change ((n m : ℝ) ^ 2)⁻¹ * ((n m : ℝ) * Var[h_ab; P_XY]) = (n m : ℝ)⁻¹ * Var[h_ab; P_XY]
    field_simp [hm0]
  have hcheb := meas_ge_le_variance_div_sq hZ_Lp hε
  have heq_set : {ω : Ω m |
      ε ≤ |((n m : ℝ)⁻¹ • ∑ i : Fin (n m), hessLoss (X m ω i) (Y m ω i)) a b - H_star a b|} =
      {ω : Ω m | ε ≤ |avg (fun i ↦ (X m ω i, Y m ω i)) -
        ∫ ω', avg (fun i ↦ (X m ω' i, Y m ω' i)) ∂(P m)|} := by
    ext ω
    rw [← hZ_mean]
    simp [avg, Matrix.sum_apply, h_ab]
  rw [heq_set, Measure.real]
  have hnn : 0 ≤ Var[fun ω ↦ avg (fun i ↦ (X m ω i, Y m ω i)); P m] / ε ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  calc ((P m) {ω | ε ≤ |avg (fun i ↦ (X m ω i, Y m ω i)) -
          ∫ ω', avg (fun i ↦ (X m ω' i, Y m ω' i)) ∂(P m)|}).toReal
      ≤ (ENNReal.ofReal
          (Var[fun ω ↦ avg (fun i ↦ (X m ω i, Y m ω i)); P m] / ε ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = ((n m : ℝ)⁻¹ * Var[h_ab; P_XY]) / ε ^ 2 := by rw [ENNReal.toReal_ofReal hnn, hZ_var]

/-- Entrywise cancellation in probability of the cross-fitted rectifier Hessian difference. -/
lemma tendsto_measureReal_rectifierHessian_entry_ge {I₀ : Type*}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {K : ℕ} {n N : ℕ → ℕ} {hessLoss : 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ} {evalModel : ℳ → 𝒳 → 𝒴}
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {Xtilde : (m : ℕ) → Ω m → Fin (N m) → 𝒳}
    {fold : (m : ℕ) → Fin (n m) → Fin K} {model : (m : ℕ) → Ω m → Fin K → ℳ}
    (hn_top : Tendsto n atTop atTop) (hN_top : Tendsto N atTop atTop)
    (hfold : ∀ m, IsEqualSizeFold (fold m))
    (hX_iid : ∀ m, iIndepFun (fun i ω ↦ X m ω i) (P m))
    (hX_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ X m ω i) (P_XY.map Prod.fst) (P m))
    (hXtilde_iid : ∀ m, iIndepFun (fun j ω ↦ Xtilde m ω j) (P m))
    (hXtilde_law : ∀ m (j : Fin (N m)), HasLaw (fun ω ↦ Xtilde m ω j) (P_XY.map Prod.fst) (P m))
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hIndepU : ∀ m k, IndepFun (fun ω ↦ model m ω k) (fun ω j ↦ Xtilde m ω j) (P m))
    (hIndep_fold : ∀ m k, IndepFun (fun ω ↦ model m ω k)
      (fun ω (i : Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k) ↦ X m ω i.1) (P m))
    (heval_meas : Measurable (Function.uncurry evalModel))
    (hhess_meas : ∀ a b : I₀, Measurable fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b)
    (hhess_pred_Lp : ∀ (m_k : ℳ) (a b : I₀),
      MemLp (fun x ↦ hessLoss x (evalModel m_k x) a b) 2 (P_XY.map Prod.fst))
    (hhess_var_bdd : ∃ C_H : ℝ, ∀ m (k : Fin K) (a b : I₀),
      Integrable (fun ω ↦ Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
        P_XY.map Prod.fst]) (P m) ∧
      ∫ ω, Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
        P_XY.map Prod.fst] ∂(P m) ≤ C_H)
    (a b : I₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤
      |((((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) -
          (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ fold m i = k),
            hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))) a b|}) atTop (𝓝 0) := by
  let P_X : Measure 𝒳 := P_XY.map Prod.fst
  have hProbX : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let D_k (m : ℕ) (k : Fin K) : Finset (Fin (n m)) := Finset.univ.filter fun i ↦ fold m i = k
  by_cases hK0 : K = 0
  · subst hK0
    have hemp : ∀ᶠ m in atTop, {ω : Ω m | ε ≤
        |((((N m : ℝ)⁻¹ * ((0 : ℕ) : ℝ)⁻¹) • ∑ k : Fin 0, ∑ j : Fin (N m),
            hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) -
          (n m : ℝ)⁻¹ • ∑ k : Fin 0, ∑ i ∈ D_k m k,
            hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))) a b|} = ∅ := by
      filter_upwards [hn_top.eventually_gt_atTop 0] with m hm
      exact False.elim (Nat.not_lt_zero _ ((hfold m).pos_of_pos hm))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hemp] with m hm; rw [hm, measureReal_empty]
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
  obtain ⟨C_H, hCH⟩ := hhess_var_bdd
  let h_p : ℳ → 𝒳 → ℝ := fun m_k x ↦ hessLoss x (evalModel m_k x) a b
  have hhp_meas : Measurable (Function.uncurry h_p) :=
    (hhess_meas a b).comp (measurable_snd.prodMk heval_meas)
  have hsqrt_var_bdd (m : ℕ) (k : Fin K) :
      Integrable (fun ω ↦ √(Var[h_p (model m ω k); P_X])) (P m) ∧
        ∫ ω, √(Var[h_p (model m ω k); P_X]) ∂(P m) ≤ (1 + max 0 C_H) / 2 := by
    have hμ_meas : Measurable fun m_k : ℳ ↦ ∫ x, h_p m_k x ∂P_X :=
      measurable_condMean_coord hhp_meas
    have hf1 : Measurable fun p : ℳ × 𝒳 ↦ (h_p p.1 p.2 - ∫ x, h_p p.1 x ∂P_X) ^ 2 :=
      (hhp_meas.sub (hμ_meas.comp measurable_fst)).pow_const 2
    have hvar_meas : Measurable fun m_k : ℳ ↦ Var[h_p m_k; P_X] := by
      have hv : (fun m_k : ℳ ↦ Var[h_p m_k; P_X]) =
          fun m_k ↦ ∫ x, (h_p m_k x - ∫ y, h_p m_k y ∂P_X) ^ 2 ∂P_X := by
        funext m_k
        exact variance_eq_integral (hhess_pred_Lp m_k a b).aestronglyMeasurable.aemeasurable
      rw [hv]; exact hf1.stronglyMeasurable.integral_prod_right.measurable
    have hdom_int : Integrable (fun ω ↦ (1 + Var[h_p (model m ω k); P_X]) / 2) (P m) :=
      ((integrable_const 1).add (hCH m k a b).1).div_const 2
    have hpt (ω : Ω m) : √(Var[h_p (model m ω k); P_X]) ≤
        (1 + Var[h_p (model m ω k); P_X]) / 2 := by
      have hv0 := variance_nonneg (h_p (model m ω k)) P_X
      have hsq := sq_nonneg (√(Var[h_p (model m ω k); P_X]) - 1)
      rw [sub_sq, Real.sq_sqrt hv0] at hsq; linarith
    have hint : Integrable (fun ω ↦ √(Var[h_p (model m ω k); P_X])) (P m) :=
      Integrable.mono' hdom_int
        (hvar_meas.sqrt.aemeasurable.comp_aemeasurable (hm_meas m k)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, √(Var[h_p (model m ω k); P_X]) ∂(P m)
        ≤ ∫ ω, (1 + Var[h_p (model m ω k); P_X]) / 2 ∂(P m) := integral_mono hint hdom_int hpt
      _ = (1 + ∫ ω, Var[h_p (model m ω k); P_X] ∂(P m)) / 2 := by
          rw [integral_div, integral_add (integrable_const 1) (hCH m k a b).1,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (1 + max 0 C_H) / 2 := by linarith [(hCH m k a b).2, le_max_right (0 : ℝ) C_H]
  let B_H : ℝ := (1 + max 0 C_H) / 2
  have hn_rate : Tendsto (fun m ↦ √(n m : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨M, hM⟩ := (hn_top.eventually_ge_atTop ⌈max 0 B ^ 2⌉₊).exists_forall_of_atTop
    refine ⟨M, fun m hm ↦ ?_⟩
    have h1 : max 0 B ^ 2 ≤ (n m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM m hm)
    calc B ≤ max 0 B := le_max_right 0 B
      _ = √(max 0 B ^ 2) := (Real.sqrt_sq (le_max_left 0 B)).symm
      _ ≤ √(n m : ℝ) := Real.sqrt_le_sqrt h1
  have hk_tend (k : Fin K) (η : ℝ) (hη : 0 < η) :
      Tendsto (fun m ↦ (P m).real {ω | η ≤
        |(N m : ℝ)⁻¹ * ∑ j : Fin (N m), h_p (model m ω k) (Xtilde m ω j) -
          (K : ℝ) * (n m : ℝ)⁻¹ * ∑ i ∈ D_k m k, h_p (model m ω k) (X m ω i)|})
        atTop (𝓝 0) := by
    have hU_tend (c : ℝ) (hc : 0 < c) : Tendsto (fun m ↦ (P m).real {ω | c ≤
        |(N m : ℝ)⁻¹ * ∑ j : Fin (N m),
          (h_p (model m ω k) (Xtilde m ω j) - ∫ x, h_p (model m ω k) x ∂P_X)|})
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun m ↦ ((√(N m : ℝ))⁻¹ * B_H) / c) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m ↦ (√(N m : ℝ))⁻¹) atTop (𝓝 0) := by
          refine tendsto_inv_atTop_zero.comp ?_
          rw [tendsto_atTop_atTop]; intro B
          obtain ⟨M, hM⟩ := (hN_top.eventually_ge_atTop ⌈max 0 B ^ 2⌉₊).exists_forall_of_atTop
          refine ⟨M, fun m hm ↦ ?_⟩
          have h1 : max 0 B ^ 2 ≤ (N m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM m hm)
          calc B ≤ max 0 B := le_max_right 0 B
            _ = √(max 0 B ^ 2) := (Real.sqrt_sq (le_max_left 0 B)).symm
            _ ≤ √(N m : ℝ) := Real.sqrt_le_sqrt h1
        simpa using (hinv.mul_const B_H).div_const c
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
      filter_upwards [hN_top.eventually_gt_atTop 0] with m hm
      have hm_pos : (0 : ℝ) < N m := Nat.cast_pos.mpr hm
      have hMark := mul_measureReal_abs_sum_centered_le (ι := Fin (N m)) (thr := c)
        (by positivity : 0 ≤ (N m : ℝ)⁻¹) (hm_meas m k) hhp_meas
        (fun m_k ↦ hhess_pred_Lp m_k a b) (hXtilde_iid m) (hXtilde_law m) (hIndepU m k)
        (hsqrt_var_bdd m k).1
      have hsc : (N m : ℝ)⁻¹ * √(Fintype.card (Fin (N m)) : ℝ) = (√(N m : ℝ))⁻¹ := by
        rw [Fintype.card_fin]
        have hsq := Real.mul_self_sqrt hm_pos.le
        field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; linarith
      rw [hsc] at hMark
      exact (le_div_iff₀' hc).mpr
        (hMark.trans (mul_le_mul_of_nonneg_left (hsqrt_var_bdd m k).2 (by positivity)))
    have hL_tend (c : ℝ) (hc : 0 < c) : Tendsto (fun m ↦ (P m).real {ω | c ≤
        |((K : ℝ) * (n m : ℝ)⁻¹) * ∑ i ∈ D_k m k,
          (h_p (model m ω k) (X m ω i) - ∫ x, h_p (model m ω k) x ∂P_X)|})
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun m ↦ ((√(K : ℝ) * (√(n m : ℝ))⁻¹) * B_H) / c) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m ↦ (√(n m : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hn_rate
        simpa using ((hinv.const_mul √(K : ℝ)).mul_const B_H).div_const c
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
      filter_upwards [hn_top.eventually_gt_atTop 0] with m hm
      have hm_pos : (0 : ℝ) < n m := Nat.cast_pos.mpr hm
      have hMark := mul_measureReal_abs_sum_centered_le (P_X := P_X) (ι := D_k m k)
        (Xarr := fun ω i ↦ X m ω i.1) (thr := c)
        (by positivity : 0 ≤ (K : ℝ) * (n m : ℝ)⁻¹) (hm_meas m k) hhp_meas
        (fun m_k ↦ hhess_pred_Lp m_k a b)
        ((hX_iid m).precomp Subtype.val_injective) (fun i ↦ hX_law m i.1) (hIndep_fold m k)
        (hsqrt_var_bdd m k).1
      have hcard_eq : ((D_k m k).card : ℝ) * (K : ℝ) = (n m : ℝ) := by exact_mod_cast hfold m k
      have hsc : ((K : ℝ) * (n m : ℝ)⁻¹) * √(Fintype.card (D_k m k) : ℝ) ≤
          √(K : ℝ) * (√(n m : ℝ))⁻¹ := by
        rw [Fintype.card_coe]
        have hsq : (((K : ℝ) * (n m : ℝ)⁻¹) * √((D_k m k).card : ℝ)) ^ 2 =
            (√(K : ℝ) * (√(n m : ℝ))⁻¹) ^ 2 := by
          simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
          field_simp [hm_pos.ne', hK0']; nlinarith [hcard_eq]
        exact (abs_le_of_sq_le_sq' hsq.le (by positivity)).2
      have hsum_eq (ω : Ω m) : (∑ j : D_k m k,
          (h_p (model m ω k) (X m ω j.1) - ∫ x, h_p (model m ω k) x ∂P_X)) =
          ∑ i ∈ D_k m k,
            (h_p (model m ω k) (X m ω i) - ∫ x, h_p (model m ω k) x ∂P_X) := by
        simp only [Finset.univ_eq_attach]
        exact Finset.sum_attach (D_k m k)
          (fun i ↦ h_p (model m ω k) (X m ω i) - ∫ x, h_p (model m ω k) x ∂P_X)
      have hMark' : c * (P m).real {ω | c ≤
          |(K : ℝ) * (n m : ℝ)⁻¹ * ∑ i ∈ D_k m k,
            (h_p (model m ω k) (X m ω i) - ∫ x, h_p (model m ω k) x ∂P_X)|} ≤
          ((K : ℝ) * (n m : ℝ)⁻¹ * √(Fintype.card (D_k m k) : ℝ)) *
            ∫ ω, √(Var[h_p (model m ω k); P_X]) ∂(P m) := by
        simpa only [hsum_eq] using hMark
      exact (le_div_iff₀' hc).mpr (hMark'.trans
        (mul_le_mul hsc (hsqrt_var_bdd m k).2
          (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (by positivity)))
    have hcomb := tendsto_measureReal_norm_add_le
      (A := fun m ω ↦ (N m : ℝ)⁻¹ * ∑ j : Fin (N m),
        (h_p (model m ω k) (Xtilde m ω j) - ∫ x, h_p (model m ω k) x ∂P_X))
      (B := fun m ω ↦ -(((K : ℝ) * (n m : ℝ)⁻¹) * ∑ i ∈ D_k m k,
        (h_p (model m ω k) (X m ω i) - ∫ x, h_p (model m ω k) x ∂P_X)))
      (fun c hc ↦ by simpa only [Real.norm_eq_abs] using hU_tend c hc)
      (fun c hc ↦ by simpa only [Real.norm_eq_abs, abs_neg] using hL_tend c hc) hη
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcomb
    filter_upwards [hn_top.eventually_gt_atTop 0, hN_top.eventually_gt_atTop 0] with m hm hNm
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    have hcard_eq : ((D_k m k).card : ℝ) * (K : ℝ) = (n m : ℝ) := by exact_mod_cast hfold m k
    have hm0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hNm0 : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNm.ne'
    have hid : (N m : ℝ)⁻¹ * ∑ j : Fin (N m), h_p (model m ω k) (Xtilde m ω j) -
        (K : ℝ) * (n m : ℝ)⁻¹ * ∑ i ∈ D_k m k, h_p (model m ω k) (X m ω i) =
        (N m : ℝ)⁻¹ * ∑ j : Fin (N m),
          (h_p (model m ω k) (Xtilde m ω j) - ∫ x, h_p (model m ω k) x ∂P_X) +
        -(((K : ℝ) * (n m : ℝ)⁻¹) * ∑ i ∈ D_k m k,
          (h_p (model m ω k) (X m ω i) - ∫ x, h_p (model m ω k) x ∂P_X)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      have h1 : (N m : ℝ)⁻¹ * ((N m : ℝ) * ∫ x, h_p (model m ω k) x ∂P_X) =
          ∫ x, h_p (model m ω k) x ∂P_X := inv_mul_cancel_left₀ hNm0 _
      have h2 : (K : ℝ) * (n m : ℝ)⁻¹ * (((D_k m k).card : ℝ) * ∫ x, h_p (model m ω k) x ∂P_X) =
          ∫ x, h_p (model m ω k) x ∂P_X := by
        calc (K : ℝ) * (n m : ℝ)⁻¹ * (((D_k m k).card : ℝ) * ∫ x, h_p (model m ω k) x ∂P_X)
            = (((D_k m k).card : ℝ) * (K : ℝ)) * (n m : ℝ)⁻¹ *
                ∫ x, h_p (model m ω k) x ∂P_X := by ring
          _ = (n m : ℝ) * (n m : ℝ)⁻¹ * ∫ x, h_p (model m ω k) x ∂P_X := by rw [hcard_eq]
          _ = ∫ x, h_p (model m ω k) x ∂P_X := by rw [mul_inv_cancel₀ hm0, one_mul]
      linarith
    rwa [hid] at hω
  have hsum_tend := tendsto_measureReal_finsetSum_norm_ge (s := (Finset.univ : Finset (Fin K)))
    (A := fun k m ω ↦ (K : ℝ)⁻¹ *
      ((N m : ℝ)⁻¹ * ∑ j : Fin (N m), h_p (model m ω k) (Xtilde m ω j) -
        (K : ℝ) * (n m : ℝ)⁻¹ * ∑ i ∈ D_k m k, h_p (model m ω k) (X m ω i)))
    (fun k _ η hη ↦ by
      have hc := hk_tend k (η * (K : ℝ)) (mul_pos hη (Nat.cast_pos.mpr hK_pos))
      refine hc.congr fun m ↦ ?_; congr 2; ext ω
      simp only [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
      have hK_pos' : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      rw [mul_comm (K : ℝ)⁻¹, ← le_div_iff₀ hK_pos', div_eq_inv_mul, mul_comm])
    ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
    hsum_tend
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hrect_eq : ((((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
          hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) -
        (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
          hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))) a b =
      ∑ k : Fin K, (K : ℝ)⁻¹ *
        ((N m : ℝ)⁻¹ * ∑ j : Fin (N m), h_p (model m ω k) (Xtilde m ω j) -
          (K : ℝ) * (n m : ℝ)⁻¹ * ∑ i ∈ D_k m k, h_p (model m ω k) (X m ω i)) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, h_p]
    have h1 : (N m : ℝ)⁻¹ * (K : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ j : Fin (N m),
          hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) a b =
        ∑ k : Fin K, (K : ℝ)⁻¹ *
          ((N m : ℝ)⁻¹ * ∑ j : Fin (N m),
            hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) a b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (n m : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i ∈ D_k m k,
          hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i)) a b =
        ∑ k : Fin K, (K : ℝ)⁻¹ *
          ((K : ℝ) * (n m : ℝ)⁻¹ *
            ∑ i ∈ D_k m k, hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i)) a b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc (n m : ℝ)⁻¹ * ∑ i ∈ D_k m k,
              hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i)) a b
          = ((K : ℝ)⁻¹ * (K : ℝ)) * (n m : ℝ)⁻¹ *
              ∑ i ∈ D_k m k, hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i)) a b := by
            rw [inv_mul_cancel₀ hK0', one_mul]
        _ = _ := by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hrect_eq] at hω

/-- Probabilistic $L^1$ / Markov tail bound for the quadratic Taylor remainder envelopes of the
tuned CPPI estimating equation. -/
lemma eventually_measureReal_taylorRemainder_le
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {K : ℕ} {n N : ℕ → ℕ} {lam : ℝ} {M_rem : 𝒳 → 𝒴 → ℝ} {evalModel : ℳ → 𝒳 → 𝒴}
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {Y : (m : ℕ) → Ω m → Fin (n m) → 𝒴}
    {Xtilde : (m : ℕ) → Ω m → Fin (N m) → 𝒳}
    {fold : (m : ℕ) → Fin (n m) → Fin K} {model : (m : ℕ) → Ω m → Fin K → ℳ}
    (hn_top : Tendsto n atTop atTop) (hN_top : Tendsto N atTop atTop)
    (hfold : ∀ m, IsEqualSizeFold (fold m))
    (hXY_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ (X m ω i, Y m ω i)) P_XY (P m))
    (hX_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ X m ω i) (P_XY.map Prod.fst) (P m))
    (hXtilde_law : ∀ m (j : Fin (N m)), HasLaw (fun ω ↦ Xtilde m ω j) (P_XY.map Prod.fst) (P m))
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hIndepU : ∀ m k, IndepFun (fun ω ↦ model m ω k) (fun ω j ↦ Xtilde m ω j) (P m))
    (hIndep_fold : ∀ m k, IndepFun (fun ω ↦ model m ω k)
      (fun ω (i : Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k) ↦ X m ω i.1) (P m))
    (heval_meas : Measurable (Function.uncurry evalModel))
    (hM_meas : Measurable (Function.uncurry M_rem))
    (hM_nonneg : ∀ x y, 0 ≤ M_rem x y)
    (hM_int : Integrable (fun z : 𝒳 × 𝒴 ↦ M_rem z.1 z.2) P_XY)
    (hM_pred_int : ∀ m_k : ℳ, Integrable (fun x ↦ M_rem x (evalModel m_k x)) (P_XY.map Prod.fst))
    (hM_pred_bdd : ∃ C_M : ℝ, ∀ m (k : Fin K),
      Integrable (fun ω ↦ ∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) (P m) ∧
        ∫ ω, (∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) ∂(P m) ≤ C_M) :
    let D_k (m : ℕ) (k : Fin K) := Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k
    let R_erm (m : ℕ) (ω : Ω m) := (n m : ℝ)⁻¹ * ∑ i : Fin (n m), M_rem (X m ω i) (Y m ω i)
    let R_rect (m : ℕ) (ω : Ω m) :=
      ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ∑ k : Fin K, ∑ j : Fin (N m),
          M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) +
        (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
          M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ᶠ m in atTop,
      Integrable (fun ω ↦ R_erm m ω + (|lam| + 1) * R_rect m ω) (P m) ∧
      (∀ K_R : ℝ, 0 < K_R →
        (P m).real {ω | K_R ≤ R_erm m ω + (|lam| + 1) * R_rect m ω} ≤ C_R / K_R) := by
  let P_X : Measure 𝒳 := P_XY.map Prod.fst
  have hProbX : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨C_M, hCM⟩ := hM_pred_bdd
  let D_k (m : ℕ) (k : Fin K) : Finset (Fin (n m)) := Finset.univ.filter fun i ↦ fold m i = k
  let R_erm (m : ℕ) (ω : Ω m) : ℝ := (n m : ℝ)⁻¹ * ∑ i : Fin (n m), M_rem (X m ω i) (Y m ω i)
  let R_rect (m : ℕ) (ω : Ω m) : ℝ :=
    ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ∑ k : Fin K, ∑ j : Fin (N m),
        M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) +
      (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
        M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))
  let B_M := max 0 C_M
  let B_M0 := ∫ z : 𝒳 × 𝒴, M_rem z.1 z.2 ∂P_XY
  let C_R := B_M0 + (|lam| + 1) * (2 * B_M)
  refine ⟨C_R, by have h0 : 0 ≤ B_M0 := integral_nonneg fun z ↦ hM_nonneg z.1 z.2; positivity, ?_⟩
  filter_upwards [hn_top.eventually_gt_atTop 0, hN_top.eventually_gt_atTop 0] with m hm hNm
  have hK0 : K ≠ 0 := fun h0 ↦ by
    have hpos := (hfold m).pos_of_pos hm; rw [h0] at hpos; exact Nat.not_lt_zero _ hpos
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
  have hm0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hNm0 : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNm.ne'
  have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  let M_p : ℳ → 𝒳 → ℝ := fun m_k x ↦ M_rem x (evalModel m_k x)
  have hMp_meas : Measurable (Function.uncurry M_p) :=
    hM_meas.comp (measurable_snd.prodMk heval_meas)
  have hRerm_int : Integrable (R_erm m) (P m) ∧ ∫ ω, R_erm m ω ∂(P m) = B_M0 := by
    have hi (i : Fin (n m)) : Integrable (fun ω ↦ M_rem (X m ω i) (Y m ω i)) (P m) :=
      (hXY_law m i).integrable_comp hM_int
    have hint : Integrable (R_erm m) (P m) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul _
    refine ⟨hint, ?_⟩
    dsimp [R_erm]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
    have hieq (i : Fin (n m)) : ∫ ω, M_rem (X m ω i) (Y m ω i) ∂(P m) = B_M0 :=
      (hXY_law m i).integral_comp hM_int.aestronglyMeasurable
    simp only [hieq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  have hRU_int (k : Fin K) (j : Fin (N m)) :
      Integrable (fun ω ↦
        M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) (P m) ∧
      ∫ ω, M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) ∂(P m) ≤ B_M :=
    integrable_and_integral_le_of_indepFun (h := M_p) hMp_meas (fun _ x ↦ hM_nonneg x _)
      hM_pred_int (hm_meas m k) (hXtilde_law m j)
      ((hIndepU m k).comp measurable_id (measurable_pi_apply j))
      (hCM m k).1 ((hCM m k).2.trans (le_max_right 0 C_M))
  have hIndep_f (k : Fin K) : IndepFun (fun ω ↦ model m ω k)
      (fun ω (i : D_k m k) ↦ X m ω i.1) (P m) := hIndep_fold m k
  have hRL_int (k : Fin K) (i : D_k m k) :
      Integrable (fun ω ↦ M_rem (X m ω i.1) (evalModel (model m ω k) (X m ω i.1))) (P m) ∧
      ∫ ω, M_rem (X m ω i.1) (evalModel (model m ω k) (X m ω i.1)) ∂(P m) ≤ B_M :=
    integrable_and_integral_le_of_indepFun (h := M_p) hMp_meas (fun _ x ↦ hM_nonneg x _)
      hM_pred_int (hm_meas m k) (hX_law m i.1)
      ((hIndep_f k).comp measurable_id (measurable_pi_apply i))
      (hCM m k).1 ((hCM m k).2.trans (le_max_right 0 C_M))
  have hRrect_int : Integrable (R_rect m) (P m) ∧ ∫ ω, R_rect m ω ∂(P m) ≤ 2 * B_M := by
    have hU_int : Integrable (fun ω ↦ ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) *
        ∑ k : Fin K, ∑ j : Fin (N m),
          M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) (P m) :=
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hRU_int k j).1).const_mul _
    have hL_int : Integrable (fun ω ↦ (n m : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i ∈ D_k m k,
          M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) (P m) :=
      (integrable_finsetSum Finset.univ fun k _ ↦ by
        have hs : (fun ω ↦ ∑ i ∈ D_k m k,
            M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) =
            fun ω ↦ ∑ i : D_k m k,
              M_rem (X m ω i.1) (evalModel (model m ω k) (X m ω i.1)) := by
          ext ω; simp only [Finset.univ_eq_attach]
          exact (Finset.sum_attach (D_k m k)
            fun i ↦ M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))).symm
        rw [hs]
        exact integrable_finsetSum Finset.univ fun i _ ↦ (hRL_int k i).1).const_mul _
    have hU_le : ∫ ω, ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) *
        ∑ k : Fin K, ∑ j : Fin (N m),
          M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) ∂(P m) ≤ B_M := by
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun j _ ↦ (hRU_int k j).1]
      have hsum : ∑ k : Fin K, ∫ ω, ∑ j : Fin (N m),
          M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) ∂(P m) ≤
          (K : ℝ) * ((N m : ℝ) * B_M) := by
        calc ∑ k : Fin K, ∫ ω, ∑ j : Fin (N m),
                M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) ∂(P m)
            = ∑ k : Fin K, ∑ j : Fin (N m),
                ∫ ω, M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) ∂(P m) := by
              refine Finset.sum_congr rfl fun k _ ↦
                integral_finsetSum _ fun j _ ↦ (hRU_int k j).1
          _ ≤ ∑ _k : Fin K, ∑ _j : Fin (N m), B_M :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ (hRU_int k j).2
          _ = (K : ℝ) * ((N m : ℝ) * B_M) := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * _ ≤
            ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ((K : ℝ) * ((N m : ℝ) * B_M)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = B_M := by field_simp [hm0, hNm0, hK0']
    have hL_le : ∫ ω, (n m : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i ∈ D_k m k,
          M_rem (X m ω i) (evalModel (model m ω k) (X m ω i)) ∂(P m) ≤ B_M := by
      have hsum_int (k : Fin K) : Integrable (fun ω ↦ ∑ i ∈ D_k m k,
          M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) (P m) := by
        have hs : (fun ω ↦ ∑ i ∈ D_k m k,
            M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) =
            fun ω ↦ ∑ i : D_k m k,
              M_rem (X m ω i.1) (evalModel (model m ω k) (X m ω i.1)) := by
          ext ω; simp only [Finset.univ_eq_attach]
          exact (Finset.sum_attach (D_k m k)
            fun i ↦ M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))).symm
        rw [hs]; exact integrable_finsetSum _ fun i _ ↦ (hRL_int k i).1
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hsum_int k]
      have hsum : ∑ k : Fin K, ∫ ω, ∑ i ∈ D_k m k,
          M_rem (X m ω i) (evalModel (model m ω k) (X m ω i)) ∂(P m) ≤ (n m : ℝ) * B_M := by
        calc ∑ k : Fin K, ∫ ω, ∑ i ∈ D_k m k,
                M_rem (X m ω i) (evalModel (model m ω k) (X m ω i)) ∂(P m)
            = ∑ k : Fin K, ∑ i : D_k m k,
                ∫ ω, M_rem (X m ω i.1) (evalModel (model m ω k) (X m ω i.1)) ∂(P m) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hs : (fun ω ↦ ∑ i ∈ D_k m k,
                  M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) =
                  fun ω ↦ ∑ i : D_k m k,
                    M_rem (X m ω i.1) (evalModel (model m ω k) (X m ω i.1)) := by
                ext ω; simp only [Finset.univ_eq_attach]
                exact (Finset.sum_attach (D_k m k)
                  fun i ↦ M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))).symm
              rw [hs]; exact integral_finsetSum _ fun i _ ↦ (hRL_int k i).1
          _ ≤ ∑ k : Fin K, ∑ _i : D_k m k, B_M :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ (hRL_int k i).2
          _ = ∑ k : Fin K, ((D_k m k).card : ℝ) * B_M := by
              refine Finset.sum_congr rfl fun k _ ↦ by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ = (n m : ℝ) * B_M := by
              have hcard (k : Fin K) : ((D_k m k).card : ℝ) * (K : ℝ) = (n m : ℝ) := by
                exact_mod_cast hfold m k
              calc ∑ k : Fin K, ((D_k m k).card : ℝ) * B_M
                  = ∑ k : Fin K, ((n m : ℝ) / (K : ℝ)) * B_M := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [← hcard k]; field_simp [hK0']
                _ = (n m : ℝ) * B_M := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    field_simp [hK0']
      calc (n m : ℝ)⁻¹ * _ ≤ (n m : ℝ)⁻¹ * ((n m : ℝ) * B_M) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = B_M := by field_simp [hm0]
    refine ⟨hU_int.add hL_int, ?_⟩
    change ∫ ω,
        (((fun ω ↦ ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ∑ k : Fin K, ∑ j : Fin (N m),
            M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) ω) +
          (fun ω ↦ (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
            M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) ω) ∂(P m) ≤ 2 * B_M
    rw [integral_add hU_int hL_int]
    linarith
  have hsum_int : Integrable (fun ω ↦ R_erm m ω + (|lam| + 1) * R_rect m ω) (P m) :=
    hRerm_int.1.add (hRrect_int.1.const_mul (|lam| + 1))
  refine ⟨hsum_int, fun K_R hKR ↦ ?_⟩
  have hnn : ∀ ω : Ω m, 0 ≤ R_erm m ω + (|lam| + 1) * R_rect m ω := fun ω ↦ by
    have h1 : 0 ≤ R_erm m ω :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ hM_nonneg _ _)
    have h2 : 0 ≤ R_rect m ω :=
      add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          hM_nonneg _ _))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          hM_nonneg _ _))
    positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hsum_int K_R
  have hint_le : ∫ ω, (R_erm m ω + (|lam| + 1) * R_rect m ω) ∂(P m) ≤ C_R := by
    have h2 : ∫ ω, (|lam| + 1) * R_rect m ω ∂(P m) ≤ (|lam| + 1) * (2 * B_M) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hRrect_int.2 (by positivity)
    rw [integral_add (f := R_erm m) (g := fun ω ↦ (|lam| + 1) * R_rect m ω)
      hRerm_int.1 (hRrect_int.1.const_mul _), hRerm_int.2]
    exact add_le_add_right h2 _
  exact (le_div_iff₀' hKR).mpr (hmark.trans hint_le)

/-- Stochastic equicontinuity for the tuned CPPI sample estimating equation around `θstar`. -/
lemma tendsto_measureReal_tunedCppi_equicontinuity {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {K : ℕ} {n N : ℕ → ℕ} {lam δ : ℝ}
    {gradLoss : EuclideanSpace ℝ I₀ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀}
    {hessLoss : 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ} {M_rem : 𝒳 → 𝒴 → ℝ}
    {H_star : Matrix I₀ I₀ ℝ} {θstar : EuclideanSpace ℝ I₀}
    {evalModel : ℳ → 𝒳 → 𝒴}
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {Y : (m : ℕ) → Ω m → Fin (n m) → 𝒴}
    {Xtilde : (m : ℕ) → Ω m → Fin (N m) → 𝒳}
    {fold : (m : ℕ) → Fin (n m) → Fin K} {model : (m : ℕ) → Ω m → Fin K → ℳ}
    {lam_hat : (m : ℕ) → Ω m → ℝ} {θ_hat : (m : ℕ) → Ω m → EuclideanSpace ℝ I₀}
    (hn_top : Tendsto n atTop atTop) (hN_top : Tendsto N atTop atTop)
    (hfold : ∀ m, IsEqualSizeFold (fold m))
    (hXY_iid : ∀ m, iIndepFun (fun i ω ↦ (X m ω i, Y m ω i)) (P m))
    (hXY_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ (X m ω i, Y m ω i)) P_XY (P m))
    (hX_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ X m ω i) (P_XY.map Prod.fst) (P m))
    (hXtilde_iid : ∀ m, iIndepFun (fun j ω ↦ Xtilde m ω j) (P m))
    (hXtilde_law : ∀ m (j : Fin (N m)), HasLaw (fun ω ↦ Xtilde m ω j) (P_XY.map Prod.fst) (P m))
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hIndepU : ∀ m k, IndepFun (fun ω ↦ model m ω k) (fun ω j ↦ Xtilde m ω j) (P m))
    (hIndep_fold : ∀ m k, IndepFun (fun ω ↦ model m ω k)
      (fun ω (i : Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k) ↦ X m ω i.1) (P m))
    (heval_meas : Measurable (Function.uncurry evalModel))
    (hhess_meas : ∀ a b : I₀, Measurable fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b)
    (hM_meas : Measurable (Function.uncurry M_rem))
    (hδ : 0 < δ)
    (hgrad_taylor : ∀ θ ∈ Metric.ball θstar δ, ∀ x y,
      ‖gradLoss θ x y - gradLoss θstar x y -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss x y) (θ - θstar)‖ ≤
        M_rem x y * ‖θ - θstar‖ ^ 2)
    (hM_nonneg : ∀ x y, 0 ≤ M_rem x y)
    (hM_int : Integrable (fun z : 𝒳 × 𝒴 ↦ M_rem z.1 z.2) P_XY)
    (hM_pred_int : ∀ m_k : ℳ, Integrable (fun x ↦ M_rem x (evalModel m_k x)) (P_XY.map Prod.fst))
    (hM_pred_bdd : ∃ C_M : ℝ, ∀ m (k : Fin K),
      Integrable (fun ω ↦ ∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) (P m) ∧
        ∫ ω, (∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) ∂(P m) ≤ C_M)
    (hH_eq : H_star = Matrix.of fun a b ↦ ∫ z : 𝒳 × 𝒴, hessLoss z.1 z.2 a b ∂P_XY)
    (hhess_Lp : ∀ a b : I₀, MemLp (fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b) 2 P_XY)
    (hhess_pred_Lp : ∀ (m_k : ℳ) (a b : I₀),
      MemLp (fun x ↦ hessLoss x (evalModel m_k x) a b) 2 (P_XY.map Prod.fst))
    (hhess_var_bdd : ∃ C_H : ℝ, ∀ m (k : Fin K) (a b : I₀),
      Integrable (fun ω ↦ Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
        P_XY.map Prod.fst]) (P m) ∧
      ∫ ω, Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
        P_XY.map Prod.fst] ∂(P m) ≤ C_H)
    (hlam_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |lam_hat m ω - lam|}) atTop (𝓝 0))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θ_hat m ω - θstar‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let D_k (m : ℕ) (k : Fin K) := Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k
    let Ψ_est (m : ℕ) (ω : Ω m) (θ : EuclideanSpace ℝ I₀) :=
      (n m : ℝ)⁻¹ • ∑ i : Fin (n m), gradLoss θ (X m ω i) (Y m ω i) +
        lam_hat m ω • (((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            gradLoss θ (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
          (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
            gradLoss θ (X m ω i) (evalModel (model m ω k) (X m ω i)))
    let Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
      fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H_star (θ - θstar)
    Tendsto (fun m ↦ (P m).real
      {ω | ε * ((√(n m : ℝ))⁻¹ + ‖θ_hat m ω - θstar‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θstar - Ψ θstar)‖})
      atTop (𝓝 0) := by
  let D_k (m : ℕ) (k : Fin K) : Finset (Fin (n m)) := Finset.univ.filter fun i ↦ fold m i = k
  let Ψ_est (m : ℕ) (ω : Ω m) (θ : EuclideanSpace ℝ I₀) : EuclideanSpace ℝ I₀ :=
    (n m : ℝ)⁻¹ • ∑ i : Fin (n m), gradLoss θ (X m ω i) (Y m ω i) +
      lam_hat m ω • (((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
          gradLoss θ (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
        (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
          gradLoss θ (X m ω i) (evalModel (model m ω k) (X m ω i)))
  let Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
    fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H_star (θ - θstar)
  let H_erm (m : ℕ) (ω : Ω m) : Matrix I₀ I₀ ℝ :=
    (n m : ℝ)⁻¹ • ∑ i : Fin (n m), hessLoss (X m ω i) (Y m ω i)
  let H_rect (m : ℕ) (ω : Ω m) : Matrix I₀ I₀ ℝ :=
    ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
        hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
      (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
        hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))
  let H_hat (m : ℕ) (ω : Ω m) : Matrix I₀ I₀ ℝ := H_erm m ω + lam_hat m ω • H_rect m ω
  have hX_iid : ∀ m, iIndepFun (fun i ω ↦ X m ω i) (P m) :=
    fun m ↦ (hXY_iid m).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hH_hat (η : ℝ) (hη : 0 < η) :
      Tendsto (fun m ↦ (P m).real
        {ω | η ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖}) atTop (𝓝 0) := by
    have hHerm_norm : ∀ c > 0, Tendsto (fun m ↦ (P m).real
        {ω | c ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_erm m ω - H_star)‖}) atTop (𝓝 0) :=
      fun c hc ↦ tendsto_measureReal_opNorm_toEuclideanCLM_of_entrywise
        (fun a b d hd ↦ by
          simpa only [Matrix.sub_apply] using
            tendsto_measureReal_empiricalHessian_const_entry_ge hn_top hXY_iid hXY_law hhess_meas
              hH_eq hhess_Lp a b hd) hc
    have hHrect_norm : ∀ c > 0, Tendsto (fun m ↦ (P m).real
        {ω | c ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω)‖}) atTop (𝓝 0) :=
      fun c hc ↦ tendsto_measureReal_opNorm_toEuclideanCLM_of_entrywise
        (fun a b d hd ↦ tendsto_measureReal_rectifierHessian_entry_ge hn_top hN_top hfold
          hX_iid hX_law hXtilde_iid hXtilde_law hm_meas hIndepU hIndep_fold heval_meas
          hhess_meas hhess_pred_Lp hhess_var_bdd a b hd) hc
    have hprod_norm : ∀ c > 0, Tendsto (fun m ↦ (P m).real
        {ω | c ≤ ‖lam_hat m ω • Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω)‖}) atTop (𝓝 0) :=
      fun c hc ↦ tendsto_measureReal_smul_zero_of_bounded_prob hlam_cons hHrect_norm hc
    have hsum := tendsto_measureReal_norm_add_le hHerm_norm hprod_norm hη
    refine hsum.congr fun m ↦ ?_; congr 2; ext ω
    have hmat_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (H_erm m ω - H_star) +
          lam_hat m ω • Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω) := by
      have hid : H_hat m ω - H_star = (H_erm m ω - H_star) + lam_hat m ω • H_rect m ω := by
        dsimp [H_hat]; abel
      rw [hid, map_add, map_smul]
    rw [hmat_eq]
  let R_erm (m : ℕ) (ω : Ω m) : ℝ := (n m : ℝ)⁻¹ * ∑ i : Fin (n m), M_rem (X m ω i) (Y m ω i)
  let R_rect (m : ℕ) (ω : Ω m) : ℝ :=
    ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ∑ k : Fin K, ∑ j : Fin (N m),
        M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) +
      (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
        M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))
  obtain ⟨C_R, hCR_nn, hR_ev⟩ := eventually_measureReal_taylorRemainder_le (lam := lam)
    hn_top hN_top hfold hXY_law hX_law hXtilde_law hm_meas hIndepU hIndep_fold
    heval_meas hM_meas hM_nonneg hM_int hM_pred_int hM_pred_bdd
  rw [Metric.tendsto_nhds]; intro γ hγ
  let K_R : ℝ := 4 * (C_R + 1) / γ
  have hKR_pos : 0 < K_R := by positivity
  have hCK_lt : C_R / K_R < γ / 4 := by
    have hcalc : C_R / K_R = (C_R / (C_R + 1)) * (γ / 4) := by
      dsimp [K_R]; field_simp [hγ.ne', (show C_R + 1 ≠ 0 by positivity)]
    have hfrac : C_R / (C_R + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [hcalc]
    nlinarith
  let r_lim : ℝ := min (δ / 2) (ε / (2 * K_R))
  have hr_lim_pos : 0 < r_lim := lt_min (half_pos hδ) (div_pos hε (mul_pos zero_lt_two hKR_pos))
  have hr_lt_δ : r_lim < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hH_ev : ∀ᶠ m in atTop,
      (P m).real {ω | ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖} < γ / 4 := by
    have ht := (Metric.tendsto_nhds.mp (hH_hat (ε / 2) (half_pos hε))) (γ / 4) (by linarith)
    filter_upwards [ht] with m hm
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hm
  have hθ_ev : ∀ᶠ m in atTop, (P m).real {ω | r_lim ≤ ‖θ_hat m ω - θstar‖} < γ / 4 := by
    have ht := (Metric.tendsto_nhds.mp (hθ_cons r_lim hr_lim_pos)) (γ / 4) (by linarith)
    filter_upwards [ht] with m hm
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hm
  have hlam_ev : ∀ᶠ m in atTop, (P m).real {ω | 1 ≤ |lam_hat m ω - lam|} < γ / 4 := by
    have ht := (Metric.tendsto_nhds.mp (hlam_cons 1 zero_lt_one)) (γ / 4) (by linarith)
    filter_upwards [ht] with m hm
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hm
  filter_upwards [hn_top.eventually_gt_atTop 0, hN_top.eventually_gt_atTop 0,
    hR_ev, hH_ev, hθ_ev, hlam_ev] with m hm hNm hmR hHm hθm hlamm
  have hK0 : K ≠ 0 := fun h0 ↦ by
    have hpos := (hfold m).pos_of_pos hm; rw [h0] at hpos; exact Nat.not_lt_zero _ hpos
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
  have hsub : {ω : Ω m | ε * ((√(n m : ℝ))⁻¹ + ‖θ_hat m ω - θstar‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θstar - Ψ θstar)‖} ⊆
      ({ω | ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖} ∪
        {ω | r_lim ≤ ‖θ_hat m ω - θstar‖}) ∪
        ({ω | 1 ≤ |lam_hat m ω - lam|} ∪
          {ω | K_R ≤ R_erm m ω + (|lam| + 1) * R_rect m ω}) := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨hH_lt, hθ_lt⟩, ⟨hlam_lt, hR_lt⟩⟩ := hnot
    have hθ_ball : θ_hat m ω ∈ Metric.ball θstar δ := Metric.mem_ball.mpr (lt_trans hθ_lt hr_lt_δ)
    have hlam_abs : |lam_hat m ω| ≤ |lam| + 1 := by
      have ht := abs_add_le (lam_hat m ω - lam) lam
      rw [sub_add_cancel] at ht; linarith
    let θ₀ := θ_hat m ω - θstar
    let R1 := (n m : ℝ)⁻¹ • ∑ i : Fin (n m),
      (gradLoss (θ_hat m ω) (X m ω i) (Y m ω i) - gradLoss θstar (X m ω i) (Y m ω i) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss (X m ω i) (Y m ω i)) θ₀)
    let R2 := ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
      (gradLoss (θ_hat m ω) (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
        gradLoss θstar (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) θ₀)
    let R3 := (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
      (gradLoss (θ_hat m ω) (X m ω i) (evalModel (model m ω k) (X m ω i)) -
        gradLoss θstar (X m ω i) (evalModel (model m ω k) (X m ω i)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))) θ₀)
    have hHerm_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_erm m ω) =
        (n m : ℝ)⁻¹ • ∑ i : Fin (n m),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss (X m ω i) (Y m ω i)) := by
      simp only [H_erm, map_smul, map_sum]
    have hHrect_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω) =
        ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            Matrix.toEuclideanCLM (𝕜 := ℝ)
              (hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) -
          (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
            Matrix.toEuclideanCLM (𝕜 := ℝ)
              (hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))) := by
      dsimp only [H_rect]
      rw [map_sub, map_smul, map_smul, map_sum, map_sum]
      simp_rw [map_sum]
    have hHhat_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (H_erm m ω) +
          lam_hat m ω • Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) H_star := by
      dsimp only [H_hat]
      rw [map_sub, map_add, map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) (lam_hat m ω) (H_rect m ω)]
    have hHerm_app : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_erm m ω) θ₀ =
        (n m : ℝ)⁻¹ • ∑ i : Fin (n m),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss (X m ω i) (Y m ω i)) θ₀ := by
      rw [hHerm_clm, smul_apply, FunLike.coe_sum, Finset.sum_apply]
    have hHrect_app : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω) θ₀ =
        ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            Matrix.toEuclideanCLM (𝕜 := ℝ)
              (hessLoss (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) θ₀ -
          (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
            Matrix.toEuclideanCLM (𝕜 := ℝ)
              (hessLoss (X m ω i) (evalModel (model m ω k) (X m ω i))) θ₀ := by
      rw [hHrect_clm, sub_apply, smul_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_sum, Finset.sum_apply]
      simp_rw [FunLike.coe_sum, Finset.sum_apply]
    have hHhat_app : Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star) θ₀ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (H_erm m ω) θ₀ +
          lam_hat m ω • Matrix.toEuclideanCLM (𝕜 := ℝ) (H_rect m ω) θ₀ -
          Matrix.toEuclideanCLM (𝕜 := ℝ) H_star θ₀ := by
      rw [hHhat_clm, sub_apply, add_apply, smul_apply]
    have hdiff_id : (Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θstar - Ψ θstar) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star) θ₀ +
          (R1 + lam_hat m ω • (R2 - R3)) := by
      have hΨ_sub : Ψ (θ_hat m ω) - Ψ θstar = Matrix.toEuclideanCLM (𝕜 := ℝ) H_star θ₀ := by
        simp [Ψ, θ₀]
      have hlin : (Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θstar - Ψ θstar) =
          (Ψ_est m ω (θ_hat m ω) - Ψ_est m ω θstar) - (Ψ (θ_hat m ω) - Ψ θstar) := by abel
      rw [hHhat_app, hHerm_app, hHrect_app, hlin, hΨ_sub]
      dsimp only [Ψ_est, R1, R2, R3]
      simp only [Finset.sum_sub_distrib, smul_sub]
      abel
    have hR1_le : ‖R1‖ ≤ R_erm m ω * ‖θ₀‖ ^ 2 := by
      dsimp only [R1, R_erm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc (n m : ℝ)⁻¹ * ‖∑ i : Fin (n m), _‖
          ≤ (n m : ℝ)⁻¹ * ∑ i : Fin (n m), M_rem (X m ω i) (Y m ω i) * ‖θ₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
              hgrad_taylor (θ_hat m ω) hθ_ball (X m ω i) (Y m ω i)))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = _ := by rw [← Finset.sum_mul, mul_assoc]
    have hR2_le : ‖R2‖ ≤ ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ j : Fin (N m),
          M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j))) * ‖θ₀‖ ^ 2 := by
      dsimp only [R2]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ‖∑ k : Fin K, ∑ j : Fin (N m), _‖
          ≤ ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) * ∑ k : Fin K, ∑ j : Fin (N m),
              M_rem (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) * ‖θ₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
                hgrad_taylor (θ_hat m ω) hθ_ball (Xtilde m ω j)
                  (evalModel (model m ω k) (Xtilde m ω j))))) (by positivity)
        _ = _ := by simp_rw [← Finset.sum_mul, mul_assoc]
    have hR3_le : ‖R3‖ ≤ ((n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
        M_rem (X m ω i) (evalModel (model m ω k) (X m ω i))) * ‖θ₀‖ ^ 2 := by
      dsimp only [R3]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc (n m : ℝ)⁻¹ * ‖∑ k : Fin K, ∑ i ∈ D_k m k, _‖
          ≤ (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
              M_rem (X m ω i) (evalModel (model m ω k) (X m ω i)) * ‖θ₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
                hgrad_taylor (θ_hat m ω) hθ_ball (X m ω i)
                  (evalModel (model m ω k) (X m ω i))))) (by positivity)
        _ = _ := by simp_rw [← Finset.sum_mul, mul_assoc]
    have hRtot_le : ‖R1 + lam_hat m ω • (R2 - R3)‖ ≤
        (R_erm m ω + (|lam| + 1) * R_rect m ω) * ‖θ₀‖ ^ 2 := by
      have hR23 : ‖R2 - R3‖ ≤ R_rect m ω * ‖θ₀‖ ^ 2 := by
        have hsub_le := (norm_sub_le R2 R3).trans (add_le_add hR2_le hR3_le)
        simpa only [← add_mul, R_rect] using hsub_le
      calc ‖R1 + lam_hat m ω • (R2 - R3)‖
          ≤ ‖R1‖ + ‖lam_hat m ω • (R2 - R3)‖ := norm_add_le _ _
        _ = ‖R1‖ + |lam_hat m ω| * ‖R2 - R3‖ := by
            rw [norm_smul (lam_hat m ω) (R2 - R3), Real.norm_eq_abs]
        _ ≤ R_erm m ω * ‖θ₀‖ ^ 2 + (|lam| + 1) * (R_rect m ω * ‖θ₀‖ ^ 2) :=
            add_le_add hR1_le (mul_le_mul hlam_abs hR23 (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have hnorm_tot :
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θstar - Ψ θstar)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖ * ‖θ₀‖ +
          (R_erm m ω + (|lam| + 1) * R_rect m ω) * ‖θ₀‖ ^ 2 := by
      rw [hdiff_id]
      exact (norm_add_le _ _).trans (add_le_add
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)).le_opNorm _) hRtot_le)
    have hKθ_lt : (R_erm m ω + (|lam| + 1) * R_rect m ω) * ‖θ₀‖ < ε / 2 := by
      have h2 : K_R * r_lim ≤ ε / 2 := by
        calc K_R * r_lim ≤ K_R * (ε / (2 * K_R)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hKR_pos.le
          _ = ε / 2 := by field_simp [hKR_pos.ne']
      have hstrict : (R_erm m ω + (|lam| + 1) * R_rect m ω) * ‖θ₀‖ < K_R * r_lim :=
        mul_lt_mul' hR_lt.le hθ_lt (norm_nonneg _) hKR_pos
      exact hstrict.trans_le h2
    have hcomb_lt :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖ * ‖θ₀‖ +
          (R_erm m ω + (|lam| + 1) * R_rect m ω) * ‖θ₀‖ ^ 2 ≤ ε * ‖θ₀‖ := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖ * ‖θ₀‖ ≤
          (ε / 2) * ‖θ₀‖ :=
        mul_le_mul_of_nonneg_right hH_lt.le (norm_nonneg _)
      have h2 : (R_erm m ω + (|lam| + 1) * R_rect m ω) * ‖θ₀‖ ^ 2 ≤ (ε / 2) * ‖θ₀‖ := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hKθ_lt.le (norm_nonneg _)
      exact (add_le_add h1 h2).trans_eq (by ring)
    have hstrict_inv : ε * ‖θ₀‖ < ε * ((√(n m : ℝ))⁻¹ + ‖θ₀‖) := by
      have hpos_rt : (0 : ℝ) < (√(n m : ℝ))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hpos_rt) hε
    exact not_le_of_gt ((hnorm_tot.trans hcomb_lt).trans_lt hstrict_inv) hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc (P m).real {ω | ε * ((√(n m : ℝ))⁻¹ + ‖θ_hat m ω - θstar‖) ≤ _}
      ≤ (P m).real (({ω | ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖} ∪
          {ω | r_lim ≤ ‖θ_hat m ω - θstar‖}) ∪
          ({ω | 1 ≤ |lam_hat m ω - lam|} ∪
            {ω | K_R ≤ R_erm m ω + (|lam| + 1) * R_rect m ω})) := measureReal_mono hsub
    _ ≤ (P m).real {ω | ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖} +
          (P m).real {ω | r_lim ≤ ‖θ_hat m ω - θstar‖} +
          ((P m).real {ω | 1 ≤ |lam_hat m ω - lam|} +
            (P m).real {ω | K_R ≤ R_erm m ω + (|lam| + 1) * R_rect m ω}) := by
        have u1 := measureReal_union_le (μ := P m)
          ({ω | ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖} ∪
            {ω | r_lim ≤ ‖θ_hat m ω - θstar‖})
          ({ω | 1 ≤ |lam_hat m ω - lam|} ∪
            {ω | K_R ≤ R_erm m ω + (|lam| + 1) * R_rect m ω})
        have u2 := measureReal_union_le (μ := P m)
          {ω | ε / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat m ω - H_star)‖}
          {ω | r_lim ≤ ‖θ_hat m ω - θstar‖}
        have u3 := measureReal_union_le (μ := P m)
          {ω | 1 ≤ |lam_hat m ω - lam|}
          {ω | K_R ≤ R_erm m ω + (|lam| + 1) * R_rect m ω}
        linarith
    _ < γ := by linarith [hmR.2 K_R hKR_pos]

end TheoremOnePrep

end Papers.arxiv_2405_15415
