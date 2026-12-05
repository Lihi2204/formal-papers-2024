module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.DualEvaluation
public import Papers.arxiv_2403_03637.FeasibilityAndMeanWidth

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuity, Poincaré Transfer, and Uniform Empirical-Law Bounds for Random RHS

This helper module proves the finite-`n` continuity, measurability, RHS-uniform dual-Slater
concentration, Fubini-slice product bound, and empirical-to-law profile WLLN uniform approximation
used by `Papers.«arxiv-2403.03637».RandomLawObjective`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2403_03637

section RandomRHSHelpers

theorem tendsto_measureReal_eq_one_of_compl_event {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {E : ∀ n, Set (Ω n)} (h : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h)
    tendsto_const_nhds (fun n ↦ by
      have h1 : (1 : ℝ) ≤ (μ n).real (E n) + (μ n).real (E n)ᶜ :=
        (probReal_univ (μ := μ n)).symm.trans_le (union_compl_self (E n) ▸ measureReal_union_le _ _)
      linarith) (fun _ ↦ measureReal_le_one)

private lemma continuous_sum_pi {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_nhds_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma abs_sqrt_sub_sqrt_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
  have h2 : |Real.sqrt x - Real.sqrt y| ^ 2 = (x + y) - 2 * (Real.sqrt x * Real.sqrt y) := by
    rw [sq_abs]; nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hxy : min x y ≤ Real.sqrt x * Real.sqrt y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
        _ ≤ Real.sqrt x * Real.sqrt y :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    · rw [min_eq_right h]
      calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy).symm
        _ ≤ Real.sqrt x * Real.sqrt y :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
  have hmin : (x + y) - 2 * min x y = |x - y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  linarith

private lemma exists_radius_params_of_law {α : ℝ} (M : ℝ) {x₀ : ℝ} (hα : 2 < α)
    {F : ℝ → ℝ} (hx₀ : 0 < x₀) (hFx₀ : F x₀ < x₀)
    (hF_lim : ∃ R₁ > 0, ∀ x, R₁ < x → x < F x)
    (hF_nn : ∀ x ≥ 0, 0 ≤ F x) :
    ∃ (δ γ R_x R_y : ℝ),
      0 < δ ∧ 0 < γ ∧ 0 < R_x ∧ 0 < R_y ∧
      δ = (Real.sqrt (α / 2) - 1) / 2 ∧
      x₀ ≤ R_x ∧
      F x₀ ≤ x₀ - 4 * γ ∧
      Real.sqrt M / δ ≤ R_x ∧
      (x₀ + R_x) / γ ≤ R_y ∧
      2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y ∧
      ∀ x, R_x < x → x < F x := by
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hF_lim
  let δ := (Real.sqrt (α / 2) - 1) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 1 < Real.sqrt (α / 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp only [δ]; linarith
  let γ := (x₀ - F x₀) / 4
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  let R_x := max x₀ (max R₁ (Real.sqrt M / δ))
  have hRx_pos : 0 < R_x := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hx₀R : x₀ ≤ R_x := le_max_left _ _
  have hR₁R : R₁ ≤ R_x := (le_max_left _ _).trans (le_max_right _ _)
  have hMR : Real.sqrt M / δ ≤ R_x := (le_max_right _ _).trans (le_max_right _ _)
  have hout : ∀ x, R_x < x → x < F x := fun x hx ↦ hR₁ x (hR₁R.trans_lt hx)
  have hbdd := bddBelow_rlpOptObjectiveOfProfile_of_out hout
  have hv_neg : rlpOptObjectiveOfProfile F < 0 :=
    (rlpOptObjectiveOfProfile_le_of_slater hx₀ (hF_nn x₀ hx₀.le) hFx₀ hbdd).2
  let R_y := max ((x₀ + R_x) / γ) (2 * R_x / (-rlpOptObjectiveOfProfile F))
  have hRy_pos : 0 < R_y := lt_of_lt_of_le
    (div_pos (add_pos hx₀ hRx_pos) hγ_pos) (le_max_left _ _)
  refine ⟨δ, γ, R_x, R_y, hδ_pos, hγ_pos, hRx_pos, hRy_pos, rfl, hx₀R, ?_, hMR, le_max_left _ _,
    le_max_right _ _, hout⟩
  dsimp only [γ]; linarith

private lemma tendsto_subgamma_poincare_bound {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(t - c / Real.sqrt (n : ℝ)) ^ 2 /
      ((c / Real.sqrt (n : ℝ)) ^ 2 + (c / Real.sqrt (n : ℝ)) * t))) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu_zero : Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hdom : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((t / (6 * c)) * Real.sqrt (n : ℝ))))
      atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -((t / (6 * c)) * Real.sqrt (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (by positivity) hsqrt_top)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ hdom
  filter_upwards [eventually_gt_atTop 0,
    hu_zero.eventually (gt_mem_nhds (half_pos ht))] with n hn hu_lt
  have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set u := c / Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := div_pos hc hn_pos
  have hnum : (t / 2) ^ 2 ≤ (t - u) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hquot : (t / (6 * c)) * Real.sqrt (n : ℝ) ≤ (t - u) ^ 2 / (u ^ 2 + u * t) := by
    have h1 : (t / 2) ^ 2 / ((3 / 2 * t) * u) ≤ (t - u) ^ 2 / (u ^ 2 + u * t) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)
    have heq : (t / 2) ^ 2 / ((3 / 2 * t) * u) = (t / (6 * c)) * Real.sqrt (n : ℝ) := by
      dsimp only [u]; field_simp [ht.ne', hc.ne', hn_pos.ne']; ring
    exact heq.symm.le.trans h1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [neg_div]; linarith

private lemma isCompact_nonnegSphere (m : ℕ) (r : ℝ) : IsCompact (nonnegSphere m r) := by
  rw [show nonnegSphere m r =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r ∩ ⋂ i : Fin m, {y | 0 ≤ y i} by
    ext y; simp [mem_nonnegSphere_iff, and_comm]]
  exact (isCompact_sphere 0 r).inter_right (isClosed_iInter fun i ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))

private lemma nonempty_nonnegSphere {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    (nonnegSphere m r).Nonempty :=
  ⟨r • EuclideanSpace.single ⟨0, hm⟩ 1, mem_nonnegSphere_iff.mpr
    ⟨fun i ↦ mul_nonneg hr (by by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]),
      by simp [norm_smul, Real.norm_of_nonneg hr, PiLp.norm_single]⟩⟩

theorem exists_tendsto_zero_measureReal_rlpDualSlaterVal_lt_of_profile
    {m : ℕ → ℕ} {α x₀ γ : ℝ} (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α))
    (hα : 0 < α) (hx₀ : 0 < x₀) (hγ : 0 < γ) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Tendsto b atTop (nhds 0) ∧
      ∀ n (a : Fin (m n) → ℝ), rlpEmpiricalProfile n a x₀ ≤ x₀ - 3 * γ →
        (TauCeti.Probability.stdGaussianMatrix (m n) n).real
          {A | rlpDualSlaterVal x₀ a A < γ} ≤ b n := by
  let B₁ : ℕ → ℝ := fun n ↦ 2 * Real.exp (-((γ / x₀) - 1 / Real.sqrt (n : ℝ)) ^ 2 /
    ((1 / Real.sqrt (n : ℝ)) ^ 2 + (1 / Real.sqrt (n : ℝ)) * (γ / x₀)))
  let B₂ : ℕ → ℝ := fun n ↦ 2 * Real.exp (-(γ - x₀ / Real.sqrt (n : ℝ)) ^ 2 /
    ((x₀ / Real.sqrt (n : ℝ)) ^ 2 + (x₀ / Real.sqrt (n : ℝ)) * γ))
  let rawB : ℕ → ℝ := fun n ↦ 2 * (B₁ n + B₂ n)
  have hrawB0 : Tendsto rawB atTop (nhds 0) := by
    simpa only [rawB, add_zero, mul_zero] using ((tendsto_subgamma_poincare_bound zero_lt_one
      (div_pos hγ hx₀)).add (tendsto_subgamma_poincare_bound hx₀ hγ)).const_mul 2
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev_mn : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [hm.eventually (lt_mem_nhds hα), eventually_gt_atTop 0] with n hdiv hn
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hdiv)
  let good : ℕ → Prop := fun n ↦
    0 < n ∧ 0 < m n ∧ 1 / Real.sqrt (n : ℝ) ≤ γ / x₀ ∧ x₀ / Real.sqrt (n : ℝ) ≤ γ
  have hev_good : ∀ᶠ n : ℕ in atTop, good n :=
    (eventually_gt_atTop 0).and <| hev_mn.and <|
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_top).eventually
        (ge_mem_nhds (div_pos hγ hx₀))).and
      (((tendsto_const_nhds (x := x₀)).div_atTop hsqrt_top).eventually (ge_mem_nhds hγ))
  classical
  let b : ℕ → ℝ := fun n ↦ if good n then rawB n else 1
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ by dsimp only [b]; split_ifs <;> positivity
  refine ⟨b, hb_nn, hrawB0.congr' (hev_good.mono fun n hn ↦ by simp only [b, hn, ↓reduceIte]),
    fun n a hprof_n ↦ ?_⟩
  by_cases hn_good : good n
  · simp only [b, hn_good, ↓reduceIte]
    obtain ⟨hn, hmn, hinv₁, hinv₂⟩ := hn_good
    let r_n : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have hr_n : 0 ≤ r_n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    let S_x : Set (EuclideanSpace ℝ (Fin (m n))) := nonnegSphere (m n) r_n
    let S_y : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 x₀
    have hSx_cpt : IsCompact S_x := isCompact_nonnegSphere (m n) r_n
    have hSx_ne : S_x.Nonempty := nonempty_nonnegSphere hmn hr_n
    have hSy_cpt : IsCompact S_y := isCompact_closedBall 0 x₀
    have hSy_ne : S_y.Nonempty := Metric.nonempty_closedBall.mpr hx₀.le
    have hmp_nt := measurePreserving_neg_transpose_stdGaussianMatrix (m n) n
    have hprimal_meas : Measurable
        (ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi a)) :=
      (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact hSx_cpt hSx_ne hSy_cpt hSy_ne
        (continuous_rlpDualSlaterPsi a).continuousOn).measurable
    have htrans_eq : (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | rlpDualSlaterVal x₀ a A < γ} = (TauCeti.Probability.stdGaussianMatrix n (m n)).real
          {G | ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi a) G < γ} := by
      have hpre : {A : Matrix (Fin (m n)) (Fin n) ℝ | rlpDualSlaterVal x₀ a A < γ} =
          (fun A ↦ -Aᵀ) ⁻¹'
            {G | ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi a) G < γ} := by
        ext A; simp [rlpDualSlaterVal_def, S_x, S_y, r_n]
      rw [hpre]
      exact hmp_nt.measureReal_preimage (hprimal_meas measurableSet_Iio).nullMeasurableSet
    set μg : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    set μh : Measure (Fin (m n) → ℝ) := Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
    have hgordon : (TauCeti.Probability.stdGaussianMatrix n (m n)).real
        {G | ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi a) G < γ} ≤
        2 * (μg.prod μh).real {p | rlpDualSlaterAuxVal x₀ a p.1 p.2 < γ} := by
      simpa only [rlpDualSlaterAuxVal_def] using
        ProbabilityTheory.gordon_compact_measureReal_lt_le hSx_cpt hSx_ne hSy_cpt hSy_ne
          (continuous_rlpDualSlaterPsi a).continuousOn γ
    let E₁ : Set (Fin n → ℝ) := {g | γ / x₀ ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 g‖ - 1|}
    let E₂ : Set (Fin (m n) → ℝ) := {h | γ ≤ |(Real.sqrt (n : ℝ))⁻¹ *
      ‖WithLp.toLp 2 (fun i : Fin (m n) ↦ max (x₀ * (-h i) - a i) 0)‖ -
      rlpEmpiricalProfile n a x₀|}
    have hsub : {p : (Fin n → ℝ) × (Fin (m n) → ℝ) | rlpDualSlaterAuxVal x₀ a p.1 p.2 < γ} ⊆
        Prod.fst ⁻¹' E₁ ∪ Prod.snd ⁻¹' E₂ := by
      intro p hp; simp only [mem_ofPred_eq, mem_union, mem_preimage, E₁, E₂] at hp ⊢
      have hlow := (rlpDualSlaterAuxVal_ge hmn hn hx₀.le a p.1 p.2).trans_lt hp
      by_contra hnot; push Not at hnot
      have h1 : -γ < x₀ * ((Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 p.1‖ - 1) := by
        have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hnot.1).1 hx₀
        rwa [mul_neg, mul_div_cancel₀ _ hx₀.ne'] at hmul
      linarith [(abs_lt.mp hnot.2).2]
    have hE₁_meas : MeasurableSet E₁ := measurableSet_le measurable_const (by fun_prop)
    have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const (by fun_prop)
    have hprob₁ : (μg.prod μh).real (Prod.fst ⁻¹' E₁) ≤ B₁ n := by
      rw [MeasureTheory.measurePreserving_fst.measureReal_preimage hE₁_meas.nullMeasurableSet]
      have hmp_g : MeasurePreserving (WithLp.toLp 2) μg
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
      let S₁ : Set (EuclideanSpace ℝ (Fin n)) := {g | γ / x₀ ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖g‖ - 1|}
      have hS₁_meas : MeasurableSet S₁ := measurableSet_le measurable_const (by fun_prop)
      rw [show E₁ = WithLp.toLp 2 ⁻¹' S₁ from rfl,
        hmp_g.measureReal_preimage hS₁_meas.nullMeasurableSet]
      have hinv_eq : (Real.sqrt (n : ℝ))⁻¹ ≤ γ / x₀ := by simpa only [one_div] using hinv₁
      refine (measureReal_abs_div_sqrt_norm_sub_one_ge_le hn hinv_eq).trans_eq ?_
      simp only [B₁, one_div]
    have hprob₂ : (μg.prod μh).real (Prod.snd ⁻¹' E₂) ≤ B₂ n := by
      rw [MeasureTheory.measurePreserving_snd.measureReal_preimage hE₂_meas.nullMeasurableSet]
      have hneg_mp : MeasurePreserving (fun h : Fin (m n) → ℝ ↦ -h) μh μh := by
        refine ⟨measurable_neg, ?_⟩
        change (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).map
            (fun (h : Fin (m n) → ℝ) i ↦ -(h i)) = μh
        rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
        simp only [ProbabilityTheory.gaussianReal_map_neg, neg_zero]; rfl
      have hmp_h : MeasurePreserving (fun h : Fin (m n) → ℝ ↦ WithLp.toLp 2 (-h)) μh
          (stdGaussian (EuclideanSpace ℝ (Fin (m n)))) :=
        MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ hneg_mp
      have hprof_eq : rlpEmpiricalProfile n a x₀ =
          Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin (m n), x₀ ^ 2 * gaussianPosPartSqMean (a i / x₀)) := by
        rw [rlpEmpiricalProfile_eq_of_pos n a hx₀, ← Finset.mul_sum,
          show (n : ℝ)⁻¹ * (x₀ ^ 2 * ∑ i : Fin (m n), gaussianPosPartSqMean (a i / x₀)) =
            x₀ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin (m n), gaussianPosPartSqMean (a i / x₀)) by ring,
          Real.sqrt_mul (sq_nonneg x₀), Real.sqrt_sq hx₀.le]
      let S₂ : Set (EuclideanSpace ℝ (Fin (m n))) := {g | γ ≤ |(Real.sqrt (n : ℝ))⁻¹ *
        ‖WithLp.toLp 2 (fun i : Fin (m n) ↦ max (x₀ * g i - a i) 0)‖ -
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin (m n), x₀ ^ 2 * gaussianPosPartSqMean (a i / x₀))|}
      have hS₂_meas : MeasurableSet S₂ := measurableSet_le measurable_const (by fun_prop)
      have hE₂_eq : E₂ = (fun h : Fin (m n) → ℝ ↦ WithLp.toLp 2 (-h)) ⁻¹' S₂ := by
        ext h; simp only [E₂, S₂, mem_preimage, mem_ofPred_eq, hprof_eq]; rfl
      rw [hE₂_eq, hmp_h.measureReal_preimage hS₂_meas.nullMeasurableSet]
      exact measureReal_abs_div_sqrt_norm_posPart_sub_ge_le hx₀ a hinv₂
    have haux_union : (μg.prod μh).real {p | rlpDualSlaterAuxVal x₀ a p.1 p.2 < γ} ≤
        (μg.prod μh).real (Prod.fst ⁻¹' E₁) + (μg.prod μh).real (Prod.snd ⁻¹' E₂) :=
      (measureReal_mono (μ := μg.prod μh) hsub).trans (measureReal_union_le _ _)
    change (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | rlpDualSlaterVal x₀ a A < γ} ≤ 2 * (B₁ n + B₂ n)
    linarith [htrans_eq, hgordon]
  · simp only [b, hn_good, ↓reduceIte]; exact measureReal_le_one

theorem continuous_rlpFeasVal {m n : ℕ} :
    Continuous (rlpFeasVal (m := m) (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : rlpFeasVal (m := m) (n := 0) = fun _ ↦ 0 := by
      ext A
      have hemp : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
        rw [isEmpty_coe_sort]
        refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
        have h0 : u = 0 := Subsingleton.elim u 0
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu
        norm_num at hu
      rw [rlpFeasVal_def, ProbabilityTheory.gordonPrimalVal_def,
        ProbabilityTheory.gordonMinMax_def]
      simp [Real.sInf_empty]
    rw [heq]; exact continuous_const
  · exact ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact
      (isCompact_sphere 0 1)
      ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [PiLp.norm_single]⟩
      (isCompact_nonnegClosedBall m (Real.sqrt (n : ℝ))⁻¹)
      (nonempty_nonnegClosedBall_iff.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      continuousOn_const

private lemma continuous_rlpDualSlaterVal_mat {m n : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (a : Fin m → ℝ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ rlpDualSlaterVal x₀ a A) := by
  have hSx_cpt : IsCompact (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹) := isCompact_nonnegSphere m _
  have hSy_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) :=
    isCompact_closedBall 0 x₀
  have hSy_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀).Nonempty :=
    Metric.nonempty_closedBall.mpr hx₀
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : rlpDualSlaterVal (m := m) (n := 0) x₀ a = fun _ ↦ 0 := by
      ext A
      rw [rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
        ProbabilityTheory.gordonMinMax_def]
      have : Nonempty (nonnegSphere m (Real.sqrt ((0 : ℕ) : ℝ))⁻¹) :=
        ⟨0, by simp [mem_nonnegSphere_iff]⟩
      have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) x₀) := hSy_ne.to_subtype
      have hzero : ∀ (v : nonnegSphere m (Real.sqrt ((0 : ℕ) : ℝ))⁻¹)
          (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) x₀),
          ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v.1 u.1 = 0 := by
        intro v u
        have hv0 : v.1 = 0 := norm_eq_zero.mp (by simpa using (mem_nonnegSphere_iff.mp v.2).2)
        have hu0 : u.1 = 0 := Subsingleton.elim u.1 0
        rw [ProbabilityTheory.gordonPrimalKernel_def, hv0, hu0, rlpDualSlaterPsi_apply]
        simp
      simp_rw [hzero, ciSup_const, ciInf_const]
    rw [heq]; exact continuous_const
  · rcases Nat.eq_zero_or_pos m with hmn | hmn
    · have heq : rlpDualSlaterVal (m := m) (n := n) x₀ a = fun _ ↦ 0 := by
        ext A
        have hemp : IsEmpty (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹) := by
          rw [isEmpty_coe_sort]
          refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
          have hv0 : v = 0 := by ext i; exact Fin.elim0 (hmn ▸ i)
          have hnorm := (mem_nonnegSphere_iff.mp hv).2
          rw [hv0, norm_zero] at hnorm
          exact (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).ne' hnorm.symm
        rw [rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
          ProbabilityTheory.gordonMinMax_def]
        simp [Real.sInf_empty]
      rw [heq]; exact continuous_const
    · have hSx_ne : (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹).Nonempty :=
        nonempty_nonnegSphere hmn (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hcont_mat : Continuous fun A : Matrix (Fin m) (Fin n) ℝ ↦
          ProbabilityTheory.gordonPrimalVal (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
            (Metric.closedBall 0 x₀) (rlpDualSlaterPsi a) (-Aᵀ) :=
        (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact hSx_cpt hSx_ne
          hSy_cpt hSy_ne (continuous_rlpDualSlaterPsi a).continuousOn).comp
          (continuous_id.matrix_transpose.neg)
      have heq : rlpDualSlaterVal (m := m) (n := n) x₀ a = fun A ↦
          ProbabilityTheory.gordonPrimalVal (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
            (Metric.closedBall 0 x₀) (rlpDualSlaterPsi a) (-Aᵀ) :=
        funext fun A ↦ rlpDualSlaterVal_def x₀ a A
      exact heq ▸ hcont_mat

private lemma abs_rlpDualSlaterVal_sub_rhs_le {m n : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (a b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    |rlpDualSlaterVal x₀ a A - rlpDualSlaterVal x₀ b A| ≤
      (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (a - b)‖ := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hm_pos
  · have hm0 : m = 0 := h0.symm
    have heq : a = b := by ext i; exact Fin.elim0 (hm0 ▸ i)
    rw [heq, sub_self, abs_zero]; positivity
  · have hSx_ne : (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹).Nonempty :=
      nonempty_nonnegSphere hm_pos (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hSy_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀).Nonempty :=
      Metric.nonempty_closedBall.mpr hx₀
    have : Nonempty (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹) := hSx_ne.to_subtype
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) := hSy_ne.to_subtype
    let η : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (a - b)‖
    have hker_diff : ∀ (v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
        (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀),
        |ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v.1 u.1 -
          ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi b) (-Aᵀ) v.1 u.1| ≤ η := by
      intro v u
      rw [ProbabilityTheory.gordonPrimalKernel_def, ProbabilityTheory.gordonPrimalKernel_def,
        rlpDualSlaterPsi_apply, rlpDualSlaterPsi_apply]
      have hsub : WithLp.toLp 2 a - WithLp.toLp 2 b = WithLp.toLp 2 (a - b) := rfl
      have heq : (⟪u.1, WithLp.toLp 2 ((-Aᵀ) *ᵥ v.1.ofLp)⟫_ℝ + ⟪v.1, WithLp.toLp 2 a⟫_ℝ) -
          (⟪u.1, WithLp.toLp 2 ((-Aᵀ) *ᵥ v.1.ofLp)⟫_ℝ + ⟪v.1, WithLp.toLp 2 b⟫_ℝ) =
          ⟪v.1, WithLp.toLp 2 (a - b)⟫_ℝ := by
        rw [← hsub, inner_sub_right]; ring
      rw [heq]
      exact (abs_real_inner_le_norm v.1 _).trans (by rw [v.2.2])
    have hbdd_sup (d : Fin m → ℝ) (v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹) :
        BddAbove (Set.range fun u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀ ↦
          ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d) (-Aᵀ) v.1 u.1) := by
      refine ⟨x₀ * ‖WithLp.toLp 2 ((-Aᵀ) *ᵥ v.1.ofLp)‖ +
          (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 d‖, Set.forall_mem_range.mpr fun u ↦ ?_⟩
      rw [ProbabilityTheory.gordonPrimalKernel_def, rlpDualSlaterPsi_apply]
      have hu_norm : ‖u.1‖ ≤ x₀ := by simpa only [Metric.mem_closedBall, dist_zero_right] using u.2
      have h1 : ⟪u.1, WithLp.toLp 2 ((-Aᵀ) *ᵥ v.1.ofLp)⟫_ℝ ≤
          x₀ * ‖WithLp.toLp 2 ((-Aᵀ) *ᵥ v.1.ofLp)‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _))
      have h2 : ⟪v.1, WithLp.toLp 2 d⟫_ℝ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 d‖ :=
        (real_inner_le_norm _ _).trans (by rw [v.2.2])
      linarith
    have hbdd_inf (d : Fin m → ℝ) :
        BddBelow (Set.range fun v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹ ↦
          ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
            ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d) (-Aᵀ) v.1 u.1) := by
      refine ⟨-(Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 d‖, Set.forall_mem_range.mpr fun v ↦ ?_⟩
      have h0 : ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d) (-Aᵀ) v.1 0 ≤
          ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
            ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d) (-Aᵀ) v.1 u.1 :=
        le_ciSup (hbdd_sup d v) ⟨0, Metric.mem_closedBall_self hx₀⟩
      refine le_trans ?_ h0
      rw [ProbabilityTheory.gordonPrimalKernel_zero_right, rlpDualSlaterPsi_apply]
      have habs := (neg_le_abs _).trans (abs_real_inner_le_norm v.1 (WithLp.toLp 2 d))
      rw [v.2.2] at habs
      linarith
    have hstep : ∀ d₁ d₂ : Fin m → ℝ,
        (∀ (v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
          (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀),
          ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₁) (-Aᵀ) v.1 u.1 -
            ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₂) (-Aᵀ) v.1 u.1 ≤ η) →
        rlpDualSlaterVal x₀ d₁ A - rlpDualSlaterVal x₀ d₂ A ≤ η := by
      intro d₁ d₂ hpt
      rw [rlpDualSlaterVal_def, rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
        ProbabilityTheory.gordonPrimalVal_def, ProbabilityTheory.gordonMinMax_def,
        ProbabilityTheory.gordonMinMax_def, sub_le_iff_le_add]
      have hsub : (⨅ v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹,
            ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
              ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₁) (-Aᵀ) v.1 u.1) - η ≤
          ⨅ v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹,
            ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
              ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₂) (-Aᵀ) v.1 u.1 := by
        refine le_ciInf fun v ↦ ?_
        have h1 : (⨅ v' : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹,
              ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
                ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₁) (-Aᵀ) v'.1 u.1) ≤
            ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
              ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₁) (-Aᵀ) v.1 u.1 :=
          ciInf_le (hbdd_inf d₁) v
        have h2 : (⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
              ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₁) (-Aᵀ) v.1 u.1) ≤
            (⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
              ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₂) (-Aᵀ) v.1 u.1) + η := by
          refine ciSup_le fun u ↦ ?_
          have hmem : ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₂) (-Aᵀ) v.1 u.1 ≤
              ⨆ u' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
                ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi d₂) (-Aᵀ) v.1 u'.1 :=
            le_ciSup (hbdd_sup d₂ v) u
          linarith [hpt v u]
        linarith [h1, h2]
      linarith
    have h12 := hstep a b fun v u ↦ (abs_le.mp (hker_diff v u)).2
    have h21 := hstep b a fun v u ↦ by linarith [(abs_le.mp (hker_diff v u)).1]
    exact abs_le.mpr ⟨by linarith, h12⟩

theorem continuous_rlpDualSlaterVal_prod {m n : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    Continuous (fun q : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      rlpDualSlaterVal x₀ q.2 q.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨A₀, a₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hnhds_A : {A : Matrix (Fin m) (Fin n) ℝ |
      dist (rlpDualSlaterVal x₀ a₀ A) (rlpDualSlaterVal x₀ a₀ A₀) < ε / 2} ∈ nhds A₀ :=
    Metric.tendsto_nhds.mp
      (continuous_rlpDualSlaterVal_mat hx₀ a₀).continuousAt.tendsto (ε / 2) (half_pos hε)
  let K_a : ℝ := (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (m : ℝ) + 1
  have hKa_pos : 0 < K_a := by positivity
  let δ_a : ℝ := (ε / 2) / K_a
  have hδa_pos : 0 < δ_a := div_pos (half_pos hε) hKa_pos
  have hnhds_a : Metric.ball a₀ δ_a ∈ nhds a₀ := Metric.ball_mem_nhds a₀ hδa_pos
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hnhds_A hnhds_a] with ⟨A, a⟩ ⟨hA, ha⟩
  have ha_diff : ∀ i : Fin m, |a i - a₀ i| < δ_a := fun i ↦ by
    simpa only [Real.dist_eq] using (dist_pi_lt_iff hδa_pos).mp (Metric.mem_ball.mp ha) i
  have ha_l2 : ‖WithLp.toLp 2 (a - a₀)‖ ≤ Real.sqrt (m : ℝ) * δ_a := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖(WithLp.toLp 2 (a - a₀)) i‖ ^ 2
        ≤ ∑ _i : Fin m, δ_a ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [Real.norm_eq_abs, Pi.sub_apply]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha_diff i).le 2
      _ = (m : ℝ) * δ_a ^ 2 := by simp
  have h1 : |rlpDualSlaterVal x₀ a A - rlpDualSlaterVal x₀ a₀ A| < ε / 2 := by
    have hlip := abs_rlpDualSlaterVal_sub_rhs_le hx₀ a a₀ A
    have hmul1 : (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (a - a₀)‖ ≤
        (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * δ_a) :=
      mul_le_mul_of_nonneg_left ha_l2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hmul2 : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * δ_a) < K_a * δ_a := by
      have hlt : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (m : ℝ) < K_a := by dsimp only [K_a]; linarith
      exact (mul_lt_mul_of_pos_right hlt hδa_pos).trans_eq' (by ring)
    have hmul3 : K_a * δ_a = ε / 2 := mul_div_cancel₀ _ hKa_pos.ne'
    linarith
  have h2 : |rlpDualSlaterVal x₀ a₀ A - rlpDualSlaterVal x₀ a₀ A₀| < ε / 2 := by
    simpa only [mem_ofPred_eq, Real.dist_eq] using hA
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

private lemma abs_rlpTruncPrimalVal_sub_obj {m n : ℕ} {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    |rlpTruncPrimalVal R_x R_y c₁ a A - rlpTruncPrimalVal R_x R_y c₂ a A| ≤
      (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖c₁ - c₂‖ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let pen : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ((Real.sqrt (n : ℝ))⁻¹ * R_y) * ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖
  have hne : S.Nonempty := Metric.nonempty_closedBall.mpr hRx
  have hlin_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun i : Fin m ↦ (∑ j : Fin n, A i j * x j) - a i)) := by fun_prop
  have hpen_cont : Continuous pen :=
    continuous_const.mul ((lipschitzWith_one_posPartVec.continuous.comp hlin_cont).norm)
  have hbdd (c : EuclideanSpace ℝ (Fin n)) :
      BddBelow ((fun x ↦ rlpScaledLinearObj c x + pen x) '' S) := by
    have hc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ rlpScaledLinearObj c x) := by
      change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ
      fun_prop
    exact ((isCompact_closedBall 0 R_x).image (hc_cont.add hpen_cont)).bddBelow
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin n),
      sInf ((fun x ↦ rlpScaledLinearObj u x + pen x) '' S) -
        sInf ((fun x ↦ rlpScaledLinearObj v x + pen x) '' S) ≤
        (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖u - v‖ := by
    intro u v
    have hle : sInf ((fun x ↦ rlpScaledLinearObj u x + pen x) '' S) -
        (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖u - v‖ ≤
        sInf ((fun x ↦ rlpScaledLinearObj v x + pen x) '' S) := by
      refine le_csInf (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ R_x := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hdiff : rlpScaledLinearObj u x - rlpScaledLinearObj v x ≤
          (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖u - v‖ := by
        rw [rlpScaledLinearObj_def, rlpScaledLinearObj_def, ← mul_sub, ← inner_sub_left]
        have hcs : ⟪u - v, x⟫_ℝ ≤ R_x * ‖u - v‖ := by
          calc ⟪u - v, x⟫_ℝ ≤ ‖u - v‖ * ‖x‖ := real_inner_le_norm _ _
            _ ≤ ‖u - v‖ * R_x := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
            _ = R_x * ‖u - v‖ := mul_comm _ _
        exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
          (by ring)
      linarith [csInf_le (hbdd u) ⟨x, hx, rfl⟩]
    linarith
  have h1 := hstep c₁ c₂
  have h2 := hstep c₂ c₁
  rw [norm_sub_rev c₂ c₁] at h2
  rw [rlpTruncPrimalVal_eq_sInf_penalized hRy c₁ a A,
    rlpTruncPrimalVal_eq_sInf_penalized hRy c₂ a A]
  change |sInf ((fun x ↦ rlpScaledLinearObj c₁ x + pen x) '' S) -
    sInf ((fun x ↦ rlpScaledLinearObj c₂ x + pen x) '' S)| ≤ _
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma abs_rlpTruncPrimalVal_sub_mat_rhs_le {m n : ℕ} {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a₁ a₂ : Fin m → ℝ) (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ) :
    |rlpTruncPrimalVal R_x R_y c a₁ A₁ - rlpTruncPrimalVal R_x R_y c a₂ A₂| ≤
      ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        (R_x * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2) +
          ‖WithLp.toLp 2 (a₁ - a₂)‖) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let r_y : ℝ := (Real.sqrt (n : ℝ))⁻¹ * R_y
  have hr_y : 0 ≤ r_y := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy
  let pen (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    r_y * ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖
  have hne : S.Nonempty := Metric.nonempty_closedBall.mpr hRx
  have hbdd (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
      BddBelow ((fun x ↦ rlpScaledLinearObj c x + pen A a x) '' S) := by
    have hlin_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (fun i : Fin m ↦ (∑ j : Fin n, A i j * x j) - a i)) := by fun_prop
    have hpen_cont : Continuous (pen A a) :=
      continuous_const.mul (lipschitzWith_one_posPartVec.continuous.comp hlin_cont).norm
    have hc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ rlpScaledLinearObj c x) := by
      change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ
      fun_prop
    exact ((isCompact_closedBall 0 R_x).image (hc_cont.add hpen_cont)).bddBelow
  let Frob : ℝ := Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2)
  have hmat_diff (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) :
      ‖WithLp.toLp 2 ((A₁ - A₂) *ᵥ x.ofLp)‖ ≤ R_x * Frob := by
    have hx_norm : ‖x‖ ≤ R_x := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hcoord (i : Fin m) : ‖((WithLp.toLp 2 ((A₁ - A₂) *ᵥ x.ofLp)) i)‖ ^ 2 ≤
        (∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2) * ‖x‖ ^ 2 := by
      let row_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ A₁ i j - A₂ i j)
      have hdot : (WithLp.toLp 2 ((A₁ - A₂) *ᵥ x.ofLp)) i = ⟪row_i, x⟫_ℝ := by
        simp [row_i, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hdot, Real.norm_eq_abs, sq_abs]
      have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm row_i x) 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq] at hcs
      simpa only [row_i, Real.norm_eq_abs, sq_abs] using hcs
    calc ∑ i : Fin m, ‖((WithLp.toLp 2 ((A₁ - A₂) *ᵥ x.ofLp)) i)‖ ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin m, ∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2) * ‖x‖ ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin m, ∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2) * R_x ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_norm 2)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = R_x ^ 2 * ∑ i : Fin m, ∑ j : Fin n, (A₁ i j - A₂ i j) ^ 2 := by ring
  have hpen_diff (B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) (b₁ b₂ : Fin m → ℝ)
      (hB : ∀ x ∈ S, ‖WithLp.toLp 2 ((B₁ - B₂) *ᵥ x.ofLp)‖ ≤ R_x * Frob)
      (hb : ‖WithLp.toLp 2 (b₁ - b₂)‖ = ‖WithLp.toLp 2 (a₁ - a₂)‖) :
      sInf ((fun x ↦ rlpScaledLinearObj c x + pen B₁ b₁ x) '' S) -
        sInf ((fun x ↦ rlpScaledLinearObj c x + pen B₂ b₂ x) '' S) ≤
        r_y * (R_x * Frob + ‖WithLp.toLp 2 (a₁ - a₂)‖) := by
    have hle : sInf ((fun x ↦ rlpScaledLinearObj c x + pen B₁ b₁ x) '' S) -
        r_y * (R_x * Frob + ‖WithLp.toLp 2 (a₁ - a₂)‖) ≤
        sInf ((fun x ↦ rlpScaledLinearObj c x + pen B₂ b₂ x) '' S) := by
      refine le_csInf (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
      have hv_eq : WithLp.toLp 2 (B₁ *ᵥ x.ofLp - b₁) - WithLp.toLp 2 (B₂ *ᵥ x.ofLp - b₂) =
          WithLp.toLp 2 ((B₁ - B₂) *ᵥ x.ofLp) - WithLp.toLp 2 (b₁ - b₂) := by
        ext i; simp [Matrix.sub_mulVec]; ring
      have hv_norm : ‖posPartVec (WithLp.toLp 2 (B₁ *ᵥ x.ofLp - b₁))‖ -
            ‖posPartVec (WithLp.toLp 2 (B₂ *ᵥ x.ofLp - b₂))‖ ≤
          R_x * Frob + ‖WithLp.toLp 2 (a₁ - a₂)‖ := by
        calc ‖posPartVec (WithLp.toLp 2 (B₁ *ᵥ x.ofLp - b₁))‖ -
              ‖posPartVec (WithLp.toLp 2 (B₂ *ᵥ x.ofLp - b₂))‖
            ≤ ‖posPartVec (WithLp.toLp 2 (B₁ *ᵥ x.ofLp - b₁)) -
                posPartVec (WithLp.toLp 2 (B₂ *ᵥ x.ofLp - b₂))‖ :=
              (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
          _ ≤ ‖WithLp.toLp 2 (B₁ *ᵥ x.ofLp - b₁) - WithLp.toLp 2 (B₂ *ᵥ x.ofLp - b₂)‖ :=
              norm_posPartVec_sub_le _ _
          _ ≤ ‖WithLp.toLp 2 ((B₁ - B₂) *ᵥ x.ofLp)‖ + ‖WithLp.toLp 2 (b₁ - b₂)‖ := by
              rw [hv_eq]; exact norm_sub_le _ _
          _ ≤ R_x * Frob + ‖WithLp.toLp 2 (a₁ - a₂)‖ := by linarith [hB x hx]
      have hpen : pen B₁ b₁ x - pen B₂ b₂ x ≤ r_y * (R_x * Frob + ‖WithLp.toLp 2 (a₁ - a₂)‖) := by
        dsimp only [pen]; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hv_norm hr_y
      linarith [csInf_le (hbdd B₁ b₁) ⟨x, hx, rfl⟩]
    linarith
  have h12 := hpen_diff A₁ A₂ a₁ a₂ hmat_diff rfl
  have h21 := hpen_diff A₂ A₁ a₂ a₁ (fun x hx ↦ by
    have hneg : WithLp.toLp 2 ((A₂ - A₁) *ᵥ x.ofLp) = -WithLp.toLp 2 ((A₁ - A₂) *ᵥ x.ofLp) := by
      ext i; simp [Matrix.sub_mulVec]
    rw [hneg, norm_neg]; exact hmat_diff x hx) (by
      have hneg : WithLp.toLp 2 (a₂ - a₁) = -WithLp.toLp 2 (a₁ - a₂) := by ext i; simp
      rw [hneg, norm_neg])
  rw [rlpTruncPrimalVal_eq_sInf_penalized hRy c a₁ A₁,
    rlpTruncPrimalVal_eq_sInf_penalized hRy c a₂ A₂]
  change |sInf ((fun x ↦ rlpScaledLinearObj c x + pen A₁ a₁ x) '' S) -
    sInf ((fun x ↦ rlpScaledLinearObj c x + pen A₂ a₂ x) '' S)| ≤ _
  exact abs_le.mpr ⟨by linarith, h12⟩

theorem continuous_rlpTruncPrimalVal_prod_mat_rhs {m n : ℕ} {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) (c : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
      rlpTruncPrimalVal R_x R_y c p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨A₀, a₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let F : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
      (R_x * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (p.1 i j - A₀ i j) ^ 2) +
        ‖WithLp.toLp 2 (p.2 - a₀)‖)
  have hF_cont : Continuous F := by
    have hsum_cont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
        ∑ i : Fin m, ∑ j : Fin n, (A i j - A₀ i j) ^ 2) :=
      continuous_sum_pi Finset.univ fun i _ ↦
        continuous_sum_pi Finset.univ fun j _ ↦ by fun_prop
    have hnorm_cont : Continuous (fun a : Fin m → ℝ ↦ ‖WithLp.toLp 2 (a - a₀)‖) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_id.sub continuous_const)).norm
    exact continuous_const.mul ((continuous_const.mul (hsum_cont.comp continuous_fst).sqrt).add
      (hnorm_cont.comp continuous_snd))
  have hF0 : F (A₀, a₀) = 0 := by simp [F]
  have hnhds : {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) | F p < ε} ∈ nhds (A₀, a₀) :=
    hF_cont.continuousAt.preimage_mem_nhds (by rw [hF0]; exact Iio_mem_nhds hε)
  filter_upwards [hnhds] with p hp
  rw [Real.dist_eq]
  exact (abs_rlpTruncPrimalVal_sub_mat_rhs_le hRx hRy c p.2 a₀ p.1 A₀).trans_lt hp

theorem continuous_spherical_rlpTruncPrimalVal_prod_mat_rhs {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) :
    Continuous (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) ↦
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • q.1.1)) q.2.2 q.2.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ₀, ⟨A₀, a₀⟩⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hnhds_p : {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) |
      dist (rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) p.2 p.1)
        (rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a₀ A₀) < ε / 2} ∈
      nhds (A₀, a₀) :=
    Metric.tendsto_nhds.mp
      (continuous_rlpTruncPrimalVal_prod_mat_rhs hRx hRy _).continuousAt.tendsto
      (ε / 2) (half_pos hε)
  let δ_θ : ℝ := (ε / 2) / (R_x + 1)
  have hnhds_θ : Metric.ball θ₀ δ_θ ∈ nhds θ₀ :=
    Metric.ball_mem_nhds θ₀ (div_pos (half_pos hε) (by positivity))
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hnhds_θ hnhds_p] with ⟨θ, ⟨A, a⟩⟩ ⟨hθ, hp⟩
  have hdθ : ‖θ.1 - θ₀.1‖ < δ_θ := by
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hθ
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A -
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A| < ε / 2 := by
    have hlip := abs_rlpTruncPrimalVal_sub_obj hRx hRy
      (-(Real.sqrt (n : ℝ) • θ.1)) (-(Real.sqrt (n : ℝ) • θ₀.1)) a A
    have hnorm : ‖-(Real.sqrt (n : ℝ) • θ.1) - -(Real.sqrt (n : ℝ) • θ₀.1)‖ =
        Real.sqrt (n : ℝ) * ‖θ.1 - θ₀.1‖ := by
      rw [show -(Real.sqrt (n : ℝ) • θ.1) - -(Real.sqrt (n : ℝ) • θ₀.1) =
          -(Real.sqrt (n : ℝ) • (θ.1 - θ₀.1)) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    have hprod : (Real.sqrt (n : ℝ))⁻¹ * R_x * (Real.sqrt (n : ℝ) * ‖θ.1 - θ₀.1‖) =
        R_x * ‖θ.1 - θ₀.1‖ := by field_simp [hsqrt_pos.ne']
    calc |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A -
            rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A|
        ≤ R_x * ‖θ.1 - θ₀.1‖ := hlip.trans (hnorm ▸ hprod.le)
      _ ≤ (R_x + 1) * ‖θ.1 - θ₀.1‖ := by nlinarith [norm_nonneg (θ.1 - θ₀.1)]
      _ < (R_x + 1) * δ_θ := mul_lt_mul_of_pos_left hdθ (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity : (R_x + 1) ≠ 0)
  have h2 : |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A -
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a₀ A₀| < ε / 2 := by
    simpa [Real.dist_eq] using hp
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

private lemma abs_rlpLawProfile_sub_le {α : ℝ} (hα : 0 ≤ α) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν) (x y : ℝ) :
    |rlpLawProfile α ν x - rlpLawProfile α ν y| ≤ Real.sqrt α * |x - y| := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) γ :=
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
      ).integrable_sq
  have hstep (r₁ r₂ : ℝ) :
      Real.sqrt (∫ a : ℝ, (∫ z : ℝ, max (r₁ * z - a) 0 ^ 2 ∂γ) ∂ν) ≤
        Real.sqrt (∫ a : ℝ, (∫ z : ℝ, max (r₂ * z - a) 0 ^ 2 ∂γ) ∂ν) + |r₁ - r₂| := by
    let μ := ν.prod γ
    let u : ℝ × ℝ → ℝ := fun p ↦ max (r₁ * p.2 - p.1) 0
    let v : ℝ × ℝ → ℝ := fun p ↦ max (r₂ * p.2 - p.1) 0
    have hz2_prod : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) μ :=
      (integrable_const (1 : ℝ)).mul_prod hz2 |>.congr (.of_forall fun p ↦ by simp)
    have ha2_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) μ :=
      hν2.mul_prod (integrable_const (1 : ℝ)) |>.congr (.of_forall fun p ↦ by simp)
    have hdom (r : ℝ) : Integrable (fun p : ℝ × ℝ ↦ 2 * (r ^ 2 * p.2 ^ 2 + p.1 ^ 2)) μ := by
      simpa [Pi.add_apply] using ((hz2_prod.const_mul (r ^ 2)).add ha2_prod).const_mul 2
    have hsq_int (r : ℝ) : Integrable (fun p : ℝ × ℝ ↦ max (r * p.2 - p.1) 0 ^ 2) μ := by
      refine (hdom r).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rcases le_total (r * p.2 - p.1) 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
      · rw [max_eq_left h]; nlinarith [sq_nonneg (r * p.2 + p.1)]
    have hu_int : Integrable (fun p ↦ u p ^ 2) μ := hsq_int r₁
    have hv_int : Integrable (fun p ↦ v p ^ 2) μ := hsq_int r₂
    have heq_fub (r : ℝ) : ∫ a : ℝ, (∫ z : ℝ, max (r * z - a) 0 ^ 2 ∂γ) ∂ν =
        ∫ p : ℝ × ℝ, max (r * p.2 - p.1) 0 ^ 2 ∂μ :=
      (MeasureTheory.integral_prod _ (hsq_int r)).symm
    rw [heq_fub r₁, heq_fub r₂]
    set B := Real.sqrt (∫ p : ℝ × ℝ, v p ^ 2 ∂μ)
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hBsq : B ^ 2 = ∫ p : ℝ × ℝ, v p ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have hz2_eq1 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ = 1 := by
      rw [MeasureTheory.integral_prod _ hz2_prod]
      have h1 : ∫ z : ℝ, z ^ 2 ∂γ = 1 := by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
      simp [h1]
    have huv : ∀ p : ℝ × ℝ, u p ≤ v p + |r₁ - r₂| * |p.2| := fun p ↦ by
      refine max_le ?_ (by positivity)
      have h1 : (r₁ - r₂) * p.2 ≤ |r₁ - r₂| * |p.2| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith [le_max_left (r₂ * p.2 - p.1) 0]
    rcases eq_or_lt_of_le (integral_nonneg (μ := μ) fun p ↦ sq_nonneg (v p)) with hv_z | hv_pos
    · have hv_ae : (fun p : ℝ × ℝ ↦ v p ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv_int).mp hv_z.symm
      have hu_le_ae : (fun p : ℝ × ℝ ↦ u p ^ 2) ≤ᵐ[μ] fun p ↦ |r₁ - r₂| ^ 2 * p.2 ^ 2 := by
        filter_upwards [hv_ae] with p hp
        have hp0 : v p = 0 := sq_eq_zero_iff.mp hp
        have h1 : u p ≤ |r₁ - r₂| * |p.2| := by simpa [hp0] using huv p
        exact (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans_eq
          (by rw [mul_pow, sq_abs, sq_abs])
      have hint_le := integral_mono_ae hu_int (hz2_prod.const_mul _) hu_le_ae
      rw [integral_const_mul, hz2_eq1, mul_one] at hint_le
      have hB0 : B = 0 := by simp [B, ← hv_z]
      rw [hB0, zero_add, ← Real.sqrt_sq (abs_nonneg (r₁ - r₂))]
      exact Real.sqrt_le_sqrt hint_le
    · have hB_pos : 0 < B := Real.sqrt_pos.mpr hv_pos
      have hdom_vz : Integrable (fun p : ℝ × ℝ ↦ (v p ^ 2 + p.2 ^ 2) / 2) μ :=
        ((hv_int.add hz2_prod).div_const 2).congr (.of_forall fun _ ↦ rfl)
      have hvz_int : Integrable (fun p : ℝ × ℝ ↦ v p * |p.2|) μ := by
        refine hdom_vz.mono' ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ v p * |p.2|
          ).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _))]
        nlinarith [sq_nonneg (v p - |p.2|), sq_abs p.2]
      have hcs : ∫ p : ℝ × ℝ, v p * |p.2| ∂μ ≤ B := by
        have hpt : ∀ p : ℝ × ℝ, 2 * B * (v p * |p.2|) ≤ v p ^ 2 + B ^ 2 * p.2 ^ 2 := fun p ↦ by
          nlinarith [sq_nonneg (v p - B * |p.2|), sq_abs p.2]
        have hrhs_int : Integrable (fun p : ℝ × ℝ ↦ v p ^ 2 + B ^ 2 * p.2 ^ 2) μ :=
          (hv_int.add (hz2_prod.const_mul (B ^ 2))).congr (.of_forall fun _ ↦ rfl)
        have hint := integral_mono (hvz_int.const_mul (2 * B)) hrhs_int hpt
        rw [integral_const_mul, integral_add hv_int (hz2_prod.const_mul (B ^ 2)),
          integral_const_mul, hz2_eq1, mul_one, ← hBsq] at hint
        exact le_of_mul_le_mul_left (hint.trans_eq (by ring)) (by positivity : 0 < 2 * B)
      have hpt2 : ∀ p : ℝ × ℝ,
          u p ^ 2 ≤ (v p ^ 2 + 2 * |r₁ - r₂| * (v p * |p.2|)) + |r₁ - r₂| ^ 2 * p.2 ^ 2 := by
        intro p
        have h1 := pow_le_pow_left₀ (le_max_right _ _) (huv p) 2
        nlinarith [sq_abs p.2]
      have h1_int : Integrable (fun p : ℝ × ℝ ↦ v p ^ 2 + 2 * |r₁ - r₂| * (v p * |p.2|)) μ :=
        (hv_int.add (hvz_int.const_mul (2 * |r₁ - r₂|))).congr (.of_forall fun _ ↦ rfl)
      have h2_int : Integrable (fun p : ℝ × ℝ ↦
          (v p ^ 2 + 2 * |r₁ - r₂| * (v p * |p.2|)) + |r₁ - r₂| ^ 2 * p.2 ^ 2) μ :=
        (h1_int.add (hz2_prod.const_mul (|r₁ - r₂| ^ 2))).congr (.of_forall fun _ ↦ rfl)
      have hint2 := integral_mono hu_int h2_int hpt2
      rw [integral_add h1_int (hz2_prod.const_mul (|r₁ - r₂| ^ 2)),
        integral_add hv_int (hvz_int.const_mul (2 * |r₁ - r₂|)),
        integral_const_mul, integral_const_mul, hz2_eq1, mul_one, ← hBsq] at hint2
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg (r₁ - r₂)]
  have hL := hstep x y
  have hR := hstep y x
  rw [abs_sub_comm y x] at hR
  rw [rlpLawProfile_def, rlpLawProfile_def, Real.sqrt_mul hα, Real.sqrt_mul hα, ← mul_sub,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    (Real.sqrt_nonneg α)

private lemma continuous_rlpEmpiricalProfile (n m : ℕ) (x : ℝ) :
    Continuous (fun a : Fin m → ℝ ↦ rlpEmpiricalProfile n a x) := by
  have hcoord (i : Fin m) : Continuous (fun a : Fin m → ℝ ↦
      ∫ z : ℝ, max (x * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) := by
    let γ := ProbabilityTheory.gaussianReal 0 1
    have hz1 : Integrable (fun z : ℝ ↦ |z|) γ :=
      ((ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
        ).integrable one_le_two).norm
    have h1d : Continuous (fun t : ℝ ↦ ∫ z : ℝ, max (x * z - t) 0 ^ 2 ∂γ) := by
      rw [Metric.continuous_iff]
      intro a ε hε
      let M := 2 * |x| * (∫ z : ℝ, |z| ∂γ) + 2 * |a| + 2
      have hM_pos : 0 < M := by
        have : 0 ≤ ∫ z : ℝ, |z| ∂γ := integral_nonneg fun _ ↦ abs_nonneg _
        positivity
      refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun b hb ↦ ?_⟩
      rw [Real.dist_eq] at hb ⊢
      have hba1 : |b - a| < 1 := hb.trans_le (min_le_left _ _)
      have hbaM : |b - a| < ε / M := hb.trans_le (min_le_right _ _)
      have hb_le : |b| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub b a]
      have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) γ :=
        (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
          ).integrable_sq
      have hint_t (t : ℝ) : Integrable (fun z : ℝ ↦ max (x * z - t) 0 ^ 2) γ := by
        have hdom : Integrable (fun z : ℝ ↦ 2 * (x ^ 2 * z ^ 2 + t ^ 2)) γ := by
          simpa [Pi.add_apply] using
            ((hz2.const_mul (x ^ 2)).add (integrable_const (t ^ 2))).const_mul 2
        refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rcases le_total (x * z - t) 0 with h | h
        · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
        · rw [max_eq_left h]; nlinarith [sq_nonneg (x * z + t)]
      rw [← integral_sub (hint_t b) (hint_t a)]
      have hsum1_int : Integrable (fun z : ℝ ↦ 2 * |x| * |z| + |a|) γ := by
        simpa [Pi.add_apply] using (hz1.const_mul (2 * |x|)).add (integrable_const |a|)
      have hsum2_int : Integrable (fun z : ℝ ↦ (2 * |x| * |z| + |a|) + |b|) γ := by
        simpa [Pi.add_apply] using hsum1_int.add (integrable_const |b|)
      have hdom_int : Integrable (fun z : ℝ ↦ |b - a| * ((2 * |x| * |z| + |a|) + |b|)) γ :=
        hsum2_int.const_mul |b - a|
      have hpt : ∀ z : ℝ, ‖max (x * z - b) 0 ^ 2 - max (x * z - a) 0 ^ 2‖ ≤
          |b - a| * ((2 * |x| * |z| + |a|) + |b|) := fun z ↦ by
        set ub := max (x * z - b) 0
        set ua := max (x * z - a) 0
        have hub : ub ≤ |x| * |z| + |b| :=
          max_le (by have := le_abs_self (x * z); rw [abs_mul] at this
                     linarith [neg_abs_le b]) (by positivity)
        have hua : ua ≤ |x| * |z| + |a| :=
          max_le (by have := le_abs_self (x * z); rw [abs_mul] at this
                     linarith [neg_abs_le a]) (by positivity)
        have hdiff : |ub - ua| ≤ |b - a| := abs_le.mpr
          ⟨by have := neg_abs_le (a - b); rw [abs_sub_comm] at this
              exact neg_le_sub_iff_le_add.mpr
                (max_le (by linarith [le_max_left (x * z - b) 0]) (by positivity)),
           sub_le_iff_le_add.mpr (max_le
              (by have := le_abs_self (a - b); rw [abs_sub_comm] at this
                  linarith [le_max_left (x * z - a) 0]) (by positivity))⟩
        have hsum_nn : 0 ≤ ub + ua := add_nonneg (le_max_right _ _) (le_max_right _ _)
        rw [Real.norm_eq_abs, show ub ^ 2 - ua ^ 2 = (ub - ua) * (ub + ua) by ring, abs_mul,
          abs_of_nonneg hsum_nn]
        exact mul_le_mul hdiff (by linarith) hsum_nn (abs_nonneg _)
      have hnorm_int : Integrable (fun z : ℝ ↦
          ‖max (x * z - b) 0 ^ 2 - max (x * z - a) 0 ^ 2‖) γ := by
        simpa [Pi.sub_apply] using ((hint_t b).sub (hint_t a)).norm
      have hint_le := (norm_integral_le_integral_norm _).trans
        (integral_mono hnorm_int hdom_int hpt)
      rw [Real.norm_eq_abs, integral_const_mul, integral_add hsum1_int (integrable_const |b|),
        integral_add (hz1.const_mul (2 * |x|)) (integrable_const |a|),
        integral_const_mul, integral_const, integral_const, probReal_univ, one_smul,
        one_smul] at hint_le
      have hsum_le : (2 * |x| * (∫ z : ℝ, |z| ∂γ) + |a|) + |b| ≤ M := by simp only [M]; linarith
      calc |∫ z : ℝ, (max (x * z - b) 0 ^ 2 - max (x * z - a) 0 ^ 2) ∂γ|
          ≤ |b - a| * M := hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hbaM hM_pos
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    exact h1d.comp (continuous_apply i)
  have heq : (fun a : Fin m → ℝ ↦ rlpEmpiricalProfile n a x) = fun a ↦
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ z : ℝ, max (x * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) :=
    funext fun a ↦ rlpEmpiricalProfile_def n a x
  rw [heq]
  exact (continuous_const.mul (continuous_sum_pi Finset.univ fun i _ ↦ hcoord i)).sqrt

private lemma abs_rlpEmpiricalProfile_sub_vec_le (n m : ℕ) (a b : Fin m → ℝ) (x : ℝ) :
    |rlpEmpiricalProfile n a x - rlpEmpiricalProfile n b x| ≤
      (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (a - b)‖ := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let hstep (d₁ d₂ : Fin m → ℝ) :
      rlpEmpiricalProfile n d₁ x ≤
        rlpEmpiricalProfile n d₂ x + (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (d₁ - d₂)‖ := by
    have hdiff_i (i : Fin m) :
        Real.sqrt (∫ z : ℝ, max (x * z - d₁ i) 0 ^ 2 ∂γ) ≤
          Real.sqrt (∫ z : ℝ, max (x * z - d₂ i) 0 ^ 2 ∂γ) + |d₁ i - d₂ i| := by
      have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) γ :=
        (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
          ).integrable_sq
      have hint_t (t : ℝ) : Integrable (fun z : ℝ ↦ max (x * z - t) 0 ^ 2) γ := by
        have hdom : Integrable (fun z : ℝ ↦ 2 * (x ^ 2 * z ^ 2 + t ^ 2)) γ := by
          simpa [Pi.add_apply] using
            ((hz2.const_mul (x ^ 2)).add (integrable_const (t ^ 2))).const_mul 2
        refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rcases le_total (x * z - t) 0 with h | h
        · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
        · rw [max_eq_left h]; nlinarith [sq_nonneg (x * z + t)]
      set v₁ : ℝ → ℝ := fun z ↦ max (x * z - d₁ i) 0
      set v₂ : ℝ → ℝ := fun z ↦ max (x * z - d₂ i) 0
      have hv₁_int : Integrable (fun z ↦ v₁ z ^ 2) γ := hint_t (d₁ i)
      have hv₂_int : Integrable (fun z ↦ v₂ z ^ 2) γ := hint_t (d₂ i)
      have hv_le : ∀ z, v₁ z ≤ v₂ z + |d₁ i - d₂ i| := fun z ↦
        max_le (by linarith [le_max_left (x * z - d₂ i) 0, neg_abs_le (d₁ i - d₂ i)])
          (by positivity)
      set B : ℝ := Real.sqrt (∫ z : ℝ, v₂ z ^ 2 ∂γ)
      have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
      have hBsq : B ^ 2 = ∫ z : ℝ, v₂ z ^ 2 ∂γ :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hv₂_1 : Integrable v₂ γ := by
        have hdom : Integrable (fun z : ℝ ↦ (v₂ z ^ 2 + 1) / 2) γ :=
          ((hv₂_int.add (integrable_const 1)).div_const 2).congr (.of_forall fun _ ↦ rfl)
        refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        nlinarith [sq_nonneg (v₂ z - 1)]
      have hmean_le : ∫ z : ℝ, v₂ z ∂γ ≤ B := by
        rcases eq_or_lt_of_le (integral_nonneg (μ := γ) fun z ↦ sq_nonneg (v₂ z)) with hz | hp
        · have hae : (fun z : ℝ ↦ v₂ z ^ 2) =ᵐ[γ] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv₂_int).mp hz.symm
          have h0 : ∫ z : ℝ, v₂ z ∂γ = 0 :=
            integral_eq_zero_of_ae (hae.mono fun _ h ↦ sq_eq_zero_iff.mp h)
          rw [h0]; exact hB_nn
        · have hB_pos : 0 < B := Real.sqrt_pos.mpr hp
          have hrhs : Integrable (fun z : ℝ ↦ v₂ z ^ 2 + B ^ 2) γ :=
            (hv₂_int.add (integrable_const (B ^ 2))).congr (.of_forall fun _ ↦ rfl)
          have hint := integral_mono (hv₂_1.const_mul (2 * B)) hrhs
            fun z ↦ (by nlinarith [sq_nonneg (v₂ z - B)] : 2 * B * v₂ z ≤ v₂ z ^ 2 + B ^ 2)
          rw [integral_const_mul, integral_add hv₂_int (integrable_const (B ^ 2)),
            integral_const, probReal_univ, one_smul, ← hBsq] at hint
          exact le_of_mul_le_mul_left (hint.trans_eq (by ring)) (by positivity : 0 < 2 * B)
      have hpt2 : ∀ z : ℝ, v₁ z ^ 2 ≤
          (v₂ z ^ 2 + 2 * |d₁ i - d₂ i| * v₂ z) + |d₁ i - d₂ i| ^ 2 := fun z ↦ by
        have h1 := pow_le_pow_left₀ (le_max_right _ _) (hv_le z) 2
        nlinarith
      have h1_int : Integrable (fun z ↦ v₂ z ^ 2 + 2 * |d₁ i - d₂ i| * v₂ z) γ :=
        (hv₂_int.add (hv₂_1.const_mul _)).congr (.of_forall fun _ ↦ rfl)
      have h2_int : Integrable (fun z ↦
          (v₂ z ^ 2 + 2 * |d₁ i - d₂ i| * v₂ z) + |d₁ i - d₂ i| ^ 2) γ :=
        (h1_int.add (integrable_const _)).congr (.of_forall fun _ ↦ rfl)
      have hint2 := integral_mono hv₁_int h2_int hpt2
      rw [integral_add h1_int (integrable_const _), integral_add hv₂_int (hv₂_1.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, ← hBsq] at hint2
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg (d₁ i - d₂ i)]
    let w₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
      Real.sqrt (∫ z : ℝ, max (x * z - d₁ i) 0 ^ 2 ∂γ)
    let w₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
      Real.sqrt (∫ z : ℝ, max (x * z - d₂ i) 0 ^ 2 ∂γ)
    have hw1 : rlpEmpiricalProfile n d₁ x = (Real.sqrt (n : ℝ))⁻¹ * ‖w₁‖ := by
      rw [rlpEmpiricalProfile_def, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
        Real.sqrt_inv]
      congr 1
      rw [← Real.sqrt_sq (norm_nonneg w₁), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w₁, Real.norm_eq_abs, sq_abs]
      exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    have hw2 : rlpEmpiricalProfile n d₂ x = (Real.sqrt (n : ℝ))⁻¹ * ‖w₂‖ := by
      rw [rlpEmpiricalProfile_def, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
        Real.sqrt_inv]
      congr 1
      rw [← Real.sqrt_sq (norm_nonneg w₂), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w₂, Real.norm_eq_abs, sq_abs]
      exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    have hw_tri : ‖w₁‖ ≤ ‖w₂‖ + ‖WithLp.toLp 2 (d₁ - d₂)‖ := by
      have hcoord : ‖w₁‖ ≤ ‖w₂ + WithLp.toLp 2 fun i ↦ |d₁ i - d₂ i|‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.add_apply, w₁, w₂]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnn1 : 0 ≤ Real.sqrt (∫ z : ℝ, max (x * z - d₁ i) 0 ^ 2 ∂γ) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ Real.sqrt (∫ z : ℝ, max (x * z - d₂ i) 0 ^ 2 ∂γ) + |d₁ i - d₂ i| := by
          positivity
        exact pow_le_pow_left₀ hnn1 (hdiff_i i) 2
      have hnorm_abs : ‖(WithLp.toLp 2 fun i ↦ |d₁ i - d₂ i| : EuclideanSpace ℝ (Fin m))‖ =
          ‖WithLp.toLp 2 (d₁ - d₂)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp [EuclideanSpace.norm_sq_eq, sq_abs]
      exact hcoord.trans ((norm_add_le _ _).trans_eq (by rw [hnorm_abs]))
    rw [hw1, hw2, ← mul_add]
    exact mul_le_mul_of_nonneg_left hw_tri (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h1 := hstep a b
  have h2 := hstep b a
  have hneg : ‖WithLp.toLp 2 (b - a)‖ = ‖WithLp.toLp 2 (a - b)‖ := by
    rw [show WithLp.toLp 2 (b - a) = -WithLp.toLp 2 (a - b) by ext i; simp, norm_neg]
  rw [hneg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_rlpTruncScalarVal_emp {n m : ℕ} {R_x R_y : ℝ}
    (hRx : 0 < R_x) (hRy : 0 ≤ R_y) :
    Continuous (fun a : Fin m → ℝ ↦ rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y) := by
  rw [Metric.continuous_iff]
  intro a₀ ε hε
  let K : ℝ := R_y * (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (m : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := ε / K
  have hδ_pos : 0 < δ := div_pos hε hK_pos
  refine ⟨δ, hδ_pos, fun a ha ↦ ?_⟩
  rw [Real.dist_eq]
  have ha_diff : ∀ i : Fin m, |a i - a₀ i| < δ := fun i ↦ by
    simpa only [Real.dist_eq] using (dist_pi_lt_iff hδ_pos).mp ha i
  have ha_l2 : ‖WithLp.toLp 2 (a - a₀)‖ ≤ Real.sqrt (m : ℝ) * δ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖(WithLp.toLp 2 (a - a₀)) i‖ ^ 2
        ≤ ∑ _i : Fin m, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [Real.norm_eq_abs, Pi.sub_apply]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha_diff i).le 2
      _ = (m : ℝ) * δ ^ 2 := by simp
  have hsup := abs_rlpTruncScalarVal_sub_le (rlpEmpiricalProfile n a)
    (rlpEmpiricalProfile n a₀) hRx.le hRy (δ := (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (a - a₀)‖)
    fun x _ ↦ abs_rlpEmpiricalProfile_sub_vec_le n m a a₀ x
  have h1 : R_y * ((Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 (a - a₀)‖) ≤
      R_y * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * δ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha_l2 (inv_nonneg.mpr (Real.sqrt_nonneg _))) hRy
  have h2 : R_y * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * δ) < K * δ := by
    have hlt : R_y * (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (m : ℝ) < K := by dsimp only [K]; linarith
    exact (mul_lt_mul_of_pos_right hlt hδ_pos).trans_eq' (by ring)
  have h3 : K * δ = ε := mul_div_cancel₀ _ hK_pos.ne'
  linarith

private lemma tendsto_measureReal_abs_rlpEmpiricalProfile_sub_law_ge
    {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν)
    {x δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {a : Fin (m n) → ℝ | δ ≤ |rlpEmpiricalProfile n a x - rlpLawProfile α ν x|})
      atTop (nhds 0) := by
  let f : ℝ → ℝ := fun a ↦ ∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)
  have hf_int : Integrable f ν := integrable_coord_posPart_sq_of_sq hν2 x
  have hf_nn : ∀ a, 0 ≤ f a := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hmean_nn : 0 ≤ ∫ a : ℝ, f a ∂ν := integral_nonneg hf_nn
  have hwlln :=
    tendsto_measureReal_abs_div_sum_sub_integral_ge ν hf_int hm (by positivity : 0 < δ ^ 2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hwlln
  refine measureReal_mono fun a ha ↦ ?_
  simp only [mem_ofPred_eq] at ha ⊢
  rw [rlpEmpiricalProfile_def, rlpLawProfile_def] at ha
  have h1_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin (m n), f (a i) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hf_nn (a i))
  have h2_nn : 0 ≤ α * ∫ a : ℝ, f a ∂ν := mul_nonneg hα hmean_nn
  exact (pow_le_pow_left₀ hδ.le ha 2).trans (abs_sqrt_sub_sqrt_sq_le h1_nn h2_nn)

private lemma exists_grid_Icc_bound {N : ℕ} (hN : 0 < N) {R_x : ℝ} (hRx : 0 < R_x)
    {x : ℝ} (hx : x ∈ Icc 0 R_x) :
    ∃ k : Fin N, |x - ((k.1 : ℝ) + 1) / (N : ℝ) * R_x| ≤ R_x / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let s := x * (N : ℝ) / R_x
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hx.1 hN_pos.le) hRx.le
  have hsN : s ≤ (N : ℝ) := by dsimp only [s]; rw [div_le_iff₀ hRx]; nlinarith [hx.2]
  let j := min (N - 1) ⌊s⌋₊
  have hj_lt : j < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
  refine ⟨⟨j, hj_lt⟩, ?_⟩
  have hj_dist : |s - ((j : ℝ) + 1)| ≤ 1 := by
    by_cases hfl : ⌊s⌋₊ ≤ N - 1
    · rw [show j = ⌊s⌋₊ from min_eq_right hfl]
      exact abs_le.mpr ⟨by linarith [Nat.floor_le hs0], by linarith [Nat.lt_floor_add_one s]⟩
    · have h1 : (N : ℝ) ≤ s :=
        (show (N : ℝ) ≤ (⌊s⌋₊ : ℝ) by exact_mod_cast (show N ≤ ⌊s⌋₊ by omega)).trans
          (Nat.floor_le hs0)
      have hj1 : (j : ℝ) + 1 = (N : ℝ) := by
        rw [show j = N - 1 from min_eq_left (by omega), Nat.cast_sub hN, Nat.cast_one,
          sub_add_cancel]
      simp [le_antisymm hsN h1, hj1]
  have hdiff : x - ((j : ℝ) + 1) / (N : ℝ) * R_x = (R_x / (N : ℝ)) * (s - ((j : ℝ) + 1)) := by
    dsimp only [s]; field_simp [hRx.ne', hN_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos (div_pos hRx hN_pos)]
  exact mul_le_of_le_one_right (div_pos hRx hN_pos).le hj_dist

private lemma tendsto_measureReal_good_rhs_compl {m : ℕ → ℕ} {α M : ℝ} (x₀ : ℝ) {γ R_x R_y δ_s : ℝ}
    (hα : 0 ≤ α) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν)
    (hM_gt : ∫ a : ℝ, a ^ 2 ∂ν < M / max α 1)
    (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hγ : 0 < γ) (hδs : 0 < δ_s) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
      ({a : Fin (m n) → ℝ |
        (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2 ≤ M ∧
        |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀| ≤ γ ∧
        |rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y -
          rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y| ≤ δ_s})ᶜ)
      atTop (nhds 0) := by
  let L : ℝ := 2 * (Real.sqrt (α + 1) + 1)
  have hL_pos : 0 < L := by positivity
  let η : ℝ := δ_s / R_y
  have hη_pos : 0 < η := div_pos hδs hRy
  let N : ℕ := Nat.ceil (4 * L * R_x / η) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hmesh : L * (R_x / (N : ℝ)) ≤ η / 4 := by
    have hge : 4 * L * R_x / η ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith [(div_le_iff₀ hη_pos).mp hge]
  let x_k : Fin N → ℝ := fun k ↦ ((k.1 : ℝ) + 1) / (N : ℝ) * R_x
  have h2_pos : 0 < M - α * ∫ a : ℝ, a ^ 2 ∂ν := by
    have hmax : α ≤ max α 1 := le_max_left _ _
    have hm1 : 0 < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmul : α * ∫ a : ℝ, a ^ 2 ∂ν ≤ max α 1 * ∫ a : ℝ, a ^ 2 ∂ν :=
      mul_le_mul_of_nonneg_right hmax (integral_nonneg fun _ ↦ sq_nonneg _)
    have hmul2 : max α 1 * ∫ a : ℝ, a ^ 2 ∂ν < M := (lt_div_iff₀' hm1).mp hM_gt
    linarith
  have hm2 : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
      {a | M < (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2}) atTop (nhds 0) := by
    let δ2 := (M - α * ∫ a : ℝ, a ^ 2 ∂ν) / 2
    have hδ2 : 0 < δ2 := by dsimp only [δ2]; linarith
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
      (tendsto_measureReal_abs_div_sum_sub_integral_ge ν hν2 hm hδ2)
    refine measureReal_mono fun a ha ↦ ?_
    simp only [mem_ofPred_eq] at ha ⊢
    exact (show δ2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2 - α * ∫ a : ℝ, a ^ 2 ∂ν by
      dsimp only [δ2]; linarith).trans (le_abs_self _)
  have hprof_x₀ : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
      {a | γ < |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀|}) atTop (nhds 0) :=
    squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
      (.of_forall fun _ ↦ measureReal_mono fun _ ha ↦ by
        simp only [mem_ofPred_eq] at ha ⊢; exact le_of_lt ha)
      (tendsto_measureReal_abs_rlpEmpiricalProfile_sub_law_ge hα hm hν2 hγ)
  have hgrid : ∀ k : Fin N, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
      {a | η / 4 ≤ |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)|})
      atTop (nhds 0) := fun k ↦
    tendsto_measureReal_abs_rlpEmpiricalProfile_sub_law_ge hα hm hν2 (by positivity)
  have hsum_grid : Tendsto (fun n ↦ ∑ k : Fin N, (Measure.pi fun _ : Fin (m n) ↦ ν).real
      {a | η / 4 ≤ |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)|})
      atTop (nhds 0) :=
    tendsto_sum_nhds_zero Finset.univ fun k _ ↦ hgrid k
  have htot : Tendsto (fun n ↦
      (Measure.pi fun _ : Fin (m n) ↦ ν).real {a | M < (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2} +
      (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {a | γ < |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀|} +
      ∑ k : Fin N, (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {a | η / 4 ≤ |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)|})
      atTop (nhds 0) := by
    simpa only [add_zero] using (hm2.add hprof_x₀).add hsum_grid
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ htot
  filter_upwards [hm.eventually (gt_mem_nhds (by linarith : α < α + 1))] with n hmn
  let μ_a := Measure.pi fun _ : Fin (m n) ↦ ν
  let B₁ : Set (Fin (m n) → ℝ) := {a | M < (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2}
  let B₂ : Set (Fin (m n) → ℝ) := {a | γ < |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀|}
  let B₃ : Set (Fin (m n) → ℝ) := ⋃ k : Fin N,
    {a | η / 4 ≤ |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)|}
  have hcov : ({a : Fin (m n) → ℝ |
      (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2 ≤ M ∧
      |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀| ≤ γ ∧
      |rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y -
        rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y| ≤ δ_s})ᶜ ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro a ha_bad
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union, mem_iUnion, B₁, B₂, B₃] at ha_bad ⊢
    by_contra hgood
    push Not at hgood
    obtain ⟨⟨hm2_a, hx₀_a⟩, hgrid_a⟩ := hgood
    refine ha_bad ⟨hm2_a, hx₀_a, ?_⟩
    refine (abs_rlpTruncScalarVal_sub_le (rlpEmpiricalProfile n a) (rlpLawProfile α ν)
      hRx.le hRy.le (δ := η) fun x hx ↦ ?_).trans_eq (mul_div_cancel₀ δ_s hRy.ne')
    obtain ⟨k, hk⟩ := exists_grid_Icc_bound hN_pos hRx hx
    have hkx : |x - x_k k| ≤ R_x / (N : ℝ) := hk
    have hlip_emp : |rlpEmpiricalProfile n a x - rlpEmpiricalProfile n a (x_k k)| ≤
        (Real.sqrt (α + 1) + 1) * |x - x_k k| :=
      (abs_rlpEmpiricalProfile_sub_le n a x (x_k k)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_sqrt hmn.le]) (abs_nonneg _))
    have hlip_F : |rlpLawProfile α ν (x_k k) - rlpLawProfile α ν x| ≤
        (Real.sqrt (α + 1) + 1) * |x - x_k k| := by
      rw [abs_sub_comm]
      exact (abs_rlpLawProfile_sub_le hα hν2 x (x_k k)).trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.sqrt_le_sqrt (by linarith : α ≤ α + 1)]) (abs_nonneg _))
    have h1 : L * |x - x_k k| ≤ L * (R_x / (N : ℝ)) := mul_le_mul_of_nonneg_left hkx hL_pos.le
    have htri : |rlpEmpiricalProfile n a x - rlpLawProfile α ν x| ≤
        |rlpEmpiricalProfile n a x - rlpEmpiricalProfile n a (x_k k)| +
        |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)| +
        |rlpLawProfile α ν (x_k k) - rlpLawProfile α ν x| := by
      have h1 := abs_sub_le (rlpEmpiricalProfile n a x) (rlpEmpiricalProfile n a (x_k k))
        (rlpLawProfile α ν x)
      have h2 := abs_sub_le (rlpEmpiricalProfile n a (x_k k)) (rlpLawProfile α ν (x_k k))
        (rlpLawProfile α ν x)
      linarith
    have hsum_lip : |rlpEmpiricalProfile n a x - rlpEmpiricalProfile n a (x_k k)| +
        |rlpLawProfile α ν (x_k k) - rlpLawProfile α ν x| ≤ η / 4 := by
      have heqL : (Real.sqrt (α + 1) + 1) * |x - x_k k| +
          (Real.sqrt (α + 1) + 1) * |x - x_k k| = L * |x - x_k k| := by
        dsimp only [L]; ring
      linarith
    linarith [hgrid_a k]
  have hB3_le : μ_a.real B₃ ≤ ∑ k : Fin N, μ_a.real
      {a | η / 4 ≤ |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)|} := by
    rw [show B₃ = ⋃ k ∈ (Finset.univ : Finset (Fin N)),
        {a | η / 4 ≤ |rlpEmpiricalProfile n a (x_k k) - rlpLawProfile α ν (x_k k)|} by
      ext a; simp [B₃]]
    exact measureReal_biUnion_finset_le _ _
  have hB12 : μ_a.real (B₁ ∪ B₂) ≤ μ_a.real B₁ + μ_a.real B₂ := measureReal_union_le _ _
  have hB123 : μ_a.real (B₁ ∪ B₂ ∪ B₃) ≤ μ_a.real (B₁ ∪ B₂) + μ_a.real B₃ :=
    measureReal_union_le _ _
  linarith [measureReal_mono (μ := μ_a) hcov]

theorem measureReal_prod_bad_le_of_good_rhs
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {G : Set Ω₂} (hG_meas : MeasurableSet G) {B : Set (Ω₁ × Ω₂)} (hB : MeasurableSet B)
    {p : ℝ} (hp : 0 ≤ p)
    (hslice : ∀ y ∈ G, μ₁.real {x | (x, y) ∈ B} ≤ p) :
    (μ₁.prod μ₂).real B ≤ p + μ₂.real Gᶜ := by
  have hB_enn : (μ₁.prod μ₂) B = ∫⁻ y : Ω₂, μ₁ ((fun x ↦ (x, y)) ⁻¹' B) ∂μ₂ :=
    Measure.prod_apply_symm hB
  let indGc : Ω₂ → ENNReal := Set.indicator Gᶜ fun _ ↦ 1
  have hpt : ∀ y : Ω₂, μ₁ ((fun x ↦ (x, y)) ⁻¹' B) ≤ ENNReal.ofReal p + indGc y := by
    intro y
    by_cases hyG : y ∈ G
    · have hnot : y ∉ Gᶜ := Set.notMem_compl_iff.mpr hyG
      simp only [indGc, Set.indicator_of_notMem hnot, add_zero]
      have h1 : μ₁.real {x | (x, y) ∈ B} ≤ p := hslice y hyG
      rw [Measure.real_def] at h1
      have hne : μ₁ {x | (x, y) ∈ B} ≠ ⊤ := measure_ne_top μ₁ _
      exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal h1)
    · have hyGc : y ∈ Gᶜ := hyG
      simp only [indGc, Set.indicator_of_mem hyGc]
      exact (prob_le_one (μ := μ₁)).trans le_add_self
  have hint_le : (μ₁.prod μ₂) B ≤ ∫⁻ y : Ω₂, (ENNReal.ofReal p + indGc y) ∂μ₂ :=
    hB_enn ▸ lintegral_mono hpt
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator hG_meas.compl, setLIntegral_one] at hint_le
  have hq : 0 ≤ μ₂.real Gᶜ := measureReal_nonneg
  have hG_enn : μ₂ Gᶜ ≤ ENNReal.ofReal (μ₂.real Gᶜ) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ₂ Gᶜ)]
  have hfin_enn : (μ₁.prod μ₂) B ≤ ENNReal.ofReal (p + μ₂.real Gᶜ) := by
    calc (μ₁.prod μ₂) B ≤ ENNReal.ofReal p + μ₂ Gᶜ := hint_le
      _ ≤ ENNReal.ofReal p + ENNReal.ofReal (μ₂.real Gᶜ) := add_le_add le_rfl hG_enn
      _ = ENNReal.ofReal (p + μ₂.real Gᶜ) := (ENNReal.ofReal_add hp hq).symm
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hp hq) hfin_enn

theorem exists_law_params_and_good_rhs {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν)
    (hpos : ∀ᵐ a ∂ν, 0 < a) (δ_s : ℝ) (hδs : 0 < δ_s) :
    ∃ (x₀ δ γ R_x R_y M : ℝ) (G : ∀ n : ℕ, Set (Fin (m n) → ℝ)),
      0 < x₀ ∧ 0 < δ ∧ 0 < γ ∧ 0 < R_x ∧ 0 < R_y ∧ 0 < M ∧
      δ = (Real.sqrt (α / 2) - 1) / 2 ∧
      x₀ ≤ R_x ∧
      rlpLawProfile α ν x₀ ≤ x₀ - 4 * γ ∧
      Real.sqrt M / δ ≤ R_x ∧
      (x₀ + R_x) / γ ≤ R_y ∧
      2 * R_x / (-rlpOptObjectiveLaw α ν) ≤ R_y ∧
      rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y = rlpOptObjectiveLaw α ν ∧
      rlpOptObjectiveLaw α ν < 0 ∧
      (∀ n : ℕ, G n = {a : Fin (m n) → ℝ |
        (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2 ≤ M ∧
        |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀| ≤ γ ∧
        |rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y -
          rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y| ≤ δ_s}) ∧
      (∀ n : ℕ, MeasurableSet (G n)) ∧
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real (G n)ᶜ) atTop (nhds 0) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨x₀, hx₀, hFx₀⟩ := exists_slater_rlpLawProfile_of_ae_pos hα_pos hpos
  obtain ⟨R₀, hR₀_pos, hout0⟩ := exists_out_rlpLawProfile hα hν2
  let M : ℝ := max 1 (max α 1 * (∫ a : ℝ, a ^ 2 ∂ν + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt : ∫ a : ℝ, a ^ 2 ∂ν < M / max α 1 := by
    have hm1 : 0 < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [lt_div_iff₀' hm1]
    have h1 : max α 1 * ∫ a : ℝ, a ^ 2 ∂ν < max α 1 * (∫ a : ℝ, a ^ 2 ∂ν + 1) := by nlinarith
    exact h1.trans_le (le_max_right _ _)
  have hF_nn : ∀ x ≥ 0, 0 ≤ rlpLawProfile α ν x := fun x _ ↦ rlpLawProfile_nonneg α ν x
  obtain ⟨δ, γ, R_x, R_y, hδ, hγ, hRx, hRy, hδ_eq, hx₀R, hF_slat, hMR, hRy1, hRy2, hout⟩ :=
    exists_radius_params_of_law M hα hx₀ hFx₀ ⟨R₀, hR₀_pos, hout0⟩ hF_nn
  have htrunc_eq :
      rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y = rlpOptObjectiveLaw α ν := by
    rw [rlpOptObjectiveLaw_def]
    exact rlpTruncScalarVal_eq_rlpOptObjectiveOfProfile hF_nn hx₀ hx₀R hFx₀ hout
      (by simpa only [rlpOptObjectiveLaw_def] using hRy2)
  have hv_neg : rlpOptObjectiveLaw α ν < 0 := by
    rw [rlpOptObjectiveLaw_def]
    exact (rlpOptObjectiveOfProfile_le_of_slater hx₀ (hF_nn x₀ hx₀.le) hFx₀
      (bddBelow_rlpOptObjectiveOfProfile_of_out hout)).2
  let G : ∀ n : ℕ, Set (Fin (m n) → ℝ) := fun n ↦
    {a : Fin (m n) → ℝ |
      (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2 ≤ M ∧
      |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀| ≤ γ ∧
      |rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y -
        rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y| ≤ δ_s}
  have hG_meas : ∀ n : ℕ, MeasurableSet (G n) := fun n ↦ by
    have hcont1 : Continuous (fun a : Fin (m n) → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin (m n), a i ^ 2) :=
      continuous_const.mul (continuous_sum_pi Finset.univ fun i _ ↦ (continuous_apply i).pow 2)
    have hcont2 : Continuous (fun a : Fin (m n) → ℝ ↦
        |rlpEmpiricalProfile n a x₀ - rlpLawProfile α ν x₀|) :=
      ((continuous_rlpEmpiricalProfile n (m n) x₀).sub continuous_const).abs
    have hcont3 : Continuous (fun a : Fin (m n) → ℝ ↦
        |rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y -
          rlpTruncScalarVal (rlpLawProfile α ν) R_x R_y|) :=
      ((continuous_rlpTruncScalarVal_emp hRx hRy.le).sub continuous_const).abs
    exact (measurableSet_le hcont1.measurable measurable_const).inter
      ((measurableSet_le hcont2.measurable measurable_const).inter
      (measurableSet_le hcont3.measurable measurable_const))
  have hGc := tendsto_measureReal_good_rhs_compl x₀ hα_pos.le hm hν2 hM_gt hRx hRy hγ hδs
  refine ⟨x₀, δ, γ, R_x, R_y, M, G, hx₀, hδ, hγ, hRx, hRy, hM_pos, hδ_eq, hx₀R, hF_slat, hMR,
    hRy1, ?_, htrunc_eq, hv_neg, fun _ ↦ rfl, hG_meas, hGc⟩
  simpa only [rlpOptObjectiveLaw_def] using hRy2

theorem rlpPolyhedron_subset_closedBall_of_sq_le {m n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hfeas : δ ≤ rlpFeasVal A) :
    rlpPolyhedron A a ⊆
      Metric.closedBall 0 (Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) / δ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_le := rlpPolyhedron_subset_closedBall_of_feas hn hδ hfeas x hx
  have hnorm_le : (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 a)‖ ≤
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply]
    rcases le_total (a i) 0 with hni | hni
    · rw [max_eq_right hni, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hni]
  exact hx_le.trans (div_le_div_of_nonneg_right hnorm_le hδ.le)

theorem abs_rlpTruncPrimalVal_le_of_sq_norm {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt (n : ℝ))
    (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    |rlpTruncPrimalVal R_x R_y c a A| ≤
      R_x + R_y * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [rlpTruncPrimalVal_eq_sInf_penalized hRy c a A]
  have hne_img : ((fun x ↦ rlpScaledLinearObj c x +
      ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x).Nonempty :=
    (Metric.nonempty_closedBall.mpr hRx).image _
  have hlow_fun : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x,
      -R_x ≤ rlpScaledLinearObj c x + ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖ := fun x hx ↦ by
    have hx_norm : ‖x‖ ≤ R_x := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hlin_low : -R_x ≤ rlpScaledLinearObj c x := by
      rw [rlpScaledLinearObj_def]
      have habs : -⟪c, x⟫_ℝ ≤ ‖c‖ * ‖x‖ := (neg_le_abs _).trans (abs_real_inner_le_norm c x)
      rw [hc] at habs
      have h1 : -(Real.sqrt (n : ℝ) * R_x) ≤ ⟪c, x⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg (n : ℝ))
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsqrt_pos.le)
      calc -R_x = (Real.sqrt (n : ℝ))⁻¹ * -(Real.sqrt (n : ℝ) * R_x) := by
            field_simp [hsqrt_pos.ne']
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ := h2
    have hpen_nn : 0 ≤ ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖ := by positivity
    linarith
  have hbdd_img : BddBelow ((fun x ↦ rlpScaledLinearObj c x +
      ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) :=
    ⟨-R_x, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hlow_fun x hx⟩
  have hlow : -R_x ≤ sInf ((fun x ↦ rlpScaledLinearObj c x +
      ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) :=
    le_csInf hne_img fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hlow_fun x hx
  have hhi : sInf ((fun x ↦ rlpScaledLinearObj c x +
      ((Real.sqrt (n : ℝ))⁻¹ * R_y) *
        ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) ≤
      R_y * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) := by
    refine (csInf_le hbdd_img ⟨0, Metric.mem_closedBall_self hRx, rfl⟩).trans ?_
    have h0_lin : rlpScaledLinearObj c 0 = 0 := by simp [rlpScaledLinearObj_def]
    dsimp only
    rw [h0_lin, zero_add, WithLp.ofLp_zero, Matrix.mulVec_zero, zero_sub]
    have hnorm_a : (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (-a))‖ ≤
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply, Pi.neg_apply]
      rcases le_total (-a i) 0 with hni | hni
      · rw [max_eq_right hni, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hni, neg_sq]
    calc ((Real.sqrt (n : ℝ))⁻¹ * R_y) * ‖posPartVec (WithLp.toLp 2 (-a))‖
        = R_y * ((Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (-a))‖) := by ring
      _ ≤ R_y * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_a hRy
  have hnn2 : 0 ≤ R_y * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) :=
    mul_nonneg hRy (Real.sqrt_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RandomRHSHelpers

end Papers.arxiv_2403_03637

end
