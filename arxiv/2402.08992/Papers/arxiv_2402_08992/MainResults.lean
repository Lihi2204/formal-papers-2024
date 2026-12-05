module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.OuterLoop

/-!
# SPPM High-Probability Convergence and Sample Complexity

This module formalizes Section 6 (`\label{sec:result}`, lines 855–995) of Jiaming Liang, *Variance
Reduction and Low Sample Complexity in Stochastic Optimization via Proximal Point Method*
(`arXiv:2402.08992v3`), establishing the multi-iteration Lyapunov bound decoupled in `(M, I)` over
general measurable `Ω`, repaired Theorem 6.2, explicit parameter constructors
(`sppmParam*`) and bounds (`sppm_decoupled_parameter_bounds`), the best-iterate selector
`sppmBestIterateW`, and Theorem 6.3.

## Main declarations

- `Papers.arxiv_2402_08992.sppm_multi_iter_bound`: Telescoping Lyapunov bound across `K` outer
  iterations (`\label{ineq:sum}`–`\label{ineq:min1}`), decoupled in `(M, I)` without `Countable Ω`.
- `Papers.arxiv_2402_08992.sppm_explicit_parameter_bounds`,
  `Papers.arxiv_2402_08992.sppm_high_prob_convergence`: Repaired Theorem 6.2.
- `Papers.arxiv_2402_08992.sppmBestIterateW`, `sppmBestIterateW_mem`, `sppmBestIterateW_le_iff`:
  Best outer iterate `\bar{w}` minimizing `\phi(\bar{w}_k)` over `1 ≤ k ≤ K`.
- `Papers.arxiv_2402_08992.sppmPssCalls`, `sppmPbCalls`, `sppmSampleCount`,
  `sppm_rgeBatch_le_of_var_bound`, `sppmParamTau`–`sppmParamQ`, `sppm_decoupled_parameter_bounds`,
  `sppm_sample_complexity`: Decoupled parameter constructors and sample complexity.

## Formalization notes

- As shown in `Papers/arxiv_2402_08992/Errata.lean` (`thm_main_literal_counterexample`), coupling
  `\alpha \ge \frac{I/2 + \lambda L}{1 + I/2 + \lambda L}` to `I` forces
  `\alpha^I > e^{-2}`, blocking `\eqref{ineq:tau}` for small `\varepsilon` (`< 1/2` on
  `errataMainExampleProblem`). Decoupling `M` (`pssStepsizeCond M lam prob.L α`) from `I` restores
  `\alpha^I \le \exp(-(1 - \alpha) I)` in `sppmParamAlpha`, `sppmParamI`, and
  `sppm_decoupled_parameter_bounds`, while `sppm_high_prob_convergence` requires the achievable
  threshold `12\tau + 57\kappa\tau \le \varepsilon / 2` alongside `\eqref{def:tau}` and
  `\eqref{ineq:q}`.
- As documented in `Papers/arxiv_2402_08992/ProximalAnalysis.lean`, Lemma 4.4(a)
  and Proposition 4.1 omit `C_k = \mathbb{E}[\langle v_k - \mathbb{E}[v_k],
  w_k \rangle]`; here `\tau` bounds `8 \varepsilon(M, I) + 4 \max(0, C_k)`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P

/-! ### Multi-Iteration Lyapunov Bound and High-Probability Convergence -/

section Convergence

/-- Multi-iteration telescoping Lyapunov bound, decoupled in `(M, I)` over general measurable
`Ω`. -/
theorem sppm_multi_iter_bound {d K n q I : ℕ} {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (prob : CompositeObjective d Ω) {zBar₀ : EuclideanSpace ℝ (Fin d)} (hzBar₀ : zBar₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hK : 1 ≤ K) (hn : 1 ≤ n) (hq : 1 ≤ q) {M : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I)
    (hlam_mu : 3 ≤ lam * prob.μ) (hκ : 1 ≤ prob.condNum)
    (htau_step : pssStepsizeCond M lam prob.L α)
    {τ : ℝ} (hq_bound : 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ))
    {ξ_pss : ℕ → Fin n → ℕ → Ω₀ → Ω} {ξ_rge : ℕ → Fin n → Fin q → Ω₀ → Ω}
    (hξ_pss_meas : ∀ k j i, Measurable (ξ_pss k j i))
    (hξ_rge_meas : ∀ k j i, Measurable (ξ_rge k j i))
    (hξ_pss_law : ∀ k j i, P₀.map (ξ_pss k j i) = prob.P)
    (hξ_rge_law : ∀ k j i, P₀.map (ξ_rge k j i) = prob.P)
    (hξ_indep : iIndepFun (fun p : ℕ × (Fin n × ℕ ⊕ Fin n × Fin q) ↦
      Sum.elim (Function.uncurry (ξ_pss p.1)) (Function.uncurry (ξ_rge p.1)) p.2) P₀)
    (hint_F1 : ∀ k < K, ∀ z ∈ prob.domH, ∀ j : Fin n,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F p.1 p.2)
        ((P₀.map (fun ω ↦ pssIterateX prob z α lam (fun m ↦ ξ_pss k j m ω) 1)).prod prob.P))
    (hτ_bound : ∀ k < K, ∀ z ∈ prob.domH, ∀ j : Fin n,
      8 * ppmTolM prob α lam M I +
        4 * max 0 (ppmGradIterateCov prob z α lam I (fun m ↦ ξ_pss k j m) P₀) ≤ τ) :
    1 - 2 * (K : ℝ) * Real.exp (-(n : ℝ) / 72) ≤
      P₀.real {ω | ∃ k ∈ Finset.Icc 1 K,
        prob.compositeObj (sppmIterateW prob zBar₀ α lam I
          (fun m j i ↦ ξ_pss m j i ω) (fun m j i ↦ ξ_rge m j i ω) hn k) -
          prob.globalMinVal ≤
        ‖zBar₀ - prob.globalMin‖ ^ 2 / (14 * lam * ((8 / 7 : ℝ) ^ K - 1)) +
          12 * τ + 57 * prob.condNum * τ} := by
  let Z : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    (sppmRun prob zBar₀ α lam I (fun m j i ↦ ξ_pss m j i ω) (fun m j i ↦ ξ_rge m j i ω) hn k).1
  let W : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    (sppmRun prob zBar₀ α lam I (fun m j i ↦ ξ_pss m j i ω) (fun m j i ↦ ξ_rge m j i ω) hn k).2
  let δ : ℝ := 12 * τ + 57 * prob.condNum * τ
  let Good : ℕ → Set Ω₀ := fun k ↦ {ω |
    prob.compositeObj (W (k + 1) ω) - prob.globalMinVal -
      (1 / (2 * lam)) * ‖prob.globalMin - Z k ω‖ ^ 2 +
      (1 + lam * prob.μ) / (lam * (4 + lam * prob.μ)) * ‖prob.globalMin - Z (k + 1) ω‖ ^ 2 ≤ δ}
  have hrun := measurable_sppmRun prob zBar₀ hα0.le hα1.le hlam I hξ_pss_meas hξ_rge_meas hn
  have hGood_meas : ∀ k, MeasurableSet (Good k) := fun k ↦ by
    have hWk1_mem : ∀ ω, W (k + 1) ω ∈ prob.domH := fun ω ↦
      (sppmRun_mem prob hzBar₀ hα0.le hα1.le hlam I _ _ hn (k + 1)).2
    have hobj := prob.measurable_compositeObj_comp (hrun (k + 1)).snd hWk1_mem
    have hn1 : Measurable fun ω ↦ (1 / (2 * lam)) * ‖prob.globalMin - Z k ω‖ ^ 2 :=
      measurable_const.mul ((measurable_const.sub (hrun k).fst).norm.pow_const 2)
    have hn2 : Measurable fun ω ↦
        (1 + lam * prob.μ) / (lam * (4 + lam * prob.μ)) * ‖prob.globalMin - Z (k + 1) ω‖ ^ 2 :=
      measurable_const.mul ((measurable_const.sub (hrun (k + 1)).fst).norm.pow_const 2)
    exact measurableSet_le (((hobj.sub measurable_const).sub hn1).add hn2) measurable_const
  have hGood_prob : ∀ k ∈ Finset.range K, 1 - 2 * Real.exp (-(n : ℝ) / 72) ≤ P₀.real (Good k) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hZk_mem : ∀ ω, Z k ω ∈ prob.domH := fun ω ↦
      (sppmRun_mem prob hzBar₀ hα0.le hα1.le hlam I _ _ hn k).1
    have hstep_indep := hξ_indep.precomp (g := fun idx ↦ (k, idx)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hindep_ZW : IndepFun (Z k)
        (fun ω (idx : Fin n × ℕ ⊕ Fin n × Fin q) ↦
          Sum.elim (Function.uncurry (ξ_pss k)) (Function.uncurry (ξ_rge k)) idx ω) P₀ := by
      let S : Bool → Set (ℕ × (Fin n × ℕ ⊕ Fin n × Fin q)) :=
        fun b ↦ if b then {p | p.1 < k} else {p | p.1 = k}
      have hdisj : Pairwise (Function.onFun Disjoint S) := by
        intro b₁ b₂ hne; rw [Function.onFun, Set.disjoint_left]
        cases b₁ <;> cases b₂ <;> simp only [S, Bool.false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq] at *
        · exact absurd rfl hne
        · intro p h1 h2; omega
        · intro p h1 h2; omega
        · exact absurd rfl hne
      have hall_meas : ∀ p : ℕ × (Fin n × ℕ ⊕ Fin n × Fin q), Measurable
          (Sum.elim (Function.uncurry (ξ_pss p.1)) (Function.uncurry (ξ_rge p.1)) p.2) := by
        rintro ⟨m, ⟨j, r⟩ | ⟨j, i⟩⟩
        · exact hξ_pss_meas m j r
        · exact hξ_rge_meas m j i
      have hfin := (iIndepFun_family_of_disjoint hξ_indep hall_meas hdisj).indepFun
        (by decide : true ≠ false)
      let φ : (S true → Ω) → EuclideanSpace ℝ (Fin d) := fun u ↦
        (sppmRunPrefix prob zBar₀ α lam I hn k fun m : Fin k ↦
          ((fun j r ↦ u ⟨(m.1, Sum.inl (j, r)), m.2⟩),
           (fun j i ↦ u ⟨(m.1, Sum.inr (j, i)), m.2⟩))).1
      let ψ : (S false → Ω) → (Fin n × ℕ ⊕ Fin n × Fin q) → Ω := fun u idx ↦ u ⟨(k, idx), rfl⟩
      have hφ : Measurable φ :=
        (measurable_sppmRunPrefix q prob zBar₀ hα0.le hα1.le hlam I hn k).fst.comp
          (Measurable.of_eval fun m ↦ (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
            measurable_pi_apply _).prodMk (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
              measurable_pi_apply _))
      have hZk_eq : Z k = φ ∘ (fun ω (p : S true) ↦
          Sum.elim (Function.uncurry (ξ_pss p.1.1)) (Function.uncurry (ξ_rge p.1.1)) p.1.2 ω) := by
        ext ω; simp only [Function.comp_apply, Z, sppmRun_eq_prefix, φ]; rfl
      have hWk_eq : (fun ω (idx : Fin n × ℕ ⊕ Fin n × Fin q) ↦
            Sum.elim (Function.uncurry (ξ_pss k)) (Function.uncurry (ξ_rge k)) idx ω) =
          ψ ∘ (fun ω (p : S false) ↦ Sum.elim
            (Function.uncurry (ξ_pss p.1.1)) (Function.uncurry (ξ_rge p.1.1)) p.1.2 ω) := rfl
      rw [hZk_eq, hWk_eq]; exact hfin.comp hφ (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hgood_eq : Good k = {ω |
        let out := pbOutput prob lam (Z k ω)
          (sppmStepCandidates prob (Z k ω) α lam I (fun j m ↦ ξ_pss k j m ω))
          (fun j i ↦ ξ_rge k j i ω) hn
        prob.compositeObj out.2 - prob.globalMinVal -
          (1 / (2 * lam)) * ‖prob.globalMin - Z k ω‖ ^ 2 +
          (1 + lam * prob.μ) / (lam * (4 + lam * prob.μ)) * ‖prob.globalMin - out.1‖ ^ 2 ≤
        12 * τ + 57 * prob.condNum * τ} := by
      ext ω; simp only [Good, Z, W, sppmRun_succ, δ, Set.mem_ofPred_eq]
    rw [hgood_eq]
    exact sppm_single_iter_bound_random_of_stepsize prob (hrun k).fst hZk_mem hα0 hα1 hlam hn hq
      hM hI hκ htau_step hq_bound (hξ_pss_meas k) (hξ_rge_meas k) (hξ_pss_law k) (hξ_rge_law k)
      hstep_indep hindep_ZW (hint_F1 k hk_lt) (hτ_bound k hk_lt)
  have hbad_union :
      P₀.real (⋃ k ∈ Finset.range K, (Good k)ᶜ) ≤ 2 * (K : ℝ) * Real.exp (-(n : ℝ) / 72) := by
    have hbad_each : ∀ k ∈ Finset.range K, P₀.real (Good k)ᶜ ≤ 2 * Real.exp (-(n : ℝ) / 72) := by
      intro k hk
      simp only [Measure.real, measure_compl (hGood_meas k) (measure_ne_top P₀ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
      have h := hGood_prob k hk; simp only [Measure.real] at h; linarith
    calc P₀.real (⋃ k ∈ Finset.range K, (Good k)ᶜ)
        ≤ ∑ k ∈ Finset.range K, P₀.real (Good k)ᶜ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range K, 2 * Real.exp (-(n : ℝ) / 72) := Finset.sum_le_sum hbad_each
      _ = 2 * (K : ℝ) * Real.exp (-(n : ℝ) / 72) := by simp; ring
  have hall_good_prob :
      1 - 2 * (K : ℝ) * Real.exp (-(n : ℝ) / 72) ≤ P₀.real (⋂ k ∈ Finset.range K, Good k) := by
    have hinter_meas : MeasurableSet (⋂ k ∈ Finset.range K, Good k) :=
      Finset.measurableSet_biInter (Finset.range K) fun k _ ↦ hGood_meas k
    have hcompl_eq : (⋂ k ∈ Finset.range K, Good k)ᶜ = ⋃ k ∈ Finset.range K, (Good k)ᶜ := by
      ext ω; simp
    have hcomp_prob : P₀.real (⋃ k ∈ Finset.range K, (Good k)ᶜ) =
        1 - P₀.real (⋂ k ∈ Finset.range K, Good k) := by
      rw [← hcompl_eq]
      simp only [Measure.real, measure_compl hinter_meas (measure_ne_top P₀ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    linarith
  refine hall_good_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hall_k : ∀ k ∈ Finset.range K, ω ∈ Good k := by simpa [Set.mem_iInter] using hω
  let a : ℕ → ℝ := fun m ↦ prob.compositeObj (W (m + 1) ω) - prob.globalMinVal
  let b : ℕ → ℝ := fun m ↦ (1 / (2 * lam)) * ‖prob.globalMin - Z m ω‖ ^ 2
  let θ : ℝ := (2 + 2 * lam * prob.μ) / (4 + lam * prob.μ)
  have hμ_pos := prob.mu_pos; have h4μ_pos : 0 < 4 + lam * prob.μ := by positivity
  have hθ_ge : (8 / 7 : ℝ) ≤ θ := by rw [div_le_div_iff₀ (by norm_num) h4μ_pos]; linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_ge
  have hcoeff_eq : ∀ m : ℕ, θ * b (m + 1) =
      (1 + lam * prob.μ) / (lam * (4 + lam * prob.μ)) * ‖prob.globalMin - Z (m + 1) ω‖ ^ 2 :=
    fun m ↦ by dsimp only [θ, b]; field_simp
  have hrecur : ∀ m ∈ Finset.range K, θ ^ m * a m ≤
      (θ ^ m * b m - θ ^ (m + 1) * b (m + 1)) + θ ^ m * δ := fun m hm ↦ by
    have hgm := hall_k m hm; dsimp only [Good, Set.mem_ofPred_eq] at hgm
    have hstep : a m ≤ b m - θ * b (m + 1) + δ := by dsimp only [a, b]; linarith [hcoeff_eq m]
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hθ_pos.le m)
    have hmul_eq : θ ^ m * (b m - θ * b (m + 1) + δ) =
        (θ ^ m * b m - θ ^ (m + 1) * b (m + 1)) + θ ^ m * δ := by rw [pow_succ]; ring
    linarith [hmul, hmul_eq]
  have htele : ∑ m ∈ Finset.range K, (θ ^ m * b m - θ ^ (m + 1) * b (m + 1)) =
      b 0 - θ ^ K * b K := by
    simpa [pow_zero, one_mul] using Finset.sum_range_sub' (fun m ↦ θ ^ m * b m) K
  have hsum_le : ∑ m ∈ Finset.range K, θ ^ m * a m ≤ b 0 + (∑ m ∈ Finset.range K, θ ^ m) * δ := by
    calc ∑ m ∈ Finset.range K, θ ^ m * a m
        ≤ ∑ m ∈ Finset.range K, ((θ ^ m * b m - θ ^ (m + 1) * b (m + 1)) + θ ^ m * δ) :=
            Finset.sum_le_sum hrecur
      _ = (b 0 - θ ^ K * b K) + (∑ m ∈ Finset.range K, θ ^ m) * δ := by
            rw [Finset.sum_add_distrib, htele, Finset.sum_mul]
      _ ≤ b 0 + (∑ m ∈ Finset.range K, θ ^ m) * δ := by
            have : 0 ≤ θ ^ K * b K := by dsimp only [b]; positivity
            linarith
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 K)
    (fun k ↦ prob.compositeObj (W k ω) - prob.globalMinVal) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  refine Set.mem_ofPred_eq.mpr ⟨k₀, hk₀_mem, ?_⟩
  set a_min : ℝ := prob.compositeObj (W k₀ ω) - prob.globalMinVal
  have hsum_ge : (∑ m ∈ Finset.range K, θ ^ m) * a_min ≤ ∑ m ∈ Finset.range K, θ ^ m * a m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (hk₀_min (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩))
      (pow_nonneg hθ_pos.le m)
  have hgeom_ge : 7 * ((8 / 7 : ℝ) ^ K - 1) ≤ ∑ m ∈ Finset.range K, θ ^ m := by
    rw [← show ∑ m ∈ Finset.range K, (8 / 7 : ℝ) ^ m = 7 * ((8 / 7 : ℝ) ^ K - 1) by
      rw [geom_sum_eq (by norm_num : (8 / 7 : ℝ) ≠ 1)]; ring]
    exact Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by norm_num) hθ_ge m
  have hpow87_gt : (1 : ℝ) < (8 / 7 : ℝ) ^ K := one_lt_pow₀ (by norm_num) (by omega)
  have hgeom_pos : 0 < 7 * ((8 / 7 : ℝ) ^ K - 1) := by linarith
  have hSθ_pos : 0 < ∑ m ∈ Finset.range K, θ ^ m := lt_of_lt_of_le hgeom_pos hgeom_ge
  have hb0_eq : b 0 = ‖zBar₀ - prob.globalMin‖ ^ 2 / (2 * lam) := by
    dsimp only [b, Z]; rw [sppmRun_zero, norm_sub_rev]; ring
  have hdiv_le : b 0 / (∑ m ∈ Finset.range K, θ ^ m) ≤
      ‖zBar₀ - prob.globalMin‖ ^ 2 / (14 * lam * ((8 / 7 : ℝ) ^ K - 1)) :=
    (div_le_div_of_nonneg_left (by rw [hb0_eq]; positivity) hgeom_pos hgeom_ge).trans_eq
      (by rw [hb0_eq]; field_simp; ring)
  have hamin_div : a_min ≤ b 0 / (∑ m ∈ Finset.range K, θ ^ m) + δ :=
    (mul_le_mul_iff_of_pos_left hSθ_pos).mp
      (by rw [mul_add, mul_div_cancel₀ _ hSθ_pos.ne']; linarith)
  dsimp only [δ, a_min, W] at hamin_div; rw [sppmIterateW_def]; linarith

/-- Explicit logarithmic outer-iteration and sample-group parameter bounds. -/
theorem sppm_explicit_parameter_bounds {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    {lam ε p : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    {K n : ℕ}
    (hK_bound : Nat.ceil (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) /
      Real.log (8 / 7)) + 1 ≤ K)
    (hn_bound : Nat.ceil (72 * Real.log (2 * (K : ℝ) / p)) + 1 ≤ n) :
    1 ≤ K ∧ 1 ≤ n ∧
    ‖zBar₀ - prob.globalMin‖ ^ 2 / (14 * lam * ((8 / 7 : ℝ) ^ K - 1)) ≤ ε / 2 ∧
    1 - p ≤ 1 - 2 * (K : ℝ) * Real.exp (-(n : ℝ) / 72) := by
  have hK1 : 1 ≤ K := by omega
  have hn1 : 1 ≤ n := by omega
  refine ⟨hK1, hn1, ?_, ?_⟩
  · let R : ℝ := ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    have hlog87 : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
    have hceil_lt : Real.log (1 + R) / Real.log (8 / 7) < (K : ℝ) := by
      have h1 : (Nat.ceil (Real.log (1 + R) / Real.log (8 / 7)) : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast hK_bound
      linarith [Nat.le_ceil (Real.log (1 + R) / Real.log (8 / 7))]
    have hexp_lt : 1 + R < (8 / 7 : ℝ) ^ K := by
      have hlog_lt : Real.log (1 + R) < Real.log ((8 / 7 : ℝ) ^ K) := by
        rw [Real.log_pow]; exact (div_lt_iff₀ hlog87).mp hceil_lt
      have h := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_log (by linarith), Real.exp_log (by positivity)] at h
    have hdenom_pos : 0 < (8 / 7 : ℝ) ^ K - 1 := by linarith
    calc ‖zBar₀ - prob.globalMin‖ ^ 2 / (14 * lam * ((8 / 7 : ℝ) ^ K - 1))
        = (ε / 2) * (R / ((8 / 7 : ℝ) ^ K - 1)) := by dsimp only [R]; field_simp; ring
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hdenom_pos).mpr (by linarith))
            (by positivity)
      _ = ε / 2 := mul_one _
  · have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hn_gt : 72 * Real.log (2 * (K : ℝ) / p) < (n : ℝ) := by
      have h1 : (Nat.ceil (72 * Real.log (2 * (K : ℝ) / p)) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hn_bound
      linarith [Nat.le_ceil (72 * Real.log (2 * (K : ℝ) / p))]
    have hneg_lt : -(n : ℝ) / 72 < Real.log (p / (2 * (K : ℝ))) := by
      rw [show p / (2 * (K : ℝ)) = (2 * (K : ℝ) / p)⁻¹ by field_simp, Real.log_inv]; linarith
    have hexp_lt : Real.exp (-(n : ℝ) / 72) < p / (2 * (K : ℝ)) := by
      have h := Real.exp_lt_exp.mpr hneg_lt; rwa [Real.exp_log (by positivity)] at h
    have hmul_lt := mul_lt_mul_of_pos_left hexp_lt (by positivity : (0 : ℝ) < 2 * (K : ℝ))
    rw [mul_div_cancel₀ _ (by positivity : (2 * (K : ℝ)) ≠ 0)] at hmul_lt; linarith

/-- Repaired high-probability convergence theorem (Theorem 6.2), decoupled in `(M, I)`. -/
theorem sppm_high_prob_convergence {d K n q I : ℕ} {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (prob : CompositeObjective d Ω) {zBar₀ : EuclideanSpace ℝ (Fin d)} (hzBar₀ : zBar₀ ∈ prob.domH)
    {α lam ε p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 ≤ q) {M : ℕ} (hM : 1 ≤ M) (hI : 1 ≤ I)
    (hlam_mu : 3 ≤ lam * prob.μ) (hκ : 1 ≤ prob.condNum)
    (htau_step : pssStepsizeCond M lam prob.L α)
    {τ : ℝ} (hq_bound : 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ))
    (hτ_eps : 12 * τ + 57 * prob.condNum * τ ≤ ε / 2)
    (hK_bound : Nat.ceil (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) /
      Real.log (8 / 7)) + 1 ≤ K)
    (hn_bound : Nat.ceil (72 * Real.log (2 * (K : ℝ) / p)) + 1 ≤ n)
    {ξ_pss : ℕ → Fin n → ℕ → Ω₀ → Ω} {ξ_rge : ℕ → Fin n → Fin q → Ω₀ → Ω}
    (hξ_pss_meas : ∀ k j i, Measurable (ξ_pss k j i))
    (hξ_rge_meas : ∀ k j i, Measurable (ξ_rge k j i))
    (hξ_pss_law : ∀ k j i, P₀.map (ξ_pss k j i) = prob.P)
    (hξ_rge_law : ∀ k j i, P₀.map (ξ_rge k j i) = prob.P)
    (hξ_indep : iIndepFun (fun idx : ℕ × (Fin n × ℕ ⊕ Fin n × Fin q) ↦
      Sum.elim (Function.uncurry (ξ_pss idx.1)) (Function.uncurry (ξ_rge idx.1)) idx.2) P₀)
    (hint_F1 : ∀ k < K, ∀ z ∈ prob.domH, ∀ j : Fin n,
      Integrable (fun r : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F r.1 r.2)
        ((P₀.map (fun ω ↦ pssIterateX prob z α lam (fun m ↦ ξ_pss k j m ω) 1)).prod prob.P))
    (hτ_bound : ∀ k < K, ∀ z ∈ prob.domH, ∀ j : Fin n,
      8 * ppmTolM prob α lam M I +
        4 * max 0 (ppmGradIterateCov prob z α lam I (fun m ↦ ξ_pss k j m) P₀) ≤ τ) :
    1 - p ≤
      P₀.real {ω | ∃ k ∈ Finset.Icc 1 K,
        prob.compositeObj (sppmIterateW prob zBar₀ α lam I
          (fun m j i ↦ ξ_pss m j i ω) (fun m j i ↦ ξ_rge m j i ω)
          (Nat.le_trans (Nat.le_add_left 1 _) hn_bound) k) -
          prob.globalMinVal ≤ ε} := by
  obtain ⟨hK1, hn1, houter_le, hprob_ge⟩ :=
    sppm_explicit_parameter_bounds prob zBar₀ hlam hε hp0 hp1 hK_bound hn_bound
  have hmulti := sppm_multi_iter_bound prob hzBar₀ hα0 hα1 hlam hK1 hn1 hq hM hI hlam_mu hκ
    htau_step hq_bound hξ_pss_meas hξ_rge_meas hξ_pss_law hξ_rge_law hξ_indep hint_F1 hτ_bound
  refine (hprob_ge.trans hmulti).trans (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨k, hk, hle⟩ := Set.mem_ofPred_eq.mp hω
  exact Set.mem_ofPred_eq.mpr ⟨k, hk, by linarith⟩

/-- Best outer iterate `\bar{w} \in \{\bar{w}_1, \dots, \bar{w}_K\}` minimizing
`\phi(\bar{w}_k)` over `k \in \{1, \dots, K\}`. -/
noncomputable def sppmBestIterateW {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) {n q : ℕ} (I K : ℕ)
    (ξ_pss : ℕ → Fin n → ℕ → Ω) (ξ_rge : ℕ → Fin n → Fin q → Ω)
    (hn : 1 ≤ n) (hK : 1 ≤ K) : EuclideanSpace ℝ (Fin d) :=
  sppmIterateW prob zBar₀ α lam I ξ_pss ξ_rge hn
    (Finset.exists_min_image (Finset.Icc 1 K)
      (fun k ↦ prob.compositeObj (sppmIterateW prob zBar₀ α lam I ξ_pss ξ_rge hn k))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).choose

/-- The selected best outer iterate `sppmBestIterateW` lies in `prob.domH`. -/
theorem sppmBestIterateW_mem {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {zBar₀ : EuclideanSpace ℝ (Fin d)} (hzBar₀ : zBar₀ ∈ prob.domH)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) {n q : ℕ} (I K : ℕ)
    (ξ_pss : ℕ → Fin n → ℕ → Ω) (ξ_rge : ℕ → Fin n → Fin q → Ω)
    (hn : 1 ≤ n) (hK : 1 ≤ K) :
    sppmBestIterateW prob zBar₀ α lam I K ξ_pss ξ_rge hn hK ∈ prob.domH := by
  unfold sppmBestIterateW; rw [sppmIterateW_def]
  exact (sppmRun_mem prob hzBar₀ hα0 hα1 hlam I ξ_pss ξ_rge hn _).2

/-- The objective value at `sppmBestIterateW` is at most `t` iff some outer iterate `\bar{w}_k`
(`1 \le k \le K`) attains objective value at most `t`. -/
theorem sppmBestIterateW_le_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) {n q : ℕ} (I K : ℕ)
    (ξ_pss : ℕ → Fin n → ℕ → Ω) (ξ_rge : ℕ → Fin n → Fin q → Ω)
    (hn : 1 ≤ n) (hK : 1 ≤ K) (t : ℝ) :
    prob.compositeObj (sppmBestIterateW prob zBar₀ α lam I K ξ_pss ξ_rge hn hK) ≤ t ↔
      ∃ k ∈ Finset.Icc 1 K,
        prob.compositeObj (sppmIterateW prob zBar₀ α lam I ξ_pss ξ_rge hn k) ≤ t := by
  unfold sppmBestIterateW
  have hspec := (Finset.exists_min_image (Finset.Icc 1 K)
    (fun k ↦ prob.compositeObj (sppmIterateW prob zBar₀ α lam I ξ_pss ξ_rge hn k))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).choose_spec
  exact ⟨fun hle ↦ ⟨_, hspec.1, hle⟩, fun ⟨k, hk, hkt⟩ ↦ (hspec.2 k hk).trans hkt⟩

end Convergence

/-! ### Oracle and Sample Complexity -/

section SampleComplexity

private lemma le_ceil_add_one (x : ℝ) : x ≤ (Nat.ceil x : ℝ) + 1 := by linarith [Nat.le_ceil x]

private lemma ceil_add_one_le {x : ℝ} (hx : 0 ≤ x) : (Nat.ceil x : ℝ) + 1 ≤ x + 2 := by
  linarith [Nat.ceil_lt_add_one hx]

/-- Total number of `PSS` calls across `K` outer iterations. -/
@[expose] def sppmPssCalls (n K : ℕ) : ℕ := n * K

/-- Total number of `PB` calls across `K` outer iterations. -/
@[expose] def sppmPbCalls (K : ℕ) : ℕ := K

/-- Total stochastic gradient samples across `K` outer iterations:
`n * K * (I + 1) + K * (n * q)`. -/
@[expose] def sppmSampleCount (n q I K : ℕ) : ℕ :=
  sppmPssCalls n K * (I + 1) + sppmPbCalls K * (n * q)

/-- Closed-form expansion of total stochastic gradient samples as `n * K * (I + 1 + q)`. -/
theorem sppmSampleCount_eq (n q I K : ℕ) :
    sppmSampleCount n q I K = n * K * (I + 1 + q) := by
  unfold sppmSampleCount sppmPssCalls sppmPbCalls; ring

/-- Algebraic RGE batch bound in terms of `I` when `8 \lambda \sigma^2 / I \le \tau` and
`q = \lceil 18(1 + \lambda\mu)\sigma^2 / (\lambda L^2 \tau) \rceil + 1`. -/
theorem sppm_rgeBatch_le_of_var_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    {I q n K : ℕ} (hI : 1 ≤ I)
    (hτ_var : 8 * lam * prob.σ ^ 2 / (I : ℝ) ≤ τ)
    (hq_def : q = Nat.ceil (18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ)) + 1) :
    1 ≤ q ∧
    18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ) ∧
    (q : ℝ) ≤ 9 * (1 + lam * prob.μ) / (4 * lam ^ 2 * prob.L ^ 2) * (I : ℝ) + 2 ∧
    (sppmSampleCount n q I K : ℝ) ≤
      (n : ℝ) * (K : ℝ) *
        ((1 + 9 * (1 + lam * prob.μ) / (4 * lam ^ 2 * prob.L ^ 2)) * (I : ℝ) + 3) ∧
    (lam * prob.μ = 3 → (q : ℝ) ≤ (I : ℝ) / prob.condNum ^ 2 + 2) := by
  have hμ_pos := prob.mu_pos; have hL_pos := prob.L_pos; have hσ_nn := prob.sigma_nonneg
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  let R : ℝ := 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ)
  have hq_cast : (q : ℝ) = (Nat.ceil R : ℝ) + 1 := by rw [hq_def]; push_cast; rfl
  have hR_le_q : R ≤ (q : ℝ) := by rw [hq_cast]; exact le_ceil_add_one R
  have hq_le_R2 : (q : ℝ) ≤ R + 2 := by
    rw [hq_cast]; exact ceil_add_one_le (by dsimp only [R]; positivity)
  have hvar_mul : 8 * lam * prob.σ ^ 2 ≤ τ * (I : ℝ) := (div_le_iff₀ hI_pos).mp hτ_var
  have hR_le_I : R ≤ 9 * (1 + lam * prob.μ) / (4 * lam ^ 2 * prob.L ^ 2) * (I : ℝ) := by
    dsimp only [R]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 18 * (1 + lam * prob.μ) * prob.σ ^ 2 * (4 * lam ^ 2 * prob.L ^ 2)
        = (9 * (1 + lam * prob.μ) * lam * prob.L ^ 2) * (8 * lam * prob.σ ^ 2) := by ring
      _ ≤ (9 * (1 + lam * prob.μ) * lam * prob.L ^ 2) * (τ * (I : ℝ)) :=
          mul_le_mul_of_nonneg_left hvar_mul (by positivity)
      _ = 9 * (1 + lam * prob.μ) * (I : ℝ) * (lam * prob.L ^ 2 * τ) := by ring
  have hq_bound_I : (q : ℝ) ≤ 9 * (1 + lam * prob.μ) / (4 * lam ^ 2 * prob.L ^ 2) * (I : ℝ) + 2 :=
    by linarith
  refine ⟨by omega, hR_le_q, hq_bound_I, ?_, ?_⟩
  · rw [show (sppmSampleCount n q I K : ℝ) = (n : ℝ) * (K : ℝ) * ((I : ℝ) + 1 + (q : ℝ)) by
      rw [sppmSampleCount_eq]; push_cast; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro hlam3
    have hlam_eq : lam = 3 / prob.μ := by rw [eq_div_iff hμ_pos.ne']; exact hlam3
    have hcoeff : 9 * (1 + lam * prob.μ) / (4 * lam ^ 2 * prob.L ^ 2) * (I : ℝ) =
        (I : ℝ) / prob.condNum ^ 2 := by
      rw [CompositeObjective.condNum_def, hlam3, hlam_eq]; field_simp; ring
    rwa [← hcoeff]

/-- Explicit precision threshold `\tau = \varepsilon / (2(12 + 57\kappa))`. -/
@[expose] noncomputable def sppmParamTau {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (ε : ℝ) : ℝ :=
  ε / (2 * (12 + 57 * prob.condNum))

/-- Explicit decoupled stepsize parameter `M = \lceil 32 \lambda \sigma^2 / \tau \rceil + 1`. -/
@[expose] noncomputable def sppmParamM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam ε : ℝ) : ℕ :=
  Nat.ceil (32 * lam * prob.σ ^ 2 / sppmParamTau prob ε) + 1

/-- Explicit PSS extrapolation parameter `\alpha = \frac{M/2 + \lambda L}{1 + M/2 + \lambda L}`. -/
@[expose] noncomputable def sppmParamAlpha {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam ε : ℝ) : ℝ :=
  ((sppmParamM prob lam ε : ℝ) / 2 + lam * prob.L) /
    (1 + (sppmParamM prob lam ε : ℝ) / 2 + lam * prob.L)

/-- Explicit PSS inner iteration count
`I = \lceil (1 + M/2 + \lambda L) \log(\max(1, 32(\sigma D + L D^2 / 2)/\tau)) \rceil + 1`. -/
@[expose] noncomputable def sppmParamI {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam ε : ℝ) : ℕ :=
  Nat.ceil ((1 + (sppmParamM prob lam ε : ℝ) / 2 + lam * prob.L) *
    Real.log (max 1 (32 * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) /
      sppmParamTau prob ε))) + 1

/-- Explicit outer iteration count
`K = \lceil \log(1 + \|\bar{z}_0 - x_*\|^2 / (7\lambda\varepsilon)) / \log(8/7) \rceil + 1`. -/
@[expose] noncomputable def sppmParamK {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    (lam ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) /
    Real.log (8 / 7)) + 1

/-- The explicit outer iteration count `sppmParamK` is at least `1`. -/
theorem one_le_sppmParamK {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d)) (lam ε : ℝ) :
    1 ≤ sppmParamK prob zBar₀ lam ε := by unfold sppmParamK; exact Nat.le_add_left 1 _

/-- Explicit candidate repetition count `n = \lceil 72 \log(2K / p) \rceil + 1`. -/
@[expose] noncomputable def sppmParamN {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    (lam ε p : ℝ) : ℕ :=
  Nat.ceil (72 * Real.log (2 * (sppmParamK prob zBar₀ lam ε : ℝ) / p)) + 1

/-- The explicit candidate repetition count `sppmParamN` is at least `1`. -/
theorem one_le_sppmParamN {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d)) (lam ε p : ℝ) :
    1 ≤ sppmParamN prob zBar₀ lam ε p := by unfold sppmParamN; exact Nat.le_add_left 1 _

/-- Explicit RGE batch size
`q = \lceil 18(1 + \lambda\mu)\sigma^2 / (\lambda L^2 \tau) \rceil + 1`. -/
@[expose] noncomputable def sppmParamQ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam ε : ℝ) : ℕ :=
  Nat.ceil (18 * (1 + lam * prob.μ) * prob.σ ^ 2 /
    (lam * prob.L ^ 2 * sppmParamTau prob ε)) + 1

private lemma sppmParamN_le_via_K {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    {lam ε p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (sppmParamN prob zBar₀ lam ε p : ℝ) ≤
      72 * Real.log (2 * (sppmParamK prob zBar₀ lam ε : ℝ) / p) + 2 := by
  have hK_ge1 : (1 : ℝ) ≤ (sppmParamK prob zBar₀ lam ε : ℝ) := by
    exact_mod_cast one_le_sppmParamK prob zBar₀ lam ε
  have harg_gt1 : 1 < 2 * (sppmParamK prob zBar₀ lam ε : ℝ) / p := by rw [one_lt_div hp0]; linarith
  unfold sppmParamN; push_cast
  exact ceil_add_one_le (mul_nonneg (by norm_num) (Real.log_pos harg_gt1).le)

/-- Complete parameter validity and complexity bounds for `sppmParamTau`–`sppmParamQ`. -/
theorem sppm_decoupled_parameter_bounds {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    {lam ε p : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 1 ≤ prob.condNum) :
    let τ := sppmParamTau prob ε
    let M := sppmParamM prob lam ε
    let α := sppmParamAlpha prob lam ε
    let I := sppmParamI prob lam ε
    let K := sppmParamK prob zBar₀ lam ε
    let n := sppmParamN prob zBar₀ lam ε p
    let q := sppmParamQ prob lam ε
    0 < τ ∧
    12 * τ + 57 * prob.condNum * τ = ε / 2 ∧
    1 ≤ M ∧
    0 < α ∧ α < 1 ∧
    pssStepsizeCond M lam prob.L α ∧
    1 ≤ I ∧
    8 * ppmTolM prob α lam M I ≤ τ / 2 ∧
    1 ≤ q ∧
    18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ) ∧
    1 ≤ K ∧
    1 ≤ n ∧
    ‖zBar₀ - prob.globalMin‖ ^ 2 / (14 * lam * ((8 / 7 : ℝ) ^ K - 1)) ≤ ε / 2 ∧
    1 - p ≤ 1 - 2 * (K : ℝ) * Real.exp (-(n : ℝ) / 72) ∧
    (K : ℝ) ≤
      Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2 ∧
    (n : ℝ) ≤
      72 * Real.log
        (2 * (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2) /
          p) + 2 ∧
    (I : ℝ) ≤
      (2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε) *
        Real.log
          (max 1 (4416 * prob.condNum * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) / ε)) + 2 ∧
    (q : ℝ) ≤
      2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) + 2 ∧
    (sppmSampleCount n q I K : ℝ) ≤
      (72 * Real.log
          (2 * (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) +
            2) / p) + 2) *
        (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2) *
        ((2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε) *
          Real.log
            (max 1 (4416 * prob.condNum * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) / ε)) +
          2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) + 5) := by
  intro τ M α I K n q
  have hμ_pos := prob.mu_pos; have hL_pos := prob.L_pos
  have hσ_nn := prob.sigma_nonneg; have hD_pos := prob.D_pos
  have hτ_pos : 0 < τ := div_pos hε (by linarith)
  have hτ_eq : 12 * τ + 57 * prob.condNum * τ = ε / 2 := by dsimp only [τ, sppmParamTau]; field_simp
  have hM1 : 1 ≤ M := by dsimp only [M, sppmParamM]; exact Nat.le_add_left 1 _
  let A : ℝ := (M : ℝ) / 2 + lam * prob.L
  have hα_eq : α = A / (1 + A) := by
    dsimp only [α, sppmParamAlpha, A]; rw [add_assoc 1 ((M : ℝ) / 2) (lam * prob.L)]
  have hα0 : 0 < α := by rw [hα_eq]; positivity
  have hα1 : α < 1 := by rw [hα_eq, div_lt_one (by positivity)]; linarith
  have htau_step : pssStepsizeCond M lam prob.L α := by
    rw [pssStepsizeCond_iff]; dsimp only [α, sppmParamAlpha]; exact le_rfl
  have hI1 : 1 ≤ I := by dsimp only [I, sppmParamI]; exact Nat.le_add_left 1 _
  let C : ℝ := prob.σ * prob.D + prob.L * prob.D ^ 2 / 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have htol_le : 8 * ppmTolM prob α lam M I ≤ τ / 2 := by
    rw [ppmTolM_def]
    have hM_ge : 32 * lam * prob.σ ^ 2 / τ ≤ (M : ℝ) := by
      dsimp only [M, sppmParamM]; push_cast; exact le_ceil_add_one _
    have hvar_le : 8 * lam * prob.σ ^ 2 / (M : ℝ) ≤ τ / 4 := by
      have h1 : 32 * lam * prob.σ ^ 2 ≤ (M : ℝ) * τ := (div_le_iff₀ hτ_pos).mp hM_ge
      rw [div_le_iff₀ (by positivity)]; linarith
    have hI_ge : (1 + A) * Real.log (max 1 (32 * C / τ)) ≤ (I : ℝ) := by
      rw [show 1 + A = 1 + (M : ℝ) / 2 + lam * prob.L by dsimp only [A]; ring]
      dsimp only [I, sppmParamI, M, τ, C]; push_cast; exact le_ceil_add_one _
    have hexp_arg : (I : ℝ) * (α - 1) ≤ Real.log ((max 1 (32 * C / τ))⁻¹) := by
      rw [Real.log_inv]
      have h1 : Real.log (max 1 (32 * C / τ)) ≤ (I : ℝ) / (1 + A) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [show (I : ℝ) * (α - 1) = -((I : ℝ) / (1 + A)) by
        rw [hα_eq]; field_simp [show (1 : ℝ) + A ≠ 0 by positivity]; ring]
      linarith
    have hpow_inv : α ^ I ≤ τ / (32 * C) :=
      (((pow_le_pow_left₀ hα0.le (by linarith [Real.add_one_le_exp (α - 1)]) I).trans_eq
        (Real.exp_nat_mul (α - 1) I).symm).trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq
        (Real.exp_log (inv_pos.mpr (by positivity))))).trans
        ((inv_anti₀ (by positivity : 0 < 32 * C / τ) (le_max_right 1 _)).trans_eq (by field_simp))
    have hexp_term : 8 * (α ^ I * C) ≤ τ / 4 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_inv hC_pos.le)
        (by norm_num)).trans_eq (by field_simp; ring)
    have htol_sum : 8 * (α ^ I * C + lam * prob.σ ^ 2 / (M : ℝ)) =
        8 * (α ^ I * C) + 8 * lam * prob.σ ^ 2 / (M : ℝ) := by ring
    change 8 * (α ^ I * C + lam * prob.σ ^ 2 / (M : ℝ)) ≤ τ / 2
    linarith [htol_sum]
  have hq1 : 1 ≤ q := by dsimp only [q, sppmParamQ]; exact Nat.le_add_left 1 _
  have hq_ge : 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ) := by
    dsimp only [q, sppmParamQ]; push_cast; exact le_ceil_add_one _
  obtain ⟨hK1, hn1, houter_le, hprob_ge⟩ :=
    sppm_explicit_parameter_bounds prob zBar₀ hlam hε hp0 hp1 (K := K) (n := n) le_rfl le_rfl
  let K_ub := Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2
  have hK_le : (K : ℝ) ≤ K_ub := by
    have harg_nn : 0 ≤ Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) /
        Real.log (8 / 7) :=
      div_nonneg (Real.log_nonneg (by
        linarith [show (0 : ℝ) ≤ ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε) by positivity]))
        (Real.log_pos (by norm_num)).le
    dsimp only [K, sppmParamK, K_ub]; push_cast; exact ceil_add_one_le harg_nn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hn_le : (n : ℝ) ≤ 72 * Real.log (2 * K_ub / p) + 2 := by
    linarith [sppmParamN_le_via_K prob zBar₀ (lam := lam) (ε := ε) hp0 hp1,
      Real.log_le_log (by positivity) (show 2 * (K : ℝ) / p ≤ 2 * K_ub / p by gcongr)]
  have hinvτ : 1 / τ ≤ 138 * prob.condNum / ε := by
    dsimp only [τ, sppmParamTau]; rw [one_div_div]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hdivτ (c : ℝ) (hc : 0 ≤ c) : c / τ ≤ 138 * prob.condNum * c / ε :=
    ((mul_le_mul_of_nonneg_left hinvτ hc).trans_eq' (by ring)).trans_eq (by ring)
  have hM_ub : (M : ℝ) ≤ 4416 * prob.condNum * lam * prob.σ ^ 2 / ε + 2 := by
    have hceil : (M : ℝ) ≤ 32 * lam * prob.σ ^ 2 / τ + 2 := by
      dsimp only [M, sppmParamM]; push_cast; exact ceil_add_one_le (by positivity)
    have hstep : 32 * lam * prob.σ ^ 2 / τ ≤ 4416 * prob.condNum * lam * prob.σ ^ 2 / ε :=
      (hdivτ (32 * lam * prob.σ ^ 2) (by positivity)).trans_eq (by ring)
    linarith
  have hA_ub : 1 + A ≤ 2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε := by
    have hM_half : (M : ℝ) / 2 ≤ 2208 * prob.condNum * lam * prob.σ ^ 2 / ε + 1 :=
      (div_le_div_of_nonneg_right hM_ub (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    dsimp only [A]; linarith
  have hI_ub : (I : ℝ) ≤ (2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε) *
      Real.log (max 1 (4416 * prob.condNum * C / ε)) + 2 := by
    have hceil : (I : ℝ) ≤ (1 + A) * Real.log (max 1 (32 * C / τ)) + 2 := by
      have harg_nn : 0 ≤ (1 + (M : ℝ) / 2 + lam * prob.L) * Real.log (max 1 (32 * C / τ)) :=
        mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
      rw [show 1 + A = 1 + (M : ℝ) / 2 + lam * prob.L by dsimp only [A]; ring]
      dsimp only [I, sppmParamI]; push_cast; exact ceil_add_one_le harg_nn
    have hlog_I_le : Real.log (max 1 (32 * C / τ)) ≤
        Real.log (max 1 (4416 * prob.condNum * C / ε)) :=
      Real.log_le_log (by positivity) (max_le_max_left 1
        ((hdivτ (32 * C) (by positivity)).trans_eq (by ring)))
    linarith [mul_le_mul hA_ub hlog_I_le (Real.log_nonneg (le_max_left 1 _)) (by positivity)]
  have hq_ub : (q : ℝ) ≤
      2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) + 2 := by
    have hceil : (q : ℝ) ≤ 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) + 2 := by
      dsimp only [q, sppmParamQ]; push_cast; exact ceil_add_one_le (by positivity)
    have hstep : 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤
        2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) := by
      rw [← div_div]
      exact (hdivτ (18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2))
        (by positivity)).trans_eq (by ring)
    linarith
  refine ⟨hτ_pos, hτ_eq, hM1, hα0, hα1, htau_step, hI1, htol_le, hq1, hq_ge,
    hK1, hn1, houter_le, hprob_ge, hK_le, hn_le, hI_ub, hq_ub, ?_⟩
  rw [show (sppmSampleCount n q I K : ℝ) = (n : ℝ) * (K : ℝ) * ((I : ℝ) + 1 + (q : ℝ)) by
    rw [sppmSampleCount_eq]; push_cast; ring]
  have hIq_le : (I : ℝ) + 1 + (q : ℝ) ≤
      (2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε) *
        Real.log (max 1 (4416 * prob.condNum * C / ε)) +
      2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) + 5 := by
    linarith
  exact mul_le_mul (mul_le_mul hn_le hK_le hK_pos.le (by linarith)) hIq_le (by positivity)
    (mul_nonneg (by linarith) (lt_of_lt_of_le hK_pos hK_le).le)

/-- Oracle and stochastic gradient sample-complexity theorem (Theorem 6.3). -/
theorem sppm_sample_complexity {d : ℕ} {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (prob : CompositeObjective d Ω) {zBar₀ : EuclideanSpace ℝ (Fin d)} (hzBar₀ : zBar₀ ∈ prob.domH)
    {lam ε p : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hlam_mu : 3 ≤ lam * prob.μ) (hκ : 1 ≤ prob.condNum)
    {ξ_pss : ℕ → Fin (sppmParamN prob zBar₀ lam ε p) → ℕ → Ω₀ → Ω}
    {ξ_rge : ℕ → Fin (sppmParamN prob zBar₀ lam ε p) → Fin (sppmParamQ prob lam ε) → Ω₀ → Ω}
    (hξ_pss_meas : ∀ k j i, Measurable (ξ_pss k j i))
    (hξ_rge_meas : ∀ k j i, Measurable (ξ_rge k j i))
    (hξ_pss_law : ∀ k j i, P₀.map (ξ_pss k j i) = prob.P)
    (hξ_rge_law : ∀ k j i, P₀.map (ξ_rge k j i) = prob.P)
    (hξ_indep : iIndepFun
      (fun idx : ℕ × (Fin (sppmParamN prob zBar₀ lam ε p) × ℕ ⊕
          Fin (sppmParamN prob zBar₀ lam ε p) × Fin (sppmParamQ prob lam ε)) ↦
        Sum.elim (Function.uncurry (ξ_pss idx.1)) (Function.uncurry (ξ_rge idx.1)) idx.2) P₀)
    (hint_F1 : ∀ k < sppmParamK prob zBar₀ lam ε, ∀ z ∈ prob.domH,
      ∀ j : Fin (sppmParamN prob zBar₀ lam ε p),
      Integrable (fun r : EuclideanSpace ℝ (Fin d) × Ω ↦ prob.F r.1 r.2)
        ((P₀.map (fun ω ↦
          pssIterateX prob z (sppmParamAlpha prob lam ε) lam (fun m ↦ ξ_pss k j m ω) 1)).prod
          prob.P))
    (hcov : ∀ k < sppmParamK prob zBar₀ lam ε, ∀ z ∈ prob.domH,
      ∀ j : Fin (sppmParamN prob zBar₀ lam ε p),
      4 * max 0 (ppmGradIterateCov prob z (sppmParamAlpha prob lam ε) lam
        (sppmParamI prob lam ε) (fun m ↦ ξ_pss k j m) P₀) ≤ sppmParamTau prob ε / 2) :
    let α := sppmParamAlpha prob lam ε
    let I := sppmParamI prob lam ε
    let K := sppmParamK prob zBar₀ lam ε
    let n := sppmParamN prob zBar₀ lam ε p
    let q := sppmParamQ prob lam ε
    let wBar : Ω₀ → EuclideanSpace ℝ (Fin d) := fun ω ↦
      sppmBestIterateW prob zBar₀ α lam I K
        (fun m j i ↦ ξ_pss m j i ω) (fun m j i ↦ ξ_rge m j i ω)
        (one_le_sppmParamN prob zBar₀ lam ε p) (one_le_sppmParamK prob zBar₀ lam ε)
    (∀ ω, wBar ω ∈ prob.domH) ∧
    1 - p ≤ P₀.real {ω | prob.compositeObj (wBar ω) - prob.globalMinVal ≤ ε} ∧
    (sppmPbCalls K : ℝ) ≤
      Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2 ∧
    (sppmPssCalls n K : ℝ) ≤
      (72 * Real.log (2 * (K : ℝ) / p) + 2) *
        (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2) ∧
    (sppmSampleCount n q I K : ℝ) ≤
      (72 * Real.log
          (2 * (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) +
            2) / p) + 2) *
        (Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2) *
        ((2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε) *
          Real.log
            (max 1 (4416 * prob.condNum * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) / ε)) +
          2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) + 5) ∧
    (lam * prob.μ = 3 →
      (sppmSampleCount n q I K : ℝ) ≤
        (72 * Real.log
            (2 * (Real.log (1 + prob.μ * prob.D ^ 2 / (21 * ε)) / Real.log (8 / 7) + 2) / p) +
            2) *
          (Real.log (1 + prob.μ * prob.D ^ 2 / (21 * ε)) / Real.log (8 / 7) + 2) *
          (6629 * max prob.condNum (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) *
            (Real.log
              (max 1 (4416 * prob.condNum * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) / ε)) +
              1))) := by
  intro α I K n q wBar
  obtain ⟨_hτ_pos, hτ_eq, hM1, hα0, hα1, htau_step, hI1, htol_le, hq1, hq_ge,
    hK1, hn1, _houter_le, _hprob_ge, hK_le, _hn_le, _hI_ub, _hq_ub, hsample_le⟩ :=
    sppm_decoupled_parameter_bounds prob zBar₀ hlam hε hp0 hp1 hκ
  have hτ_bound : ∀ k < K, ∀ z ∈ prob.domH, ∀ j : Fin n,
      8 * ppmTolM prob α lam (sppmParamM prob lam ε) I +
        4 * max 0 (ppmGradIterateCov prob z α lam I (fun m ↦ ξ_pss k j m) P₀) ≤
        sppmParamTau prob ε := fun k hk z hz j ↦ by linarith [hcov k hk z hz j]
  have hconv := sppm_high_prob_convergence prob hzBar₀ hα0 hα1 hlam hε hp0 hp1 hq1 hM1 hI1
    hlam_mu hκ htau_step hq_ge hτ_eq.le (le_rfl : K ≤ K) (le_rfl : n ≤ n)
    hξ_pss_meas hξ_rge_meas hξ_pss_law hξ_rge_law hξ_indep hint_F1 hτ_bound
  have hprob_best : 1 - p ≤ P₀.real {ω | prob.compositeObj (wBar ω) - prob.globalMinVal ≤ ε} := by
    refine hconv.trans (measureReal_mono fun ω hω ↦ Set.mem_ofPred_eq.mpr ?_)
    have hω' := Set.mem_ofPred_eq.mp hω
    rw [sub_le_iff_le_add]
    simp_rw [sub_le_iff_le_add] at hω'
    exact (sppmBestIterateW_le_iff prob zBar₀ α lam I K _ _ _ _ (ε + prob.globalMinVal)).mpr hω'
  refine ⟨fun _ ↦ sppmBestIterateW_mem prob hzBar₀ hα0.le hα1.le hlam I K _ _ _ _,
    hprob_best, by unfold sppmPbCalls; exact hK_le, ?_, hsample_le, ?_⟩
  · unfold sppmPssCalls; push_cast
    exact mul_le_mul (sppmParamN_le_via_K prob zBar₀ hp0 hp1) hK_le (by positivity)
      ((Nat.cast_nonneg n).trans (sppmParamN_le_via_K prob zBar₀ hp0 hp1))
  · intro hlam3
    have hμ_pos := prob.mu_pos; have hL_pos := prob.L_pos
    have hσ_nn := prob.sigma_nonneg; have hD_pos := prob.D_pos
    have hlam_eq : lam = 3 / prob.μ := by rw [eq_div_iff hμ_pos.ne']; exact hlam3
    have hdist_sq : ‖zBar₀ - prob.globalMin‖ ^ 2 ≤ prob.D ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hD_pos.le]
                       exact prob.domH_diam zBar₀ hzBar₀ prob.globalMin prob.globalMin_mem)
    have hlog87 : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
    let K_ub := Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) / Real.log (8 / 7) + 2
    let K_lam := Real.log (1 + prob.μ * prob.D ^ 2 / (21 * ε)) / Real.log (8 / 7) + 2
    have hK_ub_ge2 : 2 ≤ K_ub := by
      have hdiv_nn : 0 ≤ Real.log (1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε)) /
          Real.log (8 / 7) :=
        div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hlog87.le
      dsimp only [K_ub]; linarith
    have hK_ub_pos : 0 < K_ub := by linarith
    have hK_ub_le : K_ub ≤ K_lam := by
      have harg_le : 1 + ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε) ≤
          1 + prob.μ * prob.D ^ 2 / (21 * ε) := by
        rw [show ‖zBar₀ - prob.globalMin‖ ^ 2 / (7 * lam * ε) =
          prob.μ * ‖zBar₀ - prob.globalMin‖ ^ 2 / (21 * ε) by rw [hlam_eq]; field_simp; ring]
        gcongr
      dsimp only [K_ub, K_lam]
      linarith [div_le_div_of_nonneg_right (Real.log_le_log (by positivity) harg_le) hlog87.le]
    have hn_ub_pos : 0 < 72 * Real.log (2 * K_ub / p) + 2 := by
      have : 1 < 2 * K_ub / p := by rw [one_lt_div hp0]; linarith
      linarith [Real.log_pos this]
    have hlog_K_le : Real.log (2 * K_ub / p) ≤ Real.log (2 * K_lam / p) :=
      Real.log_le_log (by positivity) (by gcongr)
    have houter_prod :
        (72 * Real.log (2 * K_ub / p) + 2) * K_ub ≤ (72 * Real.log (2 * K_lam / p) + 2) * K_lam :=
      mul_le_mul (by linarith) hK_ub_le hK_ub_pos.le (by linarith)
    let L_log := Real.log (max 1 (4416 * prob.condNum *
      (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) / ε))
    have hL_log_nn : 0 ≤ L_log := Real.log_nonneg (le_max_left 1 _)
    let M_max := max prob.condNum (prob.condNum * prob.σ ^ 2 / (prob.μ * ε))
    have hcoeff1 : 2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε ≤
        5 * prob.condNum + 6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) := by
      rw [show lam * prob.L = 3 * prob.condNum by
          rw [hlam_eq, CompositeObjective.condNum_def]; field_simp,
        show 2208 * prob.condNum * lam * prob.σ ^ 2 / ε =
          6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) by rw [hlam_eq]; field_simp; ring]
      linarith
    have hq_eq : 2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) =
        3312 * prob.σ ^ 2 / (prob.condNum * prob.μ * ε) := by
      rw [CompositeObjective.condNum_def, hlam3, hlam_eq]; field_simp; ring
    have hq_le_κ : 3312 * prob.σ ^ 2 / (prob.condNum * prob.μ * ε) ≤
        3312 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) := by
      have hinv_le : 1 / prob.condNum ≤ prob.condNum :=
        (div_le_one_of_le₀ hκ (by positivity)).trans hκ
      exact (mul_le_mul_of_nonneg_left hinv_le (by positivity :
        0 ≤ 3312 * prob.σ ^ 2 / (prob.μ * ε))).trans_eq' (by ring) |>.trans_eq (by ring)
    have hterm1 := mul_le_mul_of_nonneg_right hcoeff1 hL_log_nn
    have h1 : 5 * prob.condNum * (L_log + 1) ≤ 5 * M_max * (L_log + 1) := by
      gcongr; exact le_max_left _ _
    have h2 : 6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) * (L_log + 1) ≤
        6624 * M_max * (L_log + 1) := by
      have hnn : 0 ≤ prob.condNum * prob.σ ^ 2 / (prob.μ * ε) := by positivity
      gcongr; exact le_max_right _ _
    have hinner_le :
        (2 + lam * prob.L + 2208 * prob.condNum * lam * prob.σ ^ 2 / ε) * L_log +
          2484 * prob.condNum * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * ε) + 5 ≤
        6629 * M_max * (L_log + 1) := by
      have h5κ : (5 : ℝ) ≤ 5 * prob.condNum := by linarith
      have h3312 : 3312 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) ≤
          6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) := by
        have : 0 ≤ prob.condNum * prob.σ ^ 2 / (prob.μ * ε) := by positivity
        linarith
      have hexp1 : (5 * prob.condNum + 6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε))) *
            L_log + 6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) + 5 * prob.condNum =
          5 * prob.condNum * (L_log + 1) +
            6624 * (prob.condNum * prob.σ ^ 2 / (prob.μ * ε)) * (L_log + 1) := by ring
      have hexp2 : 5 * M_max * (L_log + 1) + 6624 * M_max * (L_log + 1) =
          6629 * M_max * (L_log + 1) := by ring
      rw [hq_eq]
      linarith [hterm1, hq_le_κ, h1, h2, h5κ, h3312, hexp1, hexp2]
    exact hsample_le.trans (mul_le_mul houter_prod hinner_le (by positivity)
      ((mul_pos hn_ub_pos hK_ub_pos).le.trans houter_prod))

end SampleComplexity

end Papers.arxiv_2402_08992
