module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.Contiguity
public import Papers.arxiv_2412_03511.HighTempLowerBound
public import Papers.arxiv_2412_03511.SliceComparison

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Soft Overlap Gap Property and Planted-to-Null Exponential Contiguity

Formalization (under standard Lean axioms) of Theorems 1.4 (`thm:soft_ogp0`) and 3.1
(`thm:soft_ogp`) of Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and
rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`), together with the
$\tau$-uniform planted-to-null contiguity bridge, $\beta' \in [(1-\varepsilon)\beta, \beta]$
monotone unplanted ($\tau = 1$) slice tail bound, and joint pure $p$-spin non-vacuity of the
soft-OGP window $(\bar{\beta}_d(p), \beta_c(p))$.

## Main declarations

- `Papers.arxiv_2412_03511.nullMeasure_real_eq_expected_gibbsMeasure`:
  general expectation identity under $\nu_{\mathrm{rd}}$ expressing
  $\nu_{\mathrm{rd}}(E)$ as $\mathbb{E}_{(\mathbf{G}, \mathbf{G}')}\big[\mu_{\beta,
  \mathbf{G}}\big(\{\sigma : (\mathbf{G}, \mathbf{G}_\tau, \sigma) \in E\}\big)\big]$.
- `Papers.arxiv_2412_03511.planted_to_null_uniform_tau_exponential_bound`:
  $\tau$-uniform version of Lemma 2.1 (`lem:contig0`) when the planted bound holds uniformly in
  $\tau \in [0, 1]$, yielding $(c', N_0')$ independent of $\tau$.
- `Papers.arxiv_2412_03511.soft_ogp_general`:
  Theorem 3.1 (`thm:soft_ogp`, Eq. (3.1)–(3.2)) for general finite-degree mixtures $\gamma$ with
  $\beta \in (\bar{\beta}_d, \beta_c)$, including the $\beta' \in [(1-\varepsilon)\beta, \beta]$
  extension of Eq. (3.2) needed for Section 5.
- `Papers.arxiv_2412_03511.soft_ogp0`:
  Theorem 1.4 (`thm:soft_ogp0`), the $\tau = 0$ super-level set soft overlap gap property
  on $S_\beta(\mathbf{G})$.
- `Papers.arxiv_2412_03511.soft_ogp_purePSpin`:
  quantitative pure $p$-spin part of Theorem 3.1 (`thm:soft_ogp`, line 324) jointly with
  $\beta < \beta_c(p)$ and $p^{-\delta} < \delta / 6$ (yielding $r < R / 3$).
- `Papers.arxiv_2412_03511.exists_purePSpin_soft_ogp_window_nonempty`:
  joint non-vacuity witness showing that for every $\varepsilon' \in (0, 1)$, there exists
  $p_0 \ge 4$ such that for all $p \ge p_0$,
  $[(1+\varepsilon')\sqrt{(2\log p)/p}, (1-\varepsilon')\sqrt{2\log 2}] \subset
  (\bar{\beta}_d(p), \beta_c(p))$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, Theorem 1.4 (`thm:soft_ogp0`), lines 234–240: `soft_ogp0`.
  - Section 3, Theorem 3.1 (`thm:soft_ogp`), lines 313–399: `soft_ogp_general`,
    `soft_ogp_purePSpin`.

## Formalization Notes

None in this module. (The counterexample showing the necessity of replacing Eq. (2.4)'s
exponent $\beta^2\xi(1)(t - o_N(1))^2 N / 2$ with $N(t - o_N(1))_+^2 / (2\beta^2\xi(1))$ is
recorded alongside Eq. (2.4) in `README.md#formalization-notes`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### General null expectation identity and $\tau$-uniform contiguity transfer -/

private lemma measurable_partitionFn_local {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Measurable (partitionFn (N := N) (P := P) γ β) := by
  have hcont : Continuous (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
    have heq : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
        fun G ↦ ∑ σ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) := by
      funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)
  exact hcont.measurable

private lemma measurable_gibbs_event_prod {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ)
    {E : Set (TripleSpace N P)} (hE : MeasurableSet E) :
    Measurable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).real
        {σ : Fin N → Bool | (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ E}) := by
  classical
  have hsum : (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).real
        {σ : Fin N → Bool | (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ E}) =
      fun p ↦ ∑ σ : Fin N → Bool,
        if (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ E then
          (gibbsMeasure γ β p.1).real {σ}
        else 0 := by
    ext p
    rw [gibbsMeasure_real_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hmem : (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ E <;> simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  have hmem_meas : MeasurableSet {p : DisorderSpace N P × DisorderSpace N P |
      (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ E} :=
    (continuous_fst.prodMk
      ((continuous_gaussianCorrInterp τ).prodMk continuous_const)).measurable hE
  refine Measurable.ite hmem_meas ?_ measurable_const
  simp_rw [gibbsMeasure_real_singleton, hamiltonian_eq_inner_spinFeature]
  exact Measurable.div
    (Real.measurable_exp.comp (measurable_const.mul
      ((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable.comp measurable_fst)))
    ((measurable_partitionFn_local γ β).comp measurable_fst)

private lemma nullKernel_local_measurable {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    Measurable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
        (p.1, gaussianCorrInterp τ p.1 p.2, σ))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsum : (fun p : DisorderSpace N P × DisorderSpace N P ↦
      ((gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
        (p.1, gaussianCorrInterp τ p.1 p.2, σ))) s) =
      fun p ↦ ∑ σ : Fin N → Bool,
        ENNReal.ofReal (Real.exp (β * hamiltonian γ p.1 σ) / partitionFn γ β p.1) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, gaussianCorrInterp τ p.1 p.2, σ) := by
    ext p
    rw [Measure.map_apply (measurable_of_countable _) hs, gibbsMeasure_def, ← Measure.sum_fintype,
      Measure.sum_apply_of_countable, tsum_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ ((measurable_of_countable _) hs), smul_eq_mul]
    by_cases hmem : (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ s <;> simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.mul ?_ ?_
  · refine Measurable.ennreal_ofReal (Measurable.div ?_
      ((measurable_partitionFn_local γ β).comp measurable_fst))
    simp_rw [hamiltonian_eq_inner_spinFeature]
    exact Real.measurable_exp.comp
      (measurable_const.mul ((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable.comp
        measurable_fst))
  · exact (measurable_const.indicator hs).comp
      (continuous_fst.prodMk
        ((continuous_gaussianCorrInterp τ).prodMk continuous_const)).measurable

/-- General null-ensemble expectation identity under $\nu_{\mathrm{rd}}$:
$\nu_{\mathrm{rd}}(E) = \mathbb{E}_{(\mathbf{G}, \mathbf{G}')}\big[\mu_{\beta, \mathbf{G}}\big(
\{\sigma : (\mathbf{G}, \mathbf{G}_\tau, \sigma) \in E\}\big)\big]$. -/
theorem nullMeasure_real_eq_expected_gibbsMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ)
    {E : Set (TripleSpace N P)} (hE : MeasurableSet E) :
    (nullMeasure (N := N) (P := P) γ β τ).real E =
      ∫ p : DisorderSpace N P × DisorderSpace N P,
        (gibbsMeasure γ β p.1).real
          {σ : Fin N → Bool | (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ E}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) := by
  let K : DisorderSpace N P × DisorderSpace N P → Measure (TripleSpace N P) :=
    fun p ↦ (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
      (p.1, gaussianCorrInterp τ p.1 p.2, σ))
  have hK_meas : Measurable K := nullKernel_local_measurable γ β τ
  have hfin (p : DisorderSpace N P × DisorderSpace N P) : K p E ≠ ⊤ := measure_ne_top _ _
  have hbind : (nullMeasure (N := N) (P := P) γ β τ).real E =
      ∫ p : DisorderSpace N P × DisorderSpace N P, (K p).real E
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) := by
    rw [nullMeasure_def]
    exact Measure.bind_apply_real hK_meas.aemeasurable hE (ae_of_all _ hfin)
  refine hbind.trans (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
  dsimp [K]
  rw [Measure.real_def, Measure.real_def, Measure.map_apply (measurable_of_countable _) hE]
  rfl

private lemma tendsto_nat_mul_exp_neg_mul_local {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  have h2 : (fun x : ℝ ↦ x * Real.exp (-c * x)) = fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-c * x) := by
    ext x; simp
  rw [← h2] at h1
  exact h1.comp tendsto_natCast_atTop_atTop

/-- $\tau$-uniform version of Lemma 2.1 (`lem:contig0`): when $\beta \in [0, \beta_c)$ and a
family of measurable events $E_{\tau, N}$ satisfies
$\nu_{\mathrm{pl}, \tau}(E_{\tau, N}) \le M_0 (N + 1) e^{-c N}$ uniformly over $\tau \in [0, 1]$
and $N \ge N_0$, there exist $c' > 0$ and $N_0' \ge 1$ independent of $\tau$ such that
$\nu_{\mathrm{rd}, \tau}(E_{\tau, N}) \le e^{-c' N}$ for all $\tau \in [0, 1]$ and $N \ge N_0'$.
-/
theorem planted_to_null_uniform_tau_exponential_bound {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < criticalInvTemp P γ)
    {E : ℝ → (N : ℕ) → Set (TripleSpace N P)} (hE : ∀ τ : ℝ, ∀ N : ℕ, MeasurableSet (E τ N))
    {c M₀ : ℝ} (hc : 0 < c) (_hM₀ : 0 ≤ M₀) {N₀ : ℕ}
    (hpl : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ N : ℕ, N₀ ≤ N →
      (plantedMeasure (N := N) (P := P) γ β τ).real (E τ N) ≤
        M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ))) :
    ∃ c' > 0, ∃ N₀' : ℕ, 1 ≤ N₀' ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ N : ℕ, N₀' ≤ N →
      (nullMeasure (N := N) (P := P) γ β τ).real (E τ N) ≤ Real.exp (-c' * (N : ℝ)) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · have hpl_eq (τ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
        (plantedMeasure (N := N) (P := P) γ 0 τ).real (E τ N) =
          (nullMeasure (N := N) (P := P) γ 0 τ).real (E τ N) := by
      have hmeas_eq : plantedMeasure (N := N) (P := P) γ 0 τ =
          nullMeasure (N := N) (P := P) γ 0 τ := by
        rw [plantedMeasure_eq_withDensity_nullMeasure hN hγ 0 τ]
        have h1 : (fun t : TripleSpace N P ↦ ENNReal.ofReal (plantedLikelihoodRatio γ 0 t)) =
            fun _ ↦ (1 : ℝ≥0∞) := by
          ext t; simp [plantedLikelihoodRatio_def]
        rw [h1]
        exact withDensity_one
      rw [hmeas_eq]
    have hpoly_lim : Tendsto (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ)))
        atTop (𝓝 0) := by
      have h1 := tendsto_nat_mul_exp_neg_mul_local (half_pos hc)
      have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-(c / 2) * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (neg_lt_zero.mpr (half_pos hc)) tendsto_natCast_atTop_atTop)
      have heq : (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ))) =
          fun N : ℕ ↦ M₀ * ((N : ℝ) * Real.exp (-(c / 2) * (N : ℝ))) +
            M₀ * Real.exp (-(c / 2) * (N : ℝ)) := by
        ext N; push_cast; ring
      rw [heq]
      simpa using ((tendsto_const_nhds (x := M₀)).mul h1).add
        ((tendsto_const_nhds (x := M₀)).mul h0)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpoly_lim.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨c / 2, half_pos hc, max (max N₀ N₁) 1, le_max_right _ _, fun τ hτ N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN₁' : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    rw [← hpl_eq τ N hN1]
    have hle1 : M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ)) ≤ 1 := (hN₁ N hN₁').le
    calc (plantedMeasure (N := N) (P := P) γ 0 τ).real (E τ N)
        ≤ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ)) := hpl τ hτ N hN0
      _ = (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ))) *
            Real.exp (-(c / 2) * (N : ℝ)) := by
          have hexp : Real.exp (-c * (N : ℝ)) =
              Real.exp (-(c / 2) * (N : ℝ)) * Real.exp (-(c / 2) * (N : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp, mul_assoc (M₀ * ((N + 1 : ℕ) : ℝ))]
      _ ≤ 1 * Real.exp (-(c / 2) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * (N : ℝ)) := one_mul _
  · have hlim := hasAnnealedFreeEnergyLimit_iff.mp
      (hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp hγ hβ0 hβ)
    set t : ℝ := c / 2
    have ht_pos : 0 < t := half_pos hc
    set α : ℝ := min (c / 4) (t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1))
    have hα_pos : 0 < α :=
      lt_min (by positivity) (div_pos (sq_pos_of_pos ht_pos)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hβ_pos)) hγ.covSeries_one_pos))
    set c' : ℝ := α / 2
    have hc'_pos : 0 < c' := half_pos hα_pos
    have hδ_lim : Tendsto (fun N : ℕ ↦
        |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) atTop (𝓝 0) := by
      have h1 := (hlim.sub_const (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)).abs
      simpa [sub_self, abs_zero] using h1
    have hδ_ev : ∀ᶠ N : ℕ in atTop,
        |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| ≤ t / 2 :=
      (hδ_lim.eventually (gt_mem_nhds (half_pos ht_pos))).mono fun _ h ↦ h.le
    have hpoly_ev : ∀ᶠ N : ℕ in atTop,
        M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ)) ≤ 1 := by
      have h1 := tendsto_nat_mul_exp_neg_mul_local (by positivity : 0 < c / 4)
      have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-(c / 4) * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (neg_lt_zero.mpr (by positivity : 0 < c / 4)) tendsto_natCast_atTop_atTop)
      have heq : (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) =
          fun N : ℕ ↦ M₀ * ((N : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) +
            M₀ * Real.exp (-(c / 4) * (N : ℝ)) := by
        ext N; push_cast; ring
      have hlim_p : Tendsto (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ)))
          atTop (𝓝 0) := by
        rw [heq]
        simpa using ((tendsto_const_nhds (x := M₀)).mul h1).add
          ((tendsto_const_nhds (x := M₀)).mul h0)
      exact (hlim_p.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    have hthree_ev : ∀ᶠ N : ℕ in atTop, 3 * Real.exp (-(α / 2) * (N : ℝ)) ≤ 1 := by
      have h0 : Tendsto (fun N : ℕ ↦ 3 * Real.exp (-(α / 2) * (N : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
          (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
            (neg_lt_zero.mpr (half_pos hα_pos)) tendsto_natCast_atTop_atTop))
      exact (h0.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hδ_ev.and (hpoly_ev.and hthree_ev))
    refine ⟨c', hc'_pos, max (max N₀ N₁) 1, le_max_right _ _, fun τ hτ N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN₁' : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    obtain ⟨hδN, hpolyN, hthreeN⟩ := hN₁ N hN₁'
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hbayes := nullMeasure_real_le_exp_mul_plantedMeasure_add hN1 hγ β τ t (hE τ N)
    have hplN := hpl τ hτ N hN0
    have hterm1 :
        Real.exp ((N : ℝ) * t) * (plantedMeasure (N := N) (P := P) γ β τ).real (E τ N) ≤
          Real.exp (-α * (N : ℝ)) := by
      have hexp_le :
          Real.exp ((N : ℝ) * t) * (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ))) =
          (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) *
            Real.exp (-(c / 4) * (N : ℝ)) := by
        have h1 : Real.exp ((N : ℝ) * t) * Real.exp (-c * (N : ℝ)) =
            Real.exp (-(c / 4) * (N : ℝ)) * Real.exp (-(c / 4) * (N : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          dsimp [t]; congr 1; ring
        calc Real.exp ((N : ℝ) * t) * (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ)))
            = (M₀ * ((N + 1 : ℕ) : ℝ)) * (Real.exp ((N : ℝ) * t) * Real.exp (-c * (N : ℝ))) := by
                ring
          _ = (M₀ * ((N + 1 : ℕ) : ℝ)) *
                (Real.exp (-(c / 4) * (N : ℝ)) * Real.exp (-(c / 4) * (N : ℝ))) := by rw [h1]
          _ = (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) *
                Real.exp (-(c / 4) * (N : ℝ)) := by ring
      have hα_c4 : α ≤ c / 4 := min_le_left _ _
      calc Real.exp ((N : ℝ) * t) * (plantedMeasure (N := N) (P := P) γ β τ).real (E τ N)
          ≤ Real.exp ((N : ℝ) * t) * (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hplN (Real.exp_pos _).le
        _ = (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) *
              Real.exp (-(c / 4) * (N : ℝ)) := hexp_le
        _ ≤ 1 * Real.exp (-(c / 4) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpolyN (Real.exp_pos _).le
        _ = Real.exp (-(c / 4) * (N : ℝ)) := one_mul _
        _ ≤ Real.exp (-α * (N : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hNnn)
    have hterm2 : (nullMeasure (N := N) (P := P) γ β τ).real
        {x : TripleSpace N P | plantedLikelihoodRatio γ β x ≤ Real.exp (-(N : ℝ) * t)} ≤
        2 * Real.exp (-α * (N : ℝ)) := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hinc :
          {x : TripleSpace N P | plantedLikelihoodRatio γ β x ≤ Real.exp (-(N : ℝ) * t)} ⊆
            {x : TripleSpace N P | t ≤ |(1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x)|} :=
        fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        have hlog := Real.log_le_log (plantedLikelihoodRatio_pos γ β x) hx
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hNpos.le)
        have hneg : (1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x) ≤ -t := by
          refine hmul.trans_eq ?_
          field_simp [hNpos.ne']
        exact (le_neg.mp hneg).trans (neg_le_abs _)
      have ht_ge_δ :
          |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| ≤ t :=
        hδN.trans (by linarith)
      have hconc := nullMeasure_real_abs_log_likelihoodRatio_ge_le hN1 hγ hβ_pos τ ht_ge_δ
      have hsub_t : t / 2 ≤
          t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| := by
        linarith
      have hexp_le :
          -(N : ℝ) * (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2
              / (2 * β ^ 2 * pSpinCovSeries γ 1) ≤
            -α * (N : ℝ) := by
        have hsq : (t / 2) ^ 2 ≤
            (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsub_t 2
        have hden : 0 < 2 * β ^ 2 * pSpinCovSeries γ 1 :=
          mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hβ_pos)) hγ.covSeries_one_pos
        have hdiv : (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1) =
            t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1) := by ring
        have hα_bd : α ≤ t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1) := min_le_right _ _
        have h1 : α ≤
            (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 /
              (2 * β ^ 2 * pSpinCovSeries γ 1) := by
          calc α ≤ t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1) := hα_bd
            _ = (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1) := hdiv.symm
            _ ≤ (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 /
                  (2 * β ^ 2 * pSpinCovSeries γ 1) :=
                div_le_div_of_nonneg_right hsq hden.le
        have h2 := mul_le_mul_of_nonneg_right (neg_le_neg h1) hNnn
        refine le_of_eq_of_le ?_ h2
        ring
      exact (measureReal_mono hinc (measure_ne_top _ _)).trans
        (hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))
    calc (nullMeasure (N := N) (P := P) γ β τ).real (E τ N)
        ≤ Real.exp (-α * (N : ℝ)) + 2 * Real.exp (-α * (N : ℝ)) :=
          hbayes.trans (add_le_add hterm1 hterm2)
      _ = (3 * Real.exp (-(α / 2) * (N : ℝ))) * Real.exp (-c' * (N : ℝ)) := by
          dsimp [c']; rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 1 * Real.exp (-c' * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hthreeN (Real.exp_pos _).le
      _ = Real.exp (-c' * (N : ℝ)) := one_mul _

/-! ### Soft-OGP theorems (Theorem 3.1 and Theorem 1.4) -/

private lemma measurableSet_soft_ogp_event (N P : ℕ) (γ : ℕ → ℝ) (θ : ℝ) (lbq ubq : ℝ) :
    MeasurableSet
      {t : TripleSpace N P |
        ∃ σ' ∈ energySuperLevelSet γ θ t.2.1,
          lbq ≤ pSpinOverlap t.2.2 σ' ∧ pSpinOverlap t.2.2 σ' ≤ ubq} := by
  have heq :
      {t : TripleSpace N P |
        ∃ σ' ∈ energySuperLevelSet γ θ t.2.1,
          lbq ≤ pSpinOverlap t.2.2 σ' ∧ pSpinOverlap t.2.2 σ' ≤ ubq} =
      ⋃ σ' : Fin N → Bool,
        ({t : TripleSpace N P | θ * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ t.2.1 σ'} ∩
          ((fun t : TripleSpace N P ↦ t.2.2) ⁻¹'
            {σ : Fin N → Bool | lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq})) := by
    ext t; simp
  rw [heq]
  refine MeasurableSet.iUnion fun σ' ↦ MeasurableSet.inter ?_ ?_
  · simp_rw [hamiltonian_eq_inner_spinFeature]
    exact measurableSet_le measurable_const
      ((continuous_const.inner (continuous_fst.comp continuous_snd)).measurable)
  · exact (measurable_snd.comp measurable_snd) MeasurableSet.of_discrete

private lemma soft_ogp_of_interval_gap {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β lbq ubq ε Δ : ℝ} (hβ_lo : upperDynThreshold γ < β) (hβ_hi : β < criticalInvTemp P γ)
    (hlbq0 : 0 < lbq) (hlbq_ubq : lbq < ubq) (hubq1 : ubq < 1) (_hε0 : 0 < ε) (_hε1 : ε < 1 / 2)
    (hΔ : 0 < Δ)
    (hgap : ∀ q ∈ Icc lbq ubq,
      2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) + Δ ≤
        (1 - ε) * β * pSpinCovSeries γ 1 - β * pSpinCovSeries γ q) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ N : ℕ, N₀ ≤ N →
        ∫ p : DisorderSpace N P × DisorderSpace N P,
          (gibbsMeasure γ β p.1).real
            {σ : Fin N → Bool |
              ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) (gaussianCorrInterp τ p.1 p.2),
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
          ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
          Real.exp (-c * (N : ℝ))) ∧
      (∀ N : ℕ, N₀ ≤ N → ∀ β' ∈ Icc ((1 - ε) * β) β, ∀ σ₀ : Fin N → Bool,
        (stdGaussian (DisorderSpace N P)).real
          {G' : DisorderSpace N P |
            ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
          Real.exp (-c * (N : ℝ))) := by
  have hβ_pos : 0 < β := (upperDynThreshold_nonneg hγ).trans_lt hβ_lo
  set c₁ : ℝ := Δ ^ 2 / (2 * pSpinCovSeries γ 1)
  have hc₁ : 0 < c₁ := div_pos (sq_pos_of_pos hΔ) (mul_pos zero_lt_two hγ.covSeries_one_pos)
  let E : ℝ → (N : ℕ) → Set (TripleSpace N P) := fun _ N ↦
    {t : TripleSpace N P |
      ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) t.2.1,
        lbq ≤ pSpinOverlap t.2.2 σ' ∧ pSpinOverlap t.2.2 σ' ≤ ubq}
  have hE : ∀ τ : ℝ, ∀ N : ℕ, MeasurableSet (E τ N) :=
    fun _ N ↦ measurableSet_soft_ogp_event N P γ ((1 - ε) * β) lbq ubq
  obtain ⟨c_null, hc_null, N₁, hN₁, hnull⟩ :=
    planted_to_null_uniform_tau_exponential_bound hγ hβ_pos.le hβ_hi hE hc₁
      zero_le_one (N₀ := 1) fun τ hτ N hN ↦ by
        refine (plantedMeasure_real_exists_slice_le hN hγ hβ_pos.le hτ hlbq0 hubq1 hΔ hgap).trans ?_
        refine le_of_eq ?_
        rw [one_mul]
        congr 2
        dsimp [c₁]
        ring
  set c₂ : ℝ := c₁ / 2
  have hc₂ : 0 < c₂ := half_pos hc₁
  have hpoly_lim :
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * Real.exp (-c₂ * (N : ℝ))) atTop (𝓝 0) := by
    have h1 := tendsto_nat_mul_exp_neg_mul_local hc₂
    have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-c₂ * (N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
        (neg_lt_zero.mpr hc₂) tendsto_natCast_atTop_atTop)
    have heq : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * Real.exp (-c₂ * (N : ℝ))) =
        fun N : ℕ ↦ (N : ℝ) * Real.exp (-c₂ * (N : ℝ)) + Real.exp (-c₂ * (N : ℝ)) := by
      ext N; push_cast; ring
    rw [heq]
    simpa using h1.add h0
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hpoly_lim.eventually (gt_mem_nhds zero_lt_one))
  set c : ℝ := min c_null c₂
  have hc : 0 < c := lt_min hc_null hc₂
  refine ⟨c, hc, max N₁ N₂, le_trans hN₁ (le_max_left _ _), ?_, ?_⟩
  · intro τ hτ N hN
    have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
    have hnull_N := hnull τ hτ N hN₁'
    rw [nullMeasure_real_eq_expected_gibbsMeasure γ β τ (hE τ N)] at hnull_N
    refine hnull_N.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg N)
  · intro N hN β' hβ' σ₀
    have hN1 : 1 ≤ N := (hN₁.trans (le_max_left _ _)).trans hN
    have hN₂' : N₂ ≤ N := (le_max_right _ _).trans hN
    have hgap_lbq := hgap lbq ⟨le_rfl, hlbq_ubq.le⟩
    have hξq_nn : 0 ≤ β * pSpinCovSeries γ lbq :=
      mul_nonneg hβ_pos.le (hγ.covSeries_nonneg hlbq0.le)
    have hβ'_lo : (1 - ε) * β * pSpinCovSeries γ 1 ≤ β' * pSpinCovSeries γ 1 :=
      mul_le_mul_of_nonneg_right hβ'.1 hγ.covSeries_one_pos.le
    have hgap_unp :
        2 * Real.sqrt (pSpinCovDeriv γ 1) *
          gaussianPDFReal 0 1 (stdNormalQuantile ((1 + lbq) / 2)) + Δ ≤
          β' * pSpinCovSeries γ 1 := by
      linarith
    have hlbq_Ioo : lbq ∈ Ioo (0 : ℝ) 1 := ⟨hlbq0, hlbq_ubq.trans hubq1⟩
    have htail := measureReal_exists_superLevel_overlap_ge_le hN1 hγ hlbq_Ioo hΔ hgap_unp σ₀
    have hpoly_le : ((N + 1 : ℕ) : ℝ) * Real.exp (-c₂ * (N : ℝ)) ≤ 1 := (hN₂ N hN₂').le
    have hsplit : Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) =
        Real.exp (-c₂ * (N : ℝ)) * Real.exp (-c₂ * (N : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c₂, c₁]
      ring
    refine htail.trans ?_
    calc ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1))
        = (((N + 1 : ℕ) : ℝ) * Real.exp (-c₂ * (N : ℝ))) * Real.exp (-c₂ * (N : ℝ)) := by
            rw [hsplit, mul_assoc]
      _ ≤ 1 * Real.exp (-c₂ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
      _ = Real.exp (-c₂ * (N : ℝ)) := one_mul _
      _ ≤ Real.exp (-c * (N : ℝ)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg N))

/-- **Theorem 3.1 (`thm:soft_ogp`, general mixture part)**: for any nontrivial finite-degree
mixture $\gamma$ and $\beta \in (\bar{\beta}_d, \beta_c)$, there exist $\varepsilon \in (0, 1/2)$,
$c > 0$, $0 < \underline{q} < \overline{q} < 1$, and $N_0 \ge 1$ such that uniformly for all
$\tau \in [0, 1]$ and $N \ge N_0$,
$\mathbb{E}\mu_{\beta, \mathbf{G}}\big(\{\sigma : \exists \sigma' \in S_{(1-\varepsilon)\beta}
(\mathbf{G}_\tau),\, \underline{q} \le \langle \sigma, \sigma'\rangle / N \le \overline{q}\}
\big) \le e^{-cN}$,
and at $\tau = 1$, uniformly over $N \ge N_0$, $\beta' \in [(1-\varepsilon)\beta, \beta]$,
and $\sigma_0 \in \{-1, +1\}^N$,
$\mathbb{P}\big(\exists \sigma' \in S_{\beta'}(\mathbf{G}'),\,
\langle \sigma_0, \sigma'\rangle / N \ge \underline{q}\big) \le e^{-cN}$. -/
theorem soft_ogp_general {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ_lo : upperDynThreshold γ < β) (hβ_hi : β < criticalInvTemp P γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
    ∃ c > 0, ∃ lbq ubq : ℝ, 0 < lbq ∧ lbq < ubq ∧ ubq < 1 ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ N : ℕ, N₀ ≤ N →
        ∫ p : DisorderSpace N P × DisorderSpace N P,
          (gibbsMeasure γ β p.1).real
            {σ : Fin N → Bool |
              ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) (gaussianCorrInterp τ p.1 p.2),
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
          ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
          Real.exp (-c * (N : ℝ))) ∧
      (∀ N : ℕ, N₀ ≤ N → ∀ β' ∈ Icc ((1 - ε) * β) β, ∀ σ₀ : Fin N → Bool,
        (stdGaussian (DisorderSpace N P)).real
          {G' : DisorderSpace N P |
            ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
          Real.exp (-c * (N : ℝ))) := by
  obtain ⟨lbq, ubq, ε, Δ, hlbq0, hlbq_ubq, hubq1, hε0, hε1, hΔ, hgap⟩ :=
    exists_interval_gap_of_gt_upperDynThreshold hγ hβ_lo
  obtain ⟨c, hc, N₀, hN₀, hτ_bd, hunp_bd⟩ :=
    soft_ogp_of_interval_gap hγ hβ_lo hβ_hi hlbq0 hlbq_ubq hubq1 hε0 hε1 hΔ hgap
  exact ⟨ε, hε0, hε1, c, hc, lbq, ubq, hlbq0, hlbq_ubq, hubq1, N₀, hN₀, hτ_bd, hunp_bd⟩

/-- **Theorem 1.4 (`thm:soft_ogp0`)**: for any nontrivial finite-degree mixture $\gamma$ and
$\beta \in (\bar{\beta}_d, \beta_c)$, there exist $0 < \underline{q} < \overline{q} < 1$,
$c > 0$, and $N_0 \ge 1$ such that for all $N \ge N_0$,
$\mathbb{E}\mu_{\beta, \mathbf{G}}\big(\{\sigma : \exists \sigma' \in S_{\beta}(\mathbf{G}),\,
\underline{q} \le \langle \sigma, \sigma'\rangle / N \le \overline{q}\}\big) \le e^{-cN}$. -/
theorem soft_ogp0 {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ_lo : upperDynThreshold γ < β) (hβ_hi : β < criticalInvTemp P γ) :
    ∃ lbq ubq : ℝ, 0 < lbq ∧ lbq < ubq ∧ ubq < 1 ∧ ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        ∫ G : DisorderSpace N P,
          (gibbsMeasure γ β G).real
            {σ : Fin N → Bool |
              ∃ σ' ∈ energySuperLevelSet γ β G,
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
          ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c * (N : ℝ)) := by
  obtain ⟨ε, hε0, _, c, hc, lbq, ubq, hlbq0, hlbq_ubq, hubq1, N₀, hN₀, hτ_bd, _⟩ :=
    soft_ogp_general hγ hβ_lo hβ_hi
  have hβ_pos : 0 < β := (upperDynThreshold_nonneg hγ).trans_lt hβ_lo
  refine ⟨lbq, ubq, hlbq0, hlbq_ubq, hubq1, c, hc, N₀, hN₀, fun N hN ↦ ?_⟩
  have h0 := hτ_bd 0 ⟨le_rfl, zero_le_one⟩ N hN
  simp_rw [gaussianCorrInterp_zero] at h0
  let E : Set (DisorderSpace N P × (Fin N → Bool)) :=
    {p | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) p.1,
      lbq ≤ pSpinOverlap p.2 σ' ∧ pSpinOverlap p.2 σ' ≤ ubq}
  have hfst :
      ∫ p : DisorderSpace N P × DisorderSpace N P,
        (gibbsMeasure γ β p.1).real
          {σ : Fin N → Bool |
            ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) p.1,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) =
      ∫ G : DisorderSpace N P,
        (gibbsMeasure γ β G).real
          {σ : Fin N → Bool |
            ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂stdGaussian (DisorderSpace N P) := by
    simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_fun_fst (μ := stdGaussian (DisorderSpace N P))
        (ν := stdGaussian (DisorderSpace N P))
        (fun G ↦ (gibbsMeasure γ β G).real
          {σ : Fin N → Bool |
            ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}))
  rw [hfst] at h0
  have hmono : ∀ G : DisorderSpace N P,
      (gibbsMeasure γ β G).real
        {σ : Fin N → Bool |
          ∃ σ' ∈ energySuperLevelSet γ β G,
            lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq} ≤
      (gibbsMeasure γ β G).real
        {σ : Fin N → Bool |
          ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) G,
            lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq} := by
    intro G
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro σ ⟨σ', hsup, hov⟩
    exact ⟨σ', energySuperLevelSet_anti hγ.covSeries_one_pos.le (by nlinarith) G hsup, hov⟩
  have hint_fn (θ : ℝ) :
      Integrable (fun G : DisorderSpace N P ↦
        (gibbsMeasure γ β G).real
          {σ : Fin N → Bool |
            ∃ σ' ∈ energySuperLevelSet γ θ G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq})
        (stdGaussian (DisorderSpace N P)) := by
    classical
    have hsum :
        (fun G : DisorderSpace N P ↦
          (gibbsMeasure γ β G).real
            {σ : Fin N → Bool |
              ∃ σ' ∈ energySuperLevelSet γ θ G,
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}) =
        fun G ↦ ∑ σ : Fin N → Bool,
          if ∃ σ' ∈ energySuperLevelSet γ θ G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq
          then (gibbsMeasure γ β G).real {σ} else 0 := by
      ext G
      rw [gibbsMeasure_real_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change ({σ : Fin N → Bool |
          ∃ σ' ∈ energySuperLevelSet γ θ G,
            lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}.indicator
          (fun σ ↦ Real.exp (β * hamiltonian γ G σ)) σ) / partitionFn γ β G = _
      by_cases hmem : ∃ σ' ∈ energySuperLevelSet γ θ G,
          lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq
      · rw [Set.indicator_of_mem hmem, gibbsMeasure_real_singleton]
        simp only [hmem, ↓reduceIte]
      · rw [Set.indicator_of_notMem hmem, zero_div]
        simp only [hmem, ↓reduceIte]
    have hmeas :
        Measurable (fun G : DisorderSpace N P ↦
          (gibbsMeasure γ β G).real
            {σ : Fin N → Bool |
              ∃ σ' ∈ energySuperLevelSet γ θ G,
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}) := by
      rw [hsum]
      refine Finset.measurable_sum _ fun σ _ ↦ Measurable.ite ?_ ?_ measurable_const
      · have heq :
            {G : DisorderSpace N P |
              ∃ σ' ∈ energySuperLevelSet γ θ G,
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq} =
            ⋃ σ' ∈ Finset.univ.filter (fun σ' : Fin N → Bool ↦
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq),
              {G : DisorderSpace N P | θ * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ G σ'} := by
          ext G
          simp only [Set.mem_ofPred_eq, mem_energySuperLevelSet_iff, Set.mem_iUnion,
            Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
          exact ⟨fun ⟨σ', h1, h2⟩ ↦ ⟨σ', h2, h1⟩, fun ⟨σ', h1, h2⟩ ↦ ⟨σ', h2, h1⟩⟩
        rw [heq]
        refine Finset.measurableSet_biUnion _ fun σ' _ ↦ ?_
        simp_rw [hamiltonian_eq_inner_spinFeature]
        exact measurableSet_le measurable_const
          (innerSL ℝ (spinFeature (P := P) γ σ')).continuous.measurable
      · simp_rw [gibbsMeasure_real_singleton, hamiltonian_eq_inner_spinFeature]
        exact Measurable.div
          (Real.measurable_exp.comp
            (measurable_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable))
          (measurable_partitionFn_local γ β)
    exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  exact (integral_mono (hint_fn β) (hint_fn ((1 - ε) * β)) hmono).trans h0

/-- **Theorem 3.1 (`thm:soft_ogp`, pure $p$-spin quantitative part)**: for every $\varepsilon' > 0$,
there exist $p_0 \ge 4$, $\delta \in (0, 1/4)$, and $c' > 0$ depending only on $\varepsilon'$ such
that for every $p \ge p_0$ (with $p^{-\delta} < \delta / 6$), setting
$\underline{q} = 1 - \delta / p$, $\overline{q} = 1 - p^{-(1 + \delta)}$, and
$\varepsilon = c' \sqrt{(\log p) / p} \in (0, 1/2)$, whenever
$\beta \in ((1 + \varepsilon') \sqrt{(2\log p)/p}, \sqrt{2\log 2})$ and $\beta < \beta_c(p)$, there
exist $c > 0$ and $N_0 \ge 1$ satisfying both Eq. (3.1) uniformly in $\tau \in [0, 1]$ and
Eq. (3.2) uniformly in $\beta' \in [(1 - \varepsilon)\beta, \beta]$ and $\sigma_0$. -/
theorem soft_ogp_purePSpin {ε' : ℝ} (hε' : 0 < ε') :
    ∃ (p₀ : ℕ) (δ c' : ℝ), 4 ≤ p₀ ∧ 0 < δ ∧ δ < 1 / 4 ∧ 0 < c' ∧
      ∀ p : ℕ, p₀ ≤ p →
        let γ := purePSpinWeights p
        let lbq : ℝ := 1 - δ / (p : ℝ)
        let ubq : ℝ := 1 - 1 / (p : ℝ) ^ (1 + δ)
        let ε : ℝ := c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))
        0 < lbq ∧ lbq < ubq ∧ ubq < 1 ∧ 0 < ε ∧ ε < 1 / 2 ∧ (p : ℝ) ^ (-δ) < δ / 6 ∧
        ∀ β : ℝ,
          (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) < β →
          β < Real.sqrt (2 * Real.log 2) →
          β < criticalInvTemp p γ →
          ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
            (∀ τ ∈ Icc (0 : ℝ) 1, ∀ N : ℕ, N₀ ≤ N →
              ∫ q : DisorderSpace N p × DisorderSpace N p,
                (gibbsMeasure γ β q.1).real
                  {σ : Fin N → Bool |
                    ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) (gaussianCorrInterp τ q.1 q.2),
                      lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
                ∂((stdGaussian (DisorderSpace N p)).prod (stdGaussian (DisorderSpace N p))) ≤
                Real.exp (-c * (N : ℝ))) ∧
            (∀ N : ℕ, N₀ ≤ N → ∀ β' ∈ Icc ((1 - ε) * β) β, ∀ σ₀ : Fin N → Bool,
              (stdGaussian (DisorderSpace N p)).real
                {G' : DisorderSpace N p |
                  ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
                Real.exp (-c * (N : ℝ))) := by
  obtain ⟨p₁, δ, c', hp₁, hδ0, hδ14, hc'0, hparams⟩ := exists_purePSpin_soft_ogp_params hε'
  refine ⟨max p₁ 4, δ, c', le_max_right _ _, hδ0, hδ14, hc'0, fun p hp ↦ ?_⟩
  have hp_p₁ : p₁ ≤ p := (le_max_left _ _).trans hp
  have hp4 : 4 ≤ p := (le_max_right _ _).trans hp
  have hp2 : 2 ≤ p := by omega
  have hγ : IsFiniteMixture p (purePSpinWeights p) := isFiniteMixture_purePSpinWeights hp2
  obtain ⟨hlbq0, hlbq_ubq, hubq1, hε0, hε1, hexp_lt, hgap_all⟩ := hparams p hp_p₁
  refine ⟨hlbq0, hlbq_ubq, hubq1, hε0, hε1, hexp_lt, fun β hβ_lo hβ_top hβ_c ↦ ?_⟩
  obtain ⟨Δ, hΔ, hgap⟩ := hgap_all β ⟨hβ_lo, hβ_top⟩
  have hdyn_lt : upperDynThreshold (purePSpinWeights p) < β := by
    have hq_mem : (1 - δ / (p : ℝ)) ∈ Ioo (0 : ℝ) 1 := ⟨hlbq0, hlbq_ubq.trans hubq1⟩
    have hdyn_le := upperDynThreshold_le_of_mem hγ hq_mem
    have hgap0 := hgap (1 - δ / (p : ℝ)) ⟨le_rfl, hlbq_ubq.le⟩
    have hβ_pos : 0 < β := lt_trans (by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      positivity) hβ_lo
    have hξq_nn : 0 ≤ β * pSpinCovSeries (purePSpinWeights p) (1 - δ / (p : ℝ)) :=
      mul_nonneg hβ_pos.le (hγ.covSeries_nonneg hlbq0.le)
    have hε_prod_nn : 0 ≤ (c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))) * β *
        pSpinCovSeries (purePSpinWeights p) 1 :=
      mul_nonneg (mul_nonneg hε0.le hβ_pos.le) hγ.covSeries_one_pos.le
    have hnum_lt :
        2 * Real.sqrt (pSpinCovDeriv (purePSpinWeights p) 1) *
          gaussianPDFReal 0 1 (stdNormalQuantile ((1 + (1 - δ / (p : ℝ))) / 2)) <
        β * (pSpinCovSeries (purePSpinWeights p) 1 -
          pSpinCovSeries (purePSpinWeights p) (1 - δ / (p : ℝ))) := by
      linarith
    have hpos_den : 0 < pSpinCovSeries (purePSpinWeights p) 1 -
        pSpinCovSeries (purePSpinWeights p) (1 - δ / (p : ℝ)) :=
      hγ.covSeries_one_sub_pos hlbq0.le (hlbq_ubq.trans hubq1)
    exact hdyn_le.trans_lt ((div_lt_iff₀ hpos_den).mpr hnum_lt)
  exact soft_ogp_of_interval_gap hγ hdyn_lt hβ_c hlbq0 hlbq_ubq hubq1 hε0 hε1 hΔ hgap

/-- **Joint pure $p$-spin non-vacuity witness**: for every $\varepsilon' \in (0, 1)$, there exists
$p_0 \ge 4$ such that for all $p \ge p_0$, the quantitative shattering/soft-OGP temperature window
$\big[(1 + \varepsilon')\sqrt{(2\log p)/p}, (1 - \varepsilon')\sqrt{2\log 2}\big]$ is nonempty and
strictly contained in $(\bar{\beta}_d(p), \beta_c(p))$. -/
theorem exists_purePSpin_soft_ogp_window_nonempty {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1) :
    ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      upperDynThreshold (purePSpinWeights p) <
        (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ∧
      (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤
        (1 - ε') * Real.sqrt (2 * Real.log 2) ∧
      (1 - ε') * Real.sqrt (2 * Real.log 2) < criticalInvTemp p (purePSpinWeights p) := by
  have hev_dyn := eventually_upperDynThreshold_purePSpin_lt hε'0
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.mp hev_dyn
  obtain ⟨p₂, hp₂4, hp₂⟩ := exists_purePSpin_lt_criticalInvTemp hε'0
  have hRHS_pos : 0 < (1 - ε') * Real.sqrt (2 * Real.log 2) :=
    mul_pos (sub_pos.mpr hε'1) (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two)))
  have hlog_div : Tendsto (fun p : ℕ ↦ 2 * Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun p : ℕ ↦ (8 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun p hp ↦ ?_)
      (eventually_ge_atTop 1 |>.mono fun p hp ↦ ?_) h0
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hp1)) (by positivity)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) < p := by positivity
      have hlog4 : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hp_pos] at h1; linarith
      calc 2 * Real.log (p : ℝ) / (p : ℝ)
          ≤ 2 * (4 * (p : ℝ) ^ (1 / 4 : ℝ)) / (p : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 zero_le_two) hp_pos.le
        _ = 8 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = 8 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hp_pos]; norm_num
  have hleft_lim : Tendsto
      (fun p : ℕ ↦ (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 1 + ε')).mul hlog_div.sqrt
  obtain ⟨p₃, hp₃⟩ := eventually_atTop.mp (hleft_lim.eventually (gt_mem_nhds hRHS_pos))
  refine ⟨max p₁ (max p₂ p₃), le_trans hp₂4 (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun p hp ↦ ?_⟩
  have hp_p₁ : p₁ ≤ p := (le_max_left _ _).trans hp
  have hp_p₂ : p₂ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hp_p₃ : p₃ ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  exact ⟨hp₁ p hp_p₁, (hp₃ p hp_p₃).le, hp₂ p hp_p₂⟩

end Papers.arxiv_2412_03511
