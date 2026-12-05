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

public import Papers.arxiv_2412_03511.ShatteringClusters

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shattering of the Gibbs Measure for the Ising Pure $p$-Spin Model

Formalization (under standard Lean axioms) of Section 1 Theorem 1.1 (`thm:main1`) and Section 4
(`sec:shattering`, Eq. (4.3)–(4.5)) of Ahmed El Alaoui, *Near-optimal shattering in the Ising pure
$p$-spin and rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`), built on the
cluster partition machinery of `Papers.arxiv_2412_03511.ShatteringClusters`.

## Main declarations

- `Papers.arxiv_2412_03511.shattering_purePSpin`:
  Theorem 1.1 (`thm:main1`) with $r = 1 / p^{1+\delta}$, $R = \delta / p$, and exponential rate
  $c = c(\beta, \varepsilon', p) > 0$.
- `Papers.arxiv_2412_03511.not_shattering_purePSpin_uniform_rate`:
  exact counterexample proving that no $p$-independent rate $c = c(\varepsilon) > 0$ can satisfy
  Theorem 1.1 as $\beta \sim \sqrt{2\log p / p} \to 0$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, Theorem 1.1 (`thm:main1`), lines 158–170, and Section 4 (`sec:shattering`),
    lines 404–470: `shattering_purePSpin`, `not_shattering_purePSpin_uniform_rate`.

## Formalization Notes

None in this module. (The printed statement of Theorem 1.1 states $c = c(\varepsilon) > 0$
uniformly in $p$; `not_shattering_purePSpin_uniform_rate` refutes $p$-independence while
`shattering_purePSpin` proves the theorem with $c = c(\beta, \varepsilon', p) > 0$ and the exact
radii $r = 1/p^{1+\delta}$, $R = \delta/p$.)
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Theorem 1.1: Shattering for pure $p$-spin and non-existence of $p$-uniform rate -/

private lemma card_overlapSlice_local {N : ℕ} (σ₀ : Fin N → Bool) {k : ℕ} :
    (overlapSlice σ₀ k).card = N.choose k := by
  rw [show N.choose k = ((Finset.univ : Finset (Fin N)).powersetCard k).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij
    (fun (σ' : Fin N → Bool) (_ : σ' ∈ overlapSlice σ₀ k) ↦
      Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ σ' i) ?_ ?_ ?_
  · intro σ' hσ'
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    simpa [hammingDist] using mem_overlapSlice_iff.mp hσ'
  · intro σ₁ _ σ₂ _ hset; funext i
    have hiff : (σ₀ i ≠ σ₁ i) ↔ (σ₀ i ≠ σ₂ i) := by
      simpa [Finset.ext_iff] using Finset.ext_iff.mp hset i
    cases h0 : σ₀ i <;> cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
  · intro s hs
    obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
    refine ⟨fun i ↦ if i ∈ s then !(σ₀ i) else σ₀ i, mem_overlapSlice_iff.mpr ?_, ?_⟩
    · rw [hammingDist]
      have hfilt : (Finset.univ.filter fun i : Fin N ↦
          σ₀ i ≠ if i ∈ s then !(σ₀ i) else σ₀ i) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with his <;> cases σ₀ i <;> simp [his]
      rw [hfilt, hscard]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with his <;> cases σ₀ i <;> simp [his]

private lemma measurable_partitionFn_shattering {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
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

private lemma measurable_gibbsMeasure_real_pred_local {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Measurable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) := by
  classical
  have hsum : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) =
      fun G ↦ ∑ σ : Fin N → Bool, if σ ∈ S G then (gibbsMeasure γ β G).real {σ} else 0 := by
    ext G; rw [gibbsMeasure_real_apply, Finset.sum_div]
    refine Fintype.sum_congr _ _ fun σ ↦ ?_
    by_cases hmem : σ ∈ S G <;> simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.ite (hS σ) ?_ measurable_const
  simp_rw [gibbsMeasure_real_singleton, hamiltonian_eq_inner_spinFeature]
  exact Measurable.div (Real.measurable_exp.comp
    (measurable_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable))
    (measurable_partitionFn_shattering γ β)

private lemma integrable_gibbsMeasure_real_pred_local {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Integrable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G))
      (stdGaussian (DisorderSpace N P)) :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_gibbsMeasure_real_pred_local γ β S hS).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hne (fun i ↦ f i x)) := by
        funext x; exact Finset.sup'_insert hne _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_log_div_nat_atTop :
    Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun p : ℕ ↦ (4 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun p hp ↦
      div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (by positivity))
    (eventually_ge_atTop 1 |>.mono fun p hp ↦ ?_) h0
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog4 : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hp_pos] at h1; linarith
  calc Real.log (p : ℝ) / (p : ℝ)
      ≤ (4 * (p : ℝ) ^ (1 / 4 : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right hlog4 hp_pos.le
    _ = 4 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = 4 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hp_pos]; norm_num

private lemma eventually_poly_exp_add_exp_le {a₀ a₁ b c d r : ℝ} (hb : r < b) (hd : r < d) :
    ∀ᶠ N : ℕ in atTop,
      (a₀ + a₁ * (N : ℝ)) * Real.exp (-b * (N : ℝ)) + c * Real.exp (-d * (N : ℝ)) ≤
        Real.exp (-r * (N : ℝ)) := by
  have hbr : 0 < b - r := sub_pos.mpr hb
  have hdr : 0 < d - r := sub_pos.mpr hd
  have ht1 : Tendsto (fun N : ℕ ↦ a₀ * Real.exp (-(b - r) * (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a₀)).mul (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hbr)))
  have ht2 : Tendsto (fun N : ℕ ↦ a₁ * ((N : ℝ) * Real.exp (-(b - r) * (N : ℝ))))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (b - r) hbr).comp
      tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-(b - r) * (N : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.rpow_one] using h
    simpa using (tendsto_const_nhds (x := a₁)).mul h'
  have ht3 : Tendsto (fun N : ℕ ↦ c * Real.exp (-(d - r) * (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hdr)))
  have hsum : Tendsto (fun N : ℕ ↦ a₀ * Real.exp (-(b - r) * (N : ℝ)) +
      a₁ * ((N : ℝ) * Real.exp (-(b - r) * (N : ℝ))) + c * Real.exp (-(d - r) * (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (ht1.add ht2).add ht3
  filter_upwards [hsum.eventually (ge_mem_nhds zero_lt_one)] with N hS
  have heq : (a₀ + a₁ * (N : ℝ)) * Real.exp (-b * (N : ℝ)) + c * Real.exp (-d * (N : ℝ)) =
      (a₀ * Real.exp (-(b - r) * (N : ℝ)) +
        a₁ * ((N : ℝ) * Real.exp (-(b - r) * (N : ℝ))) +
        c * Real.exp (-(d - r) * (N : ℝ))) * Real.exp (-r * (N : ℝ)) := by
    have h1 : Real.exp (-b * (N : ℝ)) =
        Real.exp (-(b - r) * (N : ℝ)) * Real.exp (-r * (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-d * (N : ℝ)) =
        Real.exp (-(d - r) * (N : ℝ)) * Real.exp (-r * (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  rw [heq]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hS

private lemma log_partitionFn_ge_event_prob_le {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β t : ℝ} (hβ0 : 0 < β) (hβc : β < criticalInvTemp P γ) (ht : 0 < t) :
    let c_fe : ℝ := (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1)
    0 < c_fe ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (stdGaussian (DisorderSpace N P)).real
        {G : DisorderSpace N P |
          β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 - t ≤
            (1 / (N : ℝ)) * Real.log (partitionFn γ β G)}ᶜ ≤
        Real.exp (-c_fe * (N : ℝ)) := by
  have hξ := hγ.covSeries_one_pos
  refine ⟨by positivity, ?_⟩
  have hfe := hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp hγ hβ0.le hβc
  rw [hasAnnealedFreeEnergyLimit_iff] at hfe
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfe.eventually (lt_mem_nhds (show
    β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 - t / 2 <
      β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 by linarith)))
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hfe_N := (hN₀ N ((le_max_left _ _).trans hN)).le
  have hsub : {G : DisorderSpace N P |
        β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 - t ≤
          (1 / (N : ℝ)) * Real.log (partitionFn γ β G)}ᶜ ⊆
      {G : DisorderSpace N P |
        t / 2 ≤ freeEnergy N P γ β - (1 / (N : ℝ)) * Real.log (partitionFn γ β G)} := by
    intro G hG; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
    rw [Set.mem_ofPred_eq]; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_freeEnergy_sub_log_partitionFn_ge_le hN1 hγ hβ0 (by positivity)).trans_eq ?_
  congr 1; ring

private lemma shatteringCluster_gibbsMeasure_le {N P : ℕ} (hN1 : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : pSpinCovSeries γ 1 = 1) {β ε_reg r_proof R_proof η t : ℝ} (hβ_pos : 0 < β)
    (hr_nn : 0 ≤ r_proof) (hr_half : r_proof ≤ 1 / 2) (hN_pos : (0 : ℝ) < N)
    {G : DisorderSpace N P} {σ₀ : Fin N → Bool}
    (hZ_lo : Real.exp ((N : ℝ) * (β ^ 2 / 2 + Real.log 2 - t)) ≤ partitionFn γ β G)
    (hexp_coeff : Real.binEntropy r_proof + (1 + ε_reg / 2) * β ^ 2 -
      (β ^ 2 / 2 + Real.log 2 - t) ≤ -η) :
    (gibbsMeasure γ β G).real (shatteringCluster γ β ε_reg r_proof R_proof G σ₀) ≤
      ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by
  classical
  have hterm_le : ∀ σ ∈ shatteringCluster γ β ε_reg r_proof R_proof G σ₀,
      Real.exp (β * hamiltonian γ G σ) ≤
        Real.exp ((1 + ε_reg / 2) * β ^ 2 * (N : ℝ)) := by
    intro σ hσ; refine Real.exp_le_exp.mpr ?_
    have hnear := (mem_shatteringRegularSet_iff.mp (mem_shatteringCluster_iff.mp hσ).1).1
    rw [mem_energyNearLevelSet_iff, hξ, mul_one] at hnear
    have hH_le : hamiltonian γ G σ ≤ (1 + ε_reg / 2) * ((N : ℝ) * β) :=
      (div_le_iff₀ (mul_pos hN_pos hβ_pos)).mp (by linarith [(abs_le.mp hnear).2])
    nlinarith [mul_le_mul_of_nonneg_left hH_le hβ_pos.le]
  have hsum_le :
      (∑ σ : Fin N → Bool,
        (shatteringCluster γ β ε_reg r_proof R_proof G σ₀).indicator
          (fun σ ↦ Real.exp (β * hamiltonian γ G σ)) σ) ≤
        ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy r_proof) *
          Real.exp ((1 + ε_reg / 2) * β ^ 2 * (N : ℝ)) := by
    calc (∑ σ : Fin N → Bool,
          (shatteringCluster γ β ε_reg r_proof R_proof G σ₀).indicator
            (fun σ ↦ Real.exp (β * hamiltonian γ G σ)) σ)
        ≤ ∑ σ : Fin N → Bool, if normHammingDist σ₀ σ ≤ r_proof then
            Real.exp ((1 + ε_reg / 2) * β ^ 2 * (N : ℝ)) else 0 := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          by_cases hσ : σ ∈ shatteringCluster γ β ε_reg r_proof R_proof G σ₀
          · rw [Set.indicator_of_mem hσ,
              ite_eq_left_iff.mpr fun h ↦ absurd (mem_shatteringCluster_iff.mp hσ).2 h]
            exact hterm_le σ hσ
          · rw [Set.indicator_of_notMem hσ]; split_ifs <;> positivity
      _ = ((Finset.univ.filter (fun σ : Fin N → Bool ↦
            normHammingDist σ₀ σ ≤ r_proof)).card : ℝ) *
            Real.exp ((1 + ε_reg / 2) * β ^ 2 * (N : ℝ)) := by
          simp [Finset.sum_ite]
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (card_normHammingBall_le hN1 σ₀ hr_nn hr_half) (Real.exp_pos _).le
  rw [gibbsMeasure_real_apply]
  calc _ ≤ (((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy r_proof) *
          Real.exp ((1 + ε_reg / 2) * β ^ 2 * (N : ℝ))) /
          Real.exp ((N : ℝ) * (β ^ 2 / 2 + Real.log 2 - t)) :=
        div_le_div₀ (by positivity) hsum_le (Real.exp_pos _) hZ_lo
    _ = ((N + 1 : ℕ) : ℝ) *
          Real.exp ((N : ℝ) * (Real.binEntropy r_proof + (1 + ε_reg / 2) * β ^ 2 -
            (β ^ 2 / 2 + Real.log 2 - t))) := by
        rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        calc (N : ℝ) * (Real.binEntropy r_proof + (1 + ε_reg / 2) * β ^ 2 -
                (β ^ 2 / 2 + Real.log 2 - t))
            ≤ (N : ℝ) * (-η) := mul_le_mul_of_nonneg_left hexp_coeff hN_pos.le
          _ = -η * (N : ℝ) := by ring

/-- **Theorem 1.1 (`thm:main1`, sharp radii)**: for every $\varepsilon' \in (0, 1)$, there exist
$p_0 \ge 4$ and $\delta > 0$ such that for every $p \ge p_0$, setting $r = 1 / p^{1+\delta}$ and
$R = \delta / p$ (satisfying $0 < r$, $3r < R < 1/2$), for every
$\beta \in [(1+\varepsilon')\sqrt{(2\log p)/p}, (1-\varepsilon')\sqrt{2\log 2}]$, there exist
$c = c(\beta, \varepsilon', p) > 0$, $N_0 \ge 1$, and for each $N \ge N_0$ a $\mathbf{G}$-measurable
partition $(\mathcal{C}_i)_{i < m}$ of nonempty disjoint clusters inside
$S_{(1-\varepsilon')\beta}(\mathbf{G})$ with diameter $\le rN$, pairwise separation $\ge RN$,
$\mathbb{E} \max_{i < m} \mu_{\beta, \mathbf{G}}(\mathcal{C}_i) \le e^{-cN}$, and
$\mathbb{E}\mu_{\beta, \mathbf{G}}(\bigcup_{i < m} \mathcal{C}_i) \ge 1 - e^{-cN}$. -/
theorem shattering_purePSpin {ε' : ℝ} (hε'0 : 0 < ε') :
    ∃ (p₀ : ℕ) (δ : ℝ), 4 ≤ p₀ ∧ 0 < δ ∧
      ∀ p : ℕ, p₀ ≤ p →
        let γ := purePSpinWeights p
        let r : ℝ := 1 / (p : ℝ) ^ (1 + δ)
        let R : ℝ := δ / (p : ℝ)
        0 < r ∧ 3 * r < R ∧ R < 1 / 2 ∧
        ∀ β : ℝ,
          (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ β →
          β ≤ (1 - ε') * Real.sqrt (2 * Real.log 2) →
          ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
            ∃ (m : DisorderSpace N p → ℕ)
              (C : DisorderSpace N p → ℕ → Set (Fin N → Bool)),
              Measurable m ∧
              (∀ i : ℕ, ∀ σ : Fin N → Bool,
                MeasurableSet {G : DisorderSpace N p | σ ∈ C G i}) ∧
              (∀ G : DisorderSpace N p, ∀ i : ℕ, i < m G →
                (C G i).Nonempty ∧
                C G i ⊆ energySuperLevelSet γ ((1 - ε') * β) G) ∧
              (∀ G : DisorderSpace N p, ∀ i j : ℕ, i < m G → j < m G → i ≠ j →
                Disjoint (C G i) (C G j)) ∧
              (∀ G : DisorderSpace N p, ∀ i : ℕ, i < m G →
                ∀ σ₁ ∈ C G i, ∀ σ₂ ∈ C G i, (hammingDist σ₁ σ₂ : ℝ) ≤ r * (N : ℝ)) ∧
              (∀ G : DisorderSpace N p, ∀ i j : ℕ, i < m G → j < m G → i ≠ j →
                R * (N : ℝ) ≤ setHammingDist (C G i) (C G j)) ∧
              (∫ G : DisorderSpace N p,
                (if h : 0 < m G then
                  (Finset.range (m G)).sup' (Finset.nonempty_range_iff.mpr h.ne')
                    (fun i ↦ (gibbsMeasure γ β G).real (C G i))
                else 0) ∂stdGaussian (DisorderSpace N p) ≤
                Real.exp (-c * (N : ℝ))) ∧
              (1 - Real.exp (-c * (N : ℝ)) ≤
                ∫ G : DisorderSpace N p,
                  (gibbsMeasure γ β G).real (⋃ i < m G, C G i)
                  ∂stdGaussian (DisorderSpace N p)) := by
  rcases le_or_gt 1 ε' with hε'1 | hε'1
  · have hlim : Tendsto (fun p : ℕ ↦ (3 : ℝ) * (p : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
    refine ⟨max p₀ 4, 1 / 10, le_max_right _ _, by norm_num, fun p hp ↦ ?_⟩
    have hp4 : 4 ≤ p := (le_max_right _ _).trans hp
    have hp_pos : (0 : ℝ) < p := by positivity
    have hr_pos : 0 < 1 / (p : ℝ) ^ (1 + (1 / 10 : ℝ)) := by positivity
    have h3r_lt_R : 3 * (1 / (p : ℝ) ^ (1 + (1 / 10 : ℝ))) < (1 / 10 : ℝ) / (p : ℝ) := by
      have hlt := hp₀ p ((le_max_left _ _).trans hp)
      have heq : 3 * (p : ℝ) ^ (-(1 / 10 : ℝ)) = 3 / (p : ℝ) ^ (1 / 10 : ℝ) := by
        rw [Real.rpow_neg hp_pos.le]; ring
      have hrpow : (p : ℝ) ^ (1 + (1 / 10 : ℝ)) = (p : ℝ) * (p : ℝ) ^ (1 / 10 : ℝ) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      calc 3 * (1 / (p : ℝ) ^ (1 + (1 / 10 : ℝ)))
          = (3 / (p : ℝ) ^ (1 / 10 : ℝ)) / (p : ℝ) := by rw [hrpow]; ring
        _ < (1 / 10 : ℝ) / (p : ℝ) := div_lt_div_of_pos_right (by linarith) hp_pos
    have hR_lt : (1 / 10 : ℝ) / (p : ℝ) < 1 / 2 := by
      have : (4 : ℝ) ≤ p := by exact_mod_cast hp4
      calc (1 / 10 : ℝ) / (p : ℝ) ≤ (1 / 10 : ℝ) / 4 := by gcongr
        _ < 1 / 2 := by norm_num
    refine ⟨hr_pos, h3r_lt_R, hR_lt, fun β hβ_lo hβ_hi ↦ False.elim ?_⟩
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlo_pos : 0 < (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by positivity
    have hhi_nonpos : (1 - ε') * Real.sqrt (2 * Real.log 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε'1) (Real.sqrt_nonneg _)
    linarith
  obtain ⟨p₁, δ₀, c', hp₁, hδ₀0, hδ₀14, hc'0, hparams⟩ := soft_ogp_purePSpin (half_pos hε'0)
  obtain ⟨p₂, hp₂4, hp₂⟩ := exists_purePSpin_soft_ogp_window_nonempty hε'0 hε'1
  set δ : ℝ := δ₀ / 2
  have hδ0 : 0 < δ := half_pos hδ₀0
  have hδ18 : δ < 1 / 8 := by dsimp [δ]; linarith
  have hL_lt : (1 - ε') ^ 2 * Real.log 2 < Real.log 2 :=
    mul_lt_of_lt_one_left (Real.log_pos one_lt_two) (by nlinarith)
  set η : ℝ := (Real.log 2 - (1 - ε') ^ 2 * Real.log 2) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hε_lim :
      Tendsto (fun p : ℕ ↦ c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c')).mul tendsto_log_div_nat_atTop.sqrt
  have hbin_lim :
      Tendsto (fun p : ℕ ↦ Real.binEntropy (1 / (2 * (p : ℝ) ^ (1 + δ₀)))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-(1 + δ₀))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 + δ₀)).comp tendsto_natCast_atTop_atTop
    have harg' : Tendsto (fun p : ℕ ↦ 1 / (2 * (p : ℝ) ^ (1 + δ₀))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 + δ₀))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hrpow
      refine h0.congr' (eventually_ge_atTop 1 |>.mono fun p hp ↦ ?_)
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [Real.rpow_neg hp_pos.le]; simp; ring
    have hcomp := Real.binEntropy_continuous.continuousAt.tendsto.comp harg'
    rw [Real.binEntropy_zero] at hcomp; exact hcomp
  have h3r_lim : Tendsto (fun p : ℕ ↦ 3 * (p : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
      ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop)
  obtain ⟨p₃, hp₃⟩ := eventually_atTop.mp (hε_lim.eventually (gt_mem_nhds (lt_min hε'0
    (div_pos (div_pos hη_pos (by norm_num : (0 : ℝ) < 4)) (Real.log_pos one_lt_two)))))
  obtain ⟨p₄, hp₄⟩ := eventually_atTop.mp
    (hbin_lim.eventually (gt_mem_nhds (div_pos hη_pos (by norm_num : (0 : ℝ) < 4))))
  obtain ⟨p₅, hp₅⟩ := eventually_atTop.mp (h3r_lim.eventually (gt_mem_nhds hδ0))
  refine ⟨max p₁ (max p₂ (max p₃ (max p₄ p₅))), δ,
    le_trans hp₂4 (le_trans (le_max_left _ _) (le_max_right _ _)), hδ0, fun p hp ↦ ?_⟩
  have hp_p₁ : p₁ ≤ p := (le_max_left _ _).trans hp
  have hp_p₂ : p₂ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hp_p₃ : p₃ ≤ p :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp
  have hp_p₄ : p₄ ≤ p := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hp
  have hp_p₅ : p₅ ≤ p := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hp
  have hp4 : 4 ≤ p := le_trans hp₂4 hp_p₂
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_le : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  set γ := purePSpinWeights p
  have hγ : IsFiniteMixture p γ := isFiniteMixture_purePSpinWeights hp2
  have hξ : pSpinCovSeries γ 1 = 1 := by simp [γ, hp2]
  set r : ℝ := 1 / (p : ℝ) ^ (1 + δ)
  set R : ℝ := δ / (p : ℝ)
  have hr_pos : 0 < r := by positivity
  have h3r_lt_R : 3 * r < R := by
    have hlt := hp₅ p hp_p₅
    have heq : 3 * (p : ℝ) ^ (-δ) = 3 / (p : ℝ) ^ δ := by rw [Real.rpow_neg hp_pos.le]; ring
    have hrpow : (p : ℝ) ^ (1 + δ) = (p : ℝ) * (p : ℝ) ^ δ := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    calc 3 * r = (3 / (p : ℝ) ^ δ) / (p : ℝ) := by dsimp [r]; rw [hrpow]; ring
      _ < δ / (p : ℝ) := div_lt_div_of_pos_right (by linarith) hp_pos
  have hR_lt : R < 1 / 2 := by
    calc R = δ / (p : ℝ) := rfl
      _ ≤ (1 / 8 : ℝ) / 4 :=
          div_le_div₀ (by norm_num) hδ18.le (by norm_num) (by exact_mod_cast hp4)
      _ < 1 / 2 := by norm_num
  refine ⟨hr_pos, h3r_lt_R, hR_lt, fun β hβ_lo hβ_hi ↦ ?_⟩
  obtain ⟨hlbq0, hlbq_ubq, hubq1, hε_ogp0, hε_ogp1, hexp_lt, hogp_all⟩ := hparams p hp_p₁
  obtain ⟨-, -, hwin_c⟩ := hp₂ p hp_p₂
  set ε_ogp : ℝ := c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hβ_ogp_lo : (1 + ε' / 2) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) < β := by
    have hsq_pos : 0 < Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by positivity
    nlinarith
  have hβ_top : β < Real.sqrt (2 * Real.log 2) := by
    have hsq2 : 0 < Real.sqrt (2 * Real.log 2) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two))
    nlinarith
  have hβ_c : β < criticalInvTemp p γ := lt_of_le_of_lt hβ_hi hwin_c
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ_ogp_lo
  obtain ⟨c_ogp, hc_ogp, N₁, hN₁, hogp, -⟩ := hogp_all β hβ_ogp_lo hβ_top hβ_c
  obtain ⟨c_typ, hc_typ, N₂, hN₂, htyp⟩ :=
    expected_gibbsMeasure_energyNearLevelSet_ge hγ hβ_pos hβ_c hε_ogp0
  set r_proof : ℝ := 1 / (2 * (p : ℝ) ^ (1 + δ₀))
  set R_proof : ℝ := δ₀ / (2 * (p : ℝ))
  set ε_reg : ℝ := 2 * ε_ogp
  have hr_proof_nn : 0 ≤ r_proof := by positivity
  have hr_proof_half : r_proof ≤ 1 / 2 := by
    have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 + δ₀) := Real.one_le_rpow hp1_le (by linarith)
    dsimp [r_proof]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3r_proof_le : 3 * r_proof ≤ R_proof := by
    have h1 : (p : ℝ) ^ (-δ₀) = 1 / (p : ℝ) ^ δ₀ := by rw [Real.rpow_neg hp_pos.le, one_div]
    have h2 : 1 / (p : ℝ) ^ δ₀ < δ₀ / 6 := h1 ▸ hexp_lt
    have hrpow : (p : ℝ) ^ (1 + δ₀) = (p : ℝ) * (p : ℝ) ^ δ₀ := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    calc 3 * r_proof = (3 / 2 : ℝ) / (p : ℝ) * (1 / (p : ℝ) ^ δ₀) := by
          dsimp [r_proof]; rw [hrpow]; ring
      _ ≤ (3 / 2 : ℝ) / (p : ℝ) * (δ₀ / 6) := mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = δ₀ / (4 * (p : ℝ)) := by ring
      _ ≤ R_proof := by dsimp [R_proof]; gcongr; norm_num
  have h2r_proof_le : 2 * r_proof ≤ R_proof := by linarith
  have hr_proof_le_r : r_proof ≤ r := by
    have hpow_le : (p : ℝ) ^ (1 + δ) ≤ 2 * (p : ℝ) ^ (1 + δ₀) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hp1_le (by dsimp [δ]; linarith : 1 + δ ≤ 1 + δ₀)
      linarith [Real.rpow_pos_of_pos hp_pos (1 + δ₀)]
    exact one_div_le_one_div_of_le (by positivity) hpow_le
  have hR_proof_eq : R_proof = R := by dsimp [R_proof, R, δ]; ring
  have hε_ogp_le : ε_ogp ≤ ε' := (hp₃ p hp_p₃).le.trans (min_le_left _ _)
  have hε_log2 : ε_ogp * Real.log 2 ≤ η / 4 :=
    (le_div_iff₀ (Real.log_pos one_lt_two)).mp ((hp₃ p hp_p₃).le.trans (min_le_right _ _))
  have hbin_le : Real.binEntropy r_proof ≤ η / 4 := (hp₄ p hp_p₄).le
  set t : ℝ := η / 4
  have ht_pos : 0 < t := by positivity
  obtain ⟨hc_fe, N₃, hN₃, hAc_prob⟩ := log_partitionFn_ge_event_prob_le hγ hβ_pos hβ_c ht_pos
  set c_fe : ℝ := (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1)
  set c : ℝ := min (min c_ogp c_typ) (min c_fe η) / 2
  have hc_pos : 0 < c := by
    dsimp [c]; exact half_pos (lt_min (lt_min hc_ogp hc_typ) (lt_min hc_fe hη_pos))
  have hc_lt_ogp : c < c_ogp := by
    dsimp [c]; linarith [min_le_left c_ogp c_typ, min_le_left (min c_ogp c_typ) (min c_fe η)]
  have hc_lt_typ : c < c_typ := by
    dsimp [c]; linarith [min_le_right c_ogp c_typ, min_le_left (min c_ogp c_typ) (min c_fe η)]
  have hc_lt_fe : c < c_fe := by
    dsimp [c]; linarith [min_le_left c_fe η, min_le_right (min c_ogp c_typ) (min c_fe η)]
  have hc_lt_η : c < η := by
    dsimp [c]; linarith [min_le_right c_fe η, min_le_right (min c_ogp c_typ) (min c_fe η)]
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    (eventually_poly_exp_add_exp_le (a₀ := 1) (a₁ := 0) (c := 1) hc_lt_ogp hc_lt_typ)
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
    (eventually_poly_exp_add_exp_le (a₀ := 1) (a₁ := 1) (c := 1) hc_lt_η hc_lt_fe)
  set N₀ : ℕ := max (max N₁ N₂) (max N₃ (max N₄ N₅))
  have hN₀1 : 1 ≤ N₀ := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c, hc_pos, N₀, hN₀1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀1.trans hN
  have hN_N₁ : N₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN_N₂ : N₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN_N₃ : N₃ ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
  have hN_N₄ : N₄ ≤ N :=
    (le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_N₅ : N₅ ≤ N :=
    (le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  let m := shatteringClusterCount (N := N) (P := p) γ β ε_reg r_proof R_proof
  let C := shatteringClusterAt (N := N) (P := p) γ β ε_reg r_proof R_proof
  refine ⟨m, C, shatteringClusterCount_measurable γ β ε_reg r_proof R_proof,
    fun i σ ↦ measurableSet_mem_shatteringClusterAt γ β ε_reg r_proof R_proof i σ, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact fun G i hi ↦ ⟨shatteringClusterAt_nonempty hr_proof_nn G hi,
      shatteringClusterAt_subset_energySuperLevelSet hN1 hγ.covSeries_one_pos hβ_pos
        (by dsimp [ε_reg]; linarith) r_proof R_proof G i⟩
  · exact fun G i j hi hj hij ↦ shatteringClusterAt_disjoint hN1 hγ.covSeries_one_pos hβ_pos
      hr_proof_nn h2r_proof_le G hi hj hij
  · exact fun G i hi σ₁ hσ₁ σ₂ hσ₂ ↦ (shatteringClusterAt_diam_le hN1 hγ.covSeries_one_pos
      hβ_pos h2r_proof_le G hi hσ₁ hσ₂).trans (mul_le_mul_of_nonneg_right hr_proof_le_r
      (Nat.cast_nonneg N))
  · exact fun G i j hi hj hij ↦ hR_proof_eq ▸ shatteringClusterAt_setHammingDist_ge hN1
      hγ.covSeries_one_pos hβ_pos hr_proof_nn h3r_proof_le G hi hj hij
  · let maxMass : DisorderSpace N p → ℝ := fun G ↦
      if h : 0 < m G then
        (Finset.range (m G)).sup' (Finset.nonempty_range_iff.mpr h.ne')
          (fun i ↦ (gibbsMeasure γ β G).real (C G i))
      else 0
    have hm_le : ∀ G : DisorderSpace N p, m G ≤ 2 ^ N :=
      shatteringClusterCount_le_two_pow γ β ε_reg r_proof R_proof
    have hmax_meas : Measurable maxMass := by
      have hmax_eq : maxMass = fun G ↦ ∑ k ∈ Finset.range (2 ^ N + 1), if m G = k then
          (if hk : 0 < k then (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne')
            (fun i ↦ (gibbsMeasure γ β G).real (C G i)) else 0) else 0 := by
        funext G
        rw [Finset.sum_eq_single (m G) (fun _ _ hk ↦ by simp [hk.symm])
          (fun hnm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm_le G))) hnm)]
        simp [maxMass]
      rw [hmax_eq]
      refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite
        ((shatteringClusterCount_measurable γ β ε_reg r_proof R_proof) (MeasurableSet.singleton k))
        ?_ measurable_const
      split_ifs with hk
      · exact measurable_finset_sup' (Finset.range k) (Finset.nonempty_range_iff.mpr hk.ne') _
          fun i _ ↦ measurable_gibbsMeasure_real_pred_local γ β (fun G ↦ C G i)
          (measurableSet_mem_shatteringClusterAt γ β ε_reg r_proof R_proof i)
      · exact measurable_const
    have hmax_le1 : ∀ G : DisorderSpace N p, 0 ≤ maxMass G ∧ maxMass G ≤ 1 := fun G ↦ by
      dsimp [maxMass]; split_ifs with h
      · exact ⟨le_trans measureReal_nonneg (Finset.le_sup'
            (fun i ↦ (gibbsMeasure γ β G).real (C G i)) (Finset.mem_range.mpr h)),
          Finset.sup'_le _ _ fun _ _ ↦ measureReal_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hmax_int : Integrable maxMass (stdGaussian (DisorderSpace N p)) :=
      (integrable_const (1 : ℝ)).mono' hmax_meas.aestronglyMeasurable
        (ae_of_all _ fun G ↦ by rw [Real.norm_of_nonneg (hmax_le1 G).1]; exact (hmax_le1 G).2)
    let A : Set (DisorderSpace N p) :=
      {G : DisorderSpace N p | β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 - t ≤
        (1 / (N : ℝ)) * Real.log (partitionFn γ β G)}
    have hA_compl_meas : MeasurableSet Aᶜ :=
      (measurableSet_le measurable_const
        (measurable_const.mul (measurable_partitionFn_shattering γ β).log)).compl
    have hexp_coeff :
        Real.binEntropy r_proof + (1 + ε_reg / 2) * β ^ 2 - (β ^ 2 / 2 + Real.log 2 - t) ≤
          -η := by
      have hε_eq : ε_reg / 2 = ε_ogp := by dsimp [ε_reg]; ring
      have hβ_sq : β ^ 2 / 2 ≤ (1 - ε') ^ 2 * Real.log 2 := by
        have hsq := pow_le_pow_left₀ hβ_pos.le hβ_hi 2
        rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)] at hsq
        linarith
      have h1m_sq : (1 - ε') ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hβ2_le : β ^ 2 ≤ 2 * Real.log 2 := by
        linarith [mul_le_mul_of_nonneg_right h1m_sq (Real.log_pos one_lt_two).le]
      have hε_prod : ε_ogp * β ^ 2 ≤ ε_ogp * (2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left hβ2_le hε_ogp0.le
      have hhalf_eq : (1 + ε_ogp) * β ^ 2 - (β ^ 2 / 2 + Real.log 2 - t) =
          β ^ 2 / 2 - Real.log 2 + ε_ogp * β ^ 2 + t := by ring
      rw [hε_eq, show Real.binEntropy r_proof + (1 + ε_ogp) * β ^ 2 -
          (β ^ 2 / 2 + Real.log 2 - t) =
          Real.binEntropy r_proof + (β ^ 2 / 2 - Real.log 2) + ε_ogp * β ^ 2 + t by ring]
      have hη_def : Real.log 2 - (1 - ε') ^ 2 * Real.log 2 = 2 * η := by dsimp [η]; ring
      linarith [hbin_le, hβ_sq, hε_prod, hε_log2, hη_def,
        show t = η / 4 from rfl]
    have hpt_bound : ∀ G : DisorderSpace N p,
        maxMass G ≤
          ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) +
            Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G := by
      intro G
      by_cases hG : G ∈ A
      · rw [Set.indicator_of_notMem (by simpa using hG), add_zero]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        have hZ_lo : Real.exp ((N : ℝ) * (β ^ 2 / 2 + Real.log 2 - t)) ≤ partitionFn γ β G := by
          rw [Set.mem_ofPred_eq, hξ, mul_one] at hG
          have hmul := mul_le_mul_of_nonneg_left hG hNpos.le
          rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at hmul
          exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (partitionFn_pos γ β G))
        have hclust_le : ∀ i < m G,
            (gibbsMeasure γ β G).real (C G i) ≤
              ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) := by
          intro i hi
          obtain ⟨σ₀, _, heq_C⟩ := exists_shatteringClusterAt_rep G hi
          change (gibbsMeasure γ β G).real (shatteringClusterAt γ β ε_reg r_proof R_proof G i) ≤ _
          rw [heq_C]
          exact shatteringCluster_gibbsMeasure_le hN1 hξ hβ_pos hr_proof_nn hr_proof_half hNpos
            hZ_lo hexp_coeff
        dsimp [maxMass]; split_ifs with hm0
        · exact Finset.sup'_le _ _ fun i hi ↦ hclust_le i (Finset.mem_range.mp hi)
        · positivity
      · rw [Set.indicator_of_mem hG]
        linarith [(hmax_le1 G).2,
          show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) by positivity]
    have hint_rhs : Integrable (fun G : DisorderSpace N p ↦
        ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G)
        (stdGaussian (DisorderSpace N p)) :=
      (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hA_compl_meas)
    calc ∫ G : DisorderSpace N p, maxMass G ∂stdGaussian (DisorderSpace N p)
        ≤ ∫ G : DisorderSpace N p,
            (((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) + Aᶜ.indicator (fun _ ↦ (1 : ℝ)) G)
            ∂stdGaussian (DisorderSpace N p) := integral_mono hmax_int hint_rhs hpt_bound
      _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) +
            (stdGaussian (DisorderSpace N p)).real Aᶜ := by
          rw [integral_add (integrable_const _)
              ((integrable_const (1 : ℝ)).indicator hA_compl_meas),
            integral_const, probReal_univ, one_smul, integral_indicator hA_compl_meas,
            setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-η * (N : ℝ)) + Real.exp (-c_fe * (N : ℝ)) :=
          add_le_add le_rfl (hAc_prob N hN_N₃)
      _ ≤ Real.exp (-c * (N : ℝ)) := by
          simpa [Nat.cast_add, Nat.cast_one, add_comm, one_mul] using hN₅ N hN_N₅
  · have hbiUnion : ∀ G : DisorderSpace N p,
        (⋃ i < m G, C G i) = shatteringRegularSet γ β ε_reg r_proof R_proof G :=
      fun G ↦ biUnion_shatteringClusterAt_eq hN1 hγ.covSeries_one_pos hβ_pos hr_proof_nn
        h2r_proof_le G
    simp_rw [hbiUnion]
    have hreg_int := integrable_gibbsMeasure_real_pred_local (N := N) (P := p) γ β
      (shatteringRegularSet γ β ε_reg r_proof R_proof)
      (measurableSet_mem_shatteringRegularSet γ β ε_reg r_proof R_proof)
    have hnear_int := integrable_gibbsMeasure_real_pred_local (N := N) (P := p) γ β
      (energyNearLevelSet γ β ε_ogp)
      (measurableSet_mem_energyNearLevelSet γ β ε_ogp)
    set lbq : ℝ := 1 - δ₀ / (p : ℝ)
    set ubq : ℝ := 1 - 1 / (p : ℝ) ^ (1 + δ₀)
    have hogp_int := integrable_gibbsMeasure_real_pred_local (N := N) (P := p) γ β
      (fun G ↦ {σ : Fin N → Bool | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
        lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq})
      (fun σ ↦ measurableSet_exists_energySuperLevelSet γ ((1 - ε_ogp) * β)
        (fun σ' ↦ lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq))
    have hpt_cov : ∀ G : DisorderSpace N p,
        (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε_ogp G) -
          (gibbsMeasure γ β G).real {σ : Fin N → Bool |
            ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq} ≤
          (gibbsMeasure γ β G).real (shatteringRegularSet γ β ε_reg r_proof R_proof G) := by
      intro G
      have hsub : energyNearLevelSet γ β ε_ogp G ⊆
          shatteringRegularSet γ β ε_reg r_proof R_proof G ∪
            {σ : Fin N → Bool | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq} := by
        intro σ hnear
        by_cases hreg : σ ∈ shatteringRegularSet γ β ε_reg r_proof R_proof G
        · exact Or.inl hreg
        · right
          rw [mem_shatteringRegularSet_iff, show ε_reg / 2 = ε_ogp by dsimp [ε_reg]; ring] at hreg
          push Not at hreg
          obtain ⟨σ', hsup, hr_le, hR_le⟩ := hreg hnear
          have hR2 : 2 * R_proof = δ₀ / (p : ℝ) := by dsimp [R_proof]; ring
          have hr2 : 2 * r_proof = 1 / (p : ℝ) ^ (1 + δ₀) := by dsimp [r_proof]; ring
          exact ⟨σ', hsup,
            by
              rw [pSpinOverlap_eq_one_sub_two_normHammingDist hN1]
              dsimp [lbq]
              linarith,
            by
              rw [pSpinOverlap_eq_one_sub_two_normHammingDist hN1]
              dsimp [ubq]
              linarith⟩
      linarith [(measureReal_mono hsub (measure_ne_top (gibbsMeasure γ β G) _)).trans
        (measureReal_union_le _ _)]
    have hnear_ge := htyp N hN_N₂
    have hogp_prod := hogp 0 (by norm_num : (0 : ℝ) ∈ Icc 0 1) N hN_N₁
    simp only [gaussianCorrInterp_zero] at hogp_prod
    have hfst :
        ∫ q : DisorderSpace N p × DisorderSpace N p,
          (gibbsMeasure γ β q.1).real
            {σ : Fin N → Bool | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) q.1,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
          ∂((stdGaussian (DisorderSpace N p)).prod (stdGaussian (DisorderSpace N p))) =
        ∫ G : DisorderSpace N p,
          (gibbsMeasure γ β G).real
            {σ : Fin N → Bool | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
          ∂stdGaussian (DisorderSpace N p) := by
      simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] using
        (integral_fun_fst (μ := stdGaussian (DisorderSpace N p))
          (ν := stdGaussian (DisorderSpace N p))
          (fun G ↦ (gibbsMeasure γ β G).real
            {σ : Fin N → Bool | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}))
    change ∫ q : DisorderSpace N p × DisorderSpace N p,
        (gibbsMeasure γ β q.1).real
          {σ : Fin N → Bool | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) q.1,
            lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂((stdGaussian (DisorderSpace N p)).prod (stdGaussian (DisorderSpace N p))) ≤
      Real.exp (-c_ogp * (N : ℝ)) at hogp_prod
    rw [hfst] at hogp_prod
    have hint_le := integral_mono (hnear_int.sub hogp_int) hreg_int hpt_cov
    dsimp only [Pi.sub_apply] at hint_le
    have hint_sub :
        (∫ G : DisorderSpace N p,
          ((gibbsMeasure γ β G).real (energyNearLevelSet γ β ε_ogp G) -
            (gibbsMeasure γ β G).real {σ : Fin N → Bool |
              ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
                lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq})
          ∂stdGaussian (DisorderSpace N p)) =
        (∫ G : DisorderSpace N p, (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε_ogp G)
          ∂stdGaussian (DisorderSpace N p)) -
        (∫ G : DisorderSpace N p,
          (gibbsMeasure γ β G).real {σ : Fin N → Bool |
            ∃ σ' ∈ energySuperLevelSet γ ((1 - ε_ogp) * β) G,
              lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
          ∂stdGaussian (DisorderSpace N p)) :=
      integral_sub hnear_int hogp_int
    have hsum_exp : Real.exp (-c_ogp * (N : ℝ)) + Real.exp (-c_typ * (N : ℝ)) ≤
        Real.exp (-c * (N : ℝ)) := by simpa using hN₄ N hN_N₄
    linarith [hnear_ge, hogp_prod, hint_le, hint_sub, hsum_exp]

/-- Disproof of the $p$-independent rate claim $c = c(\varepsilon) > 0$ in Theorem 1.1: for every
$\varepsilon' \in (0, 1)$, no tuple $(p_0, c, \delta)$ with $c > 0$ independent of $p$ can satisfy
Theorem 1.1 across all $p \ge p_0$ at $\beta = (1+\varepsilon')\sqrt{(2\log p)/p}$. -/
theorem not_shattering_purePSpin_uniform_rate {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1) :
    ¬ ∃ (p₀ : ℕ) (c δ : ℝ), 4 ≤ p₀ ∧ 0 < c ∧ 0 < δ ∧
      ∀ p : ℕ, p₀ ≤ p →
        let γ := purePSpinWeights p
        let r : ℝ := 1 / (p : ℝ) ^ (1 + δ)
        let R : ℝ := δ / (p : ℝ)
        ∀ β : ℝ,
          (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ β →
          β ≤ (1 - ε') * Real.sqrt (2 * Real.log 2) →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
            ∃ (m : DisorderSpace N p → ℕ)
              (C : DisorderSpace N p → ℕ → Set (Fin N → Bool)),
              (∀ G : DisorderSpace N p, ∀ i : ℕ, i < m G →
                ∀ σ₁ ∈ C G i, ∀ σ₂ ∈ C G i, (hammingDist σ₁ σ₂ : ℝ) ≤ r * (N : ℝ)) ∧
              (∀ G : DisorderSpace N p, ∀ i j : ℕ, i < m G → j < m G → i ≠ j →
                R * (N : ℝ) ≤ setHammingDist (C G i) (C G j)) ∧
              (1 - Real.exp (-c * (N : ℝ)) ≤
                ∫ G : DisorderSpace N p,
                  (gibbsMeasure γ β G).real (⋃ i < m G, C G i)
                  ∂stdGaussian (DisorderSpace N p)) := by
  rintro ⟨p₀, c, δ, hp₀4, hc0, hδ0, hclaim⟩
  have hβ_lim : Tendsto
      (fun p : ℕ ↦ (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun p : ℕ ↦ 2 * (Real.log (p : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_div_nat_atTop
    have h0 : Tendsto (fun p : ℕ ↦ (1 + ε') * Real.sqrt (2 * (Real.log (p : ℝ) / (p : ℝ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 + ε')).mul h2.sqrt
    exact h0.congr fun p ↦ by rw [mul_div_assoc]
  have hRHS_pos : 0 < (1 - ε') * Real.sqrt (2 * Real.log 2) :=
    mul_pos (sub_pos.mpr hε'1) (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two)))
  have hp_rR_lim : Tendsto (fun p : ℕ ↦ (2 : ℝ) * (p : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop)
  have hp_rR : ∀ᶠ p : ℕ in atTop, 2 * (p : ℝ) ^ (-δ) < δ :=
    hp_rR_lim.eventually (gt_mem_nhds hδ0)
  have hp_R1_lim : Tendsto (fun p : ℕ ↦ δ / (p : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := δ)).mul tendsto_inv_atTop_nhds_zero_nat
  have hp_R1 : ∀ᶠ p : ℕ in atTop, δ / (p : ℝ) < 1 :=
    hp_R1_lim.eventually (gt_mem_nhds one_pos)
  obtain ⟨p, hp_ge, hp_c, hp_hi, hp_rR_val, hp_R1_val⟩ :=
    ((eventually_ge_atTop p₀).and
      ((hβ_lim.eventually (gt_mem_nhds (by positivity : 0 < c / 8))).and
        ((hβ_lim.eventually (gt_mem_nhds hRHS_pos)).and (hp_rR.and hp_R1)))).exists
  have hp4 : 4 ≤ p := le_trans hp₀4 hp_ge
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hγ : IsFiniteMixture p (purePSpinWeights p) := isFiniteMixture_purePSpinWeights hp2
  have hξ : pSpinCovSeries (purePSpinWeights p) 1 = 1 := by simp [hp2]
  set r : ℝ := 1 / (p : ℝ) ^ (1 + δ)
  set R : ℝ := δ / (p : ℝ)
  set β : ℝ := (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))
  have h4β_lt : 4 * β < c / 2 := by dsimp [β] at *; linarith
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt_R : r < R := by
    have hrpow : (p : ℝ) ^ (1 + δ) = (p : ℝ) * (p : ℝ) ^ δ := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    have h2 : 2 / (p : ℝ) ^ δ < δ := by
      simpa [Real.rpow_neg hp_pos.le, div_eq_mul_inv] using hp_rR_val
    have h2r : 2 * r < R := by
      calc 2 * r = (2 / (p : ℝ) ^ δ) / (p : ℝ) := by dsimp [r]; rw [hrpow]; ring
        _ < δ / (p : ℝ) := div_lt_div_of_pos_right h2 hp_pos
    linarith
  obtain ⟨N₀, hN₀, hN_all⟩ := hclaim p hp_ge β le_rfl hp_hi.le
  have hN_exp : ∀ᶠ N : ℕ in atTop,
      Real.exp (-c * (N : ℝ)) < (1 / 4 : ℝ) * Real.exp (-4 * β * (N : ℝ)) := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) * Real.exp ((c - 4 * β) * (N : ℝ)))
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < c - 4 * β))).const_mul_atTop
        (by norm_num)
    filter_upwards [hlim.eventually_gt_atTop 1] with N hN_gt
    have hrew : Real.exp (-c * (N : ℝ)) =
        (Real.exp ((c - 4 * β) * (N : ℝ)))⁻¹ * Real.exp (-4 * β * (N : ℝ)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hinv : (Real.exp ((c - 4 * β) * (N : ℝ)))⁻¹ < 1 / 4 := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]; linarith
    rw [hrew]; exact mul_lt_mul_of_pos_right hinv (Real.exp_pos _)
  have hN_gap : ∀ᶠ N : ℕ in atTop, 2 < (R - r) * (N : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hr_lt_R)).eventually_gt_atTop 2
  obtain ⟨N, hN_ge, hN3, hN_exp_val, hN_gap_val⟩ :=
    ((eventually_ge_atTop N₀).and ((eventually_ge_atTop 3).and (hN_exp.and hN_gap))).exists
  have hN1 : 1 ≤ N := hN₀.trans hN_ge
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set k : ℕ := Nat.floor (r * (N : ℝ)) + 1
  have hk_gt : r * (N : ℝ) < (k : ℝ) := by
    dsimp [k]; push_cast; exact Nat.lt_floor_add_one (r * (N : ℝ))
  have hk_lt_R : (k : ℝ) < R * (N : ℝ) := by
    have hk_le : (k : ℝ) ≤ r * (N : ℝ) + 1 := by
      dsimp [k]; push_cast; linarith [Nat.floor_le (mul_nonneg hr_nn hNpos.le)]
    linarith
  have hk_le_N : k ≤ N :=
    (Nat.cast_lt (α := ℝ)).mp (hk_lt_R.trans (by nlinarith [hp_R1_val, hNpos])) |>.le
  obtain ⟨m, C, hdiam, hsep, hcov⟩ := hN_all N hN_ge
  let U : DisorderSpace N p → Set (Fin N → Bool) := fun G ↦ ⋃ i < m G, C G i
  let f : DisorderSpace N p → ℝ := fun G ↦ (gibbsMeasure (purePSpinWeights p) β G).real (U G)
  have hf_int : Integrable f (stdGaussian (DisorderSpace N p)) := by
    by_contra hnot; rw [integral_undef hnot] at hcov
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -c * (N : ℝ) < 0)]
  let g : DisorderSpace N p → ℝ := fun G ↦ (gibbsMeasure (purePSpinWeights p) β G).real (U G)ᶜ
  have hg_eq : g = fun G ↦ 1 - f G := by
    ext G; linarith [probReal_add_probReal_compl (μ := gibbsMeasure (purePSpinWeights p) β G)
      (s := U G) MeasurableSet.of_discrete]
  have hg_int : Integrable g (stdGaussian (DisorderSpace N p)) := by
    rw [hg_eq]; exact (integrable_const 1).sub hf_int
  have hg_int_le : ∫ G : DisorderSpace N p, g G ∂stdGaussian (DisorderSpace N p) ≤
      Real.exp (-c * (N : ℝ)) := by
    rw [hg_eq, integral_sub (integrable_const 1) hf_int, integral_const, probReal_univ, one_smul]
    linarith
  have hslice_compl : ∀ (G : DisorderSpace N p) {σ : Fin N → Bool}, σ ∈ U G →
      ∀ σ' ∈ overlapSlice σ k, σ' ∈ (U G)ᶜ := by
    intro G σ hσ σ' hσ' hσ'U
    simp only [U, Set.mem_iUnion, exists_prop] at hσ hσ'U
    obtain ⟨i, hi, hσi⟩ := hσ; obtain ⟨j, hj, hσ'j⟩ := hσ'U
    have hk_eq : (hammingDist σ σ' : ℝ) = (k : ℝ) := by
      exact_mod_cast mem_overlapSlice_iff.mp hσ'
    by_cases hij : i = j
    · subst hij; linarith [hdiam G i hi σ hσi σ' hσ'j]
    · linarith [(le_setHammingDist_iff ⟨σ, hσi⟩ ⟨σ', hσ'j⟩).mp (hsep G i j hi hj hij) σ hσi σ'
        hσ'j]
  let Ggood : Set (DisorderSpace N p) :=
    {G : DisorderSpace N p |
      ∀ τ : Fin N → Bool, |hamiltonian (purePSpinWeights p) G τ| ≤ 2 * (N : ℝ)}
  have hGgood_meas : MeasurableSet Ggood := by
    have heq : Ggood = ⋂ τ : Fin N → Bool,
        {G : DisorderSpace N p | |hamiltonian (purePSpinWeights p) G τ| ≤ 2 * (N : ℝ)} := by
      ext G; simp [Ggood]
    rw [heq]; refine MeasurableSet.iInter fun τ ↦ ?_
    simp_rw [hamiltonian_eq_inner_spinFeature]
    exact measurableSet_le
      (innerSL ℝ (spinFeature (P := p) (purePSpinWeights p) τ)).continuous.abs.measurable
      measurable_const
  have hGgood_prob : (1 / 2 : ℝ) ≤ (stdGaussian (DisorderSpace N p)).real Ggood := by
    have hcompl_le : (stdGaussian (DisorderSpace N p)).real Ggoodᶜ ≤ 1 / 2 := by
      have heq_c : Ggoodᶜ = ⋃ τ : Fin N → Bool,
          {G : DisorderSpace N p | 2 * (N : ℝ) < |hamiltonian (purePSpinWeights p) G τ|} := by
        ext G; simp [Ggood]
      have hterm_le (τ : Fin N → Bool) :
          (stdGaussian (DisorderSpace N p)).real
            {G : DisorderSpace N p | 2 * (N : ℝ) < |hamiltonian (purePSpinWeights p) G τ|} ≤
            2 * Real.exp (-2 * (N : ℝ)) := by
        have hsub : {G : DisorderSpace N p | 2 * (N : ℝ) < |hamiltonian (purePSpinWeights p) G τ|} ⊆
            {G : DisorderSpace N p | 2 * (N : ℝ) ≤ |hamiltonian (purePSpinWeights p) G τ -
              ∫ y, hamiltonian (purePSpinWeights p) y τ ∂stdGaussian (DisorderSpace N p)|} := by
          intro G hG
          have hint0 : ∫ y : DisorderSpace N p, hamiltonian (purePSpinWeights p) y τ
              ∂stdGaussian (DisorderSpace N p) = 0 := by
            simp_rw [hamiltonian_eq_inner_spinFeature]
            exact integral_strongDual_stdGaussian
              (innerSL ℝ (spinFeature (P := p) (purePSpinWeights p) τ))
          rw [Set.mem_ofPred_eq] at hG ⊢; rw [hint0, sub_zero]; exact hG.le
        refine (measureReal_mono hsub (measure_ne_top _ _)).trans
          ((measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
            (lipschitzWith_hamiltonian hN1 hγ τ) (by positivity)).trans_eq ?_)
        congr 2
        have hsq : (Real.sqrt ((N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1)) ^ 2 = (N : ℝ) :=
          by rw [hξ, mul_one, Real.sq_sqrt hNpos.le]
        change -((2 * (N : ℝ)) ^ 2) /
            (2 * (Real.sqrt ((N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1)) ^ 2) = _
        rw [hsq]; field_simp [hNpos.ne']
      have hbase_le : 2 * Real.exp (-2 : ℝ) ≤ 1 / 2 := by
        have hexp_ge : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hexp2 : (4 : ℝ) < Real.exp 2 := by
          have : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
          have heq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have hinv : Real.exp (-2 : ℝ) < 1 / 4 := by
          rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
        linarith
      calc (stdGaussian (DisorderSpace N p)).real Ggoodᶜ
          ≤ ∑ _τ : Fin N → Bool, 2 * Real.exp (-2 * (N : ℝ)) := by
            rw [heq_c]
            exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun τ _ ↦ hterm_le τ)
        _ = 2 * (2 * Real.exp (-2 : ℝ)) ^ N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              show Real.exp (-2 * (N : ℝ)) = (Real.exp (-2 : ℝ)) ^ N by
                rw [← Real.exp_nat_mul]; congr 1; ring, mul_pow]; ring
        _ ≤ 2 * (1 / 2 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) hbase_le N).trans
              (pow_le_pow_of_le_one (by positivity) (by norm_num) hN3)) zero_le_two
        _ ≤ 1 / 2 := by norm_num
    linarith [probReal_add_probReal_compl (μ := stdGaussian (DisorderSpace N p)) hGgood_meas]
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  have hg_good : ∀ G ∈ Ggood, (1 / 2 : ℝ) * Real.exp (-4 * β * (N : ℝ)) ≤ g G := by
    intro G hG
    classical
    have hpair_ge : (N.choose k : ℝ) * Real.exp (-4 * β * (N : ℝ)) * f G ≤
        ∑ σ : Fin N → Bool, ∑ σ' : Fin N → Bool,
          if σ ∈ U G ∧ hammingDist σ σ' = k then
            (gibbsMeasure (purePSpinWeights p) β G).real {σ'} else 0 := by
      have hf_eq : f G = ∑ σ : Fin N → Bool,
          if σ ∈ U G then (gibbsMeasure (purePSpinWeights p) β G).real {σ} else 0 := by
        dsimp [f]; rw [gibbsMeasure_real_apply, Finset.sum_div]
        exact Fintype.sum_congr _ _ fun σ ↦ by by_cases hmem : σ ∈ U G <;> simp [hmem]
      rw [hf_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      by_cases hσ : σ ∈ U G
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h]
        have hrew : (∑ σ' : Fin N → Bool, if σ ∈ U G ∧ hammingDist σ σ' = k then
              (gibbsMeasure (purePSpinWeights p) β G).real {σ'} else 0) =
            ∑ σ' ∈ overlapSlice σ k, (gibbsMeasure (purePSpinWeights p) β G).real {σ'} := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext σ'; simp [hσ, mem_overlapSlice_iff]
        rw [hrew]
        calc (N.choose k : ℝ) * Real.exp (-4 * β * (N : ℝ)) *
              (gibbsMeasure (purePSpinWeights p) β G).real {σ}
            = ∑ _σ' ∈ overlapSlice σ k,
                Real.exp (-4 * β * (N : ℝ)) * (gibbsMeasure (purePSpinWeights p) β G).real {σ} :=
              by rw [Finset.sum_const, card_overlapSlice_local, nsmul_eq_mul]; ring
          _ ≤ ∑ σ' ∈ overlapSlice σ k, (gibbsMeasure (purePSpinWeights p) β G).real {σ'} :=
              Finset.sum_le_sum fun σ' _ ↦ by
                rw [gibbsMeasure_real_singleton, gibbsMeasure_real_singleton, ← mul_div_assoc,
                  ← Real.exp_add]
                refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
                  (partitionFn_pos _ _ _).le
                have hdiff : -4 * (N : ℝ) ≤ hamiltonian (purePSpinWeights p) G σ' -
                    hamiltonian (purePSpinWeights p) G σ := by
                  linarith [(abs_le.mp (hG σ)).2, (abs_le.mp (hG σ')).1]
                linarith [mul_le_mul_of_nonneg_left hdiff hβ_nn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have hpair_le :
        (∑ σ : Fin N → Bool, ∑ σ' : Fin N → Bool,
          if σ ∈ U G ∧ hammingDist σ σ' = k then
            (gibbsMeasure (purePSpinWeights p) β G).real {σ'} else 0) ≤
        (N.choose k : ℝ) * g G := by
      rw [Finset.sum_comm]
      have hg_eq' : g G = ∑ σ' : Fin N → Bool,
          if σ' ∈ (U G)ᶜ then (gibbsMeasure (purePSpinWeights p) β G).real {σ'} else 0 := by
        dsimp [g]; rw [gibbsMeasure_real_apply, Finset.sum_div]
        exact Fintype.sum_congr _ _ fun σ' ↦ by by_cases hmem : σ' ∈ (U G)ᶜ <;> simp [hmem]
      rw [hg_eq', Finset.mul_sum]
      refine Finset.sum_le_sum fun σ' _ ↦ ?_
      by_cases hσ' : σ' ∈ (U G)ᶜ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ' h]
        calc (∑ σ : Fin N → Bool, if σ ∈ U G ∧ hammingDist σ σ' = k then
              (gibbsMeasure (purePSpinWeights p) β G).real {σ'} else 0)
            ≤ ∑ σ : Fin N → Bool, if hammingDist σ' σ = k then
                (gibbsMeasure (purePSpinWeights p) β G).real {σ'} else 0 := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              split_ifs with h1 h2 h2
              · exact le_rfl
              · exact absurd ((hammingDist_comm σ' σ).trans h1.2) h2
              · exact measureReal_nonneg
              · exact le_rfl
          _ = ∑ _σ ∈ overlapSlice σ' k, (gibbsMeasure (purePSpinWeights p) β G).real {σ'} := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext σ; simp [mem_overlapSlice_iff]
          _ = (N.choose k : ℝ) * (gibbsMeasure (purePSpinWeights p) β G).real {σ'} := by
              rw [Finset.sum_const, card_overlapSlice_local, nsmul_eq_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ', mul_zero]
        have hzero : ∀ σ : Fin N → Bool, ¬ (σ ∈ U G ∧ hammingDist σ σ' = k) := fun σ ⟨hσ, hk_eq⟩ ↦
          hσ' (hslice_compl G hσ σ' (mem_overlapSlice_iff.mpr hk_eq))
        simp [hzero]
    have hchoose_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_le_N
    have hge_f : Real.exp (-4 * β * (N : ℝ)) * f G ≤ g G :=
      (mul_le_mul_iff_right₀ hchoose_pos).mp
        (le_trans (by ring_nf; exact le_rfl) (hpair_ge.trans hpair_le))
    have hfg : f G + g G = 1 := by rw [hg_eq]; ring
    have h4bn : 0 ≤ 4 * β * (N : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hβ_nn) hNpos.le
    have hexp_le1 : Real.exp (-4 * β * (N : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hg_nn : 0 ≤ g G := measureReal_nonneg
    nlinarith
  have hind_le : ∀ G : DisorderSpace N p,
      Ggood.indicator (fun _ ↦ (1 / 2 : ℝ) * Real.exp (-4 * β * (N : ℝ))) G ≤ g G := fun G ↦ by
    by_cases hG : G ∈ Ggood
    · rw [Set.indicator_of_mem hG]; exact hg_good G hG
    · rw [Set.indicator_of_notMem hG]; exact measureReal_nonneg
  have hfinal := (integral_mono ((integrable_const _).indicator hGgood_meas)
    hg_int hind_le).trans hg_int_le
  rw [integral_indicator_const _ hGgood_meas, smul_eq_mul, mul_comm] at hfinal
  have hquarter : (1 / 4 : ℝ) * Real.exp (-4 * β * (N : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (-4 * β * (N : ℝ)) *
        (stdGaussian (DisorderSpace N p)).real Ggood := by
    have := mul_le_mul_of_nonneg_left hGgood_prob
      (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-4 * β * (N : ℝ)))
    linarith
  linarith

end Papers.arxiv_2412_03511
