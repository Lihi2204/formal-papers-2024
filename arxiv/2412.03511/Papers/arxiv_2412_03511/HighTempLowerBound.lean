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

public import Papers.arxiv_2412_03511.FreeEnergy
public import Papers.arxiv_2412_03511.SliceComparison

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Papers.arxiv_2412_03511.PurePSpinAnalytic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# High-Temperature Annealed Free-Energy Lower Bounds for $\beta_c$

Second-moment and Talagrand truncated second-moment lower bounds on the critical inverse
temperature $\beta_c$ (under standard Lean axioms) for Ahmed El Alaoui, *Near-optimal shattering
in the Ising pure $p$-spin and rarity of solutions returned by stable algorithms*
(`arXiv:2412.03511`, Section 1, line 151, and Theorems 1.1 and 3.1).

## Main declarations

- `Papers.arxiv_2412_03511.inv_sqrt_two_covSeries_le_criticalInvTemp`,
  `Papers.arxiv_2412_03511.criticalInvTemp_pos`:
  for every nontrivial finite-degree mixture $\gamma$, $0 < 1 / \sqrt{2 \xi(1)} \le \beta_c$.
- `Papers.arxiv_2412_03511.purePSpin_sub_exp_le_criticalInvTemp`:
  Talagrand-type truncated second-moment lower bound $(1 - 2^{-p}) \sqrt{2 \log 2} \le \beta_c(p)$
  for every pure $p$-spin model with $p \ge 4$.
- `Papers.arxiv_2412_03511.tendsto_criticalInvTemp_purePSpin`,
  `Papers.arxiv_2412_03511.eventually_purePSpin_lt_criticalInvTemp`,
  `Papers.arxiv_2412_03511.exists_purePSpin_lt_criticalInvTemp`:
  convergence $\beta_c(p) \to \sqrt{2\log 2}$ as $p \to \infty$ and eventual/quantitative strict
  inequalities $\beta < \beta_c(p)$ for all $\beta < \sqrt{2\log 2}$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, line 151: lower bound $(1 - 2^{-p})\sqrt{2\log 2} \le \beta_c$ (proved here via a
    self-contained truncated second-moment argument for all $p \ge 4$, yielding the full
    large-$p$ asymptotic limit $\beta_c(p) \to \sqrt{2\log 2}$ needed by Theorems 1.1 and 3.1).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Hamming slice cardinalities and second-moment integrability -/

private lemma card_overlapSlice {N : ℕ} (σ₀ : Fin N → Bool) {k : ℕ} (_hk : k ≤ N) :
    (overlapSlice σ₀ k).card = N.choose k := by
  have hcard : N.choose k = ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij
    (fun (σ' : Fin N → Bool) (_ : σ' ∈ overlapSlice σ₀ k) ↦
      Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ σ' i) ?_ ?_ ?_
  · intro σ' hσ'
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    simpa [hammingDist] using mem_overlapSlice_iff.mp hσ'
  · intro σ₁ _ σ₂ _ hset
    funext i
    have hiff : (σ₀ i ≠ σ₁ i) ↔ (σ₀ i ≠ σ₂ i) := by
      simpa [Finset.ext_iff] using Finset.ext_iff.mp hset i
    cases h0 : σ₀ i <;> cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
  · intro s hs
    obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
    refine ⟨fun i ↦ if i ∈ s then !(σ₀ i) else σ₀ i, mem_overlapSlice_iff.mpr ?_, ?_⟩
    · rw [hammingDist]
      have hfilt :
          (Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ if i ∈ s then !(σ₀ i) else σ₀ i) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with his <;> cases σ₀ i <;> simp [his]
      rw [hfilt, hscard]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with his <;> cases σ₀ i <;> simp [his]

private lemma hasLaw_inner_stdGaussian {N P : ℕ} (v : DisorderSpace N P) :
    HasLaw (fun G : DisorderSpace N P ↦ ⟪v, G⟫)
      (gaussianReal 0 (NNReal.mk (‖v‖ ^ 2) (sq_nonneg _)))
      (stdGaussian (DisorderSpace N P)) := by
  let L : StrongDual ℝ (DisorderSpace N P) := innerSL ℝ v
  refine ⟨L.measurable.aemeasurable, ?_⟩
  change (stdGaussian (DisorderSpace N P)).map L = _
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 1; ext
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  have hL : L = innerSL ℝ v := rfl
  rw [hL, innerSL_apply_norm]
  rfl

private lemma integrable_exp_mul_inner_sum_stdGaussian {N P : ℕ} (v₁ v₂ : DisorderSpace N P)
    (t : ℝ) :
    Integrable (fun G : DisorderSpace N P ↦ Real.exp (t * (⟪v₁, G⟫ + ⟪v₂, G⟫)))
      (stdGaussian (DisorderSpace N P)) := by
  simp_rw [← inner_add_left]
  exact (hasLaw_inner_stdGaussian (v₁ + v₂)).integrable_comp (integrable_exp_mul_gaussianReal t)

private lemma integral_exp_mul_hamiltonian_pair {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (t : ℝ) (σ₁ σ₂ : Fin N → Bool) :
    ∫ G : DisorderSpace N P,
        Real.exp (t * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂))
        ∂stdGaussian (DisorderSpace N P) =
      Real.exp
        (t ^ 2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))) := by
  simp_rw [hamiltonian_eq_inner_spinFeature, ← inner_add_left]
  set v : DisorderSpace N P := spinFeature (P := P) γ σ₁ + spinFeature (P := P) γ σ₂
  have hmgf := mgf_gaussianReal (hasLaw_inner_stdGaussian v) t
  have hnorm_v : ‖v‖ ^ 2 =
      2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)) := by
    dsimp [v]
    rw [norm_add_sq_real, norm_spinFeature_sq hN hγ σ₁, norm_spinFeature_sq hN hγ σ₂,
      inner_spinFeature_eq hN hγ]
    ring
  simp only [mgf, NNReal.coe_mk, hnorm_v, zero_mul, zero_add] at hmgf
  refine hmgf.trans ?_
  congr 1; ring

private lemma integrable_partitionFn_sq {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Integrable (fun G : DisorderSpace N P ↦ partitionFn γ β G ^ 2)
      (stdGaussian (DisorderSpace N P)) := by
  have heq : (fun G : DisorderSpace N P ↦ partitionFn γ β G ^ 2) =
      fun G ↦ ∑ p : (Fin N → Bool) × (Fin N → Bool),
        Real.exp (β * (hamiltonian γ G p.1 + hamiltonian γ G p.2)) := by
    funext G
    rw [sq, partitionFn_def, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Real.exp_add, ← mul_add]
  rw [heq]
  refine integrable_finsetSum _ fun p _ ↦ ?_
  simp_rw [hamiltonian_eq_inner_spinFeature]
  exact integrable_exp_mul_inner_sum_stdGaussian _ _ β

private lemma memLp_partitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    MemLp (fun G : DisorderSpace N P ↦ partitionFn γ β G) 2 (stdGaussian (DisorderSpace N P)) := by
  refine memLp_two_iff_integrable_sq ?_ |>.mpr (integrable_partitionFn_sq γ β)
  have hcont : Continuous (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
    have h : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
        fun G ↦ ∑ σ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) := by
      funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
    rw [h]
    exact continuous_finsetSum _ fun σ _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)
  exact hcont.aestronglyMeasurable

/-! ### Annealed limit transfer from polynomial lower tail and Gaussian concentration -/

private lemma hasAnnealedFreeEnergyLimit_of_poly_tail {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β a M : ℝ} (hβ : 0 < β) (ha : 0 < a) (hM : 0 < M)
    (htail : ∀ N : ℕ, 1 ≤ N →
      1 / (M * ((N + 1 : ℕ) : ℝ)) ≤
        (stdGaussian (DisorderSpace N P)).real
          {G : DisorderSpace N P |
            a * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) ≤
              partitionFn γ β G}) :
    HasAnnealedFreeEnergyLimit P γ β := by
  rw [hasAnnealedFreeEnergyLimit_iff]
  set C : ℝ := β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2
  let t : ℕ → ℝ := fun N ↦
    Real.sqrt (2 * β ^ 2 * pSpinCovSeries γ 1 * Real.log (2 * M * ((N + 1 : ℕ) : ℝ)) / (N : ℝ))
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hlog_le : ∀ N : ℕ, 1 ≤ N →
        Real.log (2 * M * ((N + 1 : ℕ) : ℝ)) ≤ 4 * (2 * M * ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
      intro N _
      have hpos : 0 < (2 * M * ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_rpow (by positivity)] at h1
      linarith
    have hdom_lim : Tendsto (fun N : ℕ ↦
        Real.sqrt (2 * β ^ 2 * pSpinCovSeries γ 1 *
          (4 * (2 * M) ^ (1 / 4 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) / (N : ℝ)))
        atTop (𝓝 0) := by
      have hfrac : Tendsto (fun N : ℕ ↦
          (((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
        have hrew : ∀ᶠ N : ℕ in atTop,
            (((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) =
              ((1 + 1 / (N : ℝ)) ^ (1 / 4 : ℝ)) * ((N : ℝ) ^ (-(3 / 4 : ℝ))) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hadd : ((N + 1 : ℕ) : ℝ) = (N : ℝ) * (1 + 1 / (N : ℝ)) := by
            push_cast; field_simp [hNpos.ne']
          rw [hadd, Real.mul_rpow hNpos.le (by positivity)]
          have hpow : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
            congr 1; norm_num
          calc (N : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / (N : ℝ)) ^ (1 / 4 : ℝ) / (N : ℝ)
              = (1 + 1 / (N : ℝ)) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by ring
            _ = (1 + 1 / (N : ℝ)) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hpow]
        have h1 : Tendsto (fun N : ℕ ↦ (1 + 1 / (N : ℝ)) ^ (1 / 4 : ℝ)) atTop
            (𝓝 ((1 + 0) ^ (1 / 4 : ℝ))) :=
          ((tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)).rpow_const
            (Or.inl (by norm_num)))
        have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
        simpa using (h1.mul h2).congr' (hrew.mono fun _ h ↦ h.symm)
      have harg : Tendsto (fun N : ℕ ↦
          2 * β ^ 2 * pSpinCovSeries γ 1 * (4 * (2 * M) ^ (1 / 4 : ℝ)) *
            (((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hfrac)
      have harg' : Tendsto (fun N : ℕ ↦
          2 * β ^ 2 * pSpinCovSeries γ 1 *
            (4 * (2 * M) ^ (1 / 4 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) / (N : ℝ))
          atTop (𝓝 0) :=
        harg.congr fun N ↦ by ring
      simpa using harg'.sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_ hdom_lim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hξnn : 0 ≤ pSpinCovSeries γ 1 := hγ.covSeries_one_pos.le
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Nat.cast_nonneg N))
    calc Real.log (2 * M * ((N + 1 : ℕ) : ℝ))
        ≤ 4 * (2 * M * ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := hlog_le N hN
      _ = 4 * (2 * M) ^ (1 / 4 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hlog_a_lim : Tendsto (fun N : ℕ ↦ Real.log a / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log a)).mul tendsto_inv_atTop_nhds_zero_nat
  have hlo_lim : Tendsto (fun N : ℕ ↦ C + Real.log a / (N : ℝ) - t N) atTop (𝓝 C) := by
    simpa using ((tendsto_const_nhds.add hlog_a_lim).sub ht_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 / (2 * M))))
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN_large : 1 / (2 * M) ≤ (N : ℝ) := hN₁ N ((le_max_left _ _).trans hN)
    have harg_ge1 : 1 ≤ 2 * M * ((N + 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ 2 * M * (N : ℝ) := (div_le_iff₀' (by positivity : 0 < 2 * M)).mp hN_large
      have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * M)]
    have htN_nn : 0 ≤ t N := Real.sqrt_nonneg _
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have htail_N := htail N hN1
    let A : Set (DisorderSpace N P) :=
      {G : DisorderSpace N P |
        a * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) ≤
          partitionFn γ β G}
    let B : Set (DisorderSpace N P) :=
      {G : DisorderSpace N P |
        t N ≤ (1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β}
    have hB_le : (stdGaussian (DisorderSpace N P)).real B ≤
        1 / (2 * M * ((N + 1 : ℕ) : ℝ)) := by
      refine (measureReal_log_partitionFn_sub_freeEnergy_ge_le hN1 hγ hβ htN_nn).trans ?_
      have harg_pos : 0 < 2 * M * ((N + 1 : ℕ) : ℝ) := by positivity
      have hξnn : 0 ≤ pSpinCovSeries γ 1 := hγ.covSeries_one_pos.le
      have htsq : t N ^ 2 =
          2 * β ^ 2 * pSpinCovSeries γ 1 * Real.log (2 * M * ((N + 1 : ℕ) : ℝ)) / (N : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg harg_ge1)) hNpos.le)
      have hexp : -(N : ℝ) * t N ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1) =
          -Real.log (2 * M * ((N + 1 : ℕ) : ℝ)) := by
        rw [htsq]
        have hξ0 : pSpinCovSeries γ 1 ≠ 0 := hγ.covSeries_one_pos.ne'
        have hden : 2 * β ^ 2 * pSpinCovSeries γ 1 ≠ 0 := by positivity
        field_simp [hNpos.ne', hden, hξ0]
      rw [hexp, Real.exp_neg, Real.exp_log harg_pos, one_div]
    have hB_lt_A : (stdGaussian (DisorderSpace N P)).real B <
        (stdGaussian (DisorderSpace N P)).real A := by
      have hstrict : 1 / (2 * M * ((N + 1 : ℕ) : ℝ)) < 1 / (M * ((N + 1 : ℕ) : ℝ)) := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        have hp : 0 < M * ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
      exact hB_le.trans_lt (hstrict.trans_le htail_N)
    have hnot_sub : ¬ A ⊆ B := fun hsub ↦
      hB_lt_A.not_ge (measureReal_mono hsub (measure_ne_top _ _))
    obtain ⟨G, hGA, hGB⟩ := Set.not_subset.mp hnot_sub
    have hlog_ge : C + Real.log a / (N : ℝ) ≤ (1 / (N : ℝ)) * Real.log (partitionFn γ β G) := by
      have hG_pos : 0 < a * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) :=
        by positivity
      have hlog := Real.log_le_log hG_pos hGA
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul ha.ne' (pow_pos zero_lt_two N).ne', Real.log_pow, Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hNpos.le)
      refine le_trans ?_ hmul
      dsimp [C]
      field_simp [hNpos.ne']
      ring_nf; rfl
    have hnot : ¬ t N ≤ (1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β := hGB
    change ¬ t N ≤ 1 / (N : ℝ) * Real.log (partitionFn γ β G) - freeEnergy N P γ β at hnot
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact freeEnergy_le_annealed hN hγ β

/-! ### General-mixture high-temperature bound $1 / \sqrt{2 \xi(1)} \le \beta_c$ -/

private lemma integral_partitionFn_sq_le_of_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : β ^ 2 * pSpinCovSeries γ 1 ≤ 1 / 2) :
    ∫ G : DisorderSpace N P, partitionFn γ β G ^ 2 ∂stdGaussian (DisorderSpace N P) ≤
      ((N + 1 : ℕ) : ℝ) * (∫ G : DisorderSpace N P, partitionFn γ β G
        ∂stdGaussian (DisorderSpace N P)) ^ 2 := by
  have heq_sq : (fun G : DisorderSpace N P ↦ partitionFn γ β G ^ 2) =
      fun G ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) := by
    funext G
    rw [sq, partitionFn_def, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [← Real.exp_add, ← mul_add]
  have hint_pair (σ₁ σ₂ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N P ↦
        Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)))
        (stdGaussian (DisorderSpace N P)) := by
    simp_rw [hamiltonian_eq_inner_spinFeature]
    exact integrable_exp_mul_inner_sum_stdGaussian _ _ β
  have hint_row (σ₁ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N P ↦
        ∑ σ₂ : Fin N → Bool, Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)))
        (stdGaussian (DisorderSpace N P)) :=
    integrable_finsetSum _ fun σ₂ _ ↦ hint_pair σ₁ σ₂
  rw [heq_sq, integral_finsetSum _ fun σ₁ _ ↦ hint_row σ₁]
  simp_rw [integral_finsetSum _ fun σ₂ _ ↦ hint_pair _ σ₂,
    integral_exp_mul_hamiltonian_pair hN hγ β]
  rw [integral_partitionFn hN hγ β]
  have hsq_exp : ((2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)) ^ 2 =
      (2 : ℝ) ^ N * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    · ring
    · congr 1; push_cast; ring
  rw [hsq_exp]
  have hrow_le (σ₁ : Fin N → Bool) :
      ∑ σ₂ : Fin N → Bool,
        Real.exp (β ^ 2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))) ≤
        ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) := by
    have hdecomp : (∑ σ₂ : Fin N → Bool,
        Real.exp (β ^ 2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)))) =
        ∑ k ∈ Finset.range (N + 1), ∑ σ₂ ∈ overlapSlice σ₁ k,
          Real.exp (β ^ 2 * (N : ℝ) *
            (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))) := by
      have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N → Bool)))
        (t := Finset.range (N + 1)) (g := fun σ₂ ↦ hammingDist σ₁ σ₂)
        (fun σ₂ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          (by simpa using hammingDist_le_card_fintype (x := σ₁) (y := σ₂))))
        (fun σ₂ ↦ Real.exp (β ^ 2 * (N : ℝ) *
          (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))))
      rw [← hpart]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : (Finset.univ.filter fun σ₂ : Fin N → Bool ↦ hammingDist σ₁ σ₂ = k) =
          overlapSlice σ₁ k := by
        ext σ₂; simp [mem_overlapSlice_iff]
      rw [hfilt]
    rw [hdecomp]
    have hslice_le : ∀ k ∈ Finset.range (N + 1),
        ∑ σ₂ ∈ overlapSlice σ₁ k,
          Real.exp (β ^ 2 * (N : ℝ) *
            (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))) ≤
          (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) := by
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set u : ℝ := 1 - 2 * (k : ℝ) / (N : ℝ)
      have hu_Icc : u ∈ Icc (-1 : ℝ) 1 := by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hk_r : (k : ℝ) ≤ N := by exact_mod_cast hk_le
        have hk_div : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hk_r
        have hk_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNpos.le
        dsimp [u]
        exact ⟨by linarith [show 2 * (k : ℝ) / (N : ℝ) = 2 * ((k : ℝ) / (N : ℝ)) by ring],
          by linarith [show 2 * (k : ℝ) / (N : ℝ) = 2 * ((k : ℝ) / (N : ℝ)) by ring]⟩
      have hu_abs : |u| ≤ 1 := abs_le.mpr hu_Icc
      have hξ_le : β ^ 2 * pSpinCovSeries γ u ≤
          Real.log 2 - Real.binEntropy ((k : ℝ) / (N : ℝ)) := by
        have h1 : β ^ 2 * pSpinCovSeries γ u ≤ (1 / 2 : ℝ) * u ^ 2 := by
          have h2 : pSpinCovSeries γ u ≤ pSpinCovSeries γ 1 * u ^ 2 :=
            (le_abs_self _).trans (hγ.abs_covSeries_le_covSeries_one_mul_sq hu_abs)
          calc β ^ 2 * pSpinCovSeries γ u ≤ β ^ 2 * (pSpinCovSeries γ 1 * u ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
            _ = (β ^ 2 * pSpinCovSeries γ 1) * u ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) * u ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg u)
        have h2 : (1 / 2 : ℝ) * u ^ 2 ≤ Real.log 2 - Real.binEntropy ((1 - u) / 2) := by
          simpa [div_eq_mul_inv, mul_comm] using half_sq_le_log_two_sub_binEntropy hu_Icc
        have h3 : (1 - u) / 2 = (k : ℝ) / (N : ℝ) := by
          have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
          dsimp [u]; field_simp [hN0]; ring
        rw [h3] at h2
        exact h1.trans h2
      have hchoose : (N.choose k : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ u) ≤
          (2 : ℝ) ^ N := by
        have hch := Real.choose_le_exp_mul_binEntropy hN hk_le
        have hexp_le : Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) *
            Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ u) ≤ Real.exp ((N : ℝ) * Real.log 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hξ_le (Nat.cast_nonneg N)
          linarith
        have hlog2N : Real.exp ((N : ℝ) * Real.log 2) = (2 : ℝ) ^ N := by
          rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
        calc (N.choose k : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ u)
            ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) *
                Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ u) :=
              mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
          _ ≤ Real.exp ((N : ℝ) * Real.log 2) := hexp_le
          _ = (2 : ℝ) ^ N := hlog2N
      have hsum_eq : ∑ σ₂ ∈ overlapSlice σ₁ k,
          Real.exp (β ^ 2 * (N : ℝ) *
            (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))) =
          (N.choose k : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ u) *
            Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) := by
        have hterm (σ₂ : Fin N → Bool) (hσ₂ : σ₂ ∈ overlapSlice σ₁ k) :
            Real.exp (β ^ 2 * (N : ℝ) *
              (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂))) =
              Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ u) *
                Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) := by
          rw [pSpinOverlap_of_mem_overlapSlice hN hσ₂]
          change Real.exp (β ^ 2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ u)) = _
          rw [← Real.exp_add]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_overlapSlice σ₁ hk_le, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hchoose (Real.exp_pos _).le
    calc ∑ k ∈ Finset.range (N + 1), ∑ σ₂ ∈ overlapSlice σ₁ k,
          Real.exp (β ^ 2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)))
        ≤ ∑ _k ∈ Finset.range (N + 1),
            (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) :=
          Finset.sum_le_sum hslice_le
      _ = ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        Real.exp (β ^ 2 * (N : ℝ) * (pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)))
      ≤ ∑ _σ₁ : Fin N → Bool,
          ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1) :=
        Finset.sum_le_sum fun σ₁ _ ↦ hrow_le σ₁
    _ = ((N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N *
          Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- For every nontrivial finite-degree mixture $\gamma$, the static critical inverse temperature
satisfies $1 / \sqrt{2 \xi(1)} \le \beta_c$. -/
theorem inv_sqrt_two_covSeries_le_criticalInvTemp {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    1 / Real.sqrt (2 * pSpinCovSeries γ 1) ≤ criticalInvTemp P γ := by
  have hξ_pos : 0 < pSpinCovSeries γ 1 := hγ.covSeries_one_pos
  set β₀ : ℝ := 1 / Real.sqrt (2 * pSpinCovSeries γ 1)
  have hβ₀_pos : 0 < β₀ := one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two hξ_pos))
  have hβ₀_sq : β₀ ^ 2 * pSpinCovSeries γ 1 = 1 / 2 := by
    dsimp [β₀]
    rw [one_div_pow, Real.sq_sqrt (mul_pos zero_lt_two hξ_pos).le]
    field_simp [hξ_pos.ne']
  have hlim : HasAnnealedFreeEnergyLimit P γ β₀ := by
    refine hasAnnealedFreeEnergyLimit_of_poly_tail hγ hβ₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 4) fun N hN ↦ ?_
    have hEZ : ∫ G : DisorderSpace N P, partitionFn γ β₀ G ∂stdGaussian (DisorderSpace N P) =
        (2 : ℝ) ^ N * Real.exp (β₀ ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) :=
      integral_partitionFn hN hγ β₀
    have hEZ_pos : 0 < ∫ G : DisorderSpace N P, partitionFn γ β₀ G
        ∂stdGaussian (DisorderSpace N P) := hEZ.symm ▸ by positivity
    have hpz := paley_zygmund_ge (memLp_partitionFn γ β₀)
      (ae_of_all _ fun G ↦ (partitionFn_pos γ β₀ G).le) hEZ_pos
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h2m := integral_partitionFn_sq_le_of_le hN hγ hβ₀_sq.le
    have h2m_pos : 0 < ∫ G : DisorderSpace N P, partitionFn γ β₀ G ^ 2
        ∂stdGaussian (DisorderSpace N P) :=
      integral_sq_pos_of_integral_pos (memLp_partitionFn γ β₀) hEZ_pos
    have hfrac : 1 / ((4 : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤
        (1 - (1 / 2 : ℝ)) ^ 2 *
          (∫ G : DisorderSpace N P, partitionFn γ β₀ G ∂stdGaussian (DisorderSpace N P)) ^ 2 /
          ∫ G : DisorderSpace N P, partitionFn γ β₀ G ^ 2 ∂stdGaussian (DisorderSpace N P) := by
      rw [le_div_iff₀ h2m_pos]
      have hrew : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
      rw [hrew]
      calc 1 / ((4 : ℝ) * ((N + 1 : ℕ) : ℝ)) *
            ∫ G : DisorderSpace N P, partitionFn γ β₀ G ^ 2 ∂stdGaussian (DisorderSpace N P)
          ≤ 1 / ((4 : ℝ) * ((N + 1 : ℕ) : ℝ)) *
              (((N + 1 : ℕ) : ℝ) *
                (∫ G : DisorderSpace N P, partitionFn γ β₀ G
                  ∂stdGaussian (DisorderSpace N P)) ^ 2) :=
            mul_le_mul_of_nonneg_left h2m (by positivity)
        _ = 1 / 4 *
              (∫ G : DisorderSpace N P, partitionFn γ β₀ G
                ∂stdGaussian (DisorderSpace N P)) ^ 2 := by
            have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hN1]
    refine hfrac.trans (hpz.trans_eq ?_)
    congr 1; ext G
    simp only [Set.mem_ofPred_eq, hEZ, mul_assoc]
  rw [criticalInvTemp_def]
  have hbdd : BddAbove {β : ℝ | 0 ≤ β ∧ HasAnnealedFreeEnergyLimit P γ β} :=
    ⟨Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1), fun b h ↦ by
      by_contra hgt
      push Not at hgt
      have hlim_le : b ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 ≤
          b * Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) :=
        le_of_tendsto (hasAnnealedFreeEnergyLimit_iff.mp h.2)
          (eventually_ge_atTop 1 |>.mono fun N hN ↦ freeEnergy_le_sqrt_two_log_two hN hγ hgt)
      have hsq : (b * Real.sqrt (pSpinCovSeries γ 1) - Real.sqrt (2 * Real.log 2)) ^ 2 ≤ 0 := by
        have h1 : Real.sqrt (pSpinCovSeries γ 1) ^ 2 = pSpinCovSeries γ 1 := Real.sq_sqrt hξ_pos.le
        have h2 : Real.sqrt (2 * Real.log 2) ^ 2 = 2 * Real.log 2 :=
          Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)
        have h3 : Real.sqrt (pSpinCovSeries γ 1) * Real.sqrt (2 * Real.log 2) =
            Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) := by
          rw [← Real.sqrt_mul hξ_pos.le]; congr 1; ring
        have hexp :
            (b * Real.sqrt (pSpinCovSeries γ 1) - Real.sqrt (2 * Real.log 2)) ^ 2 =
              b ^ 2 * Real.sqrt (pSpinCovSeries γ 1) ^ 2 -
                2 * b * (Real.sqrt (pSpinCovSeries γ 1) * Real.sqrt (2 * Real.log 2)) +
                Real.sqrt (2 * Real.log 2) ^ 2 := by ring
        rw [hexp, h1, h2, h3]
        linarith
      have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      have heq : b = Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1) := by
        rw [Real.sqrt_div (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)]
        exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hξ_pos).ne' hz
      linarith⟩
  exact le_csSup hbdd ⟨hβ₀_pos.le, hlim⟩

/-- Strict positivity $0 < \beta_c$ of the static critical inverse temperature for every finite
mixture. -/
theorem criticalInvTemp_pos {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 < criticalInvTemp P γ :=
  lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two hγ.covSeries_one_pos)))
    (inv_sqrt_two_covSeries_le_criticalInvTemp hγ)

/-! ### Truncated partition function moments for pure $p$-spin ($p \ge 4$) -/

private noncomputable def truncPartitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) : ℝ :=
  ∑ σ : Fin N → Bool,
    if hamiltonian γ G σ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
      Real.exp (β * hamiltonian γ G σ)
    else 0

private lemma truncPartitionFn_nonneg {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    0 ≤ truncPartitionFn γ β G :=
  Finset.sum_nonneg fun σ _ ↦ by split_ifs <;> positivity

private lemma truncPartitionFn_le_partitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) :
    truncPartitionFn γ β G ≤ partitionFn γ β G := by
  rw [truncPartitionFn, partitionFn_def]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma measurable_truncPartitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Measurable (truncPartitionFn (N := N) (P := P) γ β) := by
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  have hH : Measurable (fun G : DisorderSpace N P ↦ hamiltonian γ G σ) := by
    simp_rw [hamiltonian_eq_inner_spinFeature]
    exact (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable
  exact Measurable.ite (measurableSet_le hH measurable_const)
    (Real.measurable_exp.comp (measurable_const.mul hH)) measurable_const

private lemma memLp_truncPartitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    MemLp (fun G : DisorderSpace N P ↦ truncPartitionFn γ β G) 2
      (stdGaussian (DisorderSpace N P)) := by
  refine (memLp_partitionFn γ β).mono (measurable_truncPartitionFn γ β).aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_of_nonneg (truncPartitionFn_nonneg γ β G),
    Real.norm_of_nonneg (partitionFn_pos γ β G).le]
  exact truncPartitionFn_le_partitionFn γ β G

private lemma integral_exp_mul_gaussianReal_Iic_half {v : ℝ≥0} (hv : v ≠ 0) (β : ℝ) :
    ∫ x : ℝ, (if x ≤ β * (v : ℝ) then Real.exp (β * x) else 0) ∂gaussianReal 0 v =
      (1 / 2 : ℝ) * Real.exp (β ^ 2 * (v : ℝ) / 2) := by
  have hv_pos : (0 : ℝ) < v := hv.bot_lt
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hpt : (fun x : ℝ ↦ gaussianPDFReal 0 v x •
      if x ≤ β * (v : ℝ) then Real.exp (β * x) else 0) =
      fun x : ℝ ↦ Real.exp (β ^ 2 * (v : ℝ) / 2) *
        (Set.Iic (β * (v : ℝ))).indicator (gaussianPDFReal (β * (v : ℝ)) v) x := by
    ext x
    rw [smul_eq_mul]
    by_cases hx : x ≤ β * (v : ℝ)
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) * Real.exp (β * x) =
          Real.exp (β ^ 2 * (v : ℝ) / 2) *
            Real.exp (-(x - β * (v : ℝ)) ^ 2 / (2 * (v : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hv_pos.ne']
        ring
      rw [mul_assoc, hexp]
      ring
    · simp only [hx, ↓reduceIte, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx)]
      ring
  rw [hpt, integral_const_mul]
  have hIic_eq : ∫ x : ℝ, (Set.Iic (β * (v : ℝ))).indicator (gaussianPDFReal (β * (v : ℝ)) v) x =
      1 / 2 := by
    have hmeas : (gaussianReal (β * (v : ℝ)) v).real (Set.Iic (β * (v : ℝ))) =
        ∫ x in Set.Iic (β * (v : ℝ)), gaussianPDFReal (β * (v : ℝ)) v x := by
      rw [Measure.real_def, gaussianReal_apply_eq_integral _ hv,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦
          gaussianPDFReal_nonneg _ _ _)]
    have hset_int : ∫ x : ℝ, (Set.Iic (β * (v : ℝ))).indicator (gaussianPDFReal (β * (v : ℝ)) v) x =
        (gaussianReal (β * (v : ℝ)) v).real (Set.Iic (β * (v : ℝ))) := by
      rw [hmeas, integral_indicator measurableSet_Iic]
    rw [hset_int]
    have hshift :
        (gaussianReal (β * (v : ℝ)) v).map (fun x : ℝ ↦ -(x - β * (v : ℝ)) / Real.sqrt v) =
        gaussianReal 0 1 := by
      have heq : (fun x : ℝ ↦ -(x - β * (v : ℝ)) / Real.sqrt v) =
          (fun x : ℝ ↦ (β * (v : ℝ) / Real.sqrt v) + x) ∘
            (fun x : ℝ ↦ (-(Real.sqrt v)⁻¹) * x) := by
        ext x; simp [Function.comp_apply]; ring
      have hm1 : Measurable (fun x : ℝ ↦ (-(Real.sqrt v)⁻¹) * x) := by fun_prop
      have hm2 : Measurable (fun x : ℝ ↦ (β * (v : ℝ) / Real.sqrt v) + x) := by fun_prop
      rw [heq, ← Measure.map_map hm2 hm1, gaussianReal_map_const_mul, gaussianReal_map_const_add]
      congr 1
      · field_simp [(Real.sqrt_pos.mpr hv_pos).ne']; ring
      · ext; simp [Real.sq_sqrt hv_pos.le, hv_pos.ne']
    have hset_pull : Set.Iic (β * (v : ℝ)) =
        (fun x : ℝ ↦ -(x - β * (v : ℝ)) / Real.sqrt v) ⁻¹' Set.Ici (0 : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hv_pos), zero_mul, neg_nonneg]
      constructor <;> intro h <;> linarith
    have hm : Measurable (fun x : ℝ ↦ -(x - β * (v : ℝ)) / Real.sqrt v) := by fun_prop
    rw [hset_pull, Measure.real_def, ← Measure.map_apply hm measurableSet_Ici, hshift]
    have hIci_Ioi :
        (gaussianReal 0 1) (Set.Ici (0 : ℝ)) = (gaussianReal 0 1) (Set.Ioi (0 : ℝ)) := by
      have hss : (Set.Ici (0 : ℝ) : Set ℝ) = Set.Ioi 0 ∪ {0} := by
        ext x; simp [le_iff_lt_or_eq, or_comm]
      have hsing : (gaussianReal 0 1) {0} = 0 :=
        gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
      rw [hss, measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
        (measurableSet_singleton 0), hsing, add_zero]
    rw [hIci_Ioi, ← Measure.real_def, ← gaussianQ_eq_measureReal_Ioi, gaussianQ_zero]
  rw [hIic_eq]
  ring

private lemma integral_truncPartitionFn {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) :
    ∫ G : DisorderSpace N P, truncPartitionFn γ β G ∂stdGaussian (DisorderSpace N P) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) := by
  have hint_term (σ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N P ↦
        if hamiltonian γ G σ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
          Real.exp (β * hamiltonian γ G σ)
        else 0) (stdGaussian (DisorderSpace N P)) := by
    have hmeas : Measurable (fun G : DisorderSpace N P ↦
        if hamiltonian γ G σ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
          Real.exp (β * hamiltonian γ G σ)
        else 0) := by
      have hH : Measurable (fun G : DisorderSpace N P ↦ hamiltonian γ G σ) := by
        simp_rw [hamiltonian_eq_inner_spinFeature]
        exact (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable
      exact Measurable.ite (measurableSet_le hH measurable_const)
        (Real.measurable_exp.comp (measurable_const.mul hH)) measurable_const
    simp_rw [hamiltonian_eq_inner_spinFeature] at hmeas ⊢
    have hdom : Integrable
        (fun G : DisorderSpace N P ↦ Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫))
        (stdGaussian (DisorderSpace N P)) := by
      simpa using integrable_exp_mul_inner_sum_stdGaussian (spinFeature (P := P) γ σ) 0 β
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
  rw [show (fun G ↦ truncPartitionFn γ β G) = fun G ↦ ∑ σ : Fin N → Bool,
      if hamiltonian γ G σ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
        Real.exp (β * hamiltonian γ G σ)
      else 0 from funext fun G ↦ rfl,
    integral_finsetSum _ fun σ _ ↦ hint_term σ]
  have hterm (σ : Fin N → Bool) :
      ∫ G : DisorderSpace N P,
        (if hamiltonian γ G σ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
          Real.exp (β * hamiltonian γ G σ)
        else 0) ∂stdGaussian (DisorderSpace N P) =
        (1 / 2 : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) := by
    let v : ℝ≥0 := NNReal.mk ((N : ℝ) * pSpinCovSeries γ 1)
      (mul_nonneg (Nat.cast_nonneg N) hγ.covSeries_one_pos.le)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h0' : (v : ℝ) = 0 := congrArg NNReal.toReal h0
      change (N : ℝ) * pSpinCovSeries γ 1 = 0 at h0'
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hγ.covSeries_one_pos.ne' h0'
    have hlaw : HasLaw (fun G : DisorderSpace N P ↦ hamiltonian γ G σ)
        (gaussianReal 0 v) (stdGaussian (DisorderSpace N P)) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      convert hasLaw_inner_stdGaussian (spinFeature (P := P) γ σ) using 2
      ext; simp [norm_spinFeature_sq hN hγ σ, v]
    have hmap : ∫ G : DisorderSpace N P,
        (if hamiltonian γ G σ ≤ β * (v : ℝ) then Real.exp (β * hamiltonian γ G σ) else 0)
        ∂stdGaussian (DisorderSpace N P) =
        ∫ x : ℝ, (if x ≤ β * (v : ℝ) then Real.exp (β * x) else 0) ∂gaussianReal 0 v := by
      let φ : ℝ → ℝ := fun x ↦ if x ≤ β * (v : ℝ) then Real.exp (β * x) else 0
      have hφ_meas : Measurable φ :=
        Measurable.ite (measurableSet_le measurable_id measurable_const)
          (Real.measurable_exp.comp (measurable_const.mul measurable_id)) measurable_const
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hφ_meas.aestronglyMeasurable]
    have hmul_eq : β * pSpinCovSeries γ 1 * (N : ℝ) = β * (v : ℝ) := by dsimp [v]; ring
    rw [hmul_eq, hmap, integral_exp_mul_gaussianReal_Iic_half hv_ne β]
    dsimp [v]; congr 2; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma integral_trunc_pair_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : 0 ≤ β) (σ₁ σ₂ : Fin N → Bool) :
    ∫ G : DisorderSpace N P,
        (if hamiltonian γ G σ₁ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) ∧
            hamiltonian γ G σ₂ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
          Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂))
        else 0) ∂stdGaussian (DisorderSpace N P) ≤
      if pSpinOverlap σ₁ σ₂ = -1 ∧ 0 = 1 then 0 else
        let r : ℝ := pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) / pSpinCovSeries γ 1
        if r ≤ 0 then
          Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1)
        else
          Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 * (1 + r / (1 + r))) := by
  have hmeas_pair : Measurable (fun G : DisorderSpace N P ↦
      if hamiltonian γ G σ₁ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) ∧
          hamiltonian γ G σ₂ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
        Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂))
      else 0) := by
    have hH1 : Measurable (fun G : DisorderSpace N P ↦ hamiltonian γ G σ₁) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (innerSL ℝ (spinFeature (P := P) γ σ₁)).continuous.measurable
    have hH2 : Measurable (fun G : DisorderSpace N P ↦ hamiltonian γ G σ₂) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (innerSL ℝ (spinFeature (P := P) γ σ₂)).continuous.measurable
    exact Measurable.ite ((measurableSet_le hH1 measurable_const).inter
      (measurableSet_le hH2 measurable_const))
      (Real.measurable_exp.comp (measurable_const.mul (hH1.add hH2))) measurable_const
  have hint_pair : Integrable (fun G : DisorderSpace N P ↦
      if hamiltonian γ G σ₁ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) ∧
          hamiltonian γ G σ₂ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
        Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂))
      else 0) (stdGaussian (DisorderSpace N P)) := by
    have hdom : Integrable (fun G : DisorderSpace N P ↦
        Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)))
        (stdGaussian (DisorderSpace N P)) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact integrable_exp_mul_inner_sum_stdGaussian _ _ β
    refine hdom.mono' hmeas_pair.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
  have hfalse : ¬ (pSpinOverlap σ₁ σ₂ = -1 ∧ (0 : ℕ) = 1) := by simp
  simp only [hfalse, ite_false]
  set r : ℝ := pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) / pSpinCovSeries γ 1
  have hξ_pos : 0 < pSpinCovSeries γ 1 := hγ.covSeries_one_pos
  have hu_abs : |pSpinOverlap σ₁ σ₂| ≤ 1 := by
    rw [abs_le]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hle : (hammingDist σ₁ σ₂ : ℝ) ≤ N := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (hammingDist_le_card_fintype (x := σ₁) (y := σ₂))
    rw [pSpinOverlap_eq_one_sub_two_normHammingDist hN, normHammingDist_def]
    exact ⟨by linarith [(div_le_one hNpos).mpr hle],
      by linarith [div_nonneg (Nat.cast_nonneg (hammingDist σ₁ σ₂)) hNpos.le]⟩
  have hr_abs : |r| ≤ 1 := by
    dsimp [r]
    rw [abs_div, abs_of_pos hξ_pos, div_le_one hξ_pos]
    have h2 : |pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)| ≤
        pSpinCovSeries γ 1 * pSpinOverlap σ₁ σ₂ ^ 2 :=
      hγ.abs_covSeries_le_covSeries_one_mul_sq hu_abs
    have hsq1 : pSpinOverlap σ₁ σ₂ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hu_abs
    nlinarith [hξ_pos.le]
  split_ifs with hr0
  · change ∫ G : DisorderSpace N P, _ ∂stdGaussian (DisorderSpace N P) ≤
      Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1)
    have hpt (G : DisorderSpace N P) :
        (if hamiltonian γ G σ₁ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) ∧
            hamiltonian γ G σ₂ ≤ β * pSpinCovSeries γ 1 * (N : ℝ) then
          Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂))
        else 0) ≤ Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) := by
      split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
    have hdom : Integrable (fun G : DisorderSpace N P ↦
        Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)))
        (stdGaussian (DisorderSpace N P)) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact integrable_exp_mul_inner_sum_stdGaussian _ _ β
    refine (integral_mono hint_pair hdom hpt).trans ?_
    rw [integral_exp_mul_hamiltonian_pair hN hγ β σ₁ σ₂]
    refine Real.exp_le_exp.mpr ?_
    have hξu : pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hr0 hξ_pos.le
      dsimp [r] at this
      rwa [div_mul_cancel₀ _ hξ_pos.ne'] at this
    have hsum_le : pSpinCovSeries γ 1 + pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) ≤
        pSpinCovSeries γ 1 := by linarith
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg β) hN0)
  · push Not at hr0
    have hr1 : 0 < 1 + r := by linarith [(abs_le.mp hr_abs).1]
    set lam : ℝ := β * r / (1 + r)
    have hlam0 : 0 ≤ lam := by positivity
    set M : ℝ := β * pSpinCovSeries γ 1 * (N : ℝ)
    have hpt (G : DisorderSpace N P) :
        (if hamiltonian γ G σ₁ ≤ M ∧ hamiltonian γ G σ₂ ≤ M then
          Real.exp (β * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂))
        else 0) ≤
          Real.exp (2 * lam * M) *
            Real.exp ((β - lam) * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)) := by
      split_ifs with hM
      · rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsum_le : hamiltonian γ G σ₁ + hamiltonian γ G σ₂ ≤ 2 * M := by linarith [hM.1, hM.2]
        have hmul := mul_le_mul_of_nonneg_left hsum_le hlam0
        linarith
      · exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hdom : Integrable (fun G : DisorderSpace N P ↦
        Real.exp (2 * lam * M) *
          Real.exp ((β - lam) * (hamiltonian γ G σ₁ + hamiltonian γ G σ₂)))
        (stdGaussian (DisorderSpace N P)) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (integrable_exp_mul_inner_sum_stdGaussian _ _ (β - lam)).const_mul _
    refine (integral_mono hint_pair hdom hpt).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_hamiltonian_pair hN hγ (β - lam) σ₁ σ₂, ← Real.exp_add]
    congr 1
    have hξu : pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) = r * pSpinCovSeries γ 1 := by
      dsimp [r]; rw [div_mul_cancel₀ _ hξ_pos.ne']
    have hβ_sub : β - lam = β / (1 + r) := by
      dsimp [lam]; field_simp [hr1.ne']; ring
    rw [hξu, hβ_sub]
    dsimp [lam, M]
    field_simp [hr1.ne']
    ring

private lemma integral_truncPartitionFn_sq_purePSpin_le {N p : ℕ} (hN : 1 ≤ N) (hp : 4 ≤ p) :
    let β : ℝ := (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2)
    ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G ^ 2
        ∂stdGaussian (DisorderSpace N p) ≤
      4 * ((N + 1 : ℕ) : ℝ) *
        (∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
          ∂stdGaussian (DisorderSpace N p)) ^ 2 := by
  intro β
  have hp2 : 2 ≤ p := by omega
  have hγ : IsFiniteMixture p (purePSpinWeights p) := isFiniteMixture_purePSpinWeights hp2
  have hβ0 : 0 ≤ β := by
    have : (2 : ℝ)⁻¹ ^ p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact mul_nonneg (sub_nonneg.mpr this) (Real.sqrt_nonneg _)
  have hsq_eq : (fun G : DisorderSpace N p ↦ truncPartitionFn (purePSpinWeights p) β G ^ 2) =
      fun G ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if hamiltonian (purePSpinWeights p) G σ₁ ≤
              β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
            hamiltonian (purePSpinWeights p) G σ₂ ≤
              β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
          Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
            hamiltonian (purePSpinWeights p) G σ₂))
        else 0 := by
    funext G
    rw [sq, truncPartitionFn, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    by_cases h1 : hamiltonian (purePSpinWeights p) G σ₁ ≤
        β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) <;>
      by_cases h2 : hamiltonian (purePSpinWeights p) G σ₂ ≤
          β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) <;>
        simp [h1, h2, ← Real.exp_add, mul_add]
  have hint_pair (σ₁ σ₂ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N p ↦
        if hamiltonian (purePSpinWeights p) G σ₁ ≤
              β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
            hamiltonian (purePSpinWeights p) G σ₂ ≤
              β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
          Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
            hamiltonian (purePSpinWeights p) G σ₂))
        else 0) (stdGaussian (DisorderSpace N p)) := by
    have hH1 : Measurable (fun G : DisorderSpace N p ↦ hamiltonian (purePSpinWeights p) G σ₁) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (innerSL ℝ (spinFeature (P := p) (purePSpinWeights p) σ₁)).continuous.measurable
    have hH2 : Measurable (fun G : DisorderSpace N p ↦ hamiltonian (purePSpinWeights p) G σ₂) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (innerSL ℝ (spinFeature (P := p) (purePSpinWeights p) σ₂)).continuous.measurable
    have hm : Measurable (fun G : DisorderSpace N p ↦
        if hamiltonian (purePSpinWeights p) G σ₁ ≤
              β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
            hamiltonian (purePSpinWeights p) G σ₂ ≤
              β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
          Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
            hamiltonian (purePSpinWeights p) G σ₂))
        else 0) :=
      Measurable.ite ((measurableSet_le hH1 measurable_const).inter
        (measurableSet_le hH2 measurable_const))
        (Real.measurable_exp.comp (measurable_const.mul (hH1.add hH2))) measurable_const
    have hdom : Integrable (fun G : DisorderSpace N p ↦
        Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
          hamiltonian (purePSpinWeights p) G σ₂))) (stdGaussian (DisorderSpace N p)) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact integrable_exp_mul_inner_sum_stdGaussian _ _ β
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
  have hint_row (σ₁ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N p ↦
        ∑ σ₂ : Fin N → Bool,
          if hamiltonian (purePSpinWeights p) G σ₁ ≤
                β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
              hamiltonian (purePSpinWeights p) G σ₂ ≤
                β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
            Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
              hamiltonian (purePSpinWeights p) G σ₂))
          else 0) (stdGaussian (DisorderSpace N p)) :=
    integrable_finsetSum _ fun σ₂ _ ↦ hint_pair σ₁ σ₂
  rw [hsq_eq, integral_finsetSum _ fun σ₁ _ ↦ hint_row σ₁]
  simp_rw [integral_finsetSum _ fun σ₂ _ ↦ hint_pair _ σ₂]
  have hint_EZ : ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
      ∂stdGaussian (DisorderSpace N p) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) / 2) := by
    rw [integral_truncPartitionFn hN hγ β, pSpinCovSeries_purePSpinWeights hp2, one_pow, mul_one]
  rw [hint_EZ]
  have htarget_eq : 4 * ((N + 1 : ℕ) : ℝ) *
      ((1 / 2 : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) / 2)) ^ 2 =
      (2 : ℝ) ^ N * (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ))) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp2 : (2 : ℕ) * (β ^ 2 * (N : ℝ) / 2) = β ^ 2 * (N : ℝ) := by push_cast; ring
    rw [hexp2]
    ring
  rw [htarget_eq]
  have hrow_le (σ₁ : Fin N → Bool) :
      ∑ σ₂ : Fin N → Bool,
        ∫ G : DisorderSpace N p,
          (if hamiltonian (purePSpinWeights p) G σ₁ ≤
                β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
              hamiltonian (purePSpinWeights p) G σ₂ ≤
                β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
            Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
              hamiltonian (purePSpinWeights p) G σ₂))
          else 0) ∂stdGaussian (DisorderSpace N p) ≤
        ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ)) := by
    have hterm_le : ∑ σ₂ : Fin N → Bool,
          ∫ G : DisorderSpace N p,
            (if hamiltonian (purePSpinWeights p) G σ₁ ≤
                  β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
                hamiltonian (purePSpinWeights p) G σ₂ ≤
                  β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
              Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
                hamiltonian (purePSpinWeights p) G σ₂))
            else 0) ∂stdGaussian (DisorderSpace N p) ≤
          ∑ σ₂ : Fin N → Bool,
            if pSpinOverlap σ₁ σ₂ = -1 ∧ 0 = 1 then (0 : ℝ) else
              let r : ℝ := pSpinCovSeries (purePSpinWeights p) (pSpinOverlap σ₁ σ₂) /
                pSpinCovSeries (purePSpinWeights p) 1
              if r ≤ 0 then Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1)
              else Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1 *
                (1 + r / (1 + r))) :=
      Finset.sum_le_sum fun σ₂ _ ↦ integral_trunc_pair_le hN hγ hβ0 σ₁ σ₂
    refine hterm_le.trans ?_
    have hsimp_rhs : (∑ σ₂ : Fin N → Bool,
        if pSpinOverlap σ₁ σ₂ = -1 ∧ 0 = 1 then (0 : ℝ) else
          let r : ℝ := pSpinCovSeries (purePSpinWeights p) (pSpinOverlap σ₁ σ₂) /
            pSpinCovSeries (purePSpinWeights p) 1
          if r ≤ 0 then Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1)
          else Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1 *
            (1 + r / (1 + r)))) =
        ∑ σ₂ : Fin N → Bool,
          if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
            (1 + (pSpinOverlap σ₁ σ₂) ^ p))) := by
      refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
      simp [pSpinCovSeries_purePSpinWeights hp2]
    have hdecomp : (∑ σ₂ : Fin N → Bool,
        if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
        else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
          (1 + (pSpinOverlap σ₁ σ₂) ^ p)))) =
        ∑ k ∈ Finset.range (N + 1), ∑ σ₂ ∈ overlapSlice σ₁ k,
          (if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
            (1 + (pSpinOverlap σ₁ σ₂) ^ p)))) := by
      have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N → Bool)))
        (t := Finset.range (N + 1)) (g := fun σ₂ ↦ hammingDist σ₁ σ₂)
        (fun σ₂ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          (by simpa using hammingDist_le_card_fintype (x := σ₁) (y := σ₂))))
        (fun σ₂ ↦ if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
            (1 + (pSpinOverlap σ₁ σ₂) ^ p))))
      rw [← hpart]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : (Finset.univ.filter fun σ₂ : Fin N → Bool ↦ hammingDist σ₁ σ₂ = k) =
          overlapSlice σ₁ k := by
        ext σ₂; simp [mem_overlapSlice_iff]
      rw [hfilt]
    rw [hsimp_rhs, hdecomp]
    have hslice_le : ∀ k ∈ Finset.range (N + 1),
        ∑ σ₂ ∈ overlapSlice σ₁ k,
          (if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
            (1 + (pSpinOverlap σ₁ σ₂) ^ p)))) ≤
          (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ)) := by
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set u : ℝ := 1 - 2 * (k : ℝ) / (N : ℝ)
      have hconst_sum : ∑ σ₂ ∈ overlapSlice σ₁ k,
          (if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
            (1 + (pSpinOverlap σ₁ σ₂) ^ p)))) =
          (N.choose k : ℝ) * (if u ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + u ^ p / (1 + u ^ p)))) := by
        have hterm (σ₂ : Fin N → Bool) (hσ₂ : σ₂ ∈ overlapSlice σ₁ k) :
            (if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
            else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
              (1 + (pSpinOverlap σ₁ σ₂) ^ p)))) =
            (if u ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
            else Real.exp (β ^ 2 * (N : ℝ) * (1 + u ^ p / (1 + u ^ p)))) := by
          rw [pSpinOverlap_of_mem_overlapSlice hN hσ₂]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_overlapSlice σ₁ hk_le, nsmul_eq_mul]
      rw [hconst_sum]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hch_le := Real.choose_le_exp_mul_binEntropy hN hk_le
      have hlog2N : Real.exp ((N : ℝ) * Real.log 2) = (2 : ℝ) ^ N := by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
      by_cases hup : u ^ p ≤ 0
      · simp only [hup, ↓reduceIte]
        have hch_2N : (N.choose k : ℝ) ≤ (2 : ℝ) ^ N := by
          calc (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) := hch_le
            _ ≤ Real.exp ((N : ℝ) * Real.log 2) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two hNpos.le)
            _ = (2 : ℝ) ^ N := hlog2N
        exact mul_le_mul_of_nonneg_right hch_2N (Real.exp_pos _).le
      · simp only [hup, ↓reduceIte]
        push Not at hup
        set x : ℝ := min ((k : ℝ) / (N : ℝ)) (1 - (k : ℝ) / (N : ℝ))
        have hk_div_nonneg : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNpos.le
        have hk_div_le1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk_le)
        have hx_Icc : x ∈ Icc (0 : ℝ) (1 / 2) := by
          dsimp [x]
          exact ⟨le_min hk_div_nonneg (sub_nonneg.mpr hk_div_le1), by
            rcases le_total ((k : ℝ) / (N : ℝ)) (1 / 2) with h | h
            · exact (min_le_left _ _).trans h
            · exact (min_le_right _ _).trans (by linarith)⟩
        have hbin_eq : Real.binEntropy ((k : ℝ) / (N : ℝ)) = Real.binEntropy x := by
          dsimp [x]
          rcases le_total ((k : ℝ) / (N : ℝ)) (1 - (k : ℝ) / (N : ℝ)) with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h, Real.binEntropy_one_sub]
        have hup_le : u ^ p ≤ (1 - 2 * x) ^ p := by
          have habs_u : |u| = 1 - 2 * x := by
            dsimp [u, x]
            have hdiv : 2 * (k : ℝ) / (N : ℝ) = 2 * ((k : ℝ) / (N : ℝ)) := by ring
            rcases le_total ((k : ℝ) / (N : ℝ)) (1 / 2) with h | h
            · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith), hdiv]
            · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith), hdiv]; ring
          calc u ^ p ≤ |u ^ p| := le_abs_self _
            _ = |u| ^ p := abs_pow u p
            _ = (1 - 2 * x) ^ p := by rw [habs_u]
        have hrat_le : u ^ p / (1 + u ^ p) ≤ (1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p) := by
          have hx_nn : 0 ≤ 1 - 2 * x := by linarith [hx_Icc.2]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_right hup_le zero_le_one]
        have hβsq : β ^ 2 = (1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2) := by
          dsimp [β]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)]
        have hexp_bound : β ^ 2 * (u ^ p / (1 + u ^ p)) ≤ Real.log 2 - Real.binEntropy x := by
          calc β ^ 2 * (u ^ p / (1 + u ^ p))
              ≤ β ^ 2 * ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) :=
                mul_le_mul_of_nonneg_left hrat_le (sq_nonneg β)
            _ ≤ Real.log 2 - Real.binEntropy x := by
                rw [hβsq]; exact purePSpin_trunc_exponent_le hp hx_Icc
        have hsplit_exp : Real.exp (β ^ 2 * (N : ℝ) * (1 + u ^ p / (1 + u ^ p))) =
            Real.exp ((N : ℝ) * (β ^ 2 * (u ^ p / (1 + u ^ p)))) * Real.exp (β ^ 2 * (N : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit_exp, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (N.choose k : ℝ) * Real.exp ((N : ℝ) * (β ^ 2 * (u ^ p / (1 + u ^ p))))
            ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) *
                Real.exp ((N : ℝ) * (β ^ 2 * (u ^ p / (1 + u ^ p)))) :=
              mul_le_mul_of_nonneg_right hch_le (Real.exp_pos _).le
          _ = Real.exp ((N : ℝ) * (Real.binEntropy x + β ^ 2 * (u ^ p / (1 + u ^ p)))) := by
              rw [hbin_eq, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((N : ℝ) * Real.log 2) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hNpos.le)
          _ = (2 : ℝ) ^ N := hlog2N
    calc ∑ k ∈ Finset.range (N + 1), ∑ σ₂ ∈ overlapSlice σ₁ k,
          (if (pSpinOverlap σ₁ σ₂) ^ p ≤ 0 then Real.exp (β ^ 2 * (N : ℝ))
          else Real.exp (β ^ 2 * (N : ℝ) * (1 + (pSpinOverlap σ₁ σ₂) ^ p /
            (1 + (pSpinOverlap σ₁ σ₂) ^ p))))
        ≤ ∑ _k ∈ Finset.range (N + 1), (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ)) :=
          Finset.sum_le_sum hslice_le
      _ = ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc ∑ σ₁ : Fin N → Bool,
        ∑ σ₂ : Fin N → Bool,
          ∫ G : DisorderSpace N p,
            (if hamiltonian (purePSpinWeights p) G σ₁ ≤
                  β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) ∧
                hamiltonian (purePSpinWeights p) G σ₂ ≤
                  β * pSpinCovSeries (purePSpinWeights p) 1 * (N : ℝ) then
              Real.exp (β * (hamiltonian (purePSpinWeights p) G σ₁ +
                hamiltonian (purePSpinWeights p) G σ₂))
            else 0) ∂stdGaussian (DisorderSpace N p)
      ≤ ∑ _σ₁ : Fin N → Bool, ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ)) :=
        Finset.sum_le_sum fun σ₁ _ ↦ hrow_le σ₁
    _ = (2 : ℝ) ^ N * (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Talagrand-type truncated second-moment lower bound: for every pure $p$-spin model with
$p \ge 4$, $(1 - 2^{-p}) \sqrt{2 \log 2} \le \beta_c(p)$. -/
theorem purePSpin_sub_exp_le_criticalInvTemp {p : ℕ} (hp : 4 ≤ p) :
    (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2) ≤ criticalInvTemp p (purePSpinWeights p) := by
  have hp2 : 2 ≤ p := by omega
  have hγ : IsFiniteMixture p (purePSpinWeights p) := isFiniteMixture_purePSpinWeights hp2
  set β : ℝ := (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2)
  have hpow_lt : (2 : ℝ)⁻¹ ^ p < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hβ_pos : 0 < β := mul_pos (sub_pos.mpr hpow_lt)
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two)))
  have hlim : HasAnnealedFreeEnergyLimit p (purePSpinWeights p) β := by
    refine hasAnnealedFreeEnergyLimit_of_poly_tail hγ hβ_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 16) fun N hN ↦ ?_
    have hEZ_tr : ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
        ∂stdGaussian (DisorderSpace N p) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) *
          pSpinCovSeries (purePSpinWeights p) 1 / 2) :=
      integral_truncPartitionFn hN hγ β
    have hEZ_tr_pos : 0 < ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
        ∂stdGaussian (DisorderSpace N p) := hEZ_tr.symm ▸ by positivity
    have hpz := paley_zygmund_ge (memLp_truncPartitionFn (purePSpinWeights p) β)
      (ae_of_all _ fun G ↦ truncPartitionFn_nonneg _ β G) hEZ_tr_pos
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h2m := integral_truncPartitionFn_sq_purePSpin_le hN hp
    have h2m_pos : 0 < ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G ^ 2
        ∂stdGaussian (DisorderSpace N p) :=
      integral_sq_pos_of_integral_pos (memLp_truncPartitionFn (purePSpinWeights p) β) hEZ_tr_pos
    have hfrac : 1 / ((16 : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤
        (1 - (1 / 2 : ℝ)) ^ 2 *
          (∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
            ∂stdGaussian (DisorderSpace N p)) ^ 2 /
          ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G ^ 2
            ∂stdGaussian (DisorderSpace N p) := by
      rw [le_div_iff₀ h2m_pos]
      have hrew : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
      rw [hrew]
      calc 1 / ((16 : ℝ) * ((N + 1 : ℕ) : ℝ)) *
            ∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G ^ 2
              ∂stdGaussian (DisorderSpace N p)
          ≤ 1 / ((16 : ℝ) * ((N + 1 : ℕ) : ℝ)) *
              (4 * ((N + 1 : ℕ) : ℝ) *
                (∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
                  ∂stdGaussian (DisorderSpace N p)) ^ 2) :=
            mul_le_mul_of_nonneg_left h2m (by positivity)
        _ = 1 / 4 *
              (∫ G : DisorderSpace N p, truncPartitionFn (purePSpinWeights p) β G
                ∂stdGaussian (DisorderSpace N p)) ^ 2 := by
            have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hN1]; ring
    have hsub : {G : DisorderSpace N p |
        (1 / 2 : ℝ) * ∫ x, truncPartitionFn (purePSpinWeights p) β x
            ∂stdGaussian (DisorderSpace N p) ≤
          truncPartitionFn (purePSpinWeights p) β G} ⊆
        {G : DisorderSpace N p |
          (1 / 4 : ℝ) * (2 : ℝ) ^ N *
            Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries (purePSpinWeights p) 1 / 2) ≤
            partitionFn (purePSpinWeights p) β G} := by
      intro G hG
      rw [Set.mem_ofPred_eq, hEZ_tr] at hG
      rw [Set.mem_ofPred_eq]
      exact (le_of_eq (by ring)).trans (hG.trans (truncPartitionFn_le_partitionFn _ β G))
    exact hfrac.trans (hpz.trans (measureReal_mono hsub (measure_ne_top _ _)))
  rw [criticalInvTemp_def]
  have hbdd : BddAbove {b : ℝ | 0 ≤ b ∧ HasAnnealedFreeEnergyLimit p (purePSpinWeights p) b} :=
    ⟨Real.sqrt (2 * Real.log 2 / pSpinCovSeries (purePSpinWeights p) 1), fun b h ↦ by
      by_contra hgt
      push Not at hgt
      have hξ_pos : 0 < pSpinCovSeries (purePSpinWeights p) 1 := hγ.covSeries_one_pos
      have hlim_le : b ^ 2 * pSpinCovSeries (purePSpinWeights p) 1 / 2 + Real.log 2 ≤
          b * Real.sqrt (2 * pSpinCovSeries (purePSpinWeights p) 1 * Real.log 2) :=
        le_of_tendsto (hasAnnealedFreeEnergyLimit_iff.mp h.2)
          (eventually_ge_atTop 1 |>.mono fun N hN ↦ freeEnergy_le_sqrt_two_log_two hN hγ hgt)
      have hsq : (b * Real.sqrt (pSpinCovSeries (purePSpinWeights p) 1) -
          Real.sqrt (2 * Real.log 2)) ^ 2 ≤ 0 := by
        have h1 : Real.sqrt (pSpinCovSeries (purePSpinWeights p) 1) ^ 2 =
            pSpinCovSeries (purePSpinWeights p) 1 := Real.sq_sqrt hξ_pos.le
        have h2 : Real.sqrt (2 * Real.log 2) ^ 2 = 2 * Real.log 2 :=
          Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)
        have h3 : Real.sqrt (pSpinCovSeries (purePSpinWeights p) 1) * Real.sqrt (2 * Real.log 2) =
            Real.sqrt (2 * pSpinCovSeries (purePSpinWeights p) 1 * Real.log 2) := by
          rw [← Real.sqrt_mul hξ_pos.le]; congr 1; ring
        have hexp :
            (b * Real.sqrt (pSpinCovSeries (purePSpinWeights p) 1) -
                Real.sqrt (2 * Real.log 2)) ^ 2 =
              b ^ 2 * Real.sqrt (pSpinCovSeries (purePSpinWeights p) 1) ^ 2 -
                2 * b * (Real.sqrt (pSpinCovSeries (purePSpinWeights p) 1) *
                  Real.sqrt (2 * Real.log 2)) +
                Real.sqrt (2 * Real.log 2) ^ 2 := by ring
        rw [hexp, h1, h2, h3]
        linarith
      have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      have heq : b = Real.sqrt (2 * Real.log 2 / pSpinCovSeries (purePSpinWeights p) 1) := by
        rw [Real.sqrt_div (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)]
        exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hξ_pos).ne' hz
      linarith⟩
  exact le_csSup hbdd ⟨hβ_pos.le, hlim⟩

/-- Convergence $\beta_c(p) \to \sqrt{2\log 2}$ as $p \to \infty$ for the Ising pure $p$-spin model.
-/
theorem tendsto_criticalInvTemp_purePSpin :
    Tendsto (fun p : ℕ ↦ criticalInvTemp p (purePSpinWeights p)) atTop
      (𝓝 (Real.sqrt (2 * Real.log 2))) := by
  have hlo : Tendsto (fun p : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2)) atTop
      (𝓝 ((1 - 0) * Real.sqrt (2 * Real.log 2))) := by
    refine ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))).mul_const _)
  rw [sub_zero, one_mul] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with p hp
    exact purePSpin_sub_exp_le_criticalInvTemp hp
  · filter_upwards [eventually_ge_atTop 2] with p hp
    exact criticalInvTemp_purePSpin_le hp

/-- For every $\beta < \sqrt{2\log 2}$, eventually $\beta < \beta_c(p)$ in the pure $p$-spin
model. -/
theorem eventually_purePSpin_lt_criticalInvTemp {β : ℝ} (hβ : β < Real.sqrt (2 * Real.log 2)) :
    ∀ᶠ p : ℕ in atTop, β < criticalInvTemp p (purePSpinWeights p) :=
  tendsto_criticalInvTemp_purePSpin.eventually (lt_mem_nhds hβ)

/-- For every $\varepsilon \in (0, 1)$, there exists $p_0 \ge 4$ such that for all $p \ge p_0$,
$(1 - \varepsilon)\sqrt{2\log 2} < \beta_c(p)$. -/
theorem exists_purePSpin_lt_criticalInvTemp {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      (1 - ε) * Real.sqrt (2 * Real.log 2) < criticalInvTemp p (purePSpinWeights p) := by
  have hlt : (1 - ε) * Real.sqrt (2 * Real.log 2) < Real.sqrt (2 * Real.log 2) := by
    have hsq : 0 < Real.sqrt (2 * Real.log 2) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two))
    nlinarith
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.mp (eventually_purePSpin_lt_criticalInvTemp hlt)
  exact ⟨max p₁ 4, le_max_right _ _, fun p hp ↦ hp₁ p ((le_max_left _ _).trans hp)⟩

end Papers.arxiv_2412_03511
