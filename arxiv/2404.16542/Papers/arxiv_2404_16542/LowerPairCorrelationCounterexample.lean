module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs
public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Basic
public import Papers.arxiv_2404_16542.LowerPairCorrelationSeq

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Counterexample to the Inhomogeneous ALP Inequality

Formalizes the deterministic counterexample construction of Manuel Hauke and Agamemnon
Zafeiropoulos (*On inhomogeneous Poissonian pair correlations*, `arXiv:2404.16542`) showing
that for every $\gamma \in (0, 1)$, there exists a sequence $x : \mathbb{N} \to [0, 1]$ with
asymptotic density $g$ on $[0, 1]$ satisfying
$$\limsup_{s \to \infty} \frac{F_\gamma(s)}{2s} < \int_0^1 g(u)\,g(u + \gamma)\,du.$$

## Main declarations

- `hasAsymptoticDistribution_counterexampleSeq`
- `hasAsymptoticDensity_counterexampleSeq`
- `hasAsymptoticDensity_counterexampleSeq_half`
- `integral_mul_periodicModOne_counterexampleDensityB_lt_half`
- `integral_mul_periodicModOne_counterexampleDensityB_one_sub`
- `lowerPairCorrelation_counterexampleSeq_half`
- `lowerPairCorrelation_counterexampleSeq_lt_half`
- `exists_lowerPairCorrelation_lt_integral`

## Source correspondence

- `main.tex` (`\label{inhom_thmB}`, Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2404_16542

open scoped ENNReal

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split_ifs; rfl

/-- Asymptotic distribution of `counterexampleSeq γ ε` for $0 < \gamma \le 1/2$ and
$0 < \varepsilon \le \gamma$. -/
theorem hasAsymptoticDistribution_counterexampleSeq {γ ε : ℝ} (hγ0 : 0 < γ)
    (hε0 : 0 < ε) (hεγ : ε ≤ γ) :
    Real.HasAsymptoticDistribution (counterexampleSeq γ ε)
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, counterexampleDensityB γ ε u) := by
  rw [Real.hasAsymptoticDistribution_iff]
  intro t ht; rw [Metric.tendsto_atTop]; intro δ hδ
  let μ : ℝ := (min t ε / ε + max (min t (γ + ε) - γ) 0 / ε) / 2
  let C : ℝ := 3 + 1 / (6 * ε)
  have hC : 0 < C := by positivity
  let err : ℕ → ℝ := fun N ↦
    (3 / 2 : ℝ) / (2 : ℝ) ^ N + (C / 2) * ((N : ℝ) / (2 : ℝ) ^ N) +
      (6 + 1 / (6 * ε)) / (2 : ℝ) ^ N + 2 / (N : ℝ)
  have herr_lim : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun x ↦ ⟨Nat.ceil x, fun n hn ↦ Nat.le_of_ceil_le hn⟩
    have h2 : Filter.Tendsto (fun N : ℕ ↦ (C / 2) * ((N : ℝ) / (2 : ℝ) ^ N))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_natCast_div_two_pow_atTop
    have h4 : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
      rw [show (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) = fun N : ℕ ↦ (2 : ℝ) * ((N : ℝ))⁻¹ by ext N; ring,
        show (0 : ℝ) = (2 : ℝ) * 0 by ring]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnat)
    simpa only [add_zero] using
      (((tendsto_const_div_two_pow_atTop (3 / 2)).add h2).add
        (tendsto_const_div_two_pow_atTop (6 + 1 / (6 * ε)))).add h4
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp herr_lim δ hδ
  refine ⟨blockLen (max N₁ 1) + 1, fun M hM ↦ ?_⟩
  rw [integral_counterexampleDensityB_eq hε0 hεγ ht]
  obtain ⟨hN_ge, hlo, hhi⟩ := blockIndex_Ioc_of_gt hM
  set N : ℕ := blockIndex M
  have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN_ge
  have herr_lt : err N < δ := by
    have h := hN₁ N ((le_max_left N₁ 1).trans hN_ge)
    rw [Real.dist_eq, sub_zero] at h; exact lt_of_le_of_lt (le_abs_self _) h
  have hM_bound : |(((Finset.Icc 1 M).filter fun n ↦
      0 ≤ counterexampleSeq γ ε n ∧ counterexampleSeq γ ε n ≤ t).card : ℝ) - (M : ℝ) * μ| ≤
      (N : ℝ) * (3 + (N : ℝ) * C) + ((N + 1 : ℕ) : ℝ) * (6 + 1 / (6 * ε)) +
        4 * (2 : ℝ) ^ N := by
    dsimp only [μ, C]
    exact abs_card_filter_counterexampleSeq_sub_mul_le hγ0 hε0 ht hlo hhi
  have hM_gt : 2 * (N : ℝ) * (2 : ℝ) ^ N < (M : ℝ) := by
    have hreal : ((blockLen N : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hlo
    rw [blockLen_def] at hreal; push_cast at hreal; exact hreal
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hden_pos : (0 : ℝ) < 2 * (N : ℝ) * (2 : ℝ) ^ N := by positivity
  have hM_rpos : (0 : ℝ) < (M : ℝ) := hden_pos.trans hM_gt
  have hdiv_le : (((Finset.Icc 1 M).filter fun n ↦
      0 ≤ counterexampleSeq γ ε n ∧ counterexampleSeq γ ε n ≤ t).card : ℝ) / (M : ℝ) - μ =
      ((((Finset.Icc 1 M).filter fun n ↦
        0 ≤ counterexampleSeq γ ε n ∧ counterexampleSeq γ ε n ≤ t).card : ℝ) - (M : ℝ) * μ) /
        (M : ℝ) := by rw [sub_div, mul_div_cancel_left₀ μ hM_rpos.ne']
  rw [Real.dist_eq, hdiv_le, abs_div, abs_of_pos hM_rpos]
  have hstep1 := div_le_div₀ (by positivity) hM_bound hden_pos hM_gt.le
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
  have hstep2 : ((N : ℝ) * (3 + (N : ℝ) * C) + ((N + 1 : ℕ) : ℝ) * (6 + 1 / (6 * ε)) +
      4 * (2 : ℝ) ^ N) / (2 * (N : ℝ) * (2 : ℝ) ^ N) ≤ err N := by
    have hsplit : ((N : ℝ) * (3 + (N : ℝ) * C) + ((N + 1 : ℕ) : ℝ) * (6 + 1 / (6 * ε)) +
        4 * (2 : ℝ) ^ N) / (2 * (N : ℝ) * (2 : ℝ) ^ N) =
        (3 / 2 : ℝ) / (2 : ℝ) ^ N + (C / 2) * ((N : ℝ) / (2 : ℝ) ^ N) +
          (((N + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) * ((6 + 1 / (6 * ε)) / (2 : ℝ) ^ N) +
          2 / (N : ℝ) := by
      field_simp [hN_pos.ne', h2N_pos.ne']; ring
    have hterm3 : (((N + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) * ((6 + 1 / (6 * ε)) / (2 : ℝ) ^ N) ≤
        (6 + 1 / (6 * ε)) / (2 : ℝ) ^ N :=
      mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ hN1_le (by positivity))
    dsimp only [err]; linarith only [hsplit, hterm3]
  exact (hstep1.trans hstep2).trans_lt herr_lt

/-- Asymptotic density of `counterexampleSeq γ ε` for $0 < \gamma \le 1/2$ and
$0 < \varepsilon \le \gamma$. -/
theorem hasAsymptoticDensity_counterexampleSeq {γ ε : ℝ} (hγ0 : 0 < γ)
    (hε0 : 0 < ε) (hεγ : ε ≤ γ) :
    Real.HasAsymptoticDensity (counterexampleSeq γ ε) (counterexampleDensityB γ ε) :=
  (Real.hasAsymptoticDensity_iff _ _).mpr
    ⟨integrableOn_counterexampleDensityB hε0.le,
      Filter.Eventually.of_forall (counterexampleDensityB_nonneg hε0.le),
      hasAsymptoticDistribution_counterexampleSeq hγ0 hε0 hεγ⟩

/-- For $\gamma = 1/2$ and $\varepsilon = 1/2$, `counterexampleSeq (1/2) (1/2)` has constant
asymptotic density $1$ on $[0, 1]$. -/
theorem hasAsymptoticDensity_counterexampleSeq_half :
    Real.HasAsymptoticDensity (counterexampleSeq (1 / 2) (1 / 2)) (fun _ ↦ 1) := by
  have hlt : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  refine (Real.hasAsymptoticDensity_iff _ _).mpr
    ⟨MeasureTheory.integrableOn_const (hs := hlt.ne),
      Filter.Eventually.of_forall (fun _ ↦ zero_le_one), ?_⟩
  have hdist := hasAsymptoticDistribution_counterexampleSeq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  refine hdist.congr_on_Icc fun t ht ↦ ?_
  have heq : Set.EqOn (counterexampleDensityB (1 / 2) (1 / 2)) (fun _ ↦ 1) (Set.Icc 0 t) := by
    intro u hu; rw [counterexampleDensityB_def]
    have hmem : u ∈ Set.Icc (0 : ℝ) (1 / 2) ∨ u ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 2) := by
      rcases le_total u (1 / 2) with h | h
      · exact Or.inl ⟨hu.1, h⟩
      · exact Or.inr ⟨h, hu.2.trans (by linarith only [ht.2])⟩
    rw [ite_true_eq hmem]; norm_num
  have heq' : Set.EqOn (counterexampleDensityB (1 / 2) (1 / 2)) (fun _ ↦ 1) (Set.uIcc 0 t) := by
    rwa [Set.uIcc_of_le ht.1]
  rw [intervalIntegral.integral_congr heq']

private lemma integral_periodic_corr_of_ae {g : ℝ → ℝ} {γ a b ε : ℝ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hba : b - a = ε)
    (hae : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      g u * Real.periodicModOne g (u + γ) =
        (Set.Ioc a b).indicator (fun _ ↦ 1 / (4 * ε ^ 2)) u) :
    ∫ u in (0 : ℝ)..1, g u * Real.periodicModOne g (u + γ) = 1 / (4 * ε) := by
  have hae' := (MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc).mp hae
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mp hae'),
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc ha hb),
    MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab), hba]
  field_simp [hε.ne']

/-- For $0 < \gamma < 1/2$ and $0 < \varepsilon < \min((1/2 - \gamma)/2, \gamma)$, the periodic
correlation integral of `counterexampleDensityB γ ε` at shift $\gamma$ equals
$\frac{1}{4\varepsilon} > 0$. -/
theorem integral_mul_periodicModOne_counterexampleDensityB_lt_half {γ ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < min ((1 / 2 - γ) / 2) γ) :
    ∫ u in (0 : ℝ)..1, counterexampleDensityB γ ε u *
      Real.periodicModOne (counterexampleDensityB γ ε) (u + γ) = 1 / (4 * ε) := by
  have hεγ : ε < γ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hε_half : ε < (1 / 2 - γ) / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have h2γε1 : 2 * γ + ε < 1 := by linarith only [hε_half, hε0]
  refine integral_periodic_corr_of_ae hε0 le_rfl hε0.le (by linarith only [hεγ, h2γε1])
    (sub_zero ε) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
  rcases le_or_gt u ε with huε | huε
  · have hper : Real.periodicModOne (counterexampleDensityB γ ε) (u + γ) = 1 / (2 * ε) := by
      rw [Real.periodicModOne_eq_of_mem_Ico _
        ⟨by linarith only [hu.1, hεγ, hε0], by linarith only [huε, h2γε1, hεγ]⟩,
        counterexampleDensityB_def,
        ite_true_eq (Or.inr ⟨by linarith only [hu.1], by linarith only [huε]⟩)]
    have hgu : counterexampleDensityB γ ε u = 1 / (2 * ε) := by
      rw [counterexampleDensityB_def, ite_true_eq (Or.inl ⟨hu.1.le, huε⟩)]
    rw [hgu, hper, Set.indicator_of_mem (by exact ⟨hu.1, huε⟩ : u ∈ Set.Ioc 0 ε)]; ring
  · rw [Set.indicator_of_notMem (fun (h : u ∈ Set.Ioc 0 ε) ↦ absurd h.2 (not_le.mpr huε))]
    rcases lt_or_ge u γ with huγ | huγ
    · have hgu : counterexampleDensityB γ ε u = 0 := by
        rw [counterexampleDensityB_def, ite_false_eq]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith only [huε, huγ, h]
      rw [hgu, zero_mul]
    · rcases le_or_gt u (γ + ε) with huγε | huγε
      · have hper : Real.periodicModOne (counterexampleDensityB γ ε) (u + γ) = 0 := by
          rw [Real.periodicModOne_eq_of_mem_Ico _
            ⟨by linarith only [hu.1, hεγ, hε0], by linarith only [huγε, h2γε1]⟩,
            counterexampleDensityB_def, ite_false_eq]
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith only [huγ, huγε, hεγ, h]
        rw [hper, mul_zero]
      · have hgu : counterexampleDensityB γ ε u = 0 := by
          rw [counterexampleDensityB_def, ite_false_eq]
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith only [huε, huγε, hεγ, h]
        rw [hgu, zero_mul]

/-- For $1/2 < \gamma < 1$, letting $\gamma' = 1 - \gamma \in (0, 1/2)$ and
$0 < \varepsilon < \min((1/2 - \gamma')/2, \gamma')$, the periodic correlation integral of
`counterexampleDensityB γ' ε` at shift $\gamma$ equals $\frac{1}{4\varepsilon} > 0$. -/
theorem integral_mul_periodicModOne_counterexampleDensityB_one_sub {γ ε : ℝ}
    (hγ1 : γ < 1) (hε0 : 0 < ε) (hε_lt : ε < min ((1 / 2 - (1 - γ)) / 2) (1 - γ)) :
    ∫ u in (0 : ℝ)..1, counterexampleDensityB (1 - γ) ε u *
      Real.periodicModOne (counterexampleDensityB (1 - γ) ε) (u + γ) = 1 / (4 * ε) := by
  set γ' : ℝ := 1 - γ
  have hγ'eq : γ' = 1 - γ := rfl
  have hγ'0 : 0 < γ' := sub_pos.mpr hγ1
  have hεγ' : ε < γ' := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hε_half : ε < (1 / 2 - γ') / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hγε_lt : γ' + ε < γ := by linarith only [hε_half, hε0, hγ'eq]
  refine integral_periodic_corr_of_ae hε0 hγ'0.le (by linarith only [hε0])
    (by linarith only [hγε_lt, hγ1]) (add_sub_cancel_left γ' ε) ?_
  have hu_ne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ γ' := MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo,
    MeasureTheory.ae_restrict_of_ae hu_ne] with u hu huγ_ne
  rw [show u + γ = (u - γ') + 1 by dsimp [γ']; ring, Real.periodicModOne_add_one]
  rcases le_or_gt u ε with huε | huε
  · rw [Set.indicator_of_notMem
      (fun (h : u ∈ Set.Ioc γ' (γ' + ε)) ↦ absurd h.1 (not_lt.mpr (huε.trans hεγ'.le)))]
    have hper : Real.periodicModOne (counterexampleDensityB γ' ε) (u - γ') = 0 := by
      rw [← Real.periodicModOne_add_one _ (u - γ'),
        Real.periodicModOne_eq_of_mem_Ico _
          ⟨by linarith only [hu.1, hγ'eq, hγ'0, hγε_lt, hε0], by linarith only [huε, hεγ']⟩,
        counterexampleDensityB_def, ite_false_eq]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith only [hu.1, hγε_lt, hγ'eq, hγ'0, h]
    rw [hper, mul_zero]
  · rcases lt_or_gt_of_ne huγ_ne with huγ | huγ
    · rw [Set.indicator_of_notMem
        (fun (h : u ∈ Set.Ioc γ' (γ' + ε)) ↦ absurd h.1 (not_lt.mpr huγ.le))]
      have hgu : counterexampleDensityB γ' ε u = 0 := by
        rw [counterexampleDensityB_def, ite_false_eq]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith only [huε, huγ, h]
      rw [hgu, zero_mul]
    · rcases le_or_gt u (γ' + ε) with huγε | huγε
      · have hper : Real.periodicModOne (counterexampleDensityB γ' ε) (u - γ') = 1 / (2 * ε) := by
          rw [Real.periodicModOne_eq_of_mem_Ico _
            ⟨by linarith only [huγ], by linarith only [huγε, hγε_lt, hγ1]⟩,
            counterexampleDensityB_def,
            ite_true_eq (Or.inl ⟨by linarith only [huγ], by linarith only [huγε]⟩)]
        have hgu : counterexampleDensityB γ' ε u = 1 / (2 * ε) := by
          rw [counterexampleDensityB_def, ite_true_eq (Or.inr ⟨huγ.le, huγε⟩)]
        rw [hgu, hper, Set.indicator_of_mem (by exact ⟨huγ, huγε⟩ : u ∈ Set.Ioc γ' (γ' + ε))]
        ring
      · rw [Set.indicator_of_notMem
          (fun (h : u ∈ Set.Ioc γ' (γ' + ε)) ↦ absurd h.2 (not_le.mpr huγε))]
        have hgu : counterexampleDensityB γ' ε u = 0 := by
          rw [counterexampleDensityB_def, ite_false_eq]
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith only [huε, huγε, h]
        rw [hgu, zero_mul]

/-! ### Vanishing of lower pair correlations -/

private lemma distInt_ge_of_Icc_neg {u δ : ℝ} (hlo : -1 + δ ≤ u) (hhi : u ≤ -δ) :
    δ ≤ Real.distInt u := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases le_or_gt m (-1) with hm1 | hm1
  · have hm_r : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    exact le_trans (by linarith only [hlo, hm_r]) (le_abs_self (u - (m : ℝ)))
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
    exact le_trans (by linarith only [hhi, hm0]) (neg_le_abs (u - (m : ℝ)))

private lemma distInt_sub_ge_of_eq_div {D a b : ℕ} (hD : 0 < D) (hab : a ≠ b)
    (haD : a < D) (hbD : b < D) {u v : ℝ}
    (hu : u = (a : ℝ) / (D : ℝ)) (hv : v = (b : ℝ) / (D : ℝ)) :
    1 / (D : ℝ) ≤ Real.distInt (u - v) := by
  obtain ⟨q, hq⟩ := Real.exists_int_distInt_eq (u - v)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdiff : u - v - (q : ℝ) = (((a : ℤ) - (b : ℤ) - q * (D : ℤ) : ℤ) : ℝ) / (D : ℝ) := by
    rw [hu, hv]; push_cast; field_simp [hD_pos.ne']
  have hne : (a : ℤ) - (b : ℤ) - q * (D : ℤ) ≠ 0 := by
    intro heq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact hab (by omega)
    · have hab_abs : |(a : ℤ) - (b : ℤ)| < (D : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have hq_abs : (D : ℤ) ≤ |q * (D : ℤ)| := by
        rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hD)]
        exact le_mul_of_one_le_left (Int.natCast_nonneg D) (Int.one_le_abs hq0)
      exact absurd (congrArg abs (sub_eq_zero.mp heq)) (lt_of_lt_of_le hab_abs hq_abs).ne
  have habs_int : (1 : ℝ) ≤ |(((a : ℤ) - (b : ℤ) - q * (D : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [hq, hdiff, abs_div, abs_of_pos hD_pos]
  exact div_le_div_of_nonneg_right habs_int hD_pos.le

private lemma three_mul_sub_two_pow_ne_zero (M : ℤ) (r : ℕ) : 3 * M - (2 ^ r : ℤ) ≠ 0 := by
  intro h
  have heq : (2 ^ r : ℤ) = 3 * M := (sub_eq_zero.mp h).symm
  have hpow0 : (0 : ℤ) ≤ (2 ^ r : ℤ) := by positivity
  have hM0 : 0 ≤ M := by omega
  have hdvd : 3 ∣ 2 ^ r := ⟨M.natAbs, by zify; rw [abs_of_nonneg hM0]; exact heq⟩
  have hdvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

private lemma distInt_auxSeqY_sub_auxSeqZ_half {N k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁N : k₁ ≤ 2 ^ (N + 1)) (hk₂1 : 1 ≤ k₂) (hk₂N : k₂ ≤ 2 ^ (N + 1)) :
    1 / (3 * (2 : ℝ) ^ (N + 2)) ≤
      Real.distInt (auxSeqY (1 / 2) k₁ - auxSeqZ (1 / 2) (1 / 2) k₂ - 1 / 2) := by
  obtain ⟨j₁, _, hj₁⟩ := Real.vanDerCorputSeq_eq_div_two_pow hk₁1 hk₁N
  obtain ⟨j₂, _, hj₂⟩ := Real.vanDerCorputSeq_eq_div_two_pow hk₂1 hk₂N
  set d : ℕ := dyadicShell k₂
  have hd : d ≤ N + 1 := dyadicShell_le_of_le_pow hk₂N
  set r : ℕ := N + 2 - d
  obtain ⟨q, hq⟩ := Real.exists_int_distInt_eq
    (auxSeqY (1 / 2) k₁ - auxSeqZ (1 / 2) (1 / 2) k₂ - 1 / 2)
  have hpow_eq : (2 : ℝ) ^ (N + 2) = (2 : ℝ) ^ d * (2 : ℝ) ^ r := by
    rw [← pow_add]; congr 1; omega
  have hpow_succ : (2 : ℝ) ^ (N + 2) = 2 * (2 : ℝ) ^ (N + 1) := by rw [pow_succ']
  have h2N2_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ (N + 2) := by positivity
  have hdiv1 : (2 : ℝ) ^ (N + 2) / (2 : ℝ) ^ (N + 1) = 2 := by
    rw [hpow_succ, mul_div_cancel_right₀ _ (pow_ne_zero (N + 1) two_ne_zero)]
  have hdiv2 : (2 : ℝ) ^ (N + 2) / (2 : ℝ) ^ d = (2 : ℝ) ^ r := by
    rw [hpow_eq, mul_div_cancel_left₀ _ (pow_ne_zero d two_ne_zero)]
  set L : ℤ := (j₁ : ℤ) - (j₂ : ℤ) - 2 * (2 ^ (N + 1) : ℤ) - q * (2 ^ (N + 2) : ℤ)
  have hmul : (auxSeqY (1 / 2) k₁ - auxSeqZ (1 / 2) (1 / 2) k₂ - 1 / 2 - (q : ℝ)) *
      (3 * (2 : ℝ) ^ (N + 2)) = ((3 * L - (2 ^ r : ℤ) : ℤ) : ℝ) := by
    rw [auxSeqZ_def, auxSeqY_def, auxSeqY_def, hj₁, hj₂]; dsimp [L]; push_cast
    calc
      ((1 / 2 : ℝ) * ((j₁ : ℝ) / (2 : ℝ) ^ (N + 1)) -
          (1 / 2 + (1 / 2 : ℝ) * ((j₂ : ℝ) / (2 : ℝ) ^ (N + 1)) + 1 / (3 * (2 : ℝ) ^ d)) -
          1 / 2 - (q : ℝ)) * (3 * (2 : ℝ) ^ (N + 2))
        = (3 / 2 : ℝ) * ((j₁ : ℝ) * ((2 : ℝ) ^ (N + 2) / (2 : ℝ) ^ (N + 1))) -
          (3 / 2 : ℝ) * ((j₂ : ℝ) * ((2 : ℝ) ^ (N + 2) / (2 : ℝ) ^ (N + 1))) -
          3 * (2 : ℝ) ^ (N + 2) - ((2 : ℝ) ^ (N + 2) / (2 : ℝ) ^ d) -
          3 * (q : ℝ) * (2 : ℝ) ^ (N + 2) := by ring
      _ = 3 * ((j₁ : ℝ) - (j₂ : ℝ) - 2 * (2 : ℝ) ^ (N + 1) - (q : ℝ) * (2 : ℝ) ^ (N + 2)) -
          (2 : ℝ) ^ r := by rw [hdiv1, hdiv2, hpow_succ]; ring
  have habs_int : (1 : ℝ) ≤ |((3 * L - (2 ^ r : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (three_mul_sub_two_pow_ne_zero L r)
  rw [hq, eq_div_of_mul_eq (by positivity) hmul, abs_div, abs_of_pos h2N2_pos]
  exact div_le_div_of_nonneg_right habs_int h2N2_pos.le

private lemma distInt_pair_half_ge {N : ℕ} {a b : ℝ}
    (ha : (∃ k ∈ Finset.Icc 1 (2 ^ (N + 1)), a = auxSeqY (1 / 2) k) ∨
      (∃ k ∈ Finset.Icc 1 (2 ^ (N + 1)), a = auxSeqZ (1 / 2) (1 / 2) k))
    (hb : (∃ k ∈ Finset.Icc 1 (2 ^ (N + 1)), b = auxSeqY (1 / 2) k) ∨
      (∃ k ∈ Finset.Icc 1 (2 ^ (N + 1)), b = auxSeqZ (1 / 2) (1 / 2) k)) :
    1 / (3 * (2 : ℝ) ^ (N + 2)) ≤ Real.distInt (a - b - 1 / 2) := by
  have hy_bound : ∀ k ∈ Finset.Icc 1 (2 ^ (N + 1)),
      0 ≤ auxSeqY (1 / 2) k ∧ auxSeqY (1 / 2) k ≤ 1 / 2 - 1 / (2 : ℝ) ^ (N + 2) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [auxSeqY_def]
    have hmul : (1 / 2 : ℝ) * Real.vanDerCorputSeq k ≤ 1 / 2 - 1 / (2 * (2 : ℝ) ^ (N + 1)) :=
      (mul_le_mul_of_nonneg_left (vanDerCorputSeq_le_one_sub_inv_two_pow hk.1 hk.2)
        (by norm_num)).trans_eq (by ring)
    exact ⟨mul_nonneg (by norm_num) (Real.vanDerCorputSeq_nonneg k),
      by rw [show (2 : ℝ) ^ (N + 2) = 2 * (2 : ℝ) ^ (N + 1) by rw [pow_succ']]; exact hmul⟩
  rcases ha with ⟨k₁, hk₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩ <;>
    rcases hb with ⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩
  · have h1 := hy_bound k₁ hk₁; have h2 := hy_bound k₂ hk₂
    have hge := distInt_ge_of_Icc_neg (u := auxSeqY (1 / 2) k₁ - auxSeqY (1 / 2) k₂ - 1 / 2)
      (δ := 1 / (2 : ℝ) ^ (N + 2)) (by linarith only [h1.1, h2.2]) (by linarith only [h1.2, h2.1])
    have h2N2 : (0 : ℝ) < (2 : ℝ) ^ (N + 2) := by positivity
    exact (one_div_le_one_div_of_le h2N2 (by linarith only [h2N2])).trans hge
  · rw [Finset.mem_Icc] at hk₁ hk₂
    exact distInt_auxSeqY_sub_auxSeqZ_half hk₁.1 hk₁.2 hk₂.1 hk₂.2
  · rw [Finset.mem_Icc] at hk₁ hk₂
    have hsym : Real.distInt (auxSeqZ (1 / 2) (1 / 2) k₁ - auxSeqY (1 / 2) k₂ - 1 / 2) =
        Real.distInt (auxSeqY (1 / 2) k₂ - auxSeqZ (1 / 2) (1 / 2) k₁ - 1 / 2) := by
      rw [← Real.distInt_neg, neg_sub,
        show (1 / 2 : ℝ) - (auxSeqZ (1 / 2) (1 / 2) k₁ - auxSeqY (1 / 2) k₂) =
          (auxSeqY (1 / 2) k₂ - auxSeqZ (1 / 2) (1 / 2) k₁ - 1 / 2) + 1 by ring,
        Real.distInt_add_one]
    rw [hsym]; exact distInt_auxSeqY_sub_auxSeqZ_half hk₂.1 hk₂.2 hk₁.1 hk₁.2
  · rw [Finset.mem_Icc] at hk₁ hk₂
    have hz₁_lo := auxSeqZ_ge_add_shell_bound (γ := 1 / 2) (ε := 1 / 2) (by norm_num) hk₁.2
    have hz₁_hi := (auxSeqZ_mem_Icc (by norm_num) le_rfl (by norm_num) le_rfl hk₁.1).2
    have hz₂_lo := auxSeqZ_ge_add_shell_bound (γ := 1 / 2) (ε := 1 / 2) (by norm_num) hk₂.2
    have hz₂_hi := (auxSeqZ_mem_Icc (by norm_num) le_rfl (by norm_num) le_rfl hk₂.1).2
    have hge := distInt_ge_of_Icc_neg
      (u := auxSeqZ (1 / 2) (1 / 2) k₁ - auxSeqZ (1 / 2) (1 / 2) k₂ - 1 / 2)
      (δ := 1 / (3 * (2 : ℝ) ^ (N + 1)))
      (by linarith only [hz₁_lo, hz₂_hi]) (by linarith only [hz₁_hi, hz₂_lo])
    have hpow : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ (N + 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ (N + 1))
    exact (one_div_le_one_div_of_le (by positivity) (by linarith only [hpow])).trans hge

/-- Vanishing of `Real.lowerPairCorrelation` at offset $\gamma = 1/2$ for
`counterexampleSeq (1/2) (1/2)`. -/
theorem lowerPairCorrelation_counterexampleSeq_half {s : ℝ} (hs : 0 < s) :
    Real.lowerPairCorrelation (counterexampleSeq (1 / 2) (1 / 2)) (1 / 2) s = 0 := by
  refine Real.lowerPairCorrelation_eq_zero_of_eventually_zero ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (6 * s)
  have hN₀_pos : 0 < N₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hs]) hN₀)
  rw [Filter.eventually_atTop]
  refine ⟨blockLen N₀ + 1, fun M hM ↦ ?_⟩
  obtain ⟨hN_ge, hlo, hhi⟩ := blockIndex_Ioc_of_gt hM
  set N : ℕ := blockIndex M
  have h6s : 6 * s ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN_ge)
  have hmem : ∀ n ∈ Finset.Icc 1 M,
      (∃ k ∈ Finset.Icc 1 (2 ^ (N + 1)), counterexampleSeq (1 / 2) (1 / 2) n = auxSeqY (1 / 2) k) ∨
      (∃ k ∈ Finset.Icc 1 (2 ^ (N + 1)),
        counterexampleSeq (1 / 2) (1 / 2) n = auxSeqZ (1 / 2) (1 / 2) k) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have hsrc := seqSource_snd_mem_Icc hhi hn.1 hn.2
    rw [counterexampleSeq_def, evalPair_def]
    split_ifs
    · exact Or.inr ⟨(seqSource n).2, hsrc, rfl⟩
    · exact Or.inl ⟨(seqSource n).2, hsrc, rfl⟩
  have hM_lt : 12 * s * (2 : ℝ) ^ N < (M : ℝ) := by
    have hreal : ((blockLen N : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hlo
    rw [blockLen_def] at hreal; push_cast at hreal
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    nlinarith only [hreal, h6s, h2N]
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_lt : s / (M : ℝ) < 1 / (3 * (2 : ℝ) ^ (N + 2)) := by
    rw [show 3 * (2 : ℝ) ^ (N + 2) = 12 * (2 : ℝ) ^ N by rw [pow_add]; ring,
      div_lt_div_iff₀ hM_rpos (by positivity)]
    linarith only [hM_lt]
  have hempty : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
      p.1 ≠ p.2 ∧ Real.distInt (counterexampleSeq (1 / 2) (1 / 2) p.1 -
        counterexampleSeq (1 / 2) (1 / 2) p.2 - 1 / 2) ≤ s / (M : ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp ⟨_, hdist⟩; rw [Finset.mem_product] at hp
    linarith only [distInt_pair_half_ge (hmem p.1 hp.1) (hmem p.2 hp.2), hdist, hs_lt]
  rw [Real.inhomPairCorrelationCount_def, hempty, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma two_pow_mul_odd_inj {a b u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (h : 2 ^ a * u₁ = 2 ^ b * u₂) : a = b ∧ u₁ = u₂ := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc] at h
      have h2 : 2 ∣ u₁ := by
        rw [Nat.mul_left_cancel (by positivity) h]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rcases hu₁ with ⟨k, hk⟩; omega
    · have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc] at h
      have hcancel := Nat.mul_left_cancel (by positivity) h
      have h2 : 2 ∣ u₂ := by
        rw [← hcancel]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rcases hu₂ with ⟨k, hk⟩; omega
  rw [hab] at h; exact ⟨hab, Nat.mul_left_cancel (by positivity) h⟩

private lemma vanDerCorputSeq_odd_shell {d k : ℕ} (hd : 1 ≤ d)
    (hlo : 2 ^ (d - 1) < k) (hhi : k ≤ 2 ^ d) :
    ∃ m : ℕ, m < 2 ^ (d - 1) ∧
      Real.vanDerCorputSeq k = ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  have hhi' : k ≤ 2 ^ ((d - 1) + 1) := by rwa [← hd_eq]
  have hshift := Real.vanDerCorputSeq_shell_shift hlo hhi'
  have hsub2 : k - 2 ^ (d - 1) ≤ 2 ^ (d - 1) := by rw [pow_succ'] at hhi'; omega
  obtain ⟨m, hm, hm_val⟩ := Real.vanDerCorputSeq_eq_div_two_pow (by omega) hsub2
  refine ⟨m, hm, ?_⟩
  rw [hshift, hm_val, hd_eq, pow_succ' (2 : ℝ) (d - 1)]
  push_cast; field_simp [pow_ne_zero (d - 1) two_ne_zero]; ring

private lemma exists_auxSeqZ_mul_eq_nat {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {i : ℕ} (hi : 1 ≤ i) (hε : (2 : ℝ)⁻¹ ^ i < min ((1 / 2 - γ) / 2) γ) (N : ℕ) :
    ∃ M : Finset.Icc 1 (2 ^ (N + 1)) → ℕ,
      Function.Injective M ∧
      ∀ k : Finset.Icc 1 (2 ^ (N + 1)),
        M k < 3 * 2 ^ (N + 1 + i) ∧
        ¬ (3 ∣ M k) ∧
        auxSeqZ γ ((2 : ℝ)⁻¹ ^ i) k.1 - γ =
          ((M k : ℕ) : ℝ) / ((3 * 2 ^ (N + 1 + i) : ℕ) : ℝ) := by
  classical
  let ε : ℝ := (2 : ℝ)⁻¹ ^ i
  have hε0 : 0 < ε := by positivity
  have hε_eq : ε = 1 / (2 : ℝ) ^ i := by dsimp [ε]; rw [inv_eq_one_div, one_div_pow]
  have hε_half : ε < (1 / 2 - γ) / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hspec : ∀ k : Finset.Icc 1 (2 ^ (N + 1)),
      ∃ m : ℕ, m < 3 * 2 ^ (N + 1 + i) ∧ ¬ (3 ∣ m) ∧
        auxSeqZ γ ε k.1 - γ = (m : ℝ) / ((3 * 2 ^ (N + 1 + i) : ℕ) : ℝ) ∧
        ∃ e u : ℕ, Odd u ∧ m = 2 ^ e * u ∧
          (k.1 = 1 → e = N + 1 + i) ∧
          (2 ≤ k.1 → e = N + 1 - dyadicShell k.1 ∧
            ∃ v : ℕ, u = 3 * v + 2 ^ i ∧
              Real.vanDerCorputSeq k.1 = (v : ℝ) / (2 : ℝ) ^ dyadicShell k.1) := by
    rintro ⟨k, hk⟩; rw [Finset.mem_Icc] at hk
    have hz_lt1 : auxSeqZ γ ε k - γ < 1 := by
      have hz_mem := auxSeqZ_mem_Icc hγ0.le hγ1.le hε0.le
        (hε_half.le.trans (by linarith only [hγ0])) hk.1
      linarith only [hz_mem.2, hγ0]
    have hD_pos : (0 : ℝ) < ((3 * 2 ^ (N + 1 + i) : ℕ) : ℝ) := by positivity
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · refine ⟨2 ^ (N + 1 + i), ?_, ?_, ?_, N + 1 + i, 1, ⟨0, rfl⟩, by simp,
        fun _ ↦ rfl, fun h ↦ by simp at h⟩
      · obtain ⟨P, hP_eq⟩ : ∃ P, P = 2 ^ (N + 1 + i) := ⟨_, rfl⟩
        have hP : 0 < P := hP_eq ▸ by positivity
        rw [← hP_eq]; omega
      · exact fun hdvd ↦ absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)
      · rw [auxSeqZ_def, auxSeqY_def, Real.vanDerCorputSeq_one, dyadicShell_one, mul_zero,
          add_zero, pow_zero, mul_one, add_sub_cancel_left]
        push_cast; field_simp [pow_ne_zero (N + 1 + i) two_ne_zero]
    · set d : ℕ := dyadicShell k
      have hd1 : 1 ≤ d := dyadicShell_pos hk2
      have hdN : d ≤ N + 1 := dyadicShell_le_of_le_pow hk.2
      obtain ⟨m, _, hm_val⟩ := vanDerCorputSeq_odd_shell hd1
        (lt_two_pow_dyadicShell_sub_one hk2) (le_two_pow_dyadicShell k)
      set v : ℕ := 2 * m + 1
      set u : ℕ := 3 * v + 2 ^ i
      set M₀ : ℕ := 2 ^ (N + 1 - d) * u
      have hpow1 : (2 : ℝ) ^ (N + 1 + i) = (2 : ℝ) ^ (N + 1 - d) * (2 : ℝ) ^ d * (2 : ℝ) ^ i := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hmul_eq : (auxSeqZ γ ε k - γ) * ((3 * 2 ^ (N + 1 + i) : ℕ) : ℝ) = (M₀ : ℝ) := by
        rw [auxSeqZ_def, auxSeqY_def, hm_val, hε_eq]; dsimp [M₀, u, v, d]; push_cast; rw [hpow1]
        field_simp [pow_ne_zero (N + 1 - d) two_ne_zero, pow_ne_zero d two_ne_zero,
          pow_ne_zero i two_ne_zero]; ring
      have hval := eq_div_of_mul_eq hD_pos.ne' hmul_eq
      have hM_lt : M₀ < 3 * 2 ^ (N + 1 + i) :=
        Nat.cast_lt.mp ((div_lt_one hD_pos).mp (hval ▸ hz_lt1))
      have hdvd3 : ¬ (3 ∣ M₀) := by
        intro hdvd
        rcases Nat.prime_three.dvd_mul.mp hdvd with hpow | hsum
        · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hpow) (by decide)
        · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three
            ((Nat.dvd_add_right (dvd_mul_right 3 v)).mp hsum)) (by decide)
      rcases dvd_pow_self 2 (by omega : i ≠ 0) with ⟨t, ht⟩
      have hodd : Odd u := ⟨3 * m + 1 + t, by
        change 3 * (2 * m + 1) + 2 ^ i = 2 * (3 * m + 1 + t) + 1; rw [ht]; omega⟩
      exact ⟨M₀, hM_lt, hdvd3, hval, N + 1 - d, u, hodd, rfl,
        fun h ↦ absurd h (Nat.ne_of_gt hk2), fun _ ↦ ⟨rfl, v, rfl, hm_val⟩⟩
  refine ⟨fun k ↦ (hspec k).choose, ?_, fun k ↦
    ⟨(hspec k).choose_spec.1, (hspec k).choose_spec.2.1, (hspec k).choose_spec.2.2.1⟩⟩
  intro k₁ k₂ heq
  obtain ⟨_, _, _, e₁, u₁, hu₁, hm₁, hk₁_1, hk₁_2⟩ := (hspec k₁).choose_spec
  obtain ⟨_, _, _, e₂, u₂, hu₂, hm₂, hk₂_1, hk₂_2⟩ := (hspec k₂).choose_spec
  obtain ⟨he_eq, hu_eq⟩ := two_pow_mul_odd_inj hu₁ hu₂ (hm₁.symm.trans (heq.trans hm₂))
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp k₁.2).1 with h1 | h1 <;>
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp k₂.2).1 with h2 | h2
  · exact Subtype.ext (h1.symm.trans h2)
  · exfalso; have hd₂ := dyadicShell_le_of_le_pow (Finset.mem_Icc.mp k₂.2).2
    rw [hk₁_1 h1.symm, (hk₂_2 h2).1] at he_eq; omega
  · exfalso; have hd₁ := dyadicShell_le_of_le_pow (Finset.mem_Icc.mp k₁.2).2
    rw [(hk₁_2 h1).1, hk₂_1 h2.symm] at he_eq; omega
  · obtain ⟨hd₁_eq, v₁, hu₁_eq, hv₁⟩ := hk₁_2 h1
    obtain ⟨hd₂_eq, v₂, hu₂_eq, hv₂⟩ := hk₂_2 h2
    have hd₁ := dyadicShell_le_of_le_pow (Finset.mem_Icc.mp k₁.2).2
    have hd₂ := dyadicShell_le_of_le_pow (Finset.mem_Icc.mp k₂.2).2
    exact Subtype.ext (Real.injOn_vanDerCorputSeq_Icc (N + 1) k₁.2 k₂.2
      (by rw [hv₁, hv₂, show dyadicShell k₁.1 = dyadicShell k₂.1 by omega,
        show v₁ = v₂ by omega]))

private lemma card_filter_distInt_le_one_of_separated {α : Type*} (S : Finset α) (f : α → ℝ)
    {δ r : ℝ} (hr : 2 * r < δ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ Real.distInt (f a - f b)) (β : ℝ) :
    (S.filter fun a ↦ Real.distInt (f a - β) ≤ r).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb; rw [Finset.mem_filter] at ha hb; by_contra hab
  have h1 := hsep a ha.1 b hb.1 hab
  have h2 : Real.distInt (f a - f b) ≤ Real.distInt (f a - β) + Real.distInt (f b - β) := by
    rw [Real.distInt_sub_comm (f b) β]; exact Real.distInt_sub_le (f a) β (f b)
  linarith only [h1, h2, ha.2, hb.2, hr]

private lemma distInt_auxSeqY_sub_auxSeqZ_large_shell {γ ε : ℝ}
    (hε0 : 0 < ε) {K₁ : ℕ}
    (hK₁ : 1 / (3 * (2 : ℝ) ^ K₁) ≤ (1 - 2 * γ - 2 * ε) / 2)
    {k₁ k₂ : ℕ} (hk₂ : K₁ ≤ dyadicShell k₂) :
    min ((1 - 2 * γ) / 2) (2 * γ - ε) ≤
      Real.distInt (auxSeqY ε k₁ - auxSeqZ γ ε k₂ - γ) := by
  have hy₁ := auxSeqY_mem_Icc_eps hε0.le k₁
  have hy₂ := auxSeqY_mem_Icc_eps hε0.le k₂
  have hpow : (2 : ℝ) ^ K₁ ≤ (2 : ℝ) ^ dyadicShell k₂ := pow_le_pow_right₀ (by norm_num) hk₂
  have hshell : 1 / (3 * (2 : ℝ) ^ dyadicShell k₂) ≤ 1 / (3 * (2 : ℝ) ^ K₁) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hpow])
  have hshell_pos : 0 < 1 / (3 * (2 : ℝ) ^ dyadicShell k₂) := by positivity
  rw [auxSeqZ_def]
  exact distInt_ge_of_Icc_neg
    (by linarith only [hy₁.1, hy₂.2, hshell, hK₁, min_le_left ((1 - 2 * γ) / 2) (2 * γ - ε)])
    (by linarith only [hy₁.2, hy₂.1, hshell_pos, min_le_right ((1 - 2 * γ) / 2) (2 * γ - ε)])

private lemma distInt_auxSeqZ_sub_auxSeqZ_large_shell {γ ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < min ((1 / 2 - γ) / 2) γ) {K₀ : ℕ}
    (hK₀ : 1 / (3 * (2 : ℝ) ^ K₀) ≤ (γ - ε) / 2)
    {k₁ k₂ : ℕ} (hk₁ : K₀ ≤ dyadicShell k₁) (hk₂ : K₀ ≤ dyadicShell k₂) :
    min (1 / 8) ((γ - ε) / 2) ≤ Real.distInt (auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ) := by
  have hε_half : ε < (1 / 2 - γ) / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hy₁ := auxSeqY_mem_Icc_eps hε0.le k₁
  have hy₂ := auxSeqY_mem_Icc_eps hε0.le k₂
  have hs₁ : 1 / (3 * (2 : ℝ) ^ dyadicShell k₁) ≤ 1 / (3 * (2 : ℝ) ^ K₀) :=
    one_div_le_one_div_of_le (by positivity)
      (by linarith only [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk₁])
  have hs₂ : 1 / (3 * (2 : ℝ) ^ dyadicShell k₂) ≤ 1 / (3 * (2 : ℝ) ^ K₀) :=
    one_div_le_one_div_of_le (by positivity)
      (by linarith only [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk₂])
  have hs₁_pos : 0 < 1 / (3 * (2 : ℝ) ^ dyadicShell k₁) := by positivity
  have hs₂_pos : 0 < 1 / (3 * (2 : ℝ) ^ dyadicShell k₂) := by positivity
  rw [auxSeqZ_def, auxSeqZ_def]
  exact distInt_ge_of_Icc_neg
    (by linarith only [hy₁.1, hy₂.2, hs₁_pos, hs₂, hK₀, hε_half, hε0,
      min_le_left (1 / 8 : ℝ) ((γ - ε) / 2)])
    (by linarith only [hy₁.2, hy₂.1, hs₁, hs₂_pos, hK₀, min_le_right (1 / 8 : ℝ) ((γ - ε) / 2)])

private lemma card_biUnion_map_filter_le {α β : Type*} [DecidableEq β]
    (K : ℕ) (S : ℕ → Finset α) (hS : ∀ k ∈ Finset.Icc 1 (2 ^ K), (S k).card ≤ 1)
    (F : ℕ → α ↪ β) :
    ((Finset.Icc 1 (2 ^ K)).biUnion fun k ↦ (S k).map (F k)).card ≤ 2 ^ K := by
  refine (Finset.card_biUnion_le).trans ?_
  have hle : ∀ k ∈ Finset.Icc 1 (2 ^ K), ((S k).map (F k)).card ≤ 1 := fun k hk ↦ by
    rw [Finset.card_map]; exact hS k hk
  exact (Finset.sum_le_card_nsmul (Finset.Icc 1 (2 ^ K)) _ 1 hle).trans (by simp)

private lemma closePairs_card_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {i : ℕ} (hi : 1 ≤ i) (hε_lt : (2 : ℝ)⁻¹ ^ i < min ((1 / 2 - γ) / 2) γ)
    {K₀ K₁ : ℕ}
    (hK₀_le : 1 / (3 * (2 : ℝ) ^ K₀) ≤ (γ - (2 : ℝ)⁻¹ ^ i) / 2)
    (hK₁_le : 1 / (3 * (2 : ℝ) ^ K₁) ≤ (1 - 2 * γ - 2 * ((2 : ℝ)⁻¹ ^ i)) / 2)
    (N : ℕ) {r : ℝ}
    (hr_lt_η : r < min (γ - (2 : ℝ)⁻¹ ^ i)
      (min (min (1 / 8) ((γ - (2 : ℝ)⁻¹ ^ i) / 2))
        (min ((1 - 2 * γ) / 2) (2 * γ - (2 : ℝ)⁻¹ ^ i))))
    (hr_lt_pow : 2 * r < 1 / (3 * (2 : ℝ) ^ (N + 1 + i))) :
    (((Finset.univ ×ˢ Finset.Icc 1 (2 ^ (N + 1))) ×ˢ
        (Finset.univ ×ˢ Finset.Icc 1 (2 ^ (N + 1)))).filter fun pq ↦
      Real.distInt (evalPair γ ((2 : ℝ)⁻¹ ^ i) pq.1 -
        evalPair γ ((2 : ℝ)⁻¹ ^ i) pq.2 - γ) ≤ r).card ≤
      2 * 2 ^ K₀ + 2 ^ K₁ := by
  classical
  let ε : ℝ := (2 : ℝ)⁻¹ ^ i
  have hε0 : 0 < ε := by positivity
  have hε_eq : ε = 1 / (2 : ℝ) ^ i := by dsimp [ε]; rw [inv_eq_one_div, one_div_pow]
  have hr_lt_1 : r < γ - ε := lt_of_lt_of_le hr_lt_η (min_le_left _ _)
  have hr_lt_2 : r < min (1 / 8) ((γ - ε) / 2) :=
    lt_of_lt_of_le hr_lt_η ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt_3 : r < min ((1 - 2 * γ) / 2) (2 * γ - ε) :=
    lt_of_lt_of_le hr_lt_η ((min_le_right _ _).trans (min_le_right _ _))
  let I : Finset ℕ := Finset.Icc 1 (2 ^ (N + 1))
  let closePairs : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    ((Finset.univ ×ˢ I) ×ˢ (Finset.univ ×ˢ I)).filter fun pq ↦
      Real.distInt (evalPair γ ε pq.1 - evalPair γ ε pq.2 - γ) ≤ r
  obtain ⟨MZ, hMZ_inj, hMZ_spec⟩ := exists_auxSeqZ_mul_eq_nat hγ0 hγ1 hi hε_lt N
  have hpow_div : ∀ j : ℕ, ε * ((j : ℝ) / (2 : ℝ) ^ (N + 1)) =
      ((3 * j : ℕ) : ℝ) / ((3 * 2 ^ (N + 1 + i) : ℕ) : ℝ) := fun j ↦ by
    rw [hε_eq]; push_cast
    rw [show (2 : ℝ) ^ (N + 1 + i) = (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ i from pow_add 2 (N + 1) i]
    field_simp [pow_ne_zero (N + 1) two_ne_zero, pow_ne_zero i two_ne_zero]
  have hY_sep : ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≠ k₂ →
      1 / (3 * (2 : ℝ) ^ (N + 1 + i)) ≤ Real.distInt (auxSeqY ε k₁ - auxSeqY ε k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne
    obtain ⟨j₁, hj₁, hv₁⟩ := Real.vanDerCorputSeq_eq_div_two_pow
      (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₁).2
    obtain ⟨j₂, hj₂, hv₂⟩ := Real.vanDerCorputSeq_eq_div_two_pow
      (Finset.mem_Icc.mp hk₂).1 (Finset.mem_Icc.mp hk₂).2
    have hj_ne : j₁ ≠ j₂ := fun heq ↦
      hne (Real.injOn_vanDerCorputSeq_Icc (N + 1) hk₁ hk₂ (by rw [hv₁, hv₂, heq]))
    have hpow_le : 2 ^ (N + 1) < 2 ^ (N + 1 + i) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hge := distInt_sub_ge_of_eq_div (D := 3 * 2 ^ (N + 1 + i)) (a := 3 * j₁) (b := 3 * j₂)
      (by positivity) (by omega) (by omega) (by omega)
      (u := auxSeqY ε k₁) (v := auxSeqY ε k₂)
      (by rw [auxSeqY_def, hv₁, hpow_div]) (by rw [auxSeqY_def, hv₂, hpow_div])
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hge
  have hZ_sep : ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≠ k₂ →
      1 / (3 * (2 : ℝ) ^ (N + 1 + i)) ≤ Real.distInt (auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [show auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ = (auxSeqZ γ ε k₁ - γ) - (auxSeqZ γ ε k₂ - γ) by ring]
    have hs₁ := hMZ_spec ⟨k₁, hk₁⟩; have hs₂ := hMZ_spec ⟨k₂, hk₂⟩
    have hm_ne : MZ ⟨k₁, hk₁⟩ ≠ MZ ⟨k₂, hk₂⟩ := fun heq ↦
      hne (congrArg Subtype.val (hMZ_inj heq))
    have hge := distInt_sub_ge_of_eq_div (D := 3 * 2 ^ (N + 1 + i)) (by positivity)
      hm_ne hs₁.1 hs₂.1 (u := auxSeqZ γ ε k₁ - γ) (v := auxSeqZ γ ε k₂ - γ) hs₁.2.2 hs₂.2.2
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hge
  have hZY_ge : ∀ k₁ ∈ I, ∀ k₂ ∈ I,
      1 / (3 * (2 : ℝ) ^ (N + 1 + i)) ≤ Real.distInt (auxSeqZ γ ε k₁ - auxSeqY ε k₂ - γ) := by
    intro k₁ hk₁ k₂ hk₂
    rw [show auxSeqZ γ ε k₁ - auxSeqY ε k₂ - γ = (auxSeqZ γ ε k₁ - γ) - auxSeqY ε k₂ by ring]
    have hs₁ := hMZ_spec ⟨k₁, hk₁⟩
    obtain ⟨j₂, hj₂, hv₂⟩ := Real.vanDerCorputSeq_eq_div_two_pow
      (Finset.mem_Icc.mp hk₂).1 (Finset.mem_Icc.mp hk₂).2
    have hpow_le : 2 ^ (N + 1) < 2 ^ (N + 1 + i) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hm_ne : MZ ⟨k₁, hk₁⟩ ≠ 3 * j₂ := fun heq ↦ hs₁.2.1 ⟨j₂, heq⟩
    have hge := distInt_sub_ge_of_eq_div (D := 3 * 2 ^ (N + 1 + i))
      (a := MZ ⟨k₁, hk₁⟩) (b := 3 * j₂) (by positivity) hm_ne hs₁.1 (by omega)
      (u := auxSeqZ γ ε k₁ - γ) (v := auxSeqY ε k₂) hs₁.2.2 (by rw [auxSeqY_def, hv₂, hpow_div])
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hge
  have hYY_ge : ∀ k₁ k₂ : ℕ, γ - ε ≤ Real.distInt (auxSeqY ε k₁ - auxSeqY ε k₂ - γ) := fun k₁ k₂ ↦
    distInt_ge_of_Icc_neg (by linarith only [(auxSeqY_mem_Icc_eps hε0.le k₁).1,
      (auxSeqY_mem_Icc_eps hε0.le k₂).2, hγ1])
      (by linarith only [(auxSeqY_mem_Icc_eps hε0.le k₁).2, (auxSeqY_mem_Icc_eps hε0.le k₂).1])
  let ZZ₁ : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    (Finset.Icc 1 (2 ^ K₀)).biUnion fun k₁ ↦
      (I.filter fun k₂ ↦ Real.distInt (auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ) ≤ r).map
        ⟨fun k₂ ↦ ((true, k₁), (true, k₂)), fun a b h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let ZZ₂ : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    (Finset.Icc 1 (2 ^ K₀)).biUnion fun k₂ ↦
      (I.filter fun k₁ ↦ Real.distInt (auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ) ≤ r).map
        ⟨fun k₁ ↦ ((true, k₁), (true, k₂)), fun a b h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2⟩
  let YZ : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    (Finset.Icc 1 (2 ^ K₁)).biUnion fun k₂ ↦
      (I.filter fun k₁ ↦ Real.distInt (auxSeqY ε k₁ - auxSeqZ γ ε k₂ - γ) ≤ r).map
        ⟨fun k₁ ↦ ((false, k₁), (true, k₂)), fun a b h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2⟩
  have hsub_cp : closePairs ⊆ (ZZ₁ ∪ ZZ₂) ∪ YZ := by
    rintro ⟨⟨b₁, k₁⟩, ⟨b₂, k₂⟩⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp
    rcases hp with ⟨⟨⟨_, hk₁⟩, ⟨_, hk₂⟩⟩, hdist⟩
    cases b₁ <;> cases b₂ <;> simp only [evalPair_false, evalPair_true] at hdist
    · exfalso; linarith only [hYY_ge k₁ k₂, hdist, hr_lt_1]
    · rw [Finset.mem_union, Finset.mem_union]; refine Or.inr ?_
      have hd₂ : dyadicShell k₂ < K₁ := by
        by_contra hge; push Not at hge
        linarith only [distInt_auxSeqY_sub_auxSeqZ_large_shell hε0 hK₁_le hge (k₁ := k₁),
          hdist, hr_lt_3]
      exact Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk₂).1,
        (le_two_pow_dyadicShell k₂).trans (Nat.pow_le_pow_right two_pos hd₂.le)⟩,
        Finset.mem_map.mpr ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, hdist⟩, rfl⟩⟩
    · exfalso; linarith only [hZY_ge k₁ hk₁ k₂ hk₂, hdist, hr_lt_pow,
        (Real.distInt_nonneg _).trans hdist]
    · rw [Finset.mem_union, Finset.mem_union]; refine Or.inl ?_
      by_cases hd₁ : dyadicShell k₁ < K₀
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk₁).1,
            (le_two_pow_dyadicShell k₁).trans (Nat.pow_le_pow_right two_pos hd₁.le)⟩,
          Finset.mem_map.mpr ⟨k₂, Finset.mem_filter.mpr ⟨hk₂, hdist⟩, rfl⟩⟩)
      · push Not at hd₁
        have hd₂ : dyadicShell k₂ < K₀ := by
          by_contra hge; push Not at hge
          linarith only [distInt_auxSeqZ_sub_auxSeqZ_large_shell hε0 hε_lt hK₀_le hd₁ hge,
            hdist, hr_lt_2]
        exact Or.inr (Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk₂).1,
            (le_two_pow_dyadicShell k₂).trans (Nat.pow_le_pow_right two_pos hd₂.le)⟩,
          Finset.mem_map.mpr ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, hdist⟩, rfl⟩⟩)
  have hZZ₁_card : ZZ₁.card ≤ 2 ^ K₀ := by
    refine card_biUnion_map_filter_le K₀ _ (fun k₁ _ ↦ ?_) _
    rw [show (I.filter fun k₂ ↦ Real.distInt (auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ) ≤ r) =
      I.filter fun k₂ ↦ Real.distInt (auxSeqZ γ ε k₂ - (auxSeqZ γ ε k₁ - γ)) ≤ r from
      Finset.filter_congr fun k₂ _ ↦ by
        rw [show auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ =
          -(auxSeqZ γ ε k₂ - (auxSeqZ γ ε k₁ - γ)) by ring, Real.distInt_neg]]
    exact card_filter_distInt_le_one_of_separated I (auxSeqZ γ ε) hr_lt_pow hZ_sep _
  have hZZ₂_card : ZZ₂.card ≤ 2 ^ K₀ := by
    refine card_biUnion_map_filter_le K₀ _ (fun k₂ _ ↦ ?_) _
    rw [show (I.filter fun k₁ ↦ Real.distInt (auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ) ≤ r) =
      I.filter fun k₁ ↦ Real.distInt (auxSeqZ γ ε k₁ - (auxSeqZ γ ε k₂ + γ)) ≤ r from
      Finset.filter_congr fun k₁ _ ↦ by
        rw [show auxSeqZ γ ε k₁ - auxSeqZ γ ε k₂ - γ =
          auxSeqZ γ ε k₁ - (auxSeqZ γ ε k₂ + γ) by ring]]
    exact card_filter_distInt_le_one_of_separated I (auxSeqZ γ ε) hr_lt_pow hZ_sep _
  have hYZ_card : YZ.card ≤ 2 ^ K₁ := by
    refine card_biUnion_map_filter_le K₁ _ (fun k₂ _ ↦ ?_) _
    rw [show (I.filter fun k₁ ↦ Real.distInt (auxSeqY ε k₁ - auxSeqZ γ ε k₂ - γ) ≤ r) =
      I.filter fun k₁ ↦ Real.distInt (auxSeqY ε k₁ - (auxSeqZ γ ε k₂ + γ)) ≤ r from
      Finset.filter_congr fun k₁ _ ↦ by
        rw [show auxSeqY ε k₁ - auxSeqZ γ ε k₂ - γ =
          auxSeqY ε k₁ - (auxSeqZ γ ε k₂ + γ) by ring]]
    exact card_filter_distInt_le_one_of_separated I (auxSeqY ε) hr_lt_pow hY_sep _
  have hU1 := Finset.card_union_le (ZZ₁ ∪ ZZ₂) YZ
  have hU2 := Finset.card_union_le ZZ₁ ZZ₂
  exact (Finset.card_le_card hsub_cp).trans (by omega)

/-- Vanishing of `Real.lowerPairCorrelation` at offset $0 < \gamma < 1/2$ for
`counterexampleSeq γ ((2 : ℝ)⁻¹ ^ i)`. -/
theorem lowerPairCorrelation_counterexampleSeq_lt_half {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {i : ℕ} (hi : 1 ≤ i) (hε_lt : (2 : ℝ)⁻¹ ^ i < min ((1 / 2 - γ) / 2) γ) (s : ℝ)
    (hs : 0 < s) :
    Real.lowerPairCorrelation (counterexampleSeq γ ((2 : ℝ)⁻¹ ^ i)) γ s = 0 := by
  classical
  refine Real.lowerPairCorrelation_eq_zero_of_tendsto_zero ?_
  let ε : ℝ := (2 : ℝ)⁻¹ ^ i
  have hε0 : 0 < ε := by positivity
  have hεγ : ε < γ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hε_half : ε < (1 / 2 - γ) / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_two_pow_atTop (1 / 3))
    ((γ - ε) / 2) (by linarith only [hεγ])
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_two_pow_atTop (1 / 3))
    ((1 - 2 * γ - 2 * ε) / 2) (by linarith only [hε_half, hε0])
  have hK₀_le : 1 / (3 * (2 : ℝ) ^ K₀) ≤ (γ - ε) / 2 := by
    have h := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact (by ring_nf at h ⊢; exact h.le)
  have hK₁_le : 1 / (3 * (2 : ℝ) ^ K₁) ≤ (1 - 2 * γ - 2 * ε) / 2 := by
    have h := hK₁ K₁ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact (by ring_nf at h ⊢; exact h.le)
  let η : ℝ := min (γ - ε)
    (min (min (1 / 8) ((γ - ε) / 2)) (min ((1 - 2 * γ) / 2) (2 * γ - ε)))
  have hη_pos : 0 < η := lt_min (by linarith only [hεγ])
    (lt_min (lt_min (by norm_num) (by linarith only [hεγ]))
      (lt_min (by linarith only [hγ1]) (by linarith only [hγ0, hεγ])))
  let C : ℕ := 2 * 2 ^ K₀ + 2 ^ K₁
  let bound : ℕ → ℝ := fun N ↦
    ((C : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ) * (2 : ℝ) ^ N)
  have hbound_lim : Filter.Tendsto bound Filter.atTop (nhds 0) := by
    have h1 : ∀ N : ℕ, 1 ≤ N →
        bound N ≤ (2 * (C : ℝ)) * ((N : ℝ) / (2 : ℝ) ^ N) := fun N hN ↦ by
      dsimp [bound]
      have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      calc
        ((C : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ) * (2 : ℝ) ^ N)
          ≤ ((C : ℝ) * (2 * (N : ℝ)) ^ 2) / (2 * (N : ℝ) * (2 : ℝ) ^ N) := by gcongr
        _ = (2 * (C : ℝ)) * ((N : ℝ) / (2 : ℝ) ^ N) := by field_simp [hN_pos.ne', h2N_pos.ne']
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (2 * (C : ℝ)) * ((N : ℝ) / (2 : ℝ) ^ N))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_natCast_div_two_pow_atTop
    exact squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by dsimp [bound]; positivity)
      (Filter.eventually_ge_atTop 1 |>.mono h1) hlim
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (s / η) (6 * (2 : ℝ) ^ i * s))
  have hN₀_pos : 0 < N₀ := Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos hs hη_pos) ((le_max_left _ _).trans hN₀))
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun M ↦ Real.inhomPairCorrelationCount_nonneg _ _ _ _)
    (?_ : ∀ᶠ M : ℕ in Filter.atTop,
      Real.inhomPairCorrelationCount (counterexampleSeq γ ε) γ s M ≤ bound (blockIndex M))
    (hbound_lim.comp tendsto_blockIndex_atTop)
  rw [Filter.eventually_atTop]
  refine ⟨blockLen N₀ + 1, fun M hM ↦ ?_⟩
  obtain ⟨hN_ge, hlo, hhi⟩ := blockIndex_Ioc_of_gt hM
  set N : ℕ := blockIndex M
  have hN1 : 1 ≤ N := hN₀_pos.trans_le hN_ge
  have hN_real : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hM_gt : 2 * (N : ℝ) * (2 : ℝ) ^ N < (M : ℝ) := by
    have hreal : ((blockLen N : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hlo
    rw [blockLen_def] at hreal; push_cast at hreal; exact hreal
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := s / (M : ℝ)
  have hr_lt_η : r < η := by
    have h1 : s ≤ (N : ℝ) * η :=
      (div_le_iff₀ hη_pos).mp ((le_max_left _ _).trans (hN₀.trans hN_real))
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hM_gt' : (N : ℝ) < (M : ℝ) := by nlinarith only [hM_gt, h2N, hN0]
    have h2 : (N : ℝ) * η < (M : ℝ) * η := mul_lt_mul_of_pos_right hM_gt' hη_pos
    exact (div_lt_iff₀ hM_rpos).mpr (by linarith only [h1, h2])
  have hr_lt_pow : 2 * r < 1 / (3 * (2 : ℝ) ^ (N + 1 + i)) := by
    have hs_le : 6 * (2 : ℝ) ^ i * s ≤ (N : ℝ) := (le_max_right _ _).trans (hN₀.trans hN_real)
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hM_gt' : 12 * (2 : ℝ) ^ i * s * (2 : ℝ) ^ N < (M : ℝ) := by
      nlinarith only [hM_gt, hs_le, h2N]
    rw [show 3 * (2 : ℝ) ^ (N + 1 + i) = 6 * (2 : ℝ) ^ i * (2 : ℝ) ^ N by
      rw [pow_add, pow_add, pow_one]; ring,
      show 2 * r = (2 * s) / (M : ℝ) by dsimp [r]; ring,
      div_lt_div_iff₀ hM_rpos (by positivity)]
    linarith only [hM_gt']
  let I : Finset ℕ := Finset.Icc 1 (2 ^ (N + 1))
  let closePairs : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    ((Finset.univ ×ˢ I) ×ˢ (Finset.univ ×ˢ I)).filter fun pq ↦
      Real.distInt (evalPair γ ε pq.1 - evalPair γ ε pq.2 - γ) ≤ r
  have hraw_le : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
      p.1 ≠ p.2 ∧ Real.distInt (counterexampleSeq γ ε p.1 -
        counterexampleSeq γ ε p.2 - γ) ≤ r).card ≤
      closePairs.card * (N + 1) ^ 2 := by
    let fiber : Bool × ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 M).filter fun n ↦ seqSource n = p
    have hsub : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ Real.distInt (counterexampleSeq γ ε p.1 -
          counterexampleSeq γ ε p.2 - γ) ≤ r) ⊆
        closePairs.biUnion fun pq ↦ fiber pq.1 ×ˢ fiber pq.2 := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_biUnion]
      refine ⟨(seqSource p.1, seqSource p.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨Finset.mem_univ _, seqSource_snd_mem_Icc hhi hp.1.1.1 hp.1.1.2⟩,
          ⟨Finset.mem_univ _, seqSource_snd_mem_Icc hhi hp.1.2.1 hp.1.2.2⟩⟩, hp.2.2⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_Icc]
        exact ⟨⟨hp.1.1, rfl⟩, ⟨hp.1.2, rfl⟩⟩
    have hcard3 : ∀ pq ∈ closePairs, (fiber pq.1 ×ˢ fiber pq.2).card ≤ (N + 1) ^ 2 := by
      intro pq _; rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (card_filter_seqSource_eq_le hhi pq.1)
        (card_filter_seqSource_eq_le hhi pq.2)
    exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
      ((Finset.sum_le_card_nsmul closePairs _ ((N + 1) ^ 2) hcard3).trans_eq (smul_eq_mul _ _)))
  have hclose_card : closePairs.card ≤ C :=
    closePairs_card_le hγ0 hγ1 hi hε_lt hK₀_le hK₁_le N hr_lt_η hr_lt_pow
  rw [Real.inhomPairCorrelationCount_def]
  have hraw_real : (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
      p.1 ≠ p.2 ∧ Real.distInt (counterexampleSeq γ ε p.1 -
        counterexampleSeq γ ε p.2 - γ) ≤ s / (M : ℝ)).card : ℝ) ≤
      (C : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hraw_le.trans (Nat.mul_le_mul_right _ hclose_card)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hden_pos : (0 : ℝ) < 2 * (N : ℝ) * (2 : ℝ) ^ N := by positivity
  dsimp [bound]; exact div_le_div₀ (by positivity) hraw_real hden_pos hM_gt.le

/-! ### Main counterexample theorem -/

private lemma limsup_lowerPairCorrelation_div_eq_zero {x : ℕ → ℝ} {γ : ℝ}
    (hx : ∀ s : ℝ, 0 < s → Real.lowerPairCorrelation x γ s = 0) :
    Filter.limsup
      (fun s : ℝ ↦ Real.lowerPairCorrelation x γ s / ENNReal.ofReal (2 * s))
      Filter.atTop = 0 := by
  have hev : (fun s : ℝ ↦ Real.lowerPairCorrelation x γ s / ENNReal.ofReal (2 * s)) =ᶠ[Filter.atTop]
      fun _ ↦ (0 : ℝ≥0∞) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun s hs ↦ ?_⟩
    simp [hx s (lt_of_lt_of_le zero_lt_one hs)]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

private lemma exists_dyadic_eps_lt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ i : ℕ, 1 ≤ i ∧ (2 : ℝ)⁻¹ ^ i < min ((1 / 2 - γ) / 2) γ := by
  obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one
    (lt_min (by linarith only [hγ1]) hγ0 : 0 < min ((1 / 2 - γ) / 2) γ)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max i₀ 1, le_max_right i₀ 1, ?_⟩
  have hle : (2 : ℝ)⁻¹ ^ max i₀ 1 ≤ (2 : ℝ)⁻¹ ^ i₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left i₀ 1)
  exact hle.trans_lt (by simpa only [one_div] using hi₀)

/-- For every $\gamma \in (0, 1)$, there exist a sequence $x : \mathbb{N} \to [0, 1]$ and an
asymptotic density $g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ such that
$\limsup_{s \to \infty} \frac{F_\gamma(s)}{2s} < \int_0^1 g(u)\,g(u + \gamma)\,du$. -/
theorem exists_lowerPairCorrelation_lt_integral {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (x : ℕ → ℝ) (g : ℝ → ℝ),
      (∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1) ∧
      Real.HasAsymptoticDensity x g ∧
      Filter.limsup
        (fun s : ℝ ↦ Real.lowerPairCorrelation x γ s / ENNReal.ofReal (2 * s))
        Filter.atTop <
        ENNReal.ofReal (∫ u in (0 : ℝ)..1, g u * Real.periodicModOne g (u + γ)) := by
  rcases lt_trichotomy γ (1 / 2) with hlt | rfl | hgt
  · obtain ⟨i, hi1, hε_lt⟩ := exists_dyadic_eps_lt hγ0 hlt
    set ε : ℝ := (2 : ℝ)⁻¹ ^ i
    have hε0 : 0 < ε := by positivity
    have hεγ : ε < γ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hε_half : ε < (1 / 2 - γ) / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    refine ⟨counterexampleSeq γ ε, counterexampleDensityB γ ε,
      fun n hn ↦ counterexampleSeq_mem_Icc hγ0.le hlt.le hε0.le
        (by linarith only [hε_half, hγ0]) hn,
      hasAsymptoticDensity_counterexampleSeq hγ0 hε0 hεγ.le, ?_⟩
    rw [limsup_lowerPairCorrelation_div_eq_zero
      (lowerPairCorrelation_counterexampleSeq_lt_half hγ0 hlt hi1 hε_lt),
      integral_mul_periodicModOne_counterexampleDensityB_lt_half hε0 hε_lt]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · refine ⟨counterexampleSeq (1 / 2) (1 / 2), fun _ ↦ 1,
      fun n hn ↦ counterexampleSeq_mem_Icc (by norm_num) le_rfl (by norm_num) le_rfl hn,
      hasAsymptoticDensity_counterexampleSeq_half, ?_⟩
    rw [limsup_lowerPairCorrelation_div_eq_zero
      (fun s hs ↦ lowerPairCorrelation_counterexampleSeq_half hs)]
    have hint : ∫ u in (0 : ℝ)..1, (1 : ℝ) * Real.periodicModOne (fun _ ↦ 1) (u + 1 / 2) = 1 := by
      simp [Real.periodicModOne_def]
    rw [hint, ENNReal.ofReal_one]
    exact zero_lt_one
  · set γ' : ℝ := 1 - γ
    have hγ'0 : 0 < γ' := sub_pos.mpr hγ1
    have hγ'1 : γ' < 1 / 2 := by dsimp [γ']; linarith only [hgt]
    obtain ⟨i, hi1, hε_lt⟩ := exists_dyadic_eps_lt hγ'0 hγ'1
    set ε : ℝ := (2 : ℝ)⁻¹ ^ i
    have hε0 : 0 < ε := by positivity
    have hεγ' : ε < γ' := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hε_half : ε < (1 / 2 - γ') / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    refine ⟨counterexampleSeq γ' ε, counterexampleDensityB γ' ε,
      fun n hn ↦ counterexampleSeq_mem_Icc hγ'0.le hγ'1.le hε0.le
        (by linarith only [hε_half, hγ'0]) hn,
      hasAsymptoticDensity_counterexampleSeq hγ'0 hε0 hεγ'.le, ?_⟩
    have hpc_zero : ∀ s : ℝ, 0 < s →
        Real.lowerPairCorrelation (counterexampleSeq γ' ε) γ s = 0 := fun s hs ↦ by
      rw [← Real.lowerPairCorrelation_one_sub]
      exact lowerPairCorrelation_counterexampleSeq_lt_half hγ'0 hγ'1 hi1 hε_lt s hs
    rw [limsup_lowerPairCorrelation_div_eq_zero hpc_zero,
      integral_mul_periodicModOne_counterexampleDensityB_one_sub hγ1 hε0 hε_lt]
    exact ENNReal.ofReal_pos.mpr (by positivity)

end Papers.arxiv_2404_16542
