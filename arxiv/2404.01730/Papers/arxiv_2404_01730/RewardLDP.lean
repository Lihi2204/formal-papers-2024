module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.MismatchedInfoLDP
public import PaperLib.Probability.LargeDeviations.Varadhan

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Large Deviation Principle and Scaled Cumulants for Aligned Rewards

Formalization of Section 4.2 Theorem 1 (`thm:LDP-reward`) and Corollary 1 (`cor:varadhan_ldp`)
of Yang, Salamatian, Sun, Suresh, and Beirami (arXiv:2404.01730v1):

- Reduction of the aligned reward rate function `alignedRewardRate` to
  `mismatchedInfoRateOfFullSupport` with reference distribution `ϕ_δ = T(q, p, α(δ))` via the
  tilt semigroup identity `mismatchedTilt_add`, yielding the LDP for aligned rewards (Theorem 1).
- Exact product scaling of `rewardCumulant` and `renyiCrossEntropy`, Varadhan variational dual
  evaluation, identification of the Varadhan integral with the finite-sequence reward MGF, and
  derivation of the scaled reward cumulants via Varadhan's integral lemma (Corollary 1).

## Main declarations

- `Papers.arxiv_2404_01730.alignedRewardRate`,
  `Papers.arxiv_2404_01730.alignedRewardRate_eq_mismatchedInfoRateOfFullSupport`,
  `Papers.arxiv_2404_01730.isGoodRateFunction_alignedRewardRate`,
  `Papers.arxiv_2404_01730.aligned_reward_ldp`,
  `Papers.arxiv_2404_01730.aligned_reward_seqLDP`
- `Papers.arxiv_2404_01730.renyiCrossEntropy_pmfPi`,
  `Papers.arxiv_2404_01730.scaled_rewardCumulant_pmfPi`,
  `Papers.arxiv_2404_01730.scaled_expected_reward_pmfPi`,
  `Papers.arxiv_2404_01730.varadhanDual_alignedRewardRate`,
  `Papers.arxiv_2404_01730.clampedNegMulPot`,
  `Papers.arxiv_2404_01730.varadhanIntegral_clampedNegMulPot_eq_mgf`,
  `Papers.arxiv_2404_01730.aligned_reward_cumulant_varadhan`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Theorem 1 (`\label{thm:LDP-reward}`, L603–627, L1281–1283): `alignedRewardRate`,
    `alignedRewardRate_eq_mismatchedInfoRateOfFullSupport`,
    `isGoodRateFunction_alignedRewardRate`, `aligned_reward_ldp`, `aligned_reward_seqLDP`.
  - Corollary 1 (`\label{cor:varadhan_ldp}`, L637–649, L1286–1303):
    `renyiCrossEntropy_pmfPi`, `scaled_rewardCumulant_pmfPi`, `scaled_expected_reward_pmfPi`,
    `varadhanDual_alignedRewardRate`, `varadhanIntegral_clampedNegMulPot_eq_mgf`,
    `aligned_reward_cumulant_varadhan`.

## Formalization notes

None.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 4. Aligned reward LDP — Theorem 1 (`thm:LDP-reward`) -/

section AlignedRewardLDP

/-- Aligned reward rate function `J_δ(t) = D_KL(T(q, p, β(t)) ‖ ϕ_δ)` (`eq:J-delta`,
`main.tex:607`) where `ϕ_δ = T(q, p, α)`. -/
noncomputable def alignedRewardRate {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α t : ℝ) : ℝ≥0∞ :=
  let ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
  if t ∈ Set.Ioo (-Real.log (q (qArgmax hq)).toReal) (-Real.log (q (qArgmin hq)).toReal) then
    ENNReal.ofReal
      (realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero
        (crossEntropyTiltParam hp.apply_ne_zero hq t)) ϕδ)
  else if t = -Real.log (q (qArgmax hq)).toReal then
    ENNReal.ofReal (-Real.log (ϕδ (qArgmax hq)).toReal)
  else if t = -Real.log (q (qArgmin hq)).toReal then
    ENNReal.ofReal (-Real.log (ϕδ (qArgmin hq)).toReal)
  else
    ⊤

/-- Reduction of `alignedRewardRate` to `mismatchedInfoRateOfFullSupport` with reference
distribution `ϕ_δ = T(q, p, α)` via the tilt semigroup identity `mismatchedTilt_add`
(`main.tex:1281-1283`). -/
theorem alignedRewardRate_eq_mismatchedInfoRateOfFullSupport {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α : ℝ) :
    alignedRewardRate hp hq α =
      mismatchedInfoRateOfFullSupport
        (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) hq := by
  ext t
  set hϕδ := mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α
  rw [alignedRewardRate, mismatchedInfoRateOfFullSupport_def]
  split_ifs with ht_ioo ht_max ht_min
  · congr 2
    have hshift : crossEntropyTiltParam hp.apply_ne_zero hq t =
        α + crossEntropyTiltParam hϕδ hq t := by
      refine (crossEntropyTiltParam_unique hp.apply_ne_zero hq ht_ioo.1 ht_ioo.2 ?_).symm
      rw [← mismatchedTilt_add hp.apply_ne_zero hq.apply_ne_zero α (crossEntropyTiltParam hϕδ hq t)]
      exact crossEntropyTiltParam_spec hϕδ hq ht_ioo.1 ht_ioo.2
    rw [hshift, ← mismatchedTilt_add hp.apply_ne_zero hq.apply_ne_zero α]
  · rfl
  · rfl
  · rfl

/-- Goodness of `alignedRewardRate` (`IsGoodRateFunction`). -/
theorem isGoodRateFunction_alignedRewardRate {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α : ℝ) :
    TauCeti.Probability.IsGoodRateFunction (alignedRewardRate hp hq α) := by
  rw [alignedRewardRate_eq_mismatchedInfoRateOfFullSupport hp hq α]
  exact isGoodRateFunction_mismatchedInfoRateOfFullSupport
    (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) hq

/-- Theorem 1 (`thm:LDP-reward`, `main.tex:603-627`, `1281-1283`): for
`0 ≤ δ < -log p(kmax)` and optimal aligned model `ϕ_δ = T(q, p, α(δ))` solving
`D_KL(ϕ_δ ‖ p) = δ`, the normalized reward `-log q^{n+1}(Y^{n+1}) / (n + 1)` under `ϕ_δ^{n+1}`
satisfies the Large Deviation Principle with good rate function `alignedRewardRate hp hq α`. -/
theorem aligned_reward_ldp {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < -Real.log (p kmax).toReal) :
    ∃! α : ℝ, 0 ≤ α ∧
      realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      let ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
      TauCeti.Probability.IsGoodRateFunction (alignedRewardRate hp hq α) ∧
      TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n : ℕ ↦ (pmfPi (n + 1) ϕδ).toMeasure.map
          (fun y : Fin (n + 1) → Fin K ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ)))
        (alignedRewardRate hp hq α) := by
  obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ :=
    existsUnique_tiltParameter hp.apply_ne_zero hq.apply_ne_zero kmax hkmax hδ0 hδmax
  refine ⟨α, ⟨hα0, hα_eq, isGoodRateFunction_alignedRewardRate hp hq α, ?_⟩,
    fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩
  rw [alignedRewardRate_eq_mismatchedInfoRateOfFullSupport hp hq α]
  exact mismatched_information_ldp_ofFullSupport
    (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) hq

/-- Sequential Definition 7 form of Theorem 1 (`thm:LDP-reward`). -/
theorem aligned_reward_seqLDP {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α : ℝ) :
    SatisfiesSeqRealLDP
      (fun n : ℕ ↦ (pmfPi (n + 1) (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α)).toMeasure)
      (fun (n : ℕ) (y : Fin (n + 1) → Fin K) ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ))
      (alignedRewardRate hp hq α) := by
  have hG := isGoodRateFunction_alignedRewardRate hp hq α
  have hL : TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦
        (pmfPi (n + 1) (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α)).toMeasure.map
          (fun y : Fin (n + 1) → Fin K ↦
            -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ)))
      (alignedRewardRate hp hq α) := by
    rw [alignedRewardRate_eq_mismatchedInfoRateOfFullSupport hp hq α]
    exact mismatched_information_ldp_ofFullSupport
      (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) hq
  exact (satisfiesSeqRealLDP_iff _ _ _).mpr ⟨hG.1, hG.2, hL.2, hL.3⟩

end AlignedRewardLDP

/-! ### 5. Cumulants of the reward via Varadhan's lemma — Corollary 1 (`cor:varadhan_ldp`) -/

section VaradhanCumulants

private lemma finset_prod_rpow_nonneg_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product Rényi cross-entropy identity:
`H_t(ϕ^{⊗ m} ‖ q^{⊗ m}) = m * H_t(ϕ ‖ q)` for all `t : ℝ` when `q` has full support. -/
theorem renyiCrossEntropy_pmfPi {Y : Type*} [Fintype Y] (m : ℕ) (t : ℝ) (ϕ : PMF Y)
    {q : PMF Y} (hq : ∀ y : Y, q y ≠ 0) :
    renyiCrossEntropy t (pmfPi m ϕ) (pmfPi m q) = (m : ℝ) * renyiCrossEntropy t ϕ q := by
  by_cases ht : t = 1
  · subst ht
    rw [renyiCrossEntropy_one, renyiCrossEntropy_one, realCrossEntropy_pmfPi m ϕ hq]
  · rw [renyiCrossEntropy_of_ne_one ht, renyiCrossEntropy_of_ne_one ht]
    have hsum_prod : ∑ y : Fin m → Y, (pmfPi m ϕ y).toReal * (pmfPi m q y).toReal ^ (t - 1) =
        (∑ a : Y, (ϕ a).toReal * (q a).toReal ^ (t - 1)) ^ m := by
      have hterm : ∀ y : Fin m → Y, (pmfPi m ϕ y).toReal * (pmfPi m q y).toReal ^ (t - 1) =
          ∏ i : Fin m, ((ϕ (y i)).toReal * (q (y i)).toReal ^ (t - 1)) := fun y ↦ by
        rw [pmfPi_apply_toReal, pmfPi_apply_toReal,
          finset_prod_rpow_nonneg_real _ _ (fun i _ ↦ ENNReal.toReal_nonneg),
          ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum
        (f := fun (_ : Fin m) (a : Y) ↦ (ϕ a).toReal * (q a).toReal ^ (t - 1)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum_prod, Real.log_pow]
    ring

/-- Scaled reward cumulant under `ϕ^{⊗ m}` (`cor:varadhan_ldp`, `main.tex:640-648`): for all
`m ≥ 1` and `ρ ≥ 0`, `(1 / m) * E_ρ(ϕ^{⊗ m}, q^{⊗ m}) = -H_{1 + ρ}(ϕ ‖ q)`, with `ρ = 0`
recovering `(1 / m) * (-H(ϕ^{⊗ m} ‖ q^{⊗ m})) = -H(ϕ ‖ q)`. -/
theorem scaled_rewardCumulant_pmfPi {Y : Type*} [Fintype Y] {m : ℕ} (hm : 1 ≤ m)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ϕ : PMF Y) {q : PMF Y} (hq : ∀ y : Y, q y ≠ 0) :
    (1 / (m : ℝ)) * rewardCumulant ρ (pmfPi m ϕ) (pmfPi m q) =
      -renyiCrossEntropy (1 + ρ) ϕ q := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [rewardCumulant_eq_neg_renyiCrossEntropy hρ, renyiCrossEntropy_pmfPi m (1 + ρ) ϕ hq]
  field_simp [hm_ne]

/-- At `ρ = 0`, scaled expected reward under `ϕ^{⊗ m}` equals `-H(ϕ ‖ q)` (`main.tex:647`). -/
theorem scaled_expected_reward_pmfPi {Y : Type*} [Fintype Y] {m : ℕ} (hm : 1 ≤ m)
    (ϕ : PMF Y) {q : PMF Y} (hq : ∀ y : Y, q y ≠ 0) :
    (1 / (m : ℝ)) * (-realCrossEntropy (pmfPi m ϕ) (pmfPi m q)) = -realCrossEntropy ϕ q := by
  simpa using scaled_rewardCumulant_pmfPi hm le_rfl ϕ hq

/-- Variational dual evaluation (`main.tex:1293-1302`): for all `ρ ≥ 0` and
`ϕ_δ = T(q, p, α)`, `sup_{t ∈ ℝ} (-ρ * t - J_δ(t)) = -ρ * H_{1 + ρ}(ϕ_δ ‖ q)`. -/
theorem varadhanDual_alignedRewardRate {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TauCeti.Probability.varadhanDual (alignedRewardRate hp hq α) (fun t : ℝ ↦ -ρ * t) =
      ((-ρ * renyiCrossEntropy (1 + ρ)
        (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) q : ℝ) : EReal) := by
  obtain ⟨ϕδ, hϕδ_eq⟩ : ∃ ϕδ, ϕδ = mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α := ⟨_, rfl⟩
  have hϕδ : ∀ k : Fin K, ϕδ k ≠ 0 :=
    hϕδ_eq ▸ mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α
  have hrew : alignedRewardRate hp hq α = mismatchedInfoRateOfFullSupport hϕδ hq := by
    rw [alignedRewardRate_eq_mismatchedInfoRateOfFullSupport hp hq α]
    congr 1; exact hϕδ_eq.symm
  rw [← hϕδ_eq, hrew, TauCeti.Probability.varadhanDual_eq_sSup_range]
  have h_ident : ∀ ψ : PMF (Fin K),
      -ρ * realCrossEntropy ψ q - realKL ψ ϕδ =
        -ρ * renyiCrossEntropy (1 + ρ) ϕδ q -
          realKL ψ (mismatchedTilt hϕδ hq.apply_ne_zero ρ) := by
    intro ψ
    have h1 := realKL_of_ratio_pow (ψ := ψ) (ϕ := mismatchedTilt hϕδ hq.apply_ne_zero ρ)
      hϕδ hq.apply_ne_zero ρ (mismatchedTiltZ q ϕδ ρ) (mismatchedTiltZ_pos hϕδ hq.apply_ne_zero ρ)
      (mismatchedTilt_apply hϕδ hq.apply_ne_zero ρ)
    have h2 := realKL_of_ratio_pow (ψ := ϕδ) (ϕ := mismatchedTilt hϕδ hq.apply_ne_zero ρ)
      hϕδ hq.apply_ne_zero ρ (mismatchedTiltZ q ϕδ ρ) (mismatchedTiltZ_pos hϕδ hq.apply_ne_zero ρ)
      (mismatchedTilt_apply hϕδ hq.apply_ne_zero ρ)
    rw [realKL_self, zero_sub] at h2
    have hlogZ : Real.log (mismatchedTiltZ q ϕδ ρ) = -ρ * renyiCrossEntropy (1 + ρ) ϕδ q := by
      rcases eq_or_lt_of_le hρ with rfl | hρ_pos
      · have hZ0 : mismatchedTiltZ q ϕδ 0 = 1 := by
          simp [mismatchedTiltZ_def, ϕδ.sum_toReal_eq_one]
        simp [hZ0]
      · have h1ρ : 1 + ρ ≠ 1 := by linarith
        rw [renyiCrossEntropy_of_ne_one h1ρ, mismatchedTiltZ_def]
        have hsub1 : 1 - (1 + ρ) = -ρ := by ring
        have hsub2 : 1 + ρ - 1 = ρ := by ring
        rw [hsub1, hsub2]
        field_simp [hρ_pos.ne']
    have hkl_ϕδ : realKL ϕδ (mismatchedTilt hϕδ hq.apply_ne_zero ρ) =
        ρ * realCrossEntropy ϕδ q + Real.log (mismatchedTiltZ q ϕδ ρ) := by
      rw [realKL_def, realCrossEntropy_def]
      have hterm : ∀ k : Fin K,
          (ϕδ k).toReal * Real.log ((ϕδ k).toReal /
            (mismatchedTilt hϕδ hq.apply_ne_zero ρ k).toReal) =
          ρ * ((ϕδ k).toReal * (-Real.log (q k).toReal)) +
            (ϕδ k).toReal * Real.log (mismatchedTiltZ q ϕδ ρ) := fun k ↦ by
        have hϕ_pos : 0 < (ϕδ k).toReal := ENNReal.toReal_pos (hϕδ k) (ϕδ.apply_ne_top k)
        have hq_pos : 0 < (q k).toReal := hq.apply_toReal_pos k
        have hZ_pos : 0 < mismatchedTiltZ q ϕδ ρ := mismatchedTiltZ_pos hϕδ hq.apply_ne_zero ρ
        rw [mismatchedTilt_apply]
        have hdiv : (ϕδ k).toReal / ((ϕδ k).toReal * (q k).toReal ^ ρ / mismatchedTiltZ q ϕδ ρ) =
            mismatchedTiltZ q ϕδ ρ / (q k).toReal ^ ρ := by
          field_simp [hϕ_pos.ne', (Real.rpow_pos_of_pos hq_pos ρ).ne', hZ_pos.ne']
        rw [hdiv, Real.log_div hZ_pos.ne' (Real.rpow_pos_of_pos hq_pos ρ).ne',
          Real.log_rpow hq_pos]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ϕδ.sum_toReal_eq_one, one_mul]
    linarith
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [mismatchedInfoRateOfFullSupport_def]
    split_ifs with ht_ioo ht_max ht_min
    · set ψ := mismatchedTilt hϕδ hq.apply_ne_zero (crossEntropyTiltParam hϕδ hq t)
      have hce_t : realCrossEntropy ψ q = t :=
        crossEntropyTiltParam_spec hϕδ hq ht_ioo.1 ht_ioo.2
      have hkl_nn : 0 ≤ realKL ψ ϕδ := realKL_nonneg fun k _ ↦
        (ϕδ.mem_support_iff k).2 (hϕδ k)
      rw [EReal.coe_ennreal_ofReal, max_eq_left hkl_nn, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid := h_ident ψ
      rw [hce_t] at hid
      have hkl_tilt_nn : 0 ≤ realKL ψ (mismatchedTilt hϕδ hq.apply_ne_zero ρ) :=
        realKL_nonneg fun k _ ↦ ((mismatchedTilt hϕδ hq.apply_ne_zero ρ).mem_support_iff k).2
          (mismatchedTilt_apply_ne_zero hϕδ hq.apply_ne_zero ρ k)
      linarith
    · rw [ht_max]
      have hkl_nn : 0 ≤ -Real.log (ϕδ (qArgmax hq)).toReal :=
        neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (ϕδ.coe_le_one _)))
      rw [EReal.coe_ennreal_ofReal, max_eq_left hkl_nn, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid := h_ident (PMF.pure (qArgmax hq))
      rw [realCrossEntropy_pure, realKL_pure] at hid
      have hkl_tilt_nn : 0 ≤ realKL (PMF.pure (qArgmax hq))
          (mismatchedTilt hϕδ hq.apply_ne_zero ρ) :=
        realKL_nonneg fun k _ ↦ ((mismatchedTilt hϕδ hq.apply_ne_zero ρ).mem_support_iff k).2
          (mismatchedTilt_apply_ne_zero hϕδ hq.apply_ne_zero ρ k)
      linarith
    · rw [ht_min]
      have hkl_nn : 0 ≤ -Real.log (ϕδ (qArgmin hq)).toReal :=
        neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (ϕδ.coe_le_one _)))
      rw [EReal.coe_ennreal_ofReal, max_eq_left hkl_nn, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid := h_ident (PMF.pure (qArgmin hq))
      rw [realCrossEntropy_pure, realKL_pure] at hid
      have hkl_tilt_nn : 0 ≤ realKL (PMF.pure (qArgmin hq))
          (mismatchedTilt hϕδ hq.apply_ne_zero ρ) :=
        realKL_nonneg fun k _ ↦ ((mismatchedTilt hϕδ hq.apply_ne_zero ρ).mem_support_iff k).2
          (mismatchedTilt_apply_ne_zero hϕδ hq.apply_ne_zero ρ k)
      linarith
    · rw [EReal.coe_ennreal_top, EReal.sub_top]
      exact bot_le
  · obtain ⟨ψ_star, hψ_star⟩ : ∃ ψ_star, ψ_star = mismatchedTilt hϕδ hq.apply_ne_zero ρ :=
      ⟨_, rfl⟩
    set t_star := realCrossEntropy ψ_star q
    refine le_sSup ⟨t_star, ?_⟩
    dsimp only
    have hid_star := h_ident ψ_star
    rw [← hψ_star, realKL_self, sub_zero] at hid_star
    have hrate_star : mismatchedInfoRateOfFullSupport hϕδ hq t_star =
        ENNReal.ofReal (realKL ψ_star ϕδ) := by
      rw [mismatchedInfoRateOfFullSupport_eq_contractedRate hϕδ hq,
        TauCeti.Probability.contractedRate_apply]
      refine le_antisymm ?_ ?_
      · have hmem : ψ_star.toMeasure.toProbabilityMeasure ∈
            (crossEntropyOfProbMeasure q) ⁻¹' {t_star} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [crossEntropyOfProbMeasure_pmf]
        exact (biInf_le (fun ν ↦ TauCeti.Probability.sanovRate
          ϕδ.toMeasure.toProbabilityMeasure ν) hmem).trans_eq (sanovRate_pmf_pmf hϕδ ψ_star)
      · refine le_iInf₂ fun ν (hν : crossEntropyOfProbMeasure q ν = t_star) ↦ ?_
        rw [sanovRate_pmf_eq_ofReal_realKL hϕδ ν]
        apply ENNReal.ofReal_le_ofReal
        have hce_eq : realCrossEntropy (probMeasureToPMF ν) q = realCrossEntropy ψ_star q := by
          rw [crossEntropy_probMeasureToPMF, hν]
        have hpyth := pythagorean_realKL_mismatchedTilt hϕδ hq.apply_ne_zero ρ (hψ_star ▸ hce_eq)
        have hnn : 0 ≤ realKL (probMeasureToPMF ν) ψ_star := realKL_nonneg fun k _ ↦
          (ψ_star.mem_support_iff k).2
            (hψ_star ▸ mismatchedTilt_apply_ne_zero hϕδ hq.apply_ne_zero ρ k)
        rw [← hψ_star] at hpyth
        linarith
    have hkl_nn : 0 ≤ realKL ψ_star ϕδ := realKL_nonneg fun k _ ↦
      (ϕδ.mem_support_iff k).2 (hϕδ k)
    rw [hrate_star, EReal.coe_ennreal_ofReal, max_eq_left hkl_nn, ← EReal.coe_sub]
    congr 1

/-- Clamped linear potential `t ↦ -ρ * max a (min b t)` as a `BoundedContinuousFunction ℝ ℝ`. -/
noncomputable def clampedNegMulPot (a b ρ : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ -ρ * max a (min b t))
    (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))
    (|ρ| * (|a| + |b|))
    (fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
      have h1 : a ≤ max a (min b t) := le_max_left a _
      have h2 : max a (min b t) ≤ max a b := max_le_max_left a (min_le_left b t)
      have hab_max : max a b ≤ |a| + |b| :=
        max_le (le_trans (le_abs_self a) (le_add_of_nonneg_right (abs_nonneg b)))
          (le_trans (le_abs_self b) (le_add_of_nonneg_left (abs_nonneg a)))
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [neg_abs_le a, abs_nonneg b]
      · linarith)

/-- Pointwise evaluation of `clampedNegMulPot`. -/
@[simp, grind =]
lemma clampedNegMulPot_apply (a b ρ t : ℝ) :
    clampedNegMulPot a b ρ t = -ρ * max a (min b t) := by
  unfold clampedNegMulPot
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private lemma clampedNegMulPot_apply_of_mem_Icc {a b ρ t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampedNegMulPot a b ρ t = -ρ * t := by
  rw [clampedNegMulPot_apply, min_eq_right ht.2, max_eq_right ht.1]

private lemma alignedRewardRate_ne_top_imp_mem_Icc {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α t : ℝ)
    (ht : alignedRewardRate hp hq α t ≠ ⊤) :
    t ∈ Set.Icc (-Real.log (q (qArgmax hq)).toReal) (-Real.log (q (qArgmin hq)).toReal) := by
  have hab := neg_log_qArgmax_le_qArgmin hq
  by_contra hnot
  apply ht
  unfold alignedRewardRate
  dsimp only
  split_ifs with h1 h2 h3
  · exact absurd ⟨h1.1.le, h1.2.le⟩ hnot
  · exact absurd ⟨h2.ge, h2.symm ▸ hab⟩ hnot
  · exact absurd ⟨h3.symm ▸ hab, h3.le⟩ hnot
  · rfl

/-- Identification of the Varadhan integral of `clampedNegMulPot a b ρ` with the finite-sequence
reward moment generating function
$\mathbb{E}_{Y^{n+1} \sim \phi_\delta^{\otimes(n+1)}}[\exp(\rho \log q^{\otimes(n+1)}(Y^{n+1}))]$
(`cor:varadhan_ldp`, `main.tex:641`). -/
lemma varadhanIntegral_clampedNegMulPot_eq_mgf {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (α ρ : ℝ) (n : ℕ) :
    let ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
    let a := -Real.log (q (qArgmax hq)).toReal
    let b := -Real.log (q (qArgmin hq)).toReal
    let μn : Measure ℝ := (pmfPi (n + 1) ϕδ).toMeasure.map
      (fun y : Fin (n + 1) → Fin K ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ))
    (∫ t : ℝ, Real.exp ((clampedNegMulPot a b ρ) t / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) ∂μn) =
      ∑ y : Fin (n + 1) → Fin K,
        (pmfPi (n + 1) ϕδ y).toReal * Real.exp (ρ * Real.log (pmfPi (n + 1) q y).toReal) := by
  intro ϕδ a b μn
  let g : (Fin (n + 1) → Fin K) → ℝ :=
    fun y ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ)
  let F : ℝ → ℝ :=
    fun t ↦ Real.exp ((clampedNegMulPot a b ρ) t / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ))
  have hF_cont : Continuous F :=
    Real.continuous_exp.comp ((clampedNegMulPot a b ρ).continuous.div_const _)
  change (∫ t : ℝ, F t ∂((pmfPi (n + 1) ϕδ).toMeasure.map g)) = _
  rw [MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
    hF_cont.aestronglyMeasurable,
    MeasureTheory.integral_fintype (μ := (pmfPi (n + 1) ϕδ).toMeasure) Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmem : g y ∈ Set.Icc a b := by
    dsimp only [g, a, b]
    rw [← crossEntropyOfProbMeasure_empiricalMeasureOfFintype hq.apply_ne_zero y]
    exact crossEntropyOfProbMeasure_mem_Icc hq (TauCeti.Probability.empiricalMeasureOfFintype y)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hFg : F (g y) = Real.exp (ρ * Real.log (pmfPi (n + 1) q y).toReal) := by
    dsimp only [F]
    rw [clampedNegMulPot_apply_of_mem_Icc hmem]
    dsimp only [g]
    simp only [NNReal.coe_inv]
    rw [div_inv_eq_mul]
    congr 1
    push_cast
    field_simp [hn1]
  have hmeas : ((pmfPi (n + 1) ϕδ).toMeasure).real {y} = (pmfPi (n + 1) ϕδ y).toReal := by
    rw [measureReal_def, (pmfPi (n + 1) ϕδ).toMeasure_apply_singleton y (measurableSet_singleton y)]
  rw [smul_eq_mul, hFg, hmeas, mul_comm]

/-- Corollary 1 (`cor:varadhan_ldp`, `main.tex:637-649`, `1286-1303`): under `ϕ_δ = T(q, p, α)`,
for all `ρ ≥ 0`:
1. Varadhan's integral lemma applied to the aligned reward LDP yields
   `lim_{n → ∞} (n + 1)⁻¹ log E_{Y ∼ ϕ_δ^{n+1}}[q^{n+1}(Y)^ρ] = -ρ * H_{1 + ρ}(ϕ_δ ‖ q)`
   (both in `EReal` and as a real limit `lim_{n → ∞} (1 / (n + 1)) log E[exp(ρ log q^{n+1}(Y))]`).
2. For every `m ≥ 1`, `(1 / m) * E_ρ(ϕ_δ^{⊗ m}, q^{⊗ m}) = -H_{1 + ρ}(ϕ_δ ‖ q)`, so
   `lim_{m → ∞} (1 / m) * E_ρ(ϕ_δ^{⊗ m}, q^{⊗ m}) = -H_{1 + ρ}(ϕ_δ ‖ q)`, with `ρ = 0`
   recovering `lim_{m → ∞} (1 / m) * (-H(ϕ_δ^{⊗ m} ‖ q^{⊗ m})) = -H(ϕ_δ ‖ q)`. -/
theorem aligned_reward_cumulant_varadhan {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
    let a := -Real.log (q (Classical.choose hq.existsUnique_argmax)).toReal
    let b := -Real.log (q (Classical.choose hq.existsUnique_argmin)).toReal
    let μ := fun n : ℕ ↦ (pmfPi (n + 1) ϕδ).toMeasure.map
      (fun y : Fin (n + 1) → Fin K ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ))
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (∫ t : ℝ,
        Real.exp ((clampedNegMulPot a b ρ) t / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) ∂μ n)))
      atTop (𝓝 ((-ρ * renyiCrossEntropy (1 + ρ) ϕδ q : ℝ) : EReal)) ∧
    Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) * Real.log
      (∑ y : Fin (n + 1) → Fin K,
        (pmfPi (n + 1) ϕδ y).toReal * Real.exp (ρ * Real.log (pmfPi (n + 1) q y).toReal)))
      atTop (𝓝 (-ρ * renyiCrossEntropy (1 + ρ) ϕδ q)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (1 / (m : ℝ)) * rewardCumulant ρ (pmfPi m ϕδ) (pmfPi m q) =
        -renyiCrossEntropy (1 + ρ) ϕδ q) ∧
    Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * rewardCumulant ρ (pmfPi m ϕδ) (pmfPi m q))
      atTop (𝓝 (-renyiCrossEntropy (1 + ρ) ϕδ q)) := by
  intro ϕδ a b μ
  have hldp : TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ
      (alignedRewardRate hp hq α) := by
    dsimp only [μ]
    rw [alignedRewardRate_eq_mismatchedInfoRateOfFullSupport hp hq α]
    exact mismatched_information_ldp_ofFullSupport
      (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) hq
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1.congr fun n ↦ ?_
    simp
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
    Filter.Eventually.of_forall fun n ↦ inv_pos.mpr (by exact_mod_cast Nat.succ_pos n)
  have hvar := hldp.tendsto_varadhan_integral_boundedContinuous hε hε_pos (clampedNegMulPot a b ρ)
  have hdual_eq : TauCeti.Probability.varadhanDual (alignedRewardRate hp hq α)
      (clampedNegMulPot a b ρ) = ((-ρ * renyiCrossEntropy (1 + ρ) ϕδ q : ℝ) : EReal) := by
    rw [← varadhanDual_alignedRewardRate hp hq α hρ, TauCeti.Probability.varadhanDual_def,
      TauCeti.Probability.varadhanDual_def, TauCeti.Probability.varadhanDualOn_def,
      TauCeti.Probability.varadhanDualOn_def]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht_ne, rfl⟩
      refine ⟨t, ht_ne, ?_⟩
      have hmem := alignedRewardRate_ne_top_imp_mem_Icc hp hq α t ht_ne
      dsimp only [a, b]
      rw [← qArgmax_def hq, ← qArgmin_def hq, clampedNegMulPot_apply_of_mem_Icc hmem]
    · rintro ⟨t, ht_ne, rfl⟩
      refine ⟨t, ht_ne, ?_⟩
      have hmem := alignedRewardRate_ne_top_imp_mem_Icc hp hq α t ht_ne
      dsimp only [a, b]
      rw [← qArgmax_def hq, ← qArgmin_def hq, clampedNegMulPot_apply_of_mem_Icc hmem]
  rw [hdual_eq] at hvar
  have hmgf_lim : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) * Real.log
      (∑ y : Fin (n + 1) → Fin K,
        (pmfPi (n + 1) ϕδ y).toReal * Real.exp (ρ * Real.log (pmfPi (n + 1) q y).toReal)))
      atTop (𝓝 (-ρ * renyiCrossEntropy (1 + ρ) ϕδ q)) := by
    refine EReal.tendsto_coe.mp ?_
    refine hvar.congr fun n ↦ ?_
    have hmgf_eq := varadhanIntegral_clampedNegMulPot_eq_mgf hp hq α ρ n
    dsimp only at hmgf_eq
    dsimp only [a, b, μ, ϕδ]
    rw [← qArgmax_def hq, ← qArgmin_def hq, hmgf_eq]
    let S : ℝ := ∑ y : Fin (n + 1) → Fin K,
      (pmfPi (n + 1) (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) y).toReal *
        Real.exp (ρ * Real.log (pmfPi (n + 1) q y).toReal)
    have hS_pos : 0 < S := by
      let y₀ : Fin (n + 1) → Fin K := fun _ ↦ 0
      have hterm_pos : 0 <
          (pmfPi (n + 1) (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) y₀).toReal *
            Real.exp (ρ * Real.log (pmfPi (n + 1) q y₀).toReal) :=
        mul_pos (ENNReal.toReal_pos (pmfPi_apply_ne_zero (n + 1)
          (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α) y₀)
          ((pmfPi (n + 1) _).apply_ne_top y₀)) (Real.exp_pos _)
      have hle :
          (pmfPi (n + 1) (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) y₀).toReal *
            Real.exp (ρ * Real.log (pmfPi (n + 1) q y₀).toReal) ≤ S :=
        Finset.single_le_sum (f := fun y : Fin (n + 1) → Fin K ↦
          (pmfPi (n + 1) (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) y).toReal *
            Real.exp (ρ * Real.log (pmfPi (n + 1) q y).toReal))
          (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) (Finset.mem_univ y₀)
      exact lt_of_lt_of_le hterm_pos hle
    change (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * (ENNReal.ofReal S).log = _
    rw [ENNReal.log_ofReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hS_pos)]
    simp only [NNReal.coe_inv, ← EReal.coe_mul]
    congr 1
    dsimp only [S]
    push_cast
    ring
  refine ⟨hvar, hmgf_lim, fun m hm ↦ scaled_rewardCumulant_pmfPi hm hρ ϕδ hq.apply_ne_zero, ?_⟩
  have hev : ∀ᶠ m : ℕ in atTop,
      (1 / (m : ℝ)) * rewardCumulant ρ (pmfPi m ϕδ) (pmfPi m q) =
        -renyiCrossEntropy (1 + ρ) ϕδ q :=
    Filter.eventually_atTop.mpr ⟨1, fun m hm ↦
      scaled_rewardCumulant_pmfPi hm hρ ϕδ hq.apply_ne_zero⟩
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end VaradhanCumulants

end Papers.arxiv_2404_01730
