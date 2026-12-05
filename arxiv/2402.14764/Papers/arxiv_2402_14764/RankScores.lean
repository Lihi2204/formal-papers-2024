module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14764.SteinMethod
public import Papers.arxiv_2402_14764.StratifiedPermutation
public import Papers.arxiv_2402_14764.SteinCoupling
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile


/-!
# Monotone Score Moment Bounds, Continuous Ranks, and Two-Unit Variance Inflation

Formalizes Remark 4.2(2), the rank-uniformity reduction via van der Vaart Lemma 13.1, and
the two-unit stratum variance inflation calculation (`\eqref{eq: step}`) of Purevdorj
Tuvaandorj's paper on the combinatorial central limit theorem for stratified randomization,
developed under standard Lean axioms:

1. **Riemann-Sum Moment Bounds (Remark 4.2(2), Eq. 4.7)**:
   `riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn`,
   `riemann_sum_le_intervalIntegral_of_monotone`, `riemann_sum_le_intervalIntegral_of_antitone`,
   and exact moment evaluations for Wilcoxon (`integral_abs_rpow_three_Icc`,
   `wilcoxon_score_moment_bound`) and normal scores (`integral_abs_normalQuantile_rpow_four`,
   `normal_score_moment_bound`).
2. **Continuous Within-Stratum Ranks (van der Vaart Lemma 13.1)**: `rankOf`, `rankPerm`,
   `ae_injective_of_iIndepFun_nullSingleton`, `map_rankPerm_eq_uniformOn`, and
   `map_rankPermStrata_eq_uniformStratifiedPermMeasure`.
3. **Two-Unit Stratum Variance Inflation (Eq. 4.12)**:
   `normalQuantile_one_third_eq_neg_two_thirds` and `two_unit_stratum_normal_score_var_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open Filter MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology MatrixOrder
open scoped Papers.arxiv_2402_14764


/-- Discrete measurable space on `Equiv.Perm (Fin m)`. -/
local instance instMeasurableSpacePermFinRank {m : ℕ} : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤

local instance instMeasurableSingletonClassPermFinRank {m : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin m)) := ⟨fun _ ↦ trivial⟩

local instance instIsProbabilityMeasureChiSquaredRank {k : ℕ} :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)

private lemma uniformOn_univ_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (x : α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h), Finset.card_univ]

private lemma uniformOn_univ_apply_finset {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Finset α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) (s : Set α) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞) := by
  classical
  rw [← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, ENNReal.div_eq_inv_mul, mul_comm]


/-! ### 3. Remark 4.2(2): Riemann-Sum Bounds and Score Integrals -/

private lemma mem_uIcc_zero_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ∈ Set.uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le zero_le_one]; exact ⟨h0, h1⟩

theorem ratio_succ_div_le_two {m : ℕ} (hm : 1 ≤ m) : ((m : ℝ) + 1) / (m : ℝ) ≤ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hm_pos]; have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith

private lemma sum_intervalIntegral_grid {m : ℕ} (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) (k : ℕ) (hk : k ≤ m + 1) :
    (∑ i ∈ Finset.range k,
      ∫ x in ((i : ℝ) / ((m : ℝ) + 1))..(((i : ℝ) + 1) / ((m : ℝ) + 1)), f x) =
      ∫ x in (0 : ℝ)..((k : ℝ) / ((m : ℝ) + 1)), f x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hk_le : (k : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
      (div_le_one hm_pos).mpr (by have : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith)
    have hk1_le : ((k : ℝ) + 1) / ((m : ℝ) + 1) ≤ 1 :=
      (div_le_one hm_pos).mpr (by exact_mod_cast hk)
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (mem_uIcc_zero_one (by positivity) hk_le)))
      (hf.mono_set (Set.uIcc_subset_uIcc (mem_uIcc_zero_one (by positivity) hk_le)
        (mem_uIcc_zero_one (by positivity) hk1_le)))]
    congr 1; push_cast; ring

private lemma riemann_rect_le {m : ℕ} {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hba : b - a = ((m : ℝ) + 1)⁻¹)
    (hgi : ∀ x ∈ Set.Ioo a b, c ≤ g x) :
    ((m : ℝ) + 1)⁻¹ * c ≤ ∫ x in a..b, g x := by
  have hconst : ∫ _x in a..b, c = ((m : ℝ) + 1)⁻¹ * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hba]
  rw [← hconst]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const
    (hint.mono_set (Set.uIcc_subset_uIcc (mem_uIcc_zero_one ha0 (hab.trans hb1))
      (mem_uIcc_zero_one (ha0.trans hab) hb1))) hgi

/-- Combined Riemann-sum inequality `(m + 1)⁻¹ ∑_{i=1}^m |g(i / (m + 1))|^p ≤ ∫_0^1 |g(x)|^p dx`
for any monotone score function `g` on `(0, 1)` and exponent `p ≥ 0`. -/
theorem riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn {m : ℕ} {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Ioo 0 1)) {p : ℝ} (hp : 0 ≤ p)
    (hint : IntervalIntegrable (fun x ↦ |g x| ^ p) volume 0 1) :
    ((m : ℝ) + 1)⁻¹ * ∑ i : Fin m, |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ p ≤
      ∫ x in (0 : ℝ)..1, |g x| ^ p := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let S_neg := Finset.univ.filter (fun j : Fin m ↦ g (((j.1 : ℝ) + 1) / ((m : ℝ) + 1)) ≤ 0)
  let k : ℕ := S_neg.card
  have hk_le : k ≤ m := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hmem_grid : ∀ j : Fin m, ((j.1 : ℝ) + 1) / ((m : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨by positivity, (div_lt_one hm_pos).mpr (by
      have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
      linarith)⟩
  have hsplit_idx : ∀ i : Fin m, (g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) ≤ 0) ↔ i.1 < k := by
    intro i; constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin m ↦ j ≤ i) ⊆ S_neg := fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (hmono (hmem_grid j) (hmem_grid i)
          (by gcongr; exact Nat.cast_le.mpr hj.2)).trans hi⟩
      have hcard : (Finset.univ.filter (fun j : Fin m ↦ j ≤ i)).card = i.1 + 1 :=
        (Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun n hn ↦ ⟨⟨n, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) i.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩, rfl⟩)).trans (Finset.card_range _)
      have hle_k := Finset.card_le_card hsub; rw [hcard] at hle_k; dsimp only [k]; omega
    · intro hik; by_contra hpos; push Not at hpos
      have hsub : S_neg ⊆ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩; by_contra hge
        have hmono_ij := hmono (hmem_grid i) (hmem_grid j)
          (by gcongr; exact Nat.cast_le.mpr (Nat.not_lt.mp hge))
        linarith
      have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)).card = i.1 :=
        (Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun n hn ↦ ⟨⟨n, lt_trans (Finset.mem_range.mp hn) i.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)).trans
          (Finset.card_range _)
      have hle_i := Finset.card_le_card hsub; rw [hcard] at hle_i; dsimp only [k] at hik; omega
  have hb1 : ∀ i : Fin m, ((i.1 : ℝ) + 2) / ((m : ℝ) + 1) ≤ 1 := fun i ↦
    (div_le_one hm_pos).mpr (by
      have hi : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.2
      linarith)
  have hleft_rect : ∀ i : Fin m, i.1 < k →
      ((m : ℝ) + 1)⁻¹ * |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ p ≤
        ∫ x in ((i.1 : ℝ) / ((m : ℝ) + 1))..(((i.1 : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p := by
    intro i hik
    refine riemann_rect_le hint (by positivity) (by gcongr; linarith) (hmem_grid i).2.le
      (by ring) fun x hx ↦ ?_
    have hgb := (hsplit_idx i).mpr hik
    have hgx := hmono ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans (hmem_grid i).2⟩
      (hmem_grid i) hx.2.le
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp
    rw [abs_of_nonpos hgb, abs_of_nonpos (hgx.trans hgb)]; linarith
  have hright_rect : ∀ i : Fin m, k ≤ i.1 →
      ((m : ℝ) + 1)⁻¹ * |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ p ≤
        ∫ x in (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))..(((i.1 : ℝ) + 2) / ((m : ℝ) + 1)), |g x| ^ p := by
    intro i hik
    refine riemann_rect_le hint (by positivity) (by gcongr; linarith) (hb1 i) (by ring)
      fun x hx ↦ ?_
    have hga : 0 < g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) :=
      not_le.mp fun h ↦ not_lt.mpr hik ((hsplit_idx i).mp h)
    have hgx := hmono (hmem_grid i) ⟨(hmem_grid i).1.trans hx.1, hx.2.trans_le (hb1 i)⟩ hx.1.le
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp
    rw [abs_of_pos hga, abs_of_pos (hga.trans_le hgx)]; exact hgx
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin m ↦ i.1 < k)]
  have hsum_neg : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
      ((m : ℝ) + 1)⁻¹ * |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ p) ≤
      ∫ x in (0 : ℝ)..((k : ℝ) / ((m : ℝ) + 1)), |g x| ^ p := by
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
              ∫ x in ((i.1 : ℝ) / ((m : ℝ) + 1))..(((i.1 : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p :=
            Finset.sum_le_sum fun i hi ↦ hleft_rect i (Finset.mem_filter.mp hi).2
      _ = ∑ j ∈ Finset.range k,
              ∫ x in ((j : ℝ) / ((m : ℝ) + 1))..(((j : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p :=
            Finset.sum_bij (fun i _ ↦ i.1)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = ∫ x in (0 : ℝ)..((k : ℝ) / ((m : ℝ) + 1)), |g x| ^ p :=
            sum_intervalIntegral_grid _ hint k (hk_le.trans (Nat.le_succ m))
  have hk1 : (k : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one hm_pos).mpr (by have : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk_le; linarith)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by
      rw [Set.uIcc_of_le hk0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hk1))
    (hint.mono_set (by
      rw [Set.uIcc_of_le hk1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left hk0))
  have hsum_pos : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬i.1 < k),
      ((m : ℝ) + 1)⁻¹ * |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ p) ≤
      ∫ x in ((k : ℝ) / ((m : ℝ) + 1))..1, |g x| ^ p := by
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬i.1 < k),
              ∫ x in (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))..(((i.1 : ℝ) + 2) / ((m : ℝ) + 1)),
                |g x| ^ p :=
            Finset.sum_le_sum fun i hi ↦ hright_rect i (Nat.not_lt.mp (Finset.mem_filter.mp hi).2)
      _ = ∑ j ∈ Finset.Ico (k + 1) (m + 1),
              ∫ x in ((j : ℝ) / ((m : ℝ) + 1))..(((j : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p :=
            Finset.sum_bij (fun i _ ↦ i.1 + 1)
              (fun i hi ↦ Finset.mem_Ico.mpr
                ⟨Nat.succ_le_succ (Nat.not_lt.mp (Finset.mem_filter.mp hi).2),
                  Nat.succ_lt_succ i.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
              (fun j hj ↦ by
                obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
                exact ⟨⟨j - 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                  by dsimp only; omega⟩)
              (fun i _ ↦ by push_cast; congr 2; ring)
      _ ≤ ∑ j ∈ Finset.Ico k (m + 1),
              ∫ x in ((j : ℝ) / ((m : ℝ) + 1))..(((j : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.le_succ k))
              fun j _ _ ↦ by
                rw [intervalIntegral.integral_of_le (by gcongr; linarith)]
                exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
      _ = (∑ j ∈ Finset.range (m + 1),
              ∫ x in ((j : ℝ) / ((m : ℝ) + 1))..(((j : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p) -
            (∑ j ∈ Finset.range k,
              ∫ x in ((j : ℝ) / ((m : ℝ) + 1))..(((j : ℝ) + 1) / ((m : ℝ) + 1)), |g x| ^ p) :=
            Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hk_le)
      _ = ∫ x in ((k : ℝ) / ((m : ℝ) + 1))..1, |g x| ^ p := by
            have h1 := sum_intervalIntegral_grid _ hint (m + 1) le_rfl
            have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
            rw [hm1, div_self hm_pos.ne'] at h1
            rw [h1, sum_intervalIntegral_grid _ hint k (hk_le.trans (Nat.le_succ m))]; linarith
  linarith

private lemma riemann_sum_le_of_signed_monotone {m : ℕ} {f : ℝ → ℝ} (sgn : ℝ)
    (hsgn : ∀ x, |sgn * x| = |x|) (hmono : MonotoneOn (fun x ↦ sgn * f x) (Set.Ioo 0 1))
    (hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x) (hint : IntervalIntegrable f volume 0 1) :
    ((m : ℝ) + 1)⁻¹ * ∑ i : Fin m, f (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) ≤
      ∫ x in (0 : ℝ)..1, f x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → |sgn * f x| ^ (1 : ℝ) = f x := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.rpow_one, hsgn, abs_of_nonneg (hnonneg x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩)]
  have hint_abs := hint.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx h ↦ (hx h).symm))
  have hriem := riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn
    (m := m) hmono zero_le_one hint_abs
  rw [intervalIntegral.integral_congr_ae hae] at hriem
  have hgrid : ∀ i : Fin m, |sgn * f (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ (1 : ℝ) =
      f (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) := fun i ↦ by
    rw [Real.rpow_one, hsgn, abs_of_nonneg (hnonneg _ ⟨by positivity, (div_lt_one hm_pos).mpr (by
      have hi : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.2
      linarith)⟩)]
  simpa only [hgrid] using hriem

/-- Right-endpoint Riemann sum lower bound for monotone nonnegative functions on `(0, 1)`
(Remark 4.2(2), Eq. 4.7). -/
theorem riemann_sum_le_intervalIntegral_of_monotone {m : ℕ} {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioo 0 1)) (hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hint : IntervalIntegrable f volume 0 1) :
    ((m : ℝ) + 1)⁻¹ * ∑ i : Fin m, f (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) ≤
      ∫ x in (0 : ℝ)..1, f x :=
  riemann_sum_le_of_signed_monotone 1 (fun _ ↦ by rw [one_mul])
    (by simpa [one_mul] using hmono) hnonneg hint

/-- Left-endpoint Riemann sum lower bound for antitone nonnegative functions on `(0, 1)`. -/
theorem riemann_sum_le_intervalIntegral_of_antitone {m : ℕ} {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Set.Ioo 0 1)) (hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hint : IntervalIntegrable f volume 0 1) :
    ((m : ℝ) + 1)⁻¹ * ∑ i : Fin m, f (((i.1 : ℝ) + 1) / ((m : ℝ) + 1)) ≤
      ∫ x in (0 : ℝ)..1, f x :=
  riemann_sum_le_of_signed_monotone (-1) (fun x ↦ by rw [neg_one_mul, abs_neg])
    (by simpa [neg_one_mul] using hanti.neg) hnonneg hint

/-- Exact third-moment integral `∫_0^1 |x|^3 dx = 1 / 4` for the Wilcoxon score `g(x) = x`
(Remark 4.2(2)). -/
theorem integral_abs_rpow_three_Icc :
    ∫ x in (0 : ℝ)..1, |x| ^ (2 + (1 : ℝ)) = 1 / 4 := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ |x| ^ (2 + (1 : ℝ))) (fun x : ℝ ↦ x ^ 3)
      (Set.uIcc 0 1) := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx; dsimp only
    rw [abs_of_nonneg hx.1, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [intervalIntegral.integral_congr hcongr, integral_pow]; norm_num

/-- Discrete third-moment bound `m⁻¹ ∑_{i=1}^m (i / (m + 1))^3 ≤ 1 / 2` for the Wilcoxon score
(Remark 4.2(2)). -/
theorem wilcoxon_score_moment_bound {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, |((i.1 : ℝ) + 1) / ((m : ℝ) + 1)| ^ (2 + (1 : ℝ)) ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 + (1 : ℝ))) volume 0 1 :=
    (Continuous.rpow continuous_abs continuous_const
      (fun _ ↦ Or.inr (by norm_num))).intervalIntegrable 0 1
  have hriem := riemann_sum_le_intervalIntegral_of_monotone (m := m)
    (fun x hx y hy hxy ↦ by
      rw [abs_of_pos hx.1, abs_of_pos hy.1]; exact Real.rpow_le_rpow hx.1.le hxy (by norm_num))
    (fun _ _ ↦ by positivity) hint
  rw [integral_abs_rpow_three_Icc] at hriem
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, |((i.1 : ℝ) + 1) / ((m : ℝ) + 1)| ^ (2 + (1 : ℝ))
      = (((m : ℝ) + 1) / (m : ℝ)) * (((m : ℝ) + 1)⁻¹ *
          ∑ i : Fin m, |((i.1 : ℝ) + 1) / ((m : ℝ) + 1)| ^ (2 + (1 : ℝ))) := by field_simp
    _ ≤ 2 * (1 / 4) := mul_le_mul (ratio_succ_div_le_two hm) hriem (by positivity) (by norm_num)
    _ = 1 / 2 := by norm_num

private lemma abs_rpow_four_eq_pow_four (y : ℝ) : |y| ^ (2 + (2 : ℝ)) = y ^ 4 := by
  rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma integrable_pow_four_gaussianReal :
    Integrable (fun z : ℝ ↦ z ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
  have hnorm := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 4
    ENNReal.ofNat_ne_top).integrable_norm_rpow (by norm_num) (by norm_num)
  refine hnorm.congr (ae_of_all _ fun z ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat, show (4 : ℝ) = 2 + 2 by norm_num]
  exact abs_rpow_four_eq_pow_four z

/-- Exact fourth-moment integral `∫_0^1 |Φ⁻¹(x)|^4 dx = 3` for the normal (van der Waerden) score
(Remark 4.2(2)). -/
theorem integral_abs_normalQuantile_rpow_four :
    ∫ x in (0 : ℝ)..1, |(ProbabilityTheory.gaussianReal 0 1).quantile x| ^ (2 + (2 : ℝ)) = 3 := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ abs_rpow_four_eq_pow_four (μ.quantile x)]
  have hmap := MeasureTheory.Measure.map_quantile_volume_Ioo μ
  have hchange : (∫ x in Set.Ioo (0 : ℝ) 1, (μ.quantile x) ^ 4) = ∫ z : ℝ, z ^ 4 ∂μ := by
    conv_rhs => rw [← hmap]
    exact (integral_map (MeasureTheory.Measure.measurable_quantile μ).aemeasurable
      (by rw [hmap]; exact integrable_pow_four_gaussianReal.aestronglyMeasurable)).symm
  rw [hchange]
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

/-- Discrete fourth-moment bound `m⁻¹ ∑_{i=1}^m |Φ⁻¹(i / (m + 1))|^4 ≤ 6` for the normal score
(Remark 4.2(2)). -/
theorem normal_score_moment_bound {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
      |(ProbabilityTheory.gaussianReal 0 1).quantile (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^
        (2 + (2 : ℝ)) ≤ 6 := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_q : IntervalIntegrable (fun x : ℝ ↦ |μ.quantile x| ^ (2 + (2 : ℝ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
      integrableOn_congr_fun (fun x _ ↦ abs_rpow_four_eq_pow_four (μ.quantile x)) measurableSet_Ioo]
    exact ((MeasureTheory.Measure.measurePreserving_quantile μ).integrable_comp
      integrable_pow_four_gaussianReal.aestronglyMeasurable).mpr integrable_pow_four_gaussianReal
  have hriem := riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn (m := m)
    (MeasureTheory.Measure.monotoneOn_quantile μ) (by norm_num) hint_q
  rw [integral_abs_normalQuantile_rpow_four] at hriem
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, |μ.quantile (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ (2 + (2 : ℝ))
      = (((m : ℝ) + 1) / (m : ℝ)) * (((m : ℝ) + 1)⁻¹ * ∑ i : Fin m,
          |μ.quantile (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ (2 + (2 : ℝ))) := by field_simp
    _ ≤ 2 * 3 := mul_le_mul (ratio_succ_div_le_two hm) hriem (by positivity) (by norm_num)
    _ = 6 := by norm_num

/-! ### 4. Continuous Ranks (van der Vaart Lemma 13.1) and Two-Unit Variance Inflation -/

/-- Zero-based within-sample rank `R_i - 1 = #{j : x_j < x_i}` in `Fin m`. -/
noncomputable def rankOf {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : Fin m :=
  ⟨(Finset.univ.filter (fun j : Fin m ↦ x j < x i)).card,
    (Finset.card_lt_card (Finset.filter_ssubset (p := fun j : Fin m ↦ x j < x i).mpr
      ⟨i, Finset.mem_univ i, lt_irrefl _⟩)).trans_eq (Finset.card_fin m)⟩

/-- Definitional unfolding of `rankOf`. -/
theorem rankOf_def {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    (rankOf x i).1 = (Finset.univ.filter (fun j : Fin m ↦ x j < x i)).card := rfl

private lemma filter_lt_card_ne_of_lt {m : ℕ} {x : Fin m → ℝ} {a b : Fin m} (hlt : x a < x b) :
    (Finset.univ.filter (fun j : Fin m ↦ x j < x a)).card ≠
      (Finset.univ.filter (fun j : Fin m ↦ x j < x b)).card := by
  refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hlt⟩,
      fun heq ↦ ?_⟩)).ne
  have ha : a ∈ Finset.univ.filter (fun j : Fin m ↦ x j < x b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
  rw [← heq, Finset.mem_filter] at ha; exact lt_irrefl _ ha.2

/-- When `x : Fin m → ℝ` is injective (no ties), `rankOf x` is bijective on `Fin m`. -/
theorem bijective_rankOf_of_injective {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) :
    Function.Bijective (rankOf x) := by
  refine (Fintype.bijective_iff_injective_and_card (rankOf x)).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
  · exact absurd (congrArg Fin.val hab) (filter_lt_card_ne_of_lt hlt)
  · exact hx heq
  · exact absurd (congrArg Fin.val hab).symm (filter_lt_card_ne_of_lt hgt)

/-- Within-sample rank permutation in `Equiv.Perm (Fin m)` (defaulting to `1` on tie sets). -/
noncomputable def rankPerm {m : ℕ} (x : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  if hx : Function.Injective x then
    Equiv.ofBijective (rankOf x) (bijective_rankOf_of_injective hx) else 1

/-- Definitional unfolding of `rankPerm`. -/
theorem rankPerm_def {m : ℕ} (x : Fin m → ℝ) :
    rankPerm x = if hx : Function.Injective x then
      Equiv.ofBijective (rankOf x) (bijective_rankOf_of_injective hx) else 1 := rfl

theorem rankPerm_apply_of_injective {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) (i : Fin m) :
    rankPerm x i = rankOf x i := by simp [rankPerm_def, hx]

private lemma rankOf_comp_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    rankOf (x ∘ σ) i = rankOf x (σ i) := by
  apply Fin.ext; simp only [rankOf_def, Function.comp_apply]
  exact Finset.card_bij (fun j _ ↦ σ j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, Equiv.apply_symm_apply _ _⟩)

private lemma rankPerm_comp_perm_of_injective {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin m)) : rankPerm (x ∘ σ) = rankPerm x * σ := by
  ext i; simp only [Equiv.Perm.mul_apply, rankPerm_apply_of_injective (hx.comp σ.injective),
    rankPerm_apply_of_injective hx, rankOf_comp_perm]

theorem measurable_rankOf {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin m → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (i : Fin m) :
    Measurable (fun ω ↦ rankOf (fun j ↦ x j ω) i) := by
  have hfin : Measurable (fun ω ↦ (rankOf (fun j ↦ x j ω) i).1) := by
    simp only [rankOf_def, Finset.card_filter]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_lt (hx j) (hx i)) measurable_const measurable_const
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact i.elim0
  · let toFin : ℕ → Fin m := fun k ↦ ⟨min k (m - 1), by omega⟩
    have hcomp : (fun ω ↦ rankOf (fun j ↦ x j ω) i) =
        toFin ∘ (fun ω ↦ (rankOf (fun j ↦ x j ω) i).1) := by
      ext ω; exact (Nat.min_eq_left (Nat.le_sub_one_of_lt (rankOf (fun j ↦ x j ω) i).2)).symm
    rw [hcomp]; exact (Measurable.of_discrete (f := toFin)).comp hfin

private lemma measurable_of_fintype_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] {f : Ω → α}
    (hf : ∀ a : α, MeasurableSet (f ⁻¹' {a})) : Measurable f := by
  intro U _; classical
  let _ : Fintype α := Fintype.ofFinite α
  have hU : f ⁻¹' U = ⋃ a ∈ Finset.univ.filter (fun a : α ↦ a ∈ U), f ⁻¹' {a} := by ext ω; simp
  rw [hU]; exact Finset.measurableSet_biUnion _ fun a _ ↦ hf a

private lemma measurable_rankPerm_of_measurable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Fin m → Ω → ℝ} (hx : ∀ i, Measurable (x i)) :
    Measurable (fun ω ↦ rankPerm (fun i ↦ x i ω)) := by
  refine measurable_of_fintype_preimage_singleton fun σ ↦ ?_
  have hinj_set : MeasurableSet {ω | Function.Injective (fun i ↦ x i ω)} := by
    have heq : {ω | Function.Injective (fun i ↦ x i ω)} =
        ⋂ i : Fin m, ⋂ j ∈ Finset.univ.erase i, {ω | x i ω ≠ x j ω} := by
      ext ω; simp only [Function.Injective, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase]
      exact ⟨fun h i j hij hji ↦ hij.1 (h hji).symm, fun h i j hij ↦ by
        by_contra hne; exact h i j ⟨Ne.symm hne, Finset.mem_univ j⟩ hij⟩
    rw [heq]; refine MeasurableSet.iInter fun i ↦
      MeasurableSet.biInter (Finset.countable_toSet (Finset.univ.erase i)) fun j _ ↦ ?_
    exact ((isClosed_eq continuous_fst continuous_snd).measurableSet.compl).preimage
      ((hx i).prodMk (hx j))
  have hrank_eq : MeasurableSet {ω | ∀ i, rankOf (fun j ↦ x j ω) i = σ i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ (measurable_rankOf hx i) (measurableSet_singleton (σ i))
  have hsplit : (fun ω ↦ rankPerm (fun i ↦ x i ω)) ⁻¹' {σ} =
      ({ω | Function.Injective (fun i ↦ x i ω)} ∩
        {ω | ∀ i, rankOf (fun j ↦ x j ω) i = σ i}) ∪
      ({ω | ¬Function.Injective (fun i ↦ x i ω)} ∩ {ω | (1 : Equiv.Perm (Fin m)) = σ}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff, rankPerm_def]
    split_ifs with hinj
    · simp only [hinj, true_and, not_true_eq_false, false_and, or_false, Equiv.ext_iff,
        Equiv.ofBijective_apply]
    · simp only [hinj, false_and, not_false_eq_true, true_and, false_or]
  rw [hsplit]
  exact (hinj_set.inter hrank_eq).union (hinj_set.compl.inter (MeasurableSet.const _))

theorem measurable_rankPermStrata {S : ℕ} {n : Fin S → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {rC : (s : Fin S) → Fin (n s) → Ω → ℝ}
    (hmeas : ∀ s i, Measurable (rC s i)) :
    Measurable (fun ω (s : Fin S) ↦ rankPerm (fun i ↦ rC s i ω)) := by
  refine measurable_of_fintype_preimage_singleton fun π ↦ ?_
  have hpre : (fun ω (s : Fin S) ↦ rankPerm (fun i ↦ rC s i ω)) ⁻¹' {π} =
      ⋂ s : Fin S, {ω | rankPerm (fun i ↦ rC s i ω) = π s} := by
    ext ω; simp [funext_iff]
  rw [hpre]
  exact MeasurableSet.iInter fun s ↦
    (measurable_rankPerm_of_measurable (hmeas s)) (measurableSet_singleton (π s))

private lemma ae_ne_of_indepFun_nullSingleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hind : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y) (hnull : NullSingletonClass (P.map Y)) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have _ := hnull
  rw [ae_iff]
  simp only [ne_eq, Decidable.not_not]
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hmap_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hset : {ω : Ω | X ω = Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hset, ← Measure.map_apply (hX.prodMk hY) hdiag, hmap_prod, Measure.prod_apply hdiag]
  have hsec : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x ↦ by
    ext y; simp [eq_comm]
  simp [hsec, measure_singleton]

/-- Continuous independent variables have no ties almost surely. -/
theorem ae_injective_of_iIndepFun_nullSingleton {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hnull : ∀ i, NullSingletonClass (P.map (X i))) :
    ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω) := by
  have _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpair : ∀ p : ι × ι, ∀ᵐ ω ∂P, p.1 ≠ p.2 → X p.1 ω ≠ X p.2 ω := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · exact (ae_ne_of_indepFun_nullSingleton (hind.indepFun hij) (hmeas i) (hmeas j)
        (hnull j)).mono fun _ h _ ↦ h
  filter_upwards [eventually_all.mpr hpair] with ω hω i j hij
  by_contra hne
  exact hω (i, j) hne hij

/-- Joint stratified generalization of van der Vaart Lemma 13.1: when `{r_{Csi}}` are mutually
independent across all `(s, i)` and identically distributed with a continuous distribution within
each stratum `s`, the stratified rank permutation `ω ↦ (fun s ↦ rankPerm (fun i ↦ rC s i ω))`
has pushforward `uniformStratifiedPermMeasure n`. -/
theorem map_rankPermStrata_eq_uniformStratifiedPermMeasure {S : ℕ} {n : Fin S → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rC : (s : Fin S) → Fin (n s) → Ω → ℝ}
    (hind : iIndepFun (fun p : Σ s : Fin S, Fin (n s) ↦ rC p.1 p.2) P)
    (hmeas : ∀ s i, Measurable (rC s i))
    (hident : ∀ s i j, P.map (rC s i) = P.map (rC s j))
    (hnull : ∀ s i, NullSingletonClass (P.map (rC s i))) :
    P.map (fun ω (s : Fin S) ↦ rankPerm (fun i ↦ rC s i ω)) =
      uniformStratifiedPermMeasure n := by
  have _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hinj_ae : ∀ᵐ ω ∂P, ∀ s : Fin S, Function.Injective (fun i ↦ rC s i ω) :=
    ae_all_iff.mpr fun s ↦ ae_injective_of_iIndepFun_nullSingleton
      (hind.precomp (g := fun i : Fin (n s) ↦ (⟨s, i⟩ : Σ s', Fin (n s')))
        fun _ _ h ↦ Sigma.mk.inj_iff.mp h |> fun h' ↦ eq_of_heq h'.2)
      (hmeas s) (hnull s)
  have hexch : ∀ π : StratifiedPerm n,
      P.map (fun ω (p : Σ s : Fin S, Fin (n s)) ↦ rC p.1 (π p.1 p.2) ω) =
        P.map (fun ω (p : Σ s : Fin S, Fin (n s)) ↦ rC p.1 p.2 ω) := by
    intro π
    let eπ := Equiv.sigmaCongrRight π
    have haemeas : ∀ p : Σ s : Fin S, Fin (n s), AEMeasurable (rC p.1 p.2) P :=
      fun p ↦ (hmeas p.1 p.2).aemeasurable
    have hcomp : (fun ω (p : Σ s : Fin S, Fin (n s)) ↦ rC p.1 (π p.1 p.2) ω) =
        (fun (z : (Σ s : Fin S, Fin (n s)) → ℝ) p ↦ z (eπ p)) ∘
          (fun ω (p : Σ s : Fin S, Fin (n s)) ↦ rC p.1 p.2 ω) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun p ↦ measurable_pi_apply (eπ p))
      (Measurable.of_eval fun p ↦ hmeas p.1 p.2), hind.map_fun_eq_pi_map haemeas]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun p ↦ measurable_pi_apply (eπ p)) (.univ_pi hs)]
    have hpre : (fun (z : (Σ s : Fin S, Fin (n s)) → ℝ) p ↦ z (eπ p)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun q ↦ s (eπ.symm q)) := by
      ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h q ↦ by simpa using h (eπ.symm q), fun h p ↦ by simpa using h (eπ p)⟩
    rw [hpre, Measure.pi_pi, ← Equiv.prod_comp eπ.symm (fun p ↦ P.map (rC p.1 p.2) (s p))]
    refine Finset.prod_congr rfl fun q _ ↦ ?_; congr 1; exact hident q.1 q.2 (eπ.symm q).2
  let Φ : ((Σ s : Fin S, Fin (n s)) → ℝ) → StratifiedPerm n :=
    fun z s ↦ rankPerm (fun i ↦ z ⟨s, i⟩)
  have hΦ_meas : Measurable Φ := by
    refine measurable_of_fintype_preimage_singleton fun π ↦ ?_
    have hpre : Φ ⁻¹' {π} = ⋂ s : Fin S, {z | rankPerm (fun i ↦ z ⟨s, i⟩) = π s} := by
      ext z; simp [Φ, funext_iff]
    rw [hpre]
    exact MeasurableSet.iInter fun s ↦
      (measurable_rankPerm_of_measurable fun i ↦ measurable_pi_apply (⟨s, i⟩ : Σ s', Fin (n s')))
        (measurableSet_singleton (π s))
  have hright_inv : ∀ π : StratifiedPerm n,
      P.map (fun ω s ↦ rankPerm (fun i ↦ rC s i ω) * π s) =
        P.map (fun ω s ↦ rankPerm (fun i ↦ rC s i ω)) := by
    intro π
    rw [Measure.map_congr (hinj_ae.mono fun ω hω ↦ funext fun s ↦
      (rankPerm_comp_perm_of_injective (hω s) (π s)).symm)]
    change Measure.map (Φ ∘ fun ω (p : Σ s : Fin S, Fin (n s)) ↦ rC p.1 (π p.1 p.2) ω) P =
      Measure.map (Φ ∘ fun ω (p : Σ s : Fin S, Fin (n s)) ↦ rC p.1 p.2 ω) P
    rw [← Measure.map_map hΦ_meas (Measurable.of_eval fun p ↦ hmeas p.1 (π p.1 p.2)),
      hexch π, Measure.map_map hΦ_meas (Measurable.of_eval fun p ↦ hmeas p.1 p.2)]
  have hmeas_R := measurable_rankPermStrata hmeas
  let μR := P.map (fun ω s ↦ rankPerm (fun i ↦ rC s i ω))
  have _ : IsProbabilityMeasure μR :=
    ⟨by rw [Measure.map_apply hmeas_R MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsingle_eq : ∀ ρ : StratifiedPerm n, μR {ρ} = μR {1} := by
    intro ρ
    have h1 := congrArg (fun ν : Measure (StratifiedPerm n) ↦ ν {1}) (hright_inv ρ⁻¹)
    dsimp only [μR] at h1 ⊢
    have hmeas_mul : Measurable (fun ω s ↦ rankPerm (fun i ↦ rC s i ω) * ρ⁻¹ s) :=
      (Measurable.of_discrete (f := fun (π : StratifiedPerm n) s ↦ π s * ρ⁻¹ s)).comp hmeas_R
    have hpre : (fun ω s ↦ rankPerm (fun i ↦ rC s i ω) * ρ⁻¹ s) ⁻¹' {1} =
        (fun ω s ↦ rankPerm (fun i ↦ rC s i ω)) ⁻¹' {ρ} := by
      ext ω; simp [funext_iff, mul_inv_eq_one]
    rw [Measure.map_apply hmeas_mul (measurableSet_singleton 1),
      Measure.map_apply hmeas_R (measurableSet_singleton 1), hpre] at h1
    rwa [Measure.map_apply hmeas_R (measurableSet_singleton ρ),
      Measure.map_apply hmeas_R (measurableSet_singleton 1)]
  have huniv_sum : (Fintype.card (StratifiedPerm n) : ℝ≥0∞) * μR {1} = 1 := by
    have hsum : ∑ ρ : StratifiedPerm n, μR {ρ} = μR Set.univ := by
      rw [← MeasureTheory.measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext ρ; simp
    simpa [hsingle_eq] using hsum
  refine Measure.ext_of_singleton fun ρ ↦ ?_
  rw [uniformStratifiedPermMeasure_def, uniformOn_univ_singleton, hsingle_eq ρ]
  calc μR {1} = ((Fintype.card (StratifiedPerm n) : ℝ≥0∞)⁻¹ *
          (Fintype.card (StratifiedPerm n) : ℝ≥0∞)) * μR {1} := by
        rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    _ = (Fintype.card (StratifiedPerm n) : ℝ≥0∞)⁻¹ := by rw [mul_assoc, huniv_sum, mul_one]

/-- **van der Vaart (1998) Lemma 13.1**: for mutually independent, identically distributed real
random variables with a continuous distribution, the vector of within-sample ranks is almost surely
a bijection and is uniformly distributed over `Equiv.Perm (Fin m)`. -/
theorem map_rankPerm_eq_uniformOn {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Ω → ℝ} (hind : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hident : ∀ i j, P.map (X i) = P.map (X j))
    (hnull : ∀ i, NullSingletonClass (P.map (X i))) :
    P.map (fun ω ↦ rankPerm (fun i ↦ X i ω)) = ProbabilityTheory.uniformOn Set.univ := by
  let eSigma : (Σ _ : Fin 1, Fin m) ≃ Fin m := Equiv.uniqueSigma fun _ ↦ Fin m
  have hind' : iIndepFun (fun p : Σ _ : Fin 1, Fin m ↦ X p.2) P :=
    (hind.precomp (g := eSigma) eSigma.injective).congr fun ⟨i, j⟩ ↦ by fin_cases i; rfl
  have hstrat := map_rankPermStrata_eq_uniformStratifiedPermMeasure (S := 1) (n := fun _ ↦ m)
    (rC := fun _ i ↦ X i) hind' (fun _ i ↦ hmeas i) (fun _ i j ↦ hident i j) (fun _ i ↦ hnull i)
  let ePerm : StratifiedPerm (fun _ : Fin 1 ↦ m) ≃ Equiv.Perm (Fin m) :=
    Equiv.piUnique fun _ ↦ Equiv.Perm (Fin m)
  have hcomp : (fun ω ↦ rankPerm (fun i ↦ X i ω)) =
      ePerm ∘ (fun ω (_ : Fin 1) ↦ rankPerm (fun i ↦ X i ω)) := rfl
  rw [hcomp, ← Measure.map_map (Measurable.of_discrete (f := ePerm))
    (measurable_rankPermStrata fun _ i ↦ hmeas i), hstrat]
  refine Measure.ext_of_singleton fun ρ ↦ ?_
  have hpre_ePerm : ePerm ⁻¹' {ρ} =
      (({ePerm.symm ρ} : Finset (StratifiedPerm (fun _ : Fin 1 ↦ m))) : Set _) := by
    ext π; simp [ePerm.eq_symm_apply]
  rw [Measure.map_apply (Measurable.of_discrete (f := ePerm)) (measurableSet_singleton ρ),
    uniformStratifiedPermMeasure_def, uniformOn_univ_singleton, hpre_ePerm,
    uniformOn_univ_apply_finset, Finset.card_singleton, Nat.cast_one, mul_one,
    Fintype.card_congr ePerm]

/-- Symmetry of the standard normal quantile at `1 / 3` and `2 / 3`: `Φ⁻¹(1 / 3) = -Φ⁻¹(2 / 3)`. -/
theorem normalQuantile_one_third_eq_neg_two_thirds :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 / 3) =
      -(ProbabilityTheory.gaussianReal 0 1).quantile (2 / 3) := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩,
    TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩,
    show 2 * ((1 : ℝ) / 3) - 1 = -(2 * ((2 : ℝ) / 3) - 1) by norm_num, Real.erfInv_neg]
  ring

/-- **Two-unit stratum variance inflation (`\eqref{eq: step}`, Eq. 4.12)**: for a stratum of size
`n_s = 2` and normal score `g(x) = Φ⁻¹(x)`, the within-stratum score mean is `0` and the
within-stratum score variance `(2 - 1)⁻¹ ∑_{i=1}^2 (g_{si} - ḡ_s)^2 = 2 (Φ⁻¹(2 / 3))^2 < 1`,
demonstrating why the unadjusted covariance matrix `Ω_n` overestimates `Ω_n^*` in small strata. -/
theorem two_unit_stratum_normal_score_var_lt_one :
    let g := fun x : ℝ ↦ (ProbabilityTheory.gaussianReal 0 1).quantile x
    let g₁ := g (1 / 3)
    let g₂ := g (2 / 3)
    let gbar := (2 : ℝ)⁻¹ * (g₁ + g₂)
    gbar = 0 ∧
      ((2 : ℝ) - 1)⁻¹ * ((g₁ - gbar) ^ 2 + (g₂ - gbar) ^ 2) = 2 * g₂ ^ 2 ∧
      2 * g₂ ^ 2 < 1 := by
  dsimp only
  have hsym := normalQuantile_one_third_eq_neg_two_thirds
  have hbar : (2 : ℝ)⁻¹ * ((ProbabilityTheory.gaussianReal 0 1).quantile (1 / 3) +
      (ProbabilityTheory.gaussianReal 0 1).quantile (2 / 3)) = 0 := by rw [hsym]; ring
  have hvar_eq : ((2 : ℝ) - 1)⁻¹ *
      (((ProbabilityTheory.gaussianReal 0 1).quantile (1 / 3) - 0) ^ 2 +
        ((ProbabilityTheory.gaussianReal 0 1).quantile (2 / 3) - 0) ^ 2) =
      2 * ((ProbabilityTheory.gaussianReal 0 1).quantile (2 / 3)) ^ 2 := by rw [hsym]; ring
  refine ⟨hbar, by simpa only [hbar] using hvar_eq, ?_⟩
  let c : ℝ := 2 / 3
  let f : ℝ → ℝ := fun t ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t -
    ProbabilityTheory.gaussianPDFReal 0 1 c * t
  have hfd : ∀ x : ℝ, HasDerivAt f
      (ProbabilityTheory.gaussianPDFReal 0 1 x - ProbabilityTheory.gaussianPDFReal 0 1 c) x :=
    fun x ↦ by
      convert (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub
        ((hasDerivAt_id x).const_mul (ProbabilityTheory.gaussianPDFReal 0 1 c)) using 1
      · ext t; simp [f]
      · ring
  have hmono_diff : MonotoneOn f (Set.Icc (0 : ℝ) c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun x _ ↦ (hfd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hfd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hfd x).deriv]
        have hx' := interior_subset hx
        simp only [sub_nonneg, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hx2 : x ^ 2 ≤ c ^ 2 := sq_le_sq.mpr
          (by rw [abs_of_nonneg hx'.1, abs_of_pos (by norm_num : (0 : ℝ) < c)]; exact hx'.2)
        exact div_le_div_of_nonneg_right (neg_le_neg hx2) zero_le_two)
  have hmvt := hmono_diff (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num : (0 : ℝ) ≤ c)
  dsimp only [f] at hmvt
  simp only [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, mul_zero, sub_zero] at hmvt
  have hpdf_gt : 1 / 6 < c * ProbabilityTheory.gaussianPDFReal 0 1 c := by
    have hexp_ge : 7 / 9 ≤ Real.exp (-c ^ 2 / 2) := by
      dsimp only [c]; linarith [Real.add_one_le_exp (-(2 / 3 : ℝ) ^ 2 / 2)]
    have hsqrt_lt : Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) < 3 := by
      have hlt9 : 2 * Real.pi * ((1 : ℝ≥0) : ℝ) < 9 := by
        have := Real.pi_le_four; norm_num at this ⊢; linarith
      calc Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) < Real.sqrt 9 :=
            Real.sqrt_lt_sqrt (by positivity) hlt9
        _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfrac_gt : 1 / 3 < (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h13 : 1 / 3 < 1 / Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) hsqrt_lt
      simpa [one_div] using h13
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, ← mul_assoc]
    have hmul : (2 / 3 : ℝ) * (1 / 3) * (7 / 9) ≤
        c * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2) := by
      dsimp only [c]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac_gt.le (by norm_num)) hexp_ge
        (by norm_num) (by positivity)
    linarith
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hq_pos : 0 < μ.quantile (2 / 3) := by
    by_contra hle; push Not at hle
    rw [MeasureTheory.Measure.quantile_le_iff μ (by norm_num) (by norm_num),
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hle; linarith
  have hq_le_c : μ.quantile (2 / 3) ≤ c := by
    by_contra hlt; push Not at hlt
    rw [MeasureTheory.Measure.lt_quantile_iff μ (by norm_num) (by norm_num)] at hlt; linarith
  have hsq_le : (μ.quantile (2 / 3)) ^ 2 ≤ c ^ 2 := sq_le_sq.mpr
    (by rw [abs_of_pos hq_pos, abs_of_pos (by norm_num : (0 : ℝ) < c)]; exact hq_le_c)
  dsimp only [c] at hsq_le; linarith


end Papers.arxiv_2402_14764
