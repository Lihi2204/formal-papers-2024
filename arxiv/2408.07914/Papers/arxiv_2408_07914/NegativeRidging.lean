module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2408_07914.StochasticOrder

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2408_07914.TestError
import Papers.arxiv_2408_07914.TestErrorSeq2
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Negative Ridging, Nakkiran Optimal Ridge Penalty, and Erratum 3

Formalizes Section 3.6 of Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear
regression models* (`arXiv:2408.07914v1`, `JASA-v3.tex`, lines 678–697) under standard Lean axioms:
* `theorem_3_5_negative_ridge`, `theorem_3_5_negative_ridge_floor`: Sequence II approximation
  (`JASA-v3.tex`, `\label{thrm_negtv_ridge}`) for $0 < \nu < 1$, $\lambda \ne -1$,
  $n_0(n) - \nu n = O(\sqrt{n})$.
* `nakkiranOptimalRidge`, `isMinOn_ridgeTestError_Ioi`, `ridgeTestError_nakkiranOptimalRidge_lt`,
  `optimalRidgePenaltySeq2`, `optimalRidgePenaltyKobak`: finite-sample optimal ridge penalty
  $d_0 \sigma^2 / \|\boldsymbol{\beta}_0\|^2$ and negative optimal-penalty remarks.
* `erratum3_neg_ridge_lambda_neg_one_counterexample`: **Erratum 3** at $\lambda = -1$, $\nu = 1/2$,
  $n_0(n) = \lfloor n / 2 \rfloor$, $d_0 = 1$, $\sigma = 1$.
* `negative_ridging_joint_witness`: joint non-vacuity witness at non-degenerate parameters.
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

private abbrev stdMat (m n : ℕ) := TauCeti.Probability.stdGaussianMatrix m n

/-! ### 1. Negative ridging approximation along Sequence II -/

section NegativeRidging

private abbrev clm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  M.toEuclideanLin.toContinuousLinearMap

private lemma clm_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    clm (A + B) = clm A + clm B := toContinuousLinearMap_add A B

private lemma sqrt_bound_of_pos (K₀ c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, K₀ * Real.sqrt (n : ℝ) ≤ c * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil ((max 0 K₀ / c) ^ 2)),
    eventually_ge_atTop 1] with n hn _
  have h1 := Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  rw [Real.sqrt_sq (div_nonneg (le_max_left 0 K₀) hc.le)] at h1
  have h2 : max 0 K₀ * Real.sqrt (n : ℝ) ≤ c * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
    nlinarith [(div_le_iff₀ hc).mp h1, Real.sqrt_nonneg (n : ℝ)]
  rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 K₀) (Real.sqrt_nonneg _)).trans h2

private lemma neg_ridge_rem_and_n0_bounds {ν lam : ℝ} (hν : 0 < ν ∧ ν < 1) (hlam : lam ≠ -1)
    {n₀ : ℕ → ℕ}
    (hO : (fun n : ℕ ↦ (n₀ n : ℝ) - ν * (n : ℝ)) =O[atTop] (fun n ↦ Real.sqrt (n : ℝ))) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ (∀ᶠ n in atTop, |(n₀ n : ℝ) - ν * (n : ℝ)| ≤ K₀ * Real.sqrt (n : ℝ)) ∧
      (∀ᶠ n in atTop, |(n₀ n : ℝ) - ν * (n : ℝ)| ≤ (|1 + lam| / 4) * (n : ℝ)) ∧
      (∀ᶠ n in atTop, 1 ≤ n₀ n) ∧ (∀ᶠ n in atTop, n₀ n ≤ n) := by
  obtain ⟨K₀, hK₀, hK₀_ev⟩ := hO.exists_pos
  have hrem : ∀ᶠ n in atTop, |(n₀ n : ℝ) - ν * (n : ℝ)| ≤ K₀ * Real.sqrt (n : ℝ) := by
    rw [Asymptotics.isBigOWith_iff] at hK₀_ev; filter_upwards [hK₀_ev] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hn
  have hlin := (hrem.and (sqrt_bound_of_pos K₀ (|1 + lam| / 4)
    (div_pos (abs_pos.mpr fun h ↦ hlam (by linarith)) (by norm_num)))).mono fun _ h ↦ h.1.trans h.2
  have hge1 : ∀ᶠ n in atTop, 1 ≤ n₀ n := by
    filter_upwards [hrem, sqrt_bound_of_pos (K₀ + 1) ν hν.1, eventually_ge_atTop 1] with n hr hs hn1
    have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn1)
    exact Nat.one_le_cast.mp (by nlinarith [(abs_le.mp hr).1] : (1 : ℝ) ≤ (n₀ n : ℝ))
  have hle : ∀ᶠ n in atTop, n₀ n ≤ n := by
    filter_upwards [hrem, sqrt_bound_of_pos K₀ (1 - ν) (sub_pos.mpr hν.2)] with n hr hs
    exact Nat.cast_le.mp (by linarith [(abs_le.mp hr).2] : (n₀ n : ℝ) ≤ (n : ℝ))
  exact ⟨K₀, hK₀, hrem, hlin, hge1, hle⟩

private lemma seq2_neg_ridge_tail12 (d₀ : ℕ) (σ : ℝ) {lam : ℝ} (hlam : lam ≠ -1)
    {n₀ : ℕ → ℕ} (hge1 : ∀ᶠ n in atTop, 1 ≤ n₀ n) (hle : ∀ᶠ n in atTop, n₀ n ≤ n) :
    Tendsto (fun n ↦ (trainMeasureSeq2 (n₀ n) d₀ n σ).real
      ({ω | ‖clm ((designSeq2 ω.1 ω.2.1)ᵀ * designSeq2 ω.1 ω.2.1 - (n : ℝ) • 1)‖ ≤
          (|1 + lam| / 2) * (n : ℝ)} ∩
       {ω | ‖clm (ω.1ᵀ * ω.1 - (n₀ n : ℝ) • 1)‖ ≤ (|1 + lam| / 4) * (n : ℝ)})ᶜ)
      atTop (nhds 0) := by
  have hc_pos : 0 < |1 + lam| := abs_pos.mpr fun h ↦ hlam (by linarith)
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := (hge1.and hle).mono fun _ h ↦ h.1.trans h.2
  let Ω := fun n ↦ Matrix (Fin (n₀ n)) (Fin d₀) ℝ × Matrix (Fin (n - n₀ n)) (Fin d₀) ℝ ×
    EuclideanSpace ℝ (Fin (n₀ n))
  have hmpD (n : ℕ) : MeasurePreserving (fun ω : Ω n ↦ designSeq2 ω.1 ω.2.1)
      (trainMeasureSeq2 (n₀ n) d₀ n σ) (stdMat n d₀) := by
    rw [trainMeasureSeq2_def]
    exact (measurePreserving_designSeq2 (n₀ n) d₀ n).comp
      ((MeasurePreserving.id _).prod measurePreserving_fst)
  have hmpX (n : ℕ) : MeasurePreserving (fun ω : Ω n ↦ ω.1)
      (trainMeasureSeq2 (n₀ n) d₀ n σ) (stdMat (n₀ n) d₀) := by
    rw [trainMeasureSeq2_def]; exact measurePreserving_fst
  have ht1 := tail_comp_mp_to_zero _ (fun n ↦ {D : Matrix (Fin n) (Fin d₀) ℝ |
      ‖clm (Dᵀ * D - (n : ℝ) • 1)‖ ≤ (|1 + lam| / 2) * (n : ℝ)}) hmpD
    (fun _ ↦ (measurableSet_le (measurable_colGram_norm _) measurable_const).compl)
    (tail_centered_colGram_zero d₀ id
      (hn1.mono fun n hn ↦ mul_pos (half_pos hc_pos) (Nat.cast_pos.mpr hn))
      ((tendsto_const_nhds (x := 4 / |1 + lam| ^ 2).div_atTop tendsto_natCast_atTop_atTop).congr'
        (by filter_upwards [hn1] with n hn
            have hp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            dsimp; field_simp [hp.ne', hc_pos.ne']; ring)))
  have ht2 := tail_comp_mp_to_zero _ (fun n ↦ {X : Matrix (Fin (n₀ n)) (Fin d₀) ℝ |
      ‖clm (Xᵀ * X - (n₀ n : ℝ) • 1)‖ ≤ (|1 + lam| / 4) * (n : ℝ)}) hmpX
    (fun _ ↦ (measurableSet_le (measurable_colGram_norm _) measurable_const).compl)
    (tail_centered_colGram_zero d₀ n₀
      (hn1.mono fun n hn ↦ mul_pos (div_pos hc_pos (by norm_num)) (Nat.cast_pos.mpr hn)) (by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_const_nhds (x := 16 / |1 + lam| ^ 2).div_atTop tendsto_natCast_atTop_atTop)
          (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
        filter_upwards [hle, hn1] with n hn_le hn1_n
        have hp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1_n
        refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn_le) (by positivity)).trans_eq ?_
        field_simp [hp.ne', hc_pos.ne']; ring))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ht1.add ht2)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ by rw [Set.compl_inter]; exact measureReal_union_le _ _)

private lemma neg_ridge_XW_and_Q_bounds {n₀ d₀ n : ℕ} {X : Matrix (Fin n₀) (Fin d₀) ℝ}
    {W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ} {ν lam : ℝ} (hn : n₀ ≤ n) (hn1 : 1 ≤ n)
    (hlam : lam ≠ -1)
    (h1 : ‖clm ((designSeq2 X W)ᵀ * designSeq2 X W - (n : ℝ) • 1)‖ ≤ (|1 + lam| / 2) * (n : ℝ))
    (h2 : ‖clm (Xᵀ * X - (n₀ : ℝ) • 1)‖ ≤ (|1 + lam| / 4) * (n : ℝ))
    (hrem : |(n₀ : ℝ) - ν * (n : ℝ)| ≤ (|1 + lam| / 4) * (n : ℝ)) :
    (IsUnit (Xᵀ * X + Wᵀ * W + ((n : ℝ) * lam) • 1).det ∧
      ‖clm (Xᵀ * X + Wᵀ * W + ((n : ℝ) * lam) • 1)⁻¹‖ ≤ (2 / |1 + lam|) * (n : ℝ)⁻¹) ∧
    (IsUnit (Xᵀ * X + ((n : ℝ) * (1 - ν + lam)) • 1).det ∧
      ‖clm (Xᵀ * X + ((n : ℝ) * (1 - ν + lam)) • 1)⁻¹‖ ≤ (2 / |1 + lam|) * (n : ℝ)⁻¹) := by
  have hc_ne : 1 + lam ≠ 0 := fun h ↦ hlam (by linarith); have hc_pos := abs_pos.mpr hc_ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have habs : |(n : ℝ) * (1 + lam)| = |1 + lam| * (n : ℝ) := by
    rw [abs_mul, abs_of_pos hn_pos, mul_comm]
  have hrhs : 2 / |(n : ℝ) * (1 + lam)| = (2 / |1 + lam|) * (n : ℝ)⁻¹ := by
    rw [habs]; field_simp [hc_pos.ne', hn_pos.ne']
  have hmat1 : Xᵀ * X + Wᵀ * W + ((n : ℝ) * lam) • 1 =
      ((n : ℝ) * (1 + lam)) • 1 + ((designSeq2 X W)ᵀ * designSeq2 X W - (n : ℝ) • 1) := by
    rw [transpose_designSeq2_mul_self_of_ge X W hn, mul_add, mul_one, add_smul]; abel
  have hb1 := isUnit_det_and_opNorm_inv_le_of_smul_one_add (mul_ne_zero hn_pos.ne' hc_ne)
    (by rw [habs]; exact h1.trans_eq (by ring))
  rw [← hmat1, hrhs] at hb1
  let E₃ := (Xᵀ * X - (n₀ : ℝ) • 1) + ((n₀ : ℝ) - ν * (n : ℝ)) • 1
  have hmat2 : Xᵀ * X + ((n : ℝ) * (1 - ν + lam)) • 1 = ((n : ℝ) * (1 + lam)) • 1 + E₃ := by
    dsimp [E₃]; rw [show ((n : ℝ) * (1 - ν + lam)) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ) =
      ((n : ℝ) * (1 + lam)) • 1 - (ν * (n : ℝ)) • 1 by rw [← sub_smul]; congr 1; ring, sub_smul]
    abel
  have hE₃ : ‖clm E₃‖ ≤ |(n : ℝ) * (1 + lam)| / 2 := by
    rw [show clm E₃ = clm (Xᵀ * X - (n₀ : ℝ) • 1) + clm (((n₀ : ℝ) - ν * (n : ℝ)) • 1) from
      clm_add _ _, habs]
    linarith [norm_add_le (clm (Xᵀ * X - (n₀ : ℝ) • 1)) (clm (((n₀ : ℝ) - ν * (n : ℝ)) • 1)),
      (opNorm_smul_one_toContinuousLinearMap_le (k := d₀) ((n₀ : ℝ) - ν * (n : ℝ))).trans hrem]
  have hb2 := isUnit_det_and_opNorm_inv_le_of_smul_one_add (mul_ne_zero hn_pos.ne' hc_ne) hE₃
  rw [← hmat2, hrhs] at hb2; exact ⟨hb1, hb2⟩

private lemma seq2_neg_ridge_resolvent_isBigO (d₀ : ℕ) (σ : ℝ) {ν lam : ℝ} (hlam : lam ≠ -1)
    {n₀ : ℕ → ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hrem_ev : ∀ᶠ n in atTop, |(n₀ n : ℝ) - ν * (n : ℝ)| ≤ K₀ * Real.sqrt (n : ℝ))
    (hrem_lin : ∀ᶠ n in atTop, |(n₀ n : ℝ) - ν * (n : ℝ)| ≤ (|1 + lam| / 4) * (n : ℝ))
    (hge1 : ∀ᶠ n in atTop, 1 ≤ n₀ n) (hle : ∀ᶠ n in atTop, n₀ n ≤ n) :
    IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n ω ↦ ‖clm (resolventDiffNegRidge ω.1 ω.2.1 ((n : ℝ) * lam)
        ((n : ℝ) * (1 - ν + lam)))‖)
      (fun n ↦ ((n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
  have hc_pos : 0 < |1 + lam| := abs_pos.mpr fun h ↦ hlam (by linarith)
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := (hge1.and hle).mono fun _ h ↦ h.1.trans h.2
  have hn_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := hn1.mono fun _ h ↦ Nat.cast_pos.mpr h
  have htail12 := seq2_neg_ridge_tail12 d₀ σ hlam hge1 hle
  let Ω := fun n ↦ Matrix (Fin (n₀ n)) (Fin d₀) ℝ × Matrix (Fin (n - n₀ n)) (Fin d₀) ℝ ×
    EuclideanSpace ℝ (Fin (n₀ n))
  have hinv (f : ∀ n : ℕ, Ω n → Matrix (Fin d₀) (Fin d₀) ℝ)
      (hf : ∀ {n} {X : Matrix (Fin (n₀ n)) (Fin d₀) ℝ} {W : Matrix (Fin (n - n₀ n)) (Fin d₀) ℝ},
        n₀ n ≤ n → 1 ≤ n → |(n₀ n : ℝ) - ν * (n : ℝ)| ≤ (|1 + lam| / 4) * (n : ℝ) →
        ‖clm ((designSeq2 X W)ᵀ * designSeq2 X W - (n : ℝ) • 1)‖ ≤ (|1 + lam| / 2) * (n : ℝ) →
        ‖clm (Xᵀ * X - (n₀ n : ℝ) • 1)‖ ≤ (|1 + lam| / 4) * (n : ℝ) →
        ∀ e : EuclideanSpace ℝ (Fin (n₀ n)), ‖clm (f n (X, W, e))‖ ≤ (2 / |1 + lam|) * (n : ℝ)⁻¹) :
      IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
        (fun n ω ↦ ‖clm (f n ω)‖) (fun n ↦ ((n : ℝ)) ^ (-1 : ℝ)) := by
    refine isBigOInProb_of_event_le (B := 2 / |1 + lam|) (div_pos zero_lt_two hc_pos) htail12 ?_
    filter_upwards [hle, hrem_lin, hn1] with n hn_le hn_lin hn1_n ω hω
    rw [Real.rpow_neg_one,
      abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn1_n) : (0 : ℝ) < (n : ℝ)⁻¹)]
    exact hf hn_le hn1_n hn_lin hω.1 hω.2 ω.2.2
  have hinv1 := hinv (fun n ω ↦ (ω.1ᵀ * ω.1 + ω.2.1ᵀ * ω.2.1 + ((n : ℝ) * lam) • 1)⁻¹)
    fun hn_le hn1_n hn_lin h1 h2 _ ↦ (neg_ridge_XW_and_Q_bounds hn_le hn1_n hlam h1 h2 hn_lin).1.2
  have hinv2 := hinv (fun n ω ↦ (ω.1ᵀ * ω.1 + ((n : ℝ) * (1 - ν + lam)) • 1)⁻¹)
    fun hn_le hn1_n hn_lin h1 h2 _ ↦ (neg_ridge_XW_and_Q_bounds hn_le hn1_n hlam h1 h2 hn_lin).2.2
  have hmpW (n : ℕ) : MeasurePreserving (fun ω : Ω n ↦ ω.2.1)
      (trainMeasureSeq2 (n₀ n) d₀ n σ) (stdMat (n - n₀ n) d₀) := by
    rw [trainMeasureSeq2_def]; exact measurePreserving_fst.comp measurePreserving_snd
  have hmid : IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n ω ↦ ‖clm (((n : ℝ) * (1 - ν + lam) - (n : ℝ) * lam) • 1 - ω.2.1ᵀ * ω.2.1)‖)
      (fun n ↦ ((n : ℝ)) ^ (1 / 2 : ℝ)) := by
    have hm1 := isBigOInProb_neg_centered_colGram d₀ (fun n ↦ n - n₀ n) (fun n (ω : Ω n) ↦ ω.2.1)
      hmpW (r := fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) (hn_pos.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
      (Eventually.of_forall fun n ↦ by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact Nat.cast_le.mpr (Nat.sub_le n _))
    have hm2 : IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
        (fun n _ ↦ ‖clm (((n₀ n : ℝ) - ν * (n : ℝ)) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ))‖)
        (fun n ↦ ((n : ℝ)) ^ (1 / 2 : ℝ)) := by
      refine isBigOInProb_of_event_le (G := fun _ ↦ Set.univ) (B := K₀) hK₀ (by simp) ?_
      filter_upwards [hrem_ev, hn_pos] with n hn_rem hn1_pos _ _
      rw [abs_of_pos (Real.rpow_pos_of_pos hn1_pos _), ← Real.sqrt_eq_rpow]
      exact (opNorm_smul_one_toContinuousLinearMap_le _).trans hn_rem
    refine isBigOInProb_of_event_dom (G := fun _ ↦ Set.univ) (by simp)
      (isBigOInProb_add hm1 hm2) ?_
    filter_upwards [hle] with n hn_le ω _
    rw [show ((n : ℝ) * (1 - ν + lam) - (n : ℝ) * lam) • 1 - ω.2.1ᵀ * ω.2.1 =
        (((n - n₀ n : ℕ) : ℝ) • 1 - ω.2.1ᵀ * ω.2.1) + ((n₀ n : ℝ) - ν * (n : ℝ)) • 1 by
          rw [Nat.cast_sub hn_le, show (n : ℝ) * (1 - ν + lam) - (n : ℝ) * lam =
            ((n : ℝ) - (n₀ n : ℝ)) + ((n₀ n : ℝ) - ν * (n : ℝ)) by ring, add_smul]
          abel,
      clm_add]
  have hprod := isBigOInProb_of_mul₃_le (fun n (ω : Ω n) ↦
      clm (resolventDiffNegRidge ω.1 ω.2.1 ((n : ℝ) * lam) ((n : ℝ) * (1 - ν + lam))))
    hinv1 hmid hinv2 (Eventually.of_forall fun n (ω : Ω n) ↦ by
      rw [resolventDiffNegRidge_def]
      exact opNorm_toContinuousLinearMap_mul₃_le _ _ _)
  exact congr_rate_rpow₃ hn_pos (a := -1) (b := 1 / 2) (c := -1) (d := -(3 / 2)) (by norm_num) hprod

/-- Negative-ridge Sequence II approximation (`JASA-v3.tex`, Thm 3.5 `\label{thrm_negtv_ridge}`):
when $0 < \nu < 1$, $\lambda \ne -1$, and $n_0(n) - \nu n = O(\sqrt{n})$,
$\mathbf{L}_{(n)}(n\lambda, n(1 - \nu + \lambda)) = O_p(n^{-3/2})$ and
$\|\hat{\boldsymbol{\beta}}_{(n), n\lambda} - \hat{\boldsymbol{\beta}}_{n(1 - \nu + \lambda)}\|
= O_p(n^{-1/2})$. -/
theorem theorem_3_5_negative_ridge {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {ν lam : ℝ} (hν : 0 < ν ∧ ν < 1) (hlam : lam ≠ -1) {n₀ : ℕ → ℕ}
    (hO : (fun n : ℕ ↦ (n₀ n : ℝ) - ν * (n : ℝ)) =O[atTop] (fun n ↦ Real.sqrt (n : ℝ))) :
    let P₂ := fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖(resolventDiffNegRidge ω.1 ω.2.1 ((n : ℝ) * lam)
        ((n : ℝ) * (1 - ν + lam))).toEuclideanLin.toContinuousLinearMap‖)
      (fun n ↦ ((n : ℝ)) ^ (-(3 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop P₂
      (fun n ω ↦ ‖ridgeEstimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * lam) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * (1 - ν + lam))‖)
      (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  intro P₂
  obtain ⟨K₀, hK₀, hrem_ev, hrem_lin, hge1, hle⟩ := neg_ridge_rem_and_n0_bounds hν hlam hO
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := (hge1.and hle).mono fun _ h ↦ h.1.trans h.2
  have hn_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := hn1.mono fun _ h ↦ Nat.cast_pos.mpr h
  have hL := seq2_neg_ridge_resolvent_isBigO d₀ σ hlam hK₀ hrem_ev hrem_lin hge1 hle
  have hXty : IsBigOInProbabilityAt atTop P₂
      (fun _ ω ↦ ‖ω.1ᵀ.toEuclideanLin (responseVec ω.1 β₀ ω.2.2)‖)
      (fun n ↦ (n : ℝ) ^ (1 : ℝ)) := by
    refine isBigOInProb_congr_rate (isBigOInProb_xty_seq2 β₀ σ hn_pos ?_)
      ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩
    filter_upwards [hle, hn1] with n hn_le hn1_n
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1_n
    exact ⟨by nlinarith [Nat.cast_le (α := ℝ).mpr hn_le], Nat.cast_le.mpr hn_le⟩
  have hmul := isBigOInProb_of_mul_le _ _ _ hL hXty (Eventually.of_forall fun n ω ↦
    norm_mul_toEuclideanLin_le (resolventDiffNegRidge ω.1 ω.2.1 ((n : ℝ) * lam)
      ((n : ℝ) * (1 - ν + lam))) ω.1ᵀ (responseVec ω.1 β₀ ω.2.2))
  refine ⟨hL, isBigOInProb_of_event_dom (seq2_neg_ridge_tail12 d₀ σ hlam hge1 hle)
    (congr_rate_rpow₂ hn_pos (a := -(3 / 2)) (b := 1) (c := -(1 / 2)) (by norm_num) hmul) ?_⟩
  filter_upwards [hle, hrem_lin, hn1] with n hn_le hn_lin hn1_n ω hω
  have hb := neg_ridge_XW_and_Q_bounds hn_le hn1_n hlam hω.1 hω.2 hn_lin
  rw [ridgeEstimatorSeq2_sub_ridgeEstimator ω.1 ω.2.1 _ _ _ hn_le hb.1.1 hb.2.1]

/-- Specialization of `theorem_3_5_negative_ridge` to integer rounding
$n_0(n) = \lfloor \nu n \rfloor$ for $0 < \nu < 1$ and $\lambda \ne -1$. -/
theorem theorem_3_5_negative_ridge_floor {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {ν lam : ℝ} (hν : 0 < ν ∧ ν < 1) (hlam : lam ≠ -1) :
    let n₀ := fun n : ℕ ↦ Nat.floor (ν * (n : ℝ))
    IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n ω ↦ ‖(resolventDiffNegRidge ω.1 ω.2.1 ((n : ℝ) * lam)
        ((n : ℝ) * (1 - ν + lam))).toEuclideanLin.toContinuousLinearMap‖)
      (fun n ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n ω ↦ ‖ridgeEstimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * lam) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * (1 - ν + lam))‖)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine theorem_3_5_negative_ridge β₀ σ hν hlam (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hfl := Nat.floor_le (mul_nonneg hν.1.le (Nat.cast_nonneg n))
  have hlt := Nat.lt_floor_add_one (ν * (n : ℝ))
  have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn1)
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_le]
  exact ⟨by linarith, by linarith⟩

end NegativeRidging

/-! ### 2. Nakkiran finite-sample optimal ridge penalty and negative optimal-penalty remarks -/

section NakkiranOptimalRidge

/-- Finite-sample optimal ridge penalty $\lambda_* = d_0 \sigma^2 / \|\boldsymbol{\beta}_0\|^2$
minimizing `ridgeTestError n₀ d₀ β₀ σ` under isotropic Gaussian design (`JASA-v3.tex`, line 689). -/
def nakkiranOptimalRidge (d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ :=
  (d₀ : ℝ) * σ ^ 2 / ‖β₀‖ ^ 2

/-- Definitional unfolding of `nakkiranOptimalRidge`. -/
theorem nakkiranOptimalRidge_def (d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    nakkiranOptimalRidge d₀ β₀ σ = (d₀ : ℝ) * σ ^ 2 / ‖β₀‖ ^ 2 := by rfl

private abbrev ridgeRes {n₀ d₀ : ℕ} (lam : ℝ) (X : Matrix (Fin n₀) (Fin d₀) ℝ) :
    Matrix (Fin d₀) (Fin d₀) ℝ := (Xᵀ * X + lam • 1)⁻¹

private lemma ridgeRes_transpose {n₀ d₀ : ℕ} (lam : ℝ) (X : Matrix (Fin n₀) (Fin d₀) ℝ) :
    (ridgeRes lam X)ᵀ = ridgeRes lam X := by
  rw [ridgeRes, Matrix.transpose_nonsing_inv]; simp [Matrix.transpose_add, Matrix.transpose_mul]

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {m k r : ℕ}
    {A : α → Matrix (Fin m) (Fin k) ℝ} {B : α → Matrix (Fin k) (Fin r) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x * B x) :=
  Matrix.measurable_iff.mpr fun i j ↦ Finset.measurable_sum Finset.univ fun l _ ↦
    ((Matrix.measurable_apply (i := i) (j := l)).comp hA).mul
      ((Matrix.measurable_apply (i := l) (j := j)).comp hB)

private lemma measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A : α → Matrix (Fin m) (Fin r) ℝ} {v : α → EuclideanSpace ℝ (Fin r)}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x ↦ (A x).toEuclideanLin (v x)) := by
  rw [show (fun x ↦ (A x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ ∑ j : Fin r, A x i j * (v x).ofLp j by
    funext x; ext i; change ((A x) *ᵥ (v x).ofLp) i = _; simp [Matrix.mulVec, dotProduct]]
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum
    Finset.univ fun j _ ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hv)))

private lemma measurable_ridgeRes (n₀ d₀ : ℕ) (lam : ℝ) :
    Measurable (ridgeRes (n₀ := n₀) (d₀ := d₀) lam) := by
  refine (Matrix.measurable_iff.mpr fun i j ↦ ?_).comp
    ((measurable_matrix_mul measurable_matrix_transpose measurable_id).add_const _)
  rw [show (fun M : Matrix (Fin d₀) (Fin d₀) ℝ ↦ M⁻¹ i j) = fun M ↦ M.det⁻¹ * M.adjugate i j by
    funext M; simp [Matrix.inv_def]]
  exact continuous_id.matrix_det.measurable.inv.mul
    ((Matrix.measurable_apply (i := i) (j := j)).comp continuous_id.matrix_adjugate.measurable)

private lemma inner_toEuclideanLin_right {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin r)) :
    ⟪v, M.toEuclideanLin e⟫_ℝ = ⟪Mᵀ.toEuclideanLin v, e⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]; change (M *ᵥ e.ofLp) ⬝ᵥ v.ofLp = e.ofLp ⬝ᵥ (Mᵀ *ᵥ v.ofLp)
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma exists_unit_orthogonal_map {N : ℕ} (u w : EuclideanSpace ℝ (Fin N))
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : Matrix (Fin N) (Fin N) ℝ, Rᵀ * R = 1 ∧ R.toEuclideanLin w = u := by
  by_cases h : u = w
  · subst h; exact ⟨1, by simp, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]⟩
  · let z := u - w; have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hzw : ⟪z, w⟫_ℝ = -(‖z‖ ^ 2 / 2) := by
      have h1 : ‖z + w‖ ^ 2 = 1 := by simp [z, sub_add_cancel, hu]
      rw [norm_add_sq_real, hw] at h1; linarith
    let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ z i * z j
    have hPP : P * P = (‖z‖ ^ 2) • P := by
      have hz2 : ∑ k : Fin N, (z k) ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      ext i j; simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hz2, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    let c := 2 / ‖z‖ ^ 2; let R : Matrix (Fin N) (Fin N) ℝ := 1 - c • P
    have hRtR : Rᵀ * R = 1 := by
      rw [show Rᵀ = R by ext i j; simp [R, P, Matrix.one_apply, eq_comm, mul_comm]]
      dsimp only [R]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, smul_smul,
        show c * c * ‖z‖ ^ 2 = 2 * c by dsimp [c]; field_simp [hz_ne], two_mul, add_smul]; abel
    refine ⟨R, hRtR, ?_⟩; ext i; change (R *ᵥ w.ofLp) i = u i
    have hRw : (R *ᵥ w.ofLp) i = w i - c * (z i * ⟪z, w⟫_ℝ) := by
      simp only [R, P, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hRw, show c * (z i * ⟪z, w⟫_ℝ) = -z i by rw [hzw]; dsimp [c]; field_simp [hz_ne]]; simp [z]

private lemma trace_inv_add_smul_sq_and_gram_eq {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let s := (posSemidef_transpose_mul X).isHermitian.eigenvalues
    (((ridgeRes lam X) ^ 2).trace = ∑ i : Fin d₀, 1 / (s i + lam) ^ 2) ∧
      ((Xᵀ * X * (ridgeRes lam X) ^ 2).trace = ∑ i : Fin d₀, s i / (s i + lam) ^ 2) := by
  intro s; have hB := posSemidef_transpose_mul X; let U := hB.isHermitian.eigenvectorUnitary
  have htr (D : Matrix (Fin d₀) (Fin d₀) ℝ) : (Unitary.conjStarAlgAut ℝ _ U D).trace = D.trace := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hshift : Xᵀ * X + lam • 1 = Unitary.conjStarAlgAut ℝ _ U (diagonal fun j ↦ s j + lam) := by
    rw [show (diagonal fun j ↦ s j + lam) = diagonal (RCLike.ofReal ∘ s) + lam • 1 by
      ext i j; by_cases hij : i = j <;> simp [s, hij], map_add, map_smul, map_one,
      ← hB.isHermitian.spectral_theorem]
  have hinv : ridgeRes lam X = Unitary.conjStarAlgAut ℝ _ U (diagonal fun j ↦ (s j + lam)⁻¹) := by
    refine inv_eq_right_inv ?_; rw [hshift, ← map_mul, diagonal_mul_diagonal]
    rw [show (diagonal fun j ↦ (s j + lam) * (s j + lam)⁻¹) = (1 : Matrix (Fin d₀) (Fin d₀) ℝ) by
      rw [← diagonal_one]; exact congrArg diagonal (funext fun j ↦ mul_inv_cancel₀
        (add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg j) hlam).ne'), map_one]
  have hsq : (ridgeRes lam X) ^ 2 =
      Unitary.conjStarAlgAut ℝ _ U (diagonal fun i ↦ 1 / (s i + lam) ^ 2) := by
    rw [sq, hinv, ← map_mul, diagonal_mul_diagonal]; congr 1
    ext i j; by_cases hij : i = j <;> simp [div_eq_mul_inv, sq, hij]
  have hBsq : Xᵀ * X * (ridgeRes lam X) ^ 2 =
      Unitary.conjStarAlgAut ℝ _ U (diagonal fun i ↦ s i / (s i + lam) ^ 2) := by
    rw [hsq]; conv_lhs => rw [hB.isHermitian.spectral_theorem]
    rw [← map_mul, diagonal_mul_diagonal]; congr 1
    ext i j; by_cases hij : i = j <;> simp [s, div_eq_mul_inv, hij]
  rw [hBsq, hsq, htr, htr, Matrix.trace_diagonal, Matrix.trace_diagonal]; exact ⟨rfl, rfl⟩

private lemma integrable_ridgeRes_norm_sq {n₀ d₀ : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (v : EuclideanSpace ℝ (Fin d₀)) :
    Integrable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ‖(ridgeRes lam X).toEuclideanLin v‖ ^ 2)
      (stdMat n₀ d₀) := by
  have hm := (continuous_norm.measurable.comp (measurable_toEuclideanLin_apply
    (measurable_ridgeRes n₀ d₀ lam) (measurable_const (a := v)))).pow_const 2
  refine (integrable_const (lam⁻¹ ^ 2 * ‖v‖ ^ 2)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun X ↦ ?_); rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := (ContinuousLinearMap.le_opNorm (clm (ridgeRes lam X)) v).trans
    (mul_le_mul_of_nonneg_right (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul
      (posSemidef_transpose_mul X) hlam).2 (norm_nonneg v))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)

private lemma ridge_condTestError_eq {n₀ d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (e : EuclideanSpace ℝ (Fin n₀)) :
    condTestErrorSeq2 β₀ σ (ridgeEstimator X (responseVec X β₀ e) lam) =
      σ ^ 2 + ‖(lam • ridgeRes lam X).toEuclideanLin β₀ -
        (ridgeRes lam X * Xᵀ).toEuclideanLin e‖ ^ 2 := by
  rw [condTestErrorSeq2_eq, ridgeEstimator_def, responseVec_def, map_add]
  have hunit := (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul
    (posSemidef_transpose_mul X) hlam).1
  have h2 : 1 - ridgeRes lam X * (Xᵀ * X) = lam • ridgeRes lam X := by
    have hid : ridgeRes lam X * (Xᵀ * X + lam • 1) = 1 := Matrix.nonsing_inv_mul _ hunit
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hid; exact (eq_sub_of_add_eq' hid).symm
  have hlin : β₀ - (ridgeRes lam X * (Xᵀ * X)).toEuclideanLin β₀ =
      (lam • ridgeRes lam X).toEuclideanLin β₀ := by
    nth_rw 1 [← show (1 : Matrix (Fin d₀) (Fin d₀) ℝ).toEuclideanLin β₀ = β₀ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]]; rw [← LinearMap.sub_apply, ← map_sub, h2]
  change σ ^ 2 + ‖β₀ - ((ridgeRes lam X * Xᵀ).toEuclideanLin (X.toEuclideanLin β₀) +
    (ridgeRes lam X * Xᵀ).toEuclideanLin e)‖ ^ 2 = _
  rw [← sub_sub, show (ridgeRes lam X * Xᵀ).toEuclideanLin (X.toEuclideanLin β₀) =
    (ridgeRes lam X * (Xᵀ * X)).toEuclideanLin β₀ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hlin]

private lemma integrable_ridgeTestError_and_integral_eq {n₀ d₀ : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun X ↦ ((ridgeRes lam X) ^ 2).trace) (stdMat n₀ d₀) ∧
      Integrable (fun X ↦ (Xᵀ * X * (ridgeRes lam X) ^ 2).trace) (stdMat n₀ d₀) ∧
      ridgeTestError n₀ d₀ β₀ σ lam = σ ^ 2 +
        lam ^ 2 * (∫ X, ‖(ridgeRes lam X).toEuclideanLin β₀‖ ^ 2 ∂stdMat n₀ d₀) +
        σ ^ 2 * (∫ X, (Xᵀ * X * (ridgeRes lam X) ^ 2).trace ∂stdMat n₀ d₀) := by
  let μX := stdMat n₀ d₀; let μE := noiseVecMeasure n₀ σ
  let P := Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀)
  have hm_R := measurable_ridgeRes n₀ d₀ lam
  have hm_R2 : Measurable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ (ridgeRes lam X) ^ 2) := by
    simpa [sq] using measurable_matrix_mul hm_R hm_R
  have hm_tr {A : Matrix (Fin n₀) (Fin d₀) ℝ → Matrix (Fin d₀) (Fin d₀) ℝ} (hA : Measurable A) :
      Measurable (fun X ↦ (A X).trace) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (Matrix.measurable_apply (i := i) (j := i)).comp hA
  have hint_R2_tr : Integrable (fun X ↦ ((ridgeRes lam X) ^ 2).trace) μX := by
    refine (integrable_const ((d₀ : ℝ) / lam ^ 2)).mono' (hm_tr hm_R2).aestronglyMeasurable
      (ae_of_all _ fun X ↦ ?_)
    have htr := (trace_inv_add_smul_sq_and_gram_eq X hlam).1
    rw [Real.norm_of_nonneg (htr ▸ Finset.sum_nonneg fun _ _ ↦ by positivity), htr]
    exact (Finset.sum_le_sum fun i _ ↦ one_div_le_one_div_of_le (sq_pos_of_pos hlam)
      (pow_le_pow_left₀ hlam.le (by linarith [(posSemidef_transpose_mul X).eigenvalues_nonneg i])
        2)).trans_eq (by simp [div_eq_mul_inv])
  have hint_B_R2_tr : Integrable (fun X ↦ (Xᵀ * X * (ridgeRes lam X) ^ 2).trace) μX := by
    refine (integrable_const ((d₀ : ℝ) / (4 * lam))).mono' (hm_tr (measurable_matrix_mul
      (measurable_matrix_mul measurable_matrix_transpose measurable_id) hm_R2)).aestronglyMeasurable
      (ae_of_all _ fun X ↦ ?_)
    have htr := (trace_inv_add_smul_sq_and_gram_eq X hlam).2
    rw [Real.norm_of_nonneg (htr ▸ Finset.sum_nonneg fun i _ ↦
      div_nonneg ((posSemidef_transpose_mul X).eigenvalues_nonneg i) (sq_nonneg _)), htr]
    refine (Finset.sum_le_sum fun i _ ↦ (?_ : _ ≤ 1 / (4 * lam))).trans_eq
      (by simp [div_eq_mul_inv, mul_comm])
    have hs := (posSemidef_transpose_mul X).eigenvalues_nonneg i
    exact (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)).mpr
      (by nlinarith [sq_nonneg ((posSemidef_transpose_mul X).isHermitian.eigenvalues i - lam)])
  have hm_joint : Measurable (fun p : P ↦
      condTestErrorSeq2 β₀ σ (ridgeEstimator p.1 (responseVec p.1 β₀ p.2) lam)) := by
    rw [show (fun p : P ↦ condTestErrorSeq2 β₀ σ (ridgeEstimator p.1 (responseVec p.1 β₀ p.2) lam))
        = fun p ↦ σ ^ 2 + ‖(lam • ridgeRes lam p.1).toEuclideanLin β₀ -
          (ridgeRes lam p.1 * p.1ᵀ).toEuclideanLin p.2‖ ^ 2 from
      funext fun p ↦ ridge_condTestError_eq β₀ σ hlam p.1 p.2]
    exact measurable_const.add ((continuous_norm.measurable.comp (continuous_sub.measurable.comp
      ((measurable_toEuclideanLin_apply ((hm_R.const_smul lam).comp measurable_fst)
        (measurable_const (a := β₀))).prodMk (measurable_toEuclideanLin_apply
          ((measurable_matrix_mul hm_R measurable_matrix_transpose).comp measurable_fst)
          measurable_snd)))).pow_const 2)
  have hint_e_sq : Integrable (fun e : EuclideanSpace ℝ (Fin n₀) ↦ ‖e‖ ^ 2) μE := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using
      integrable_norm_toEuclideanLin_sq_noiseVecMeasure (p := n₀) (n₀ := n₀) σ 1
  have hint_joint : Integrable (fun p : P ↦
      condTestErrorSeq2 β₀ σ (ridgeEstimator p.1 (responseVec p.1 β₀ p.2) lam)) (μX.prod μE) := by
    refine ((integrable_const (σ ^ 2 + 2 * ‖β₀‖ ^ 2)).add
      ((hint_e_sq.const_mul (2 * (1 / (2 * Real.sqrt lam)) ^ 2)).comp_snd μX)).mono'
      hm_joint.aestronglyMeasurable (ae_of_all _ fun ⟨X, e⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (condTestErrorSeq2_nonneg _ _ _), ridge_condTestError_eq β₀ σ hlam]
    have hnorm_u : ‖(lam • ridgeRes lam X).toEuclideanLin β₀‖ ≤ ‖β₀‖ := by
      rw [show (lam • ridgeRes lam X).toEuclideanLin β₀ = lam • (ridgeRes lam X).toEuclideanLin β₀
        by simp [Matrix.toEuclideanLin], norm_smul, Real.norm_of_nonneg hlam.le]
      have h1 := (ContinuousLinearMap.le_opNorm (clm (ridgeRes lam X)) β₀).trans
        (mul_le_mul_of_nonneg_right (isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul
          (posSemidef_transpose_mul X) hlam).2 (norm_nonneg β₀))
      exact (mul_le_mul_of_nonneg_left h1 hlam.le).trans_eq (by field_simp [hlam.ne'])
    have hnorm_Me :
        ‖(ridgeRes lam X * Xᵀ).toEuclideanLin e‖ ≤ (1 / (2 * Real.sqrt lam)) * ‖e‖ := by
      open scoped Matrix.Norms.L2Operator in have h := Matrix.l2_opNorm_tikhonovMatrix_le X hlam
      rw [Matrix.l2_opNorm_def, Matrix.tikhonovMatrix_def,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact (ContinuousLinearMap.le_opNorm (clm (ridgeRes lam X * Xᵀ)) e).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg e))
    dsimp only [Pi.add_apply, Function.comp_apply]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2,
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_Me 2).trans_eq (mul_pow _ _ 2),
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((lam • ridgeRes lam X).toEuclideanLin β₀)
        ((ridgeRes lam X * Xᵀ).toEuclideanLin e)) 2,
      sq_nonneg (‖(lam • ridgeRes lam X).toEuclideanLin β₀‖ -
        ‖(ridgeRes lam X * Xᵀ).toEuclideanLin e‖)]
  refine ⟨hint_R2_tr, hint_B_R2_tr, ?_⟩
  rw [ridgeTestError_def, integral_prod _ hint_joint]
  have hinner (X : Matrix (Fin n₀) (Fin d₀) ℝ) :
      ∫ e, condTestErrorSeq2 β₀ σ (ridgeEstimator X (responseVec X β₀ e) lam) ∂μE =
        σ ^ 2 + lam ^ 2 * ‖(ridgeRes lam X).toEuclideanLin β₀‖ ^ 2 +
          σ ^ 2 * (Xᵀ * X * (ridgeRes lam X) ^ 2).trace := by
    let u := (lam • ridgeRes lam X).toEuclideanLin β₀; let M := ridgeRes lam X * Xᵀ
    have hexp : (fun e ↦ condTestErrorSeq2 β₀ σ (ridgeEstimator X (responseVec X β₀ e) lam)) =
        fun e ↦ (σ ^ 2 + ‖u‖ ^ 2 - 2 * ⟪Mᵀ.toEuclideanLin u, e⟫_ℝ) +
          ‖M.toEuclideanLin e‖ ^ 2 := by
      funext e; rw [ridge_condTestError_eq β₀ σ hlam, norm_sub_sq_real, inner_toEuclideanLin_right]
      ring
    have hMtr : (Mᵀ * M).trace = (Xᵀ * X * (ridgeRes lam X) ^ 2).trace := by
      rw [show Mᵀ * M = (X * (ridgeRes lam X * ridgeRes lam X)) * Xᵀ by
        dsimp [M]; simp [ridgeRes_transpose, Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [sq, Matrix.mul_assoc]
    have hunorm : ‖u‖ ^ 2 = lam ^ 2 * ‖(ridgeRes lam X).toEuclideanLin β₀‖ ^ 2 := by
      rw [show u = lam • (ridgeRes lam X).toEuclideanLin β₀ by simp [u, Matrix.toEuclideanLin],
        norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    dsimp only [μE]
    have h12 : Integrable (fun e ↦ σ ^ 2 + ‖u‖ ^ 2 - 2 * ⟪Mᵀ.toEuclideanLin u, e⟫_ℝ)
        (noiseVecMeasure n₀ σ) :=
      (integrable_const _).sub
        ((integrable_inner_noiseVecMeasure σ (Mᵀ.toEuclideanLin u)).const_mul 2)
    rw [hexp, integral_add (f := fun e ↦ σ ^ 2 + ‖u‖ ^ 2 - 2 * ⟪Mᵀ.toEuclideanLin u, e⟫_ℝ)
        (g := fun e ↦ ‖M.toEuclideanLin e‖ ^ 2) h12
        (integrable_norm_toEuclideanLin_sq_noiseVecMeasure σ M),
      integral_sub (f := fun _ ↦ σ ^ 2 + ‖u‖ ^ 2) (g := fun e ↦ 2 * ⟪Mᵀ.toEuclideanLin u, e⟫_ℝ)
        (integrable_const _) ((integrable_inner_noiseVecMeasure σ _).const_mul 2),
      integral_const, integral_const_mul, integral_inner_noiseVecMeasure,
      integral_norm_toEuclideanLin_sq_noiseVecMeasure, hMtr, hunorm]; simp
  simp_rw [hinner]; have hint_Rv := integrable_ridgeRes_norm_sq (n₀ := n₀) hlam β₀
  have h12X : Integrable (fun x ↦ σ ^ 2 + lam ^ 2 * ‖(ridgeRes lam x).toEuclideanLin β₀‖ ^ 2)
      μX :=
    (integrable_const _).add (hint_Rv.const_mul _)
  have h_add1 :
      ∫ x, (σ ^ 2 + lam ^ 2 * ‖(ridgeRes lam x).toEuclideanLin β₀‖ ^ 2 +
        σ ^ 2 * (xᵀ * x * (ridgeRes lam x) ^ 2).trace) ∂μX =
      (∫ x, (σ ^ 2 + lam ^ 2 * ‖(ridgeRes lam x).toEuclideanLin β₀‖ ^ 2) ∂μX) +
        (∫ x, σ ^ 2 * (xᵀ * x * (ridgeRes lam x) ^ 2).trace ∂μX) :=
    integral_add h12X (hint_B_R2_tr.const_mul (σ ^ 2))
  have h_add2 :
      ∫ x, (σ ^ 2 + lam ^ 2 * ‖(ridgeRes lam x).toEuclideanLin β₀‖ ^ 2) ∂μX =
      (∫ _ : Matrix (Fin n₀) (Fin d₀) ℝ, σ ^ 2 ∂μX) +
        (∫ x, lam ^ 2 * ‖(ridgeRes lam x).toEuclideanLin β₀‖ ^ 2 ∂μX) :=
    integral_add (integrable_const (σ ^ 2)) (hint_Rv.const_mul (lam ^ 2))
  rw [h_add1, h_add2, integral_const, integral_const_mul, integral_const_mul]; simp [μX]

private lemma integral_inv_add_smul_norm_sq_eq {n₀ d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) {lam : ℝ} (hlam : 0 < lam) :
    ∫ X : Matrix (Fin n₀) (Fin d₀) ℝ, ‖(ridgeRes lam X).toEuclideanLin β₀‖ ^ 2 ∂stdMat n₀ d₀ =
      (‖β₀‖ ^ 2 / (d₀ : ℝ)) *
        ∫ X : Matrix (Fin n₀) (Fin d₀) ℝ, ((ridgeRes lam X) ^ 2).trace ∂stdMat n₀ d₀ := by
  let μX := stdMat n₀ d₀
  by_cases hβ : β₀ = 0
  · subst hβ; simp [Matrix.toEuclideanLin]
  · have hnorm_pos : 0 < ‖β₀‖ := norm_pos_iff.mpr hβ
    have horth_inv : ∀ (Q : Matrix (Fin d₀) (Fin d₀) ℝ) (v : EuclideanSpace ℝ (Fin d₀)),
        Qᵀ * Q = 1 → ∫ X, ‖(ridgeRes lam X).toEuclideanLin (Q.toEuclideanLin v)‖ ^ 2 ∂μX =
          ∫ X, ‖(ridgeRes lam X).toEuclideanLin v‖ ^ 2 ∂μX := fun Q v hQtQ ↦ by
      have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
      have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n₀) hQtQ
      have hm_v : Measurable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦
          ‖(ridgeRes lam X).toEuclideanLin v‖ ^ 2) := (continuous_norm.measurable.comp
        (measurable_toEuclideanLin_apply (measurable_ridgeRes n₀ d₀ lam)
          (measurable_const (a := v)))).pow_const 2
      conv_rhs =>
        dsimp only [μX, stdMat]
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_v.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun X ↦ ?_); dsimp only
      have hRXQ : ridgeRes lam (X * Q) = Qᵀ * ridgeRes lam X * Q := by
        have harg : (X * Q)ᵀ * (X * Q) + lam • 1 = Qᵀ * (Xᵀ * X + lam • 1) * Q := by
          rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, hQtQ, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc]
        dsimp only [ridgeRes]; rw [harg, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
          Matrix.inv_eq_right_inv hQQt, Matrix.inv_eq_right_inv hQtQ, Matrix.mul_assoc]
      have hiso (w : EuclideanSpace ℝ (Fin d₀)) : ‖Qᵀ.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, Matrix.transpose_transpose,
          show Q.toEuclideanLin (Qᵀ.toEuclideanLin w) = (Q * Qᵀ).toEuclideanLin w by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hQQt, ← real_inner_self_eq_norm_sq]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hassoc : (Qᵀ * ridgeRes lam X * Q).toEuclideanLin v =
          Qᵀ.toEuclideanLin ((ridgeRes lam X).toEuclideanLin (Q.toEuclideanLin v)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      rw [hRXQ, hassoc, hiso]
    let e : Fin d₀ → EuclideanSpace ℝ (Fin d₀) := fun j ↦ EuclideanSpace.single j 1
    let j₀ : Fin d₀ := ⟨0, hd₀⟩
    obtain ⟨Q₀, hQ₀, hQ₀e⟩ := exists_unit_orthogonal_map (‖β₀‖⁻¹ • β₀) (e j₀)
      (by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']) (by simp [e])
    have hβ_eq : β₀ = ‖β₀‖ • Q₀.toEuclideanLin (e j₀) := by
      rw [hQ₀e]; simp [smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hdiag_entry (j : Fin d₀) : ∫ X, ‖(ridgeRes lam X).toEuclideanLin (e j)‖ ^ 2 ∂μX =
        ∫ X, ‖(ridgeRes lam X).toEuclideanLin (e j₀)‖ ^ 2 ∂μX := by
      obtain ⟨Qj, hQj, hQje⟩ := exists_unit_orthogonal_map (e j) (e j₀) (by simp [e]) (by simp [e])
      rw [← hQje, horth_inv Qj (e j₀) hQj]
    have hsum_e : ∑ j : Fin d₀, ∫ X, ‖(ridgeRes lam X).toEuclideanLin (e j)‖ ^ 2 ∂μX =
        ∫ X, ((ridgeRes lam X) ^ 2).trace ∂μX := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_ridgeRes_norm_sq hlam (e j)]
      refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
      have hcol (j : Fin d₀) :
          ‖(ridgeRes lam X).toEuclideanLin (e j)‖ ^ 2 = ((ridgeRes lam X) ^ 2) j j := by
        have h1 (i : Fin d₀) : ((ridgeRes lam X).toEuclideanLin (e j)) i = ridgeRes lam X i j := by
          change (ridgeRes lam X *ᵥ (e j).ofLp) i = _; simp [e, Matrix.mulVec, dotProduct]
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, h1]
        rw [sq (ridgeRes lam X), Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have ht : ridgeRes lam X k j = ridgeRes lam X j k :=
          congr_fun (congr_fun (ridgeRes_transpose lam X) j) k
        rw [sq, ← ht]
      simp_rw [hcol]; rfl
    have he0_val : ∫ X, ‖(ridgeRes lam X).toEuclideanLin (e j₀)‖ ^ 2 ∂μX =
        (1 / (d₀ : ℝ)) * ∫ X, ((ridgeRes lam X) ^ 2).trace ∂μX := by
      simp_rw [hdiag_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_e
      rw [one_div, mul_comm (d₀ : ℝ)⁻¹ _, ← div_eq_mul_inv, eq_div_iff (Nat.cast_pos.mpr hd₀).ne']
      exact (mul_comm _ _).trans hsum_e
    have hsmul_fn : (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ‖(ridgeRes lam X).toEuclideanLin β₀‖ ^ 2)
        = fun X ↦ ‖β₀‖ ^ 2 * ‖(ridgeRes lam X).toEuclideanLin (Q₀.toEuclideanLin (e j₀))‖ ^ 2 := by
      funext X; conv_lhs => rw [hβ_eq]; rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsmul_fn, integral_const_mul, horth_inv Q₀ (e j₀) hQ₀, he0_val]; ring

private lemma ridgeTestError_sub_nakkiranOptimalRidge_eq {n₀ d₀ : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) {σ : ℝ} (hd₀ : 1 ≤ d₀) (hβ : β₀ ≠ 0) (hσ : σ ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    let lamStar := nakkiranOptimalRidge d₀ β₀ σ; let a := ‖β₀‖ ^ 2 / (d₀ : ℝ)
    let g : Matrix (Fin n₀) (Fin d₀) ℝ → ℝ := fun X ↦ ∑ i : Fin d₀,
      let s := (posSemidef_transpose_mul X).isHermitian.eigenvalues i
      a * s * (lam - lamStar) ^ 2 / ((s + lam) ^ 2 * (s + lamStar))
    Integrable g (stdMat n₀ d₀) ∧
      ridgeTestError n₀ d₀ β₀ σ lam - ridgeTestError n₀ d₀ β₀ σ lamStar =
        ∫ X, g X ∂stdMat n₀ d₀ := by
  intro lamStar a g; let μX := stdMat n₀ d₀
  have hβ_pos : 0 < ‖β₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
  have hstar_pos : 0 < lamStar := div_pos (mul_pos hd₀_pos (sq_pos_of_ne_zero hσ)) hβ_pos
  have ha_star : a * lamStar = σ ^ 2 := by
    dsimp only [a, lamStar, nakkiranOptimalRidge]; field_simp [hd₀_pos.ne', hβ_pos.ne']
  obtain ⟨hR2_l, hBR2_l, herr_l⟩ := integrable_ridgeTestError_and_integral_eq (n₀ := n₀) β₀ σ hlam
  obtain ⟨hR2_s, hBR2_s, herr_s⟩ :=
    integrable_ridgeTestError_and_integral_eq (n₀ := n₀) β₀ σ hstar_pos
  rw [integral_inv_add_smul_norm_sq_eq (n₀ := n₀) hd₀ β₀ hlam] at herr_l
  rw [integral_inv_add_smul_norm_sq_eq (n₀ := n₀) hd₀ β₀ hstar_pos] at herr_s
  let f : ℝ → Matrix (Fin n₀) (Fin d₀) ℝ → ℝ := fun l X ↦
    (l ^ 2 * a) * ((ridgeRes l X) ^ 2).trace + σ ^ 2 * (Xᵀ * X * (ridgeRes l X) ^ 2).trace
  have hint_l := (hR2_l.const_mul (lam ^ 2 * a)).add (hBR2_l.const_mul (σ ^ 2))
  have hint_s := (hR2_s.const_mul (lamStar ^ 2 * a)).add (hBR2_s.const_mul (σ ^ 2))
  have hpt (X : Matrix (Fin n₀) (Fin d₀) ℝ) : f lam X - f lamStar X = g X := by
    have htl := trace_inv_add_smul_sq_and_gram_eq X hlam
    have hts := trace_inv_add_smul_sq_and_gram_eq X hstar_pos
    dsimp only [f, g]; rw [htl.1, htl.2, hts.1, hts.2, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set s := (posSemidef_transpose_mul X).isHermitian.eigenvalues i
    have hs := (posSemidef_transpose_mul X).eigenvalues_nonneg i
    have h1 : 0 < s + lam := add_pos_of_nonneg_of_pos hs hlam
    have h2 : 0 < s + lamStar := add_pos_of_nonneg_of_pos hs hstar_pos
    rw [← ha_star]; field_simp [h1.ne', h2.ne']; ring
  refine ⟨(hint_l.sub hint_s).congr (ae_of_all _ hpt), ?_⟩
  have herr_f (l : ℝ) (hR2 : Integrable (fun X ↦ ((ridgeRes l X) ^ 2).trace) μX)
      (hBR2 : Integrable (fun X ↦ (Xᵀ * X * (ridgeRes l X) ^ 2).trace) μX)
      (he : ridgeTestError n₀ d₀ β₀ σ l = σ ^ 2 + l ^ 2 * ((‖β₀‖ ^ 2 / (d₀ : ℝ)) *
        ∫ X, ((ridgeRes l X) ^ 2).trace ∂μX) +
        σ ^ 2 * ∫ X, (Xᵀ * X * (ridgeRes l X) ^ 2).trace ∂μX) :
      ridgeTestError n₀ d₀ β₀ σ l = σ ^ 2 + ∫ X, f l X ∂μX := by
    rw [he, add_assoc, integral_add (hR2.const_mul _) (hBR2.const_mul _),
      integral_const_mul, integral_const_mul]; dsimp only [a]; ring
  have hint_fl : Integrable (f lam) μX := hint_l
  have hint_fs : Integrable (f lamStar) μX := hint_s
  rw [herr_f lam hR2_l hBR2_l herr_l, herr_f lamStar hR2_s hBR2_s herr_s,
    add_sub_add_left_eq_sub, ← integral_sub (f := f lam) (g := f lamStar) hint_fl hint_fs]
  exact integral_congr_ae (ae_of_all _ hpt)

/-- Strict minimality of `nakkiranOptimalRidge d₀ β₀ σ` for `ridgeTestError n₀ d₀ β₀ σ` over
$(0, \infty)$ whenever $1 \le n_0, d_0$, $\boldsymbol{\beta}_0 \ne \mathbf{0}$, $\sigma \ne 0$,
and $\lambda \ne \lambda_*$. -/
theorem ridgeTestError_nakkiranOptimalRidge_lt {n₀ d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀))
    {σ : ℝ} (hn₀ : 1 ≤ n₀) (hd₀ : 1 ≤ d₀) (hβ : β₀ ≠ 0) (hσ : σ ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ nakkiranOptimalRidge d₀ β₀ σ) :
    ridgeTestError n₀ d₀ β₀ σ (nakkiranOptimalRidge d₀ β₀ σ) <
      ridgeTestError n₀ d₀ β₀ σ lam := by
  set lamStar := nakkiranOptimalRidge d₀ β₀ σ; set a := ‖β₀‖ ^ 2 / (d₀ : ℝ)
  let μX := stdMat n₀ d₀
  have hβ_pos : 0 < ‖β₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
  have ha_pos : 0 < a := div_pos hβ_pos hd₀_pos
  have hstar_pos : 0 < lamStar := div_pos (mul_pos hd₀_pos (sq_pos_of_ne_zero hσ)) hβ_pos
  let g : Matrix (Fin n₀) (Fin d₀) ℝ → ℝ := fun X ↦ ∑ i : Fin d₀,
    let s := (posSemidef_transpose_mul X).isHermitian.eigenvalues i
    a * s * (lam - lamStar) ^ 2 / ((s + lam) ^ 2 * (s + lamStar))
  obtain ⟨hg_int, hg_eq⟩ := ridgeTestError_sub_nakkiranOptimalRidge_eq (n₀ := n₀) β₀ hd₀ hβ hσ hlam
  have hg_nn : 0 ≤ᵐ[μX] g := ae_of_all _ fun X ↦ Finset.sum_nonneg fun i _ ↦ by
    have hs := (posSemidef_transpose_mul X).eigenvalues_nonneg i; positivity
  have hle : ridgeTestError n₀ d₀ β₀ σ lamStar ≤ ridgeTestError n₀ d₀ β₀ σ lam := by
    have := integral_nonneg_of_ae hg_nn; linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hg_ae := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp (by linarith)
  have htr_ae : (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ (Xᵀ * X).trace) =ᵐ[μX] fun _ ↦ 0 := by
    filter_upwards [hg_ae] with X hX
    have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      have hs := (posSemidef_transpose_mul X).eigenvalues_nonneg i; positivity).mp hX
    have hs0 (i : Fin d₀) : (posSemidef_transpose_mul X).isHermitian.eigenvalues i = 0 := by
      have hs := (posSemidef_transpose_mul X).eigenvalues_nonneg i
      have hden : ((posSemidef_transpose_mul X).isHermitian.eigenvalues i + lam) ^ 2 *
          ((posSemidef_transpose_mul X).isHermitian.eigenvalues i + lamStar) ≠ 0 := by positivity
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp
        (hsum_zero i (Finset.mem_univ i))).resolve_right hden)).resolve_right
        (pow_ne_zero 2 (sub_ne_zero.mpr hne)))).resolve_left ha_pos.ne'
    rw [(posSemidef_transpose_mul X).isHermitian.trace_eq_sum_eigenvalues]; simp [hs0]
  have htr_int : ∫ X : Matrix (Fin n₀) (Fin d₀) ℝ, (Xᵀ * X).trace ∂μX = (n₀ : ℝ) * (d₀ : ℝ) := by
    have hint_diag (i : Fin n₀) :
        Integrable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ (X * Xᵀ) i i) μX := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
      have hm : MemLp (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ X i j) 2 μX := by
        dsimp only [μX, stdMat]; rw [TauCeti.Probability.stdGaussianMatrix_def]
        exact TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 i j 2
      exact hm.integrable_sq
    rw [show (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ (Xᵀ * X).trace) =
        fun X ↦ ∑ i : Fin n₀, (X * Xᵀ) i i from funext fun X ↦ by rw [Matrix.trace_mul_comm]; rfl,
      integral_finsetSum Finset.univ fun i _ ↦ hint_diag i]
    dsimp only [μX]; simp [TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix]
  rw [integral_congr_ae htr_ae, integral_zero] at htr_int
  have hpos_nd : (0 : ℝ) < (n₀ : ℝ) * (d₀ : ℝ) := mul_pos (Nat.cast_pos.mpr hn₀) hd₀_pos
  linarith

/-- **Nakkiran optimal ridge penalty (`JASA-v3.tex`, line 689)**: for $1 \le n_0, d_0$,
$\boldsymbol{\beta}_0 \ne \mathbf{0}$, and $\sigma \ne 0$, the ridge test error `ridgeTestError`
over $\lambda \in (0, \infty)$ is minimized at
`nakkiranOptimalRidge d₀ β₀ σ = d₀ * σ² / ‖β₀‖²`. -/
theorem isMinOn_ridgeTestError_Ioi {n₀ d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) {σ : ℝ}
    (hn₀ : 1 ≤ n₀) (hd₀ : 1 ≤ d₀) (hβ : β₀ ≠ 0) (hσ : σ ≠ 0) :
    ∀ lam : ℝ, 0 < lam → ridgeTestError n₀ d₀ β₀ σ (nakkiranOptimalRidge d₀ β₀ σ) ≤
      ridgeTestError n₀ d₀ β₀ σ lam := by
  intro lam hlam
  by_cases hne : lam = nakkiranOptimalRidge d₀ β₀ σ
  · rw [hne]
  · exact (ridgeTestError_nakkiranOptimalRidge_lt β₀ hn₀ hd₀ hβ hσ hlam hne).le

/-- Optimal Sequence II ridge parameter
$\lambda_{\mathrm{opt}} = d_0 \sigma^2 / (n \|\boldsymbol{\beta}_0\|^2) - (1 - \nu)$ from
`JASA-v3.tex`, line 689. -/
def optimalRidgePenaltySeq2 (n d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ ν : ℝ) : ℝ :=
  (d₀ : ℝ) * σ ^ 2 / ((n : ℝ) * ‖β₀‖ ^ 2) - (1 - ν)

/-- Definitional unfolding of `optimalRidgePenaltySeq2`. -/
theorem optimalRidgePenaltySeq2_def (n d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ ν : ℝ) :
    optimalRidgePenaltySeq2 n d₀ β₀ σ ν = (d₀ : ℝ) * σ ^ 2 / ((n : ℝ) * ‖β₀‖ ^ 2) - (1 - ν) := by
  rfl

/-- Optimal ridge parameter $\lambda_{\mathrm{opt}} = d_0 \sigma^2 / \|\boldsymbol{\beta}_0\|^2 -
\lambda_w$ for Kobak's normalized noise predictors (`JASA-v3.tex`, line 693). -/
def optimalRidgePenaltyKobak (d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ lam_w : ℝ) : ℝ :=
  (d₀ : ℝ) * σ ^ 2 / ‖β₀‖ ^ 2 - lam_w

/-- Definitional unfolding of `optimalRidgePenaltyKobak`. -/
theorem optimalRidgePenaltyKobak_def (d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ lam_w : ℝ) :
    optimalRidgePenaltyKobak d₀ β₀ σ lam_w = (d₀ : ℝ) * σ ^ 2 / ‖β₀‖ ^ 2 - lam_w := by rfl

/-- Rescaling identity $n (1 - \nu + \lambda_{\mathrm{opt}}) = d_0 \sigma^2 /
\|\boldsymbol{\beta}_0\|^2$ matching `JASA-v3.tex`, line 689. -/
theorem mul_one_sub_add_optimalRidgePenaltySeq2 {n d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀))
    (σ ν : ℝ) (hn : n ≠ 0) :
    (n : ℝ) * (1 - ν + optimalRidgePenaltySeq2 n d₀ β₀ σ ν) = nakkiranOptimalRidge d₀ β₀ σ := by
  rw [optimalRidgePenaltySeq2_def, nakkiranOptimalRidge_def]; field_simp [Nat.cast_ne_zero.mpr hn]
  ring

/-- The Sequence II optimal ridge penalty `optimalRidgePenaltySeq2 n d₀ β₀ σ ν` is strictly
negative whenever $d_0 \sigma^2 < (1 - \nu) n \|\boldsymbol{\beta}_0\|^2$. -/
theorem optimalRidgePenaltySeq2_neg {n d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ ν : ℝ)
    (h : (d₀ : ℝ) * σ ^ 2 < (1 - ν) * (n : ℝ) * ‖β₀‖ ^ 2) :
    optimalRidgePenaltySeq2 n d₀ β₀ σ ν < 0 := by
  have hprod_pos : 0 < (1 - ν) * ((n : ℝ) * ‖β₀‖ ^ 2) :=
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (d₀ : ℝ) * σ ^ 2) (by linarith)
  have hden_pos : 0 < (n : ℝ) * ‖β₀‖ ^ 2 := lt_of_le_of_ne (by positivity) fun h0 ↦ by
    rw [← h0, mul_zero] at hprod_pos; exact lt_irrefl _ hprod_pos
  rw [optimalRidgePenaltySeq2_def, sub_neg, div_lt_iff₀ hden_pos]; linarith

/-- For any $\nu < 1$ and $\boldsymbol{\beta}_0 \ne \mathbf{0}$, `optimalRidgePenaltySeq2` is
eventually strictly negative as $n \to \infty$ (`JASA-v3.tex`, line 689). -/
theorem optimalRidgePenaltySeq2_eventually_neg (d₀ : ℕ) {β₀ : EuclideanSpace ℝ (Fin d₀)} (σ : ℝ)
    {ν : ℝ} (hν : ν < 1) (hβ : β₀ ≠ 0) :
    ∀ᶠ n : ℕ in atTop, optimalRidgePenaltySeq2 n d₀ β₀ σ ν < 0 := by
  have hden_pos : 0 < (1 - ν) * ‖β₀‖ ^ 2 :=
    mul_pos (sub_pos.mpr hν) (sq_pos_of_pos (norm_pos_iff.mpr hβ))
  filter_upwards [eventually_gt_atTop (Nat.ceil ((d₀ : ℝ) * σ ^ 2 / ((1 - ν) * ‖β₀‖ ^ 2)))]
    with n hn
  have hn_gt := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
  exact optimalRidgePenaltySeq2_neg β₀ σ ν (by have := (div_lt_iff₀ hden_pos).mp hn_gt; linarith)

/-- Additive identity $\lambda_{\mathrm{opt}} + \lambda_w = d_0 \sigma^2 /
\|\boldsymbol{\beta}_0\|^2$ for Kobak's normalized noise (`JASA-v3.tex`, line 693). -/
theorem optimalRidgePenaltyKobak_add (d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ lam_w : ℝ) :
    optimalRidgePenaltyKobak d₀ β₀ σ lam_w + lam_w = nakkiranOptimalRidge d₀ β₀ σ := by
  rw [optimalRidgePenaltyKobak_def, nakkiranOptimalRidge_def]; ring

/-- Kobak's optimal ridge penalty `optimalRidgePenaltyKobak d₀ β₀ σ lam_w` is strictly negative
whenever $d_0 \sigma^2 / \|\boldsymbol{\beta}_0\|^2 < \lambda_w$ (`JASA-v3.tex`, line 693). -/
theorem optimalRidgePenaltyKobak_neg {d₀ : ℕ} {β₀ : EuclideanSpace ℝ (Fin d₀)} {σ lam_w : ℝ}
    (h : nakkiranOptimalRidge d₀ β₀ σ < lam_w) :
    optimalRidgePenaltyKobak d₀ β₀ σ lam_w < 0 := by
  rw [optimalRidgePenaltyKobak_def, ← nakkiranOptimalRidge_def]; linarith

end NakkiranOptimalRidge

/-! ### 3. Erratum 3: Counterexample at $\lambda = -1$ -/

section Erratum3

private abbrev col0Sq {m : ℕ} (X : Matrix (Fin m) (Fin 1) ℝ) : ℝ := ∑ i : Fin m, (X i 0) ^ 2

private lemma measurable_col0Sq (m : ℕ) : Measurable (col0Sq (m := m)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := 0)).pow_const 2

private lemma measureReal_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {s : Set β} (hs : MeasurableSet s) : μ.real (f ⁻¹' s) = ν.real s := by
  rw [Measure.real, Measure.real, ← hf.map_eq, Measure.map_apply hf.measurable hs]

private abbrev col0Vec {m : ℕ} (X : Matrix (Fin m) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ X i 0

private lemma continuous_col0Vec {m : ℕ} : Continuous (col0Vec (m := m)) := by
  change Continuous (fun X : Matrix (Fin m) (Fin 1) ℝ ↦ WithLp.toLp 2 (fun i ↦ X i 0))
  fun_prop

private lemma col0Vec_norm_sq {m : ℕ} (X : Matrix (Fin m) (Fin 1) ℝ) :
    ‖col0Vec X‖ ^ 2 = col0Sq X := by
  rw [EuclideanSpace.norm_sq_eq]; simp [col0Sq, Real.norm_eq_abs, sq_abs]

private lemma cross_tail_prob_stdGaussianMatrix_noise (m : ℕ) {M : ℝ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    ((stdMat m 1).prod (noiseVecMeasure m 1)).real
        {p | col0Sq p.1 ≤ M ∧ t ≤ |⟪col0Vec p.1, p.2⟫_ℝ|} ≤ M / t ^ 2 := by
  let μ₁ := stdMat m 1; let μ₂ := noiseVecMeasure m 1; let μ := μ₁.prod μ₂
  let f : Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    if col0Sq p.1 ≤ M then ⟪col0Vec p.1, p.2⟫_ℝ ^ 2 else 0
  have hinner_cont : Continuous (fun p : Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) ↦
      ⟪col0Vec p.1, p.2⟫_ℝ ^ 2) :=
    ((continuous_inner (E := EuclideanSpace ℝ (Fin m)) (𝕜 := ℝ)).comp
      ((continuous_col0Vec.comp continuous_fst).prodMk continuous_snd)).pow 2
  have hf_meas : Measurable f := by
    have hms : MeasurableSet {X : Matrix (Fin m) (Fin 1) ℝ | col0Sq X ≤ M} :=
      measurableSet_le (measurable_col0Sq m) measurable_const
    exact hinner_cont.measurable.ite (hms.preimage measurable_fst) measurable_const
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by
    dsimp [f]; split_ifs <;> positivity
  have hμ₂_eq : μ₂ = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [show μ₂ = noiseVecMeasure m 1 from rfl, ← map_smul_stdGaussian_eq_noiseVecMeasure]; simp
  have hsec_int (X : Matrix (Fin m) (Fin 1) ℝ) :
      Integrable (fun e ↦ f (X, e)) μ₂ := by
    dsimp [f]; split_ifs
    · rw [hμ₂_eq]; exact integrable_inner_sq_stdGaussian (col0Vec X)
    · exact integrable_zero _ _ _
  have hsec_val (X : Matrix (Fin m) (Fin 1) ℝ) :
      ∫ e, f (X, e) ∂μ₂ = if col0Sq X ≤ M then col0Sq X else 0 := by
    dsimp [f]; split_ifs
    · rw [hμ₂_eq, integral_inner_sq_stdGaussian, col0Vec_norm_sq]
    · simp
  have hint_prod : Integrable f μ := by
    refine (integrable_prod_iff hf_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ hsec_int, ?_⟩
    have hbd_meas : Measurable (fun X ↦ ∫ e, ‖f (X, e)‖ ∂μ₂) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right'
        (hf_meas.norm.stronglyMeasurable)).measurable
    refine (integrable_const M).mono' hbd_meas.aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    have heq : ∫ e, ‖f (X, e)‖ ∂μ₂ = ∫ e, f (X, e) ∂μ₂ :=
      integral_congr_ae (ae_of_all _ fun e ↦ Real.norm_of_nonneg (hf_nn (X, e)))
    rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ norm_nonneg (f (X, e))), heq, hsec_val X]
    split_ifs with hXM <;> [exact hXM; exact hM.le]
  have hf_int_le : ∫ p, f p ∂μ ≤ M := by
    rw [integral_prod _ hint_prod]
    simp_rw [hsec_val]
    have hmeas_outer : Measurable (fun X : Matrix (Fin m) (Fin 1) ℝ ↦
        if col0Sq X ≤ M then col0Sq X else 0) :=
      (measurable_col0Sq m).ite (measurableSet_le (measurable_col0Sq m) measurable_const)
        measurable_const
    have hint_outer : Integrable (fun X : Matrix (Fin m) (Fin 1) ℝ ↦
        if col0Sq X ≤ M then col0Sq X else 0) μ₁ :=
      (integrable_const M).mono' hmeas_outer.aestronglyMeasurable (ae_of_all _ fun X ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _;
          exact le_rfl])]
        split_ifs with hXM <;> [exact hXM; exact hM.le])
    refine (integral_mono hint_outer (integrable_const M) fun X ↦ by
      split_ifs with hXM <;> [exact hXM; exact hM.le]).trans ?_
    simp [μ₁, integral_const, Measure.real]
  have hsub : {p : Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) |
      col0Sq p.1 ≤ M ∧ t ≤ |⟪col0Vec p.1, p.2⟫_ℝ|} ⊆ {p | t ^ 2 ≤ f p} := by
    rintro ⟨X, e⟩ ⟨hXM, ht_le⟩
    change t ^ 2 ≤ if col0Sq X ≤ M then ⟪col0Vec X, e⟫_ℝ ^ 2 else 0
    split_ifs with hXM'
    · exact (pow_le_pow_left₀ ht.le ht_le 2).trans_eq (sq_abs _)
    · exact absurd hXM hXM'
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (le_div_iff₀' (pow_pos ht 2)).mpr <|
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nn) hint_prod (t ^ 2)).trans hf_int_le

private lemma measurePreserving_col0_stdGaussianMatrix (m : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin 1) ℝ ↦ fun i : Fin m ↦ G i 0)
      (stdMat m 1) (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let e : Fin m ≃ Fin m × Fin 1 := (Equiv.prodUnique (Fin m) (Fin 1)).symm
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m 1
  have h2 := (measurePreserving_piCongrLeft (fun _ : Fin m × Fin 1 ↦ gaussianReal 0 1) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  convert h2.comp h1 using 1; funext G i; simp [e, MeasurableEquiv.piCongrLeft]

private lemma measure_sum_sq_eq_zero (m : ℕ) (hm : 1 ≤ m) (c : ℝ) :
    stdMat m 1 {X : Matrix (Fin m) (Fin 1) ℝ | col0Sq X = c} = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let φ₁ : Matrix (Fin (k + 1)) (Fin 1) ℝ → (Fin (k + 1) → ℝ) := fun X i ↦ X i 0
  let φ₂ : (Fin (k + 1) → ℝ) → (Fin k → ℝ) × ℝ :=
    Prod.swap ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)
  have hmp := (Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0)).comp
    (measurePreserving_col0_stdGaussianMatrix (k + 1))
  let S_pair : Set ((Fin k → ℝ) × ℝ) := {p | p.2 ^ 2 + ∑ j : Fin k, (p.1 j) ^ 2 = c}
  have hpre : (φ₂ ∘ φ₁) ⁻¹' S_pair = {X : Matrix (Fin (k + 1)) (Fin 1) ℝ | col0Sq X = c} := by
    ext X; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, S_pair, φ₂, φ₁,
      Prod.fst_swap, Prod.snd_swap, MeasurableEquiv.piFinSuccAbove_apply, col0Sq]
    rw [Fin.sum_univ_succ]; rfl
  have hms : MeasurableSet S_pair := ((measurable_snd.pow_const 2).add (Finset.measurable_sum
    Finset.univ fun j _ ↦ ((measurable_pi_apply j).comp measurable_fst).pow_const 2))
    (measurableSet_singleton c)
  rw [← hpre, hmp.measure_preimage hms.nullMeasurableSet, Measure.prod_apply hms]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t ↦ ?_)
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hsub : Prod.mk t ⁻¹' S_pair ⊆ {Real.sqrt (c - ∑ j : Fin k, (t j) ^ 2),
      -Real.sqrt (c - ∑ j : Fin k, (t j) ^ 2)} := fun x hx ↦ by
    have hsq : x ^ 2 = c - ∑ j : Fin k, (t j) ^ 2 := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_pair] at hx; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Real.sq_sqrt (hsq ▸ sq_nonneg x)).symm)
  exact measure_mono_null hsub (((Set.finite_singleton _).insert _).measure_zero _)

private lemma chebyshev_sum_sq_stdGaussianMatrix (m : ℕ) (hm : 1 ≤ m) {K : ℝ} (hK : 0 < K) :
    (stdMat m 1).real {X : Matrix (Fin m) (Fin 1) ℝ | K * Real.sqrt (m : ℝ) < |col0Sq X - (m : ℝ)|}
      ≤ 8 / K ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : {X : Matrix (Fin m) (Fin 1) ℝ | K * Real.sqrt (m : ℝ) < |col0Sq X - (m : ℝ)|} ⊆
      {X | K * Real.sqrt (m : ℝ) ≤ ‖clm (Xᵀ * X - (m : ℝ) • 1)‖} := fun X hX ↦ by
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
    have hM : ‖clm (Xᵀ * X - (m : ℝ) • 1) u‖ = |col0Sq X - (m : ℝ)| := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]; congr 1
      simp [clm, u, col0Sq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, sq]
    have hle := ContinuousLinearMap.le_opNorm (clm (Xᵀ * X - (m : ℝ) • 1)) u
    rw [hu, mul_one, hM] at hle; exact (Set.mem_ofPred_eq.mp hX).le.trans hle
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_opNorm_centered_colGram_ge_le m 1 (by positivity)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne', hK.ne']; ring

private lemma berry_esseen_sum_sq_window :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ m : ℕ in atTop,
      (stdMat m 1).real {W : Matrix (Fin m) (Fin 1) ℝ |
        Real.sqrt (m : ℝ) / 4 < col0Sq W - (m : ℝ) ∧
        col0Sq W - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ)} ≥ δ₀ / 2 := by
  let μ₀ := gaussianReal 0 1; let P_inf := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let sqFn : ℝ → ℝ := fun x ↦ x ^ 2; have hsq_meas : Measurable sqFn := measurable_id.pow_const 2
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ξ ↦ (ξ j) ^ 2
  have hind : iIndepFun Y P_inf :=
    iIndepFun_infinitePi (P := fun _ ↦ μ₀) (X := fun _ ↦ sqFn) fun _ ↦ hsq_meas
  have hmp_eval (j : ℕ) := measurePreserving_eval_infinitePi (fun _ ↦ μ₀) j
  have hident (j : ℕ) : IdentDistrib (Y j) (Y 0) P_inf P_inf :=
    ⟨((measurable_pi_apply j).pow_const 2).aemeasurable,
      ((measurable_pi_apply 0).pow_const 2).aemeasurable, by
      change P_inf.map (sqFn ∘ Function.eval j) = P_inf.map (sqFn ∘ Function.eval 0)
      rw [← Measure.map_map hsq_meas (hmp_eval j).measurable,
        ← Measure.map_map hsq_meas (hmp_eval 0).measurable,
        (hmp_eval j).map_eq, (hmp_eval 0).map_eq]⟩
  have hint3 : Integrable (fun ξ ↦ |Y 0 ξ| ^ 3) P_inf := by
    have h6 : MemLp (id : ℝ → ℝ) 6 μ₀ := memLp_id_gaussianReal 6
    let : ENNReal.HolderTriple 6 6 3 := .of_toReal (by norm_num [Real.holderTriple_iff])
    let : ENNReal.HolderTriple 6 3 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have h2 : MemLp (fun x : ℝ ↦ x * x) 3 μ₀ := h6.fun_mul h6
    have hμ₀ : Integrable (fun x : ℝ ↦ |x ^ 2| ^ 3) μ₀ :=
      (h6.fun_mul h2).integrable_sq.congr
        (ae_of_all _ fun x ↦ by dsimp; rw [abs_of_nonneg (sq_nonneg x)]; ring)
    exact (integrable_map_measure ((continuous_abs.pow 3).measurable.comp
      hsq_meas).aestronglyMeasurable (hmp_eval 0).measurable.aemeasurable).mp
      ((hmp_eval 0).map_eq ▸ hμ₀)
  have hmean0 : P_inf[Y 0] = 1 := by
    have hm := integral_map (μ := P_inf) (hmp_eval 0).measurable.aemeasurable
      hsq_meas.aestronglyMeasurable
    rw [(hmp_eval 0).map_eq] at hm
    exact hm.symm.trans (by simpa [sqFn] using TauCeti.Probability.integral_sq_gaussianReal 0 1)
  have hvar0 : Var[Y 0; P_inf] = 2 := by
    have hid : IdentDistrib (Y 0) sqFn P_inf μ₀ :=
      ⟨((measurable_pi_apply 0).pow_const 2).aemeasurable, hsq_meas.aemeasurable, by
        change P_inf.map (sqFn ∘ Function.eval 0) = μ₀.map sqFn
        rw [← Measure.map_map hsq_meas (hmp_eval 0).measurable, (hmp_eval 0).map_eq]⟩
    have h4 : MemLp (id : ℝ → ℝ) 4 μ₀ := memLp_id_gaussianReal 4
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    rw [hid.variance_eq,
      variance_eq_sub (by simpa [sqFn, sq] using h4.fun_mul h4 : MemLp sqFn 2 μ₀)]
    have h4i : ∫ x : ℝ, (sqFn x) ^ 2 ∂μ₀ = 3 := by
      have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h
      exact (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [sqFn]; ring)).trans h
    have h2i : ∫ x : ℝ, sqFn x ∂μ₀ = 1 := by
      simpa [sqFn] using TauCeti.Probability.integral_sq_gaussianReal 0 1
    simp only [Pi.pow_apply, h4i, h2i]; norm_num
  let C_be := 27 * (∫ ξ, |Y 0 ξ - P_inf[Y 0]| ^ 3 ∂P_inf) / (Real.sqrt Var[Y 0; P_inf]) ^ 3
  let a := 1 / (4 * Real.sqrt 2); let b := Real.sqrt 2
  have hab : a < b := by
    dsimp [a, b]; rw [div_lt_iff₀ (by positivity)]
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two; nlinarith
  let δ₀ := cdf μ₀ b - cdf μ₀ a
  have hδ₀ : 0 < δ₀ :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab)
  refine ⟨δ₀, hδ₀, ?_⟩
  have hN_ev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 2 * C_be / Real.sqrt (m : ℝ) ≤ δ₀ / 2 := by
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil ((4 * max 0 C_be / δ₀) ^ 2)))] with m hm
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
    have hsq_ge := Real.sqrt_le_sqrt
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))
    rw [Real.sqrt_sq (by positivity)] at hsq_ge
    refine ⟨hm1, (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1))).mpr ?_⟩
    nlinarith [(div_le_iff₀ hδ₀).mp hsq_ge, le_max_right 0 C_be]
  filter_upwards [hN_ev] with m ⟨hm1, hC_le⟩
  let Z (ξ : ℕ → ℝ) := (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ((ξ j) ^ 2 - 1)
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le (X := Y) (n := m)
    hind hident hint3 (by rw [hvar0]; norm_num) hm1
  have hbound_pt (x : ℝ) : |P_inf.real {ξ | Z ξ ≤ x} - cdf μ₀ x| ≤ C_be / Real.sqrt (m : ℝ) := by
    let W (z : ℝ) : Set (ℕ → ℝ) := {ξ | (Real.sqrt Var[Y 0; P_inf] * Real.sqrt (m : ℝ))⁻¹ *
      ∑ j ∈ Finset.range m, (Y j ξ - P_inf[Y 0]) ≤ z}
    rw [show {ξ | Z ξ ≤ x} = W x by simp [W, Z, Y, hvar0, hmean0]]
    refine (le_csSup ⟨1, ?_⟩ (Set.mem_range_self x)).trans (hbe.trans_eq (by dsimp [C_be]; ring))
    rintro _ ⟨z, rfl⟩; rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := P_inf)
      (s := W z), measureReal_le_one (μ := P_inf) (s := W z), cdf_nonneg μ₀ z, cdf_le_one μ₀ z]
  have hwin_inf : P_inf.real {ξ : ℕ → ℝ | a < Z ξ ∧ Z ξ ≤ b} ≥ δ₀ / 2 := by
    have hb := (abs_le.mp (hbound_pt b)).1; have ha := (abs_le.mp (hbound_pt a)).2
    have hdiff : {ξ | a < Z ξ ∧ Z ξ ≤ b} = {ξ | Z ξ ≤ b} \ {ξ | Z ξ ≤ a} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; tauto
    have hm_a : MeasurableSet {ξ | Z ξ ≤ a} := measurableSet_le (measurable_const.mul
      (Finset.measurable_sum (Finset.range m) fun j _ ↦
        ((measurable_pi_apply j).pow_const 2).sub_const 1)) measurable_const
    rw [hdiff, measureReal_sdiff (fun _ h ↦ le_trans h hab.le) hm_a (measure_ne_top P_inf _)]
    rw [mul_div_assoc] at hC_le; dsimp only [δ₀] at hC_le ⊢; linarith
  let e_m : Finset.range m ≃ Fin m := ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩,
    fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Fin.ext rfl⟩
  have hmp_inf : MeasurePreserving (fun ξ : ℕ → ℝ ↦ fun i : Fin m ↦ ξ i.1)
      P_inf (Measure.pi fun _ : Fin m ↦ μ₀) :=
    ((measurePreserving_piCongrLeft (fun _ : Fin m ↦ μ₀) e_m).comp
      ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict (μ := fun _ ↦ μ₀)⟩).congr
      (by fun_prop) (ae_of_all _ fun _ ↦ rfl)
  let E_pi : Set (Fin m → ℝ) := {v | Real.sqrt (m : ℝ) / 4 < (∑ i, (v i) ^ 2) - (m : ℝ) ∧
    (∑ i, (v i) ^ 2) - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ)}
  have hms_E : MeasurableSet E_pi := (measurableSet_lt measurable_const ((Finset.measurable_sum
    Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sub_const _)).inter
    (measurableSet_le ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).sub_const _) measurable_const)
  have hpre_inf : (fun ξ : ℕ → ℝ ↦ fun i : Fin m ↦ ξ i.1) ⁻¹' E_pi = {ξ | a < Z ξ ∧ Z ξ ≤ b} := by
    ext ξ; have hsum : ∑ j ∈ Finset.range m, ((ξ j) ^ 2 - 1) =
        (∑ i : Fin m, (ξ i.1) ^ 2) - (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ (ξ j) ^ 2)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hsc : 0 < Real.sqrt 2 * Real.sqrt (m : ℝ) := by positivity
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_pi, Z, hsum]; refine and_congr ?_ ?_
    · rw [← div_eq_inv_mul, lt_div_iff₀ hsc, show a * (Real.sqrt 2 * Real.sqrt (m : ℝ)) =
        Real.sqrt (m : ℝ) / 4 by dsimp [a]; field_simp [Real.sqrt_ne_zero'.mpr two_pos]]
    · rw [← div_eq_inv_mul, div_le_iff₀ hsc, show b * (Real.sqrt 2 * Real.sqrt (m : ℝ)) =
        2 * Real.sqrt (m : ℝ) by dsimp [b]; rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]]
  have hpre_mat : (fun W : Matrix (Fin m) (Fin 1) ℝ ↦ fun i : Fin m ↦ W i 0) ⁻¹' E_pi =
      {W | Real.sqrt (m : ℝ) / 4 < col0Sq W - (m : ℝ) ∧
        col0Sq W - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ)} := rfl
  rw [← hpre_mat, measureReal_mp (measurePreserving_col0_stdGaussianMatrix m) hms_E,
    ← measureReal_mp hmp_inf hms_E, hpre_inf]; exact hwin_inf

private lemma fin_one_diff_norm_eq {m : ℕ} (X : Matrix (Fin m) (Fin 1) ℝ)
    (W : Matrix (Fin (2 * m - m)) (Fin 1) ℝ) (e : EuclideanSpace ℝ (Fin m))
    (h1 : col0Sq X + col0Sq W - 2 * (m : ℝ) ≠ 0) (h2 : col0Sq X - (m : ℝ) ≠ 0) :
    let β₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ‖ridgeEstimatorSeq2 X W (responseVec X β₀ e) (((2 * m : ℕ) : ℝ) * (-1)) -
        ridgeEstimator X (responseVec X β₀ e) (((2 * m : ℕ) : ℝ) * (1 - 1 / 2 + (-1)))‖ =
      |(col0Sq X + ⟪col0Vec X, e⟫_ℝ) * ((m : ℝ) - col0Sq W) /
        ((col0Sq X + col0Sq W - 2 * (m : ℝ)) * (col0Sq X - (m : ℝ)))| := by
  intro β₀; rw [ridgeEstimatorSeq2_of_ge X W _ _ (by omega), ridgeEstimator_def]
  have hS : (Xᵀ * X) 0 0 = col0Sq X := by
    simp [col0Sq, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hT : (Wᵀ * W) 0 0 = col0Sq W := by
    simp [col0Sq, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hA : (Xᵀ * X + Wᵀ * W + (((2 * m : ℕ) : ℝ) * (-1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
      col0Sq X + col0Sq W - 2 * (m : ℝ) := by simp [hS, hT]; ring
  have hB : (Xᵀ * X + (((2 * m : ℕ) : ℝ) * (1 - 1 / 2 + (-1))) •
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = col0Sq X - (m : ℝ) := by simp [hS]; ring
  have hmul_y : Xᵀ.toEuclideanLin (responseVec X β₀ e) =
      WithLp.toLp 2 ![col0Sq X + ⟪col0Vec X, e⟫_ℝ] := by
    rw [responseVec_def, map_add, show Xᵀ.toEuclideanLin (X.toEuclideanLin β₀) =
      (Xᵀ * X).toEuclideanLin β₀ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
    ext i; fin_cases i
    change ((Xᵀ * X) *ᵥ β₀.ofLp) 0 + (Xᵀ *ᵥ e.ofLp) 0 = col0Sq X + ⟪col0Vec X, e⟫_ℝ
    have hedot : (Xᵀ *ᵥ e.ofLp) 0 = ⟪col0Vec X, e⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hxdot : ((Xᵀ * X) *ᵥ β₀.ofLp) 0 = col0Sq X := by
      simp [β₀, Matrix.mulVec, dotProduct, hS]
    rw [hedot, hxdot]
  have hcomp (M : Matrix (Fin 1) (Fin 1) ℝ) :
      ((M⁻¹ * Xᵀ).toEuclideanLin (responseVec X β₀ e)) 0 =
        (col0Sq X + ⟪col0Vec X, e⟫_ℝ) / M 0 0 := by
    rw [show (M⁻¹ * Xᵀ).toEuclideanLin (responseVec X β₀ e) =
      M⁻¹.toEuclideanLin (Xᵀ.toEuclideanLin (responseVec X β₀ e)) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hmul_y]
    change (M⁻¹ *ᵥ ![col0Sq X + ⟪col0Vec X, e⟫_ℝ]) 0 = (col0Sq X + ⟪col0Vec X, e⟫_ℝ) / M 0 0
    simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]
  rw [show ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| from fun v ↦ by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]]
  simp only [PiLp.sub_apply]; rw [hcomp, hcomp, hA, hB]; congr 1; field_simp [h1, h2]; ring

private lemma erratum3_det_eq {m : ℕ} (X : Matrix (Fin m) (Fin 1) ℝ)
    (W : Matrix (Fin (2 * m - m)) (Fin 1) ℝ) :
    (Xᵀ * X + Wᵀ * W + ((2 * m : ℝ) * (-1)) • 1).det = col0Sq X + col0Sq W - 2 * (m : ℝ) ∧
    (Xᵀ * X + ((2 * m : ℝ) * (1 - (1 / 2 : ℝ) + (-1))) • 1).det = col0Sq X - (m : ℝ) := by
  constructor <;> (simp [col0Sq, Matrix.mul_apply, Matrix.transpose_apply, sq]; ring)

private lemma erratum3_ae_unit (m : ℕ) (hm : 1 ≤ m) :
    ∀ᵐ ω ∂trainMeasureSeq2 m 1 (2 * m) 1,
      IsUnit ((ω.1ᵀ * ω.1 + ω.2.1ᵀ * ω.2.1 + ((2 * m : ℝ) * (-1)) • 1).det) ∧
      IsUnit ((ω.1ᵀ * ω.1 + ((2 * m : ℝ) * (1 - (1 / 2 : ℝ) + (-1))) • 1).det) := by
  let μ := trainMeasureSeq2 m 1 (2 * m) 1
  let Ω := Matrix (Fin m) (Fin 1) ℝ × Matrix (Fin (2 * m - m)) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m)
  have hae_S : ∀ᵐ ω ∂μ, col0Sq ω.1 ≠ (m : ℝ) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1) μ (stdMat m 1) := by
      dsimp [μ]; rw [trainMeasureSeq2_def]; exact measurePreserving_fst
    have hms : MeasurableSet {X : Matrix (Fin m) (Fin 1) ℝ | col0Sq X = (m : ℝ)} :=
      (measurable_col0Sq m) (measurableSet_singleton (m : ℝ))
    rw [ae_iff, show {ω : Ω | ¬col0Sq ω.1 ≠ (m : ℝ)} =
      (fun ω : Ω ↦ ω.1) ⁻¹' {X : Matrix (Fin m) (Fin 1) ℝ | col0Sq X = (m : ℝ)} by ext; simp,
      ← Measure.map_apply hmp.measurable hms, hmp.map_eq]
    exact measure_sum_sq_eq_zero m hm (m : ℝ)
  have hae_ST : ∀ᵐ ω ∂μ, col0Sq ω.1 + col0Sq ω.2.1 ≠ 2 * (m : ℝ) := by
    let S_full : Set Ω := {ω | col0Sq ω.1 + col0Sq ω.2.1 = 2 * (m : ℝ)}
    have hms : MeasurableSet S_full := (((measurable_col0Sq m).comp measurable_fst).add
      ((measurable_col0Sq (2 * m - m)).comp (measurable_fst.comp measurable_snd)))
      (measurableSet_singleton _)
    have h0 : μ S_full = 0 := by
      dsimp only [μ]; rw [trainMeasureSeq2_def, Measure.prod_apply hms]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun X ↦ ?_)
      have hpre : Prod.mk X ⁻¹' S_full = {W : Matrix (Fin (2 * m - m)) (Fin 1) ℝ |
          col0Sq W = 2 * (m : ℝ) - col0Sq X} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := by
        ext ⟨W, e⟩; change col0Sq X + col0Sq W = 2 * (m : ℝ) ↔
          col0Sq W = 2 * (m : ℝ) - col0Sq X ∧ e ∈ Set.univ
        rw [and_iff_left (Set.mem_univ e), eq_sub_iff_add_eq']
      dsimp only; rw [hpre, Measure.prod_prod,
        measure_sum_sq_eq_zero (2 * m - m) (by omega), zero_mul]; rfl
    rwa [ae_iff, show {ω : Ω | ¬col0Sq ω.1 + col0Sq ω.2.1 ≠ 2 * (m : ℝ)} = S_full by
      ext; simp [S_full]]
  filter_upwards [hae_S, hae_ST] with ω hS hST
  rw [(erratum3_det_eq ω.1 ω.2.1).1, (erratum3_det_eq ω.1 ω.2.1).2]
  exact ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hST), isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hS)⟩

/-- **Erratum 3 (`JASA-v3.tex`, lines 683–688)**: Theorem 3.5 omits $\lambda \ne -1$ and
$n_0 - \nu n = O(\sqrt{n})$. At $\lambda = -1$, $\nu = 1/2$, $n_0(n) = \lfloor n / 2 \rfloor$,
$d_0 = 1$, $\boldsymbol{\beta}_0 = (1)$, and $\sigma = 1$ (satisfying standing $\sigma^2 > 0$),
both resolvents are a.s. invertible along $n = 2m \ge 2$, yet the estimator difference is NOT
$O_p(n^{-1/2})$ (its norm grows as $\Omega(\sqrt{n})$ with uniformly positive probability). -/
theorem erratum3_neg_ridge_lambda_neg_one_counterexample :
    let n₀ : ℕ → ℕ := fun n ↦ n / 2
    let β₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ν : ℝ := 1 / 2
    let lam : ℝ := -1
    (0 < ν ∧ ν < 1) ∧
      ((fun n : ℕ ↦ (n₀ n : ℝ) - ν * (n : ℝ)) =O[atTop] (fun n ↦ Real.sqrt (n : ℝ))) ∧
      (∀ m : ℕ, (n₀ (2 * m) : ℝ) = ν * ((2 * m : ℕ) : ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m →
        ∀ᵐ ω ∂trainMeasureSeq2 m 1 (2 * m) 1,
          IsUnit ((ω.1ᵀ * ω.1 + ω.2.1ᵀ * ω.2.1 + ((2 * m : ℝ) * lam) • 1).det) ∧
          IsUnit ((ω.1ᵀ * ω.1 + ((2 * m : ℝ) * (1 - ν + lam)) • 1).det)) ∧
      ¬ IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) 1 n 1)
        (fun n ω ↦
          ‖ridgeEstimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * lam) -
            ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * (1 - ν + lam))‖)
        (fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  intro n₀ β₀ ν lam
  have hO : (fun n : ℕ ↦ (n₀ n : ℝ) - ν * (n : ℝ)) =O[atTop] (fun n ↦ Real.sqrt (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn1)
    have hd1 : ((2 * (n / 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.mul_div_le n 2)
    have hd2 : (n : ℝ) < ((2 * (n / 2) + 2 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_mul_div_succ n (by decide))
    push_cast at hd1 hd2
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (abs_le.mpr ⟨by dsimp [n₀, ν]; linarith, by dsimp [n₀, ν]; linarith⟩).trans h1
  have heven (m : ℕ) : (n₀ (2 * m) : ℝ) = ν * ((2 * m : ℕ) : ℝ) := by
    dsimp [n₀, ν]; rw [Nat.mul_div_right m (by decide)]; push_cast; ring
  refine ⟨⟨by norm_num, by norm_num⟩, hO, heven, erratum3_ae_unit, fun hbigO ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hwin_ev⟩ := berry_esseen_sum_sq_window
  let K : ℝ := Real.sqrt (64 / δ₀) + 1; have hK_pos : 0 < K := by positivity
  have hcheb_le : 8 / K ^ 2 < δ₀ / 8 := by
    have hsq : 64 / δ₀ < K ^ 2 := (Real.sq_sqrt (by positivity)).ge.trans_lt
      (pow_lt_pow_left₀ (by simp [K]) (Real.sqrt_nonneg _) two_ne_zero)
    rw [div_lt_div_iff₀ (pow_pos hK_pos 2) (by norm_num)]; linarith [(div_lt_iff₀ hδ₀).mp hsq]
  rw [isBigOInProbabilityAt_norm_iff] at hbigO
  obtain ⟨C, hC_pos, hC_ev⟩ := hbigO (δ₀ / 8) (by positivity)
  let c₁ : ℝ := 1 / (16 * (K + 2) * K); have hc₁_pos : 0 < c₁ := by positivity
  have hm_ev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ K * Real.sqrt (m : ℝ) ≤ (m : ℝ) / 2 ∧
      256 / δ₀ < (m : ℝ) ∧ C * (((2 * m : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) < c₁ * Real.sqrt (m : ℝ) ∧
      (stdMat m 1).real {W : Matrix (Fin m) (Fin 1) ℝ |
        Real.sqrt (m : ℝ) / 4 < col0Sq W - (m : ℝ) ∧
        col0Sq W - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ)} ≥ δ₀ / 2 := by
    filter_upwards [eventually_ge_atTop 1, sqrt_bound_of_pos K (1 / 2) (by norm_num),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (256 / δ₀),
      eventually_gt_atTop (Nat.ceil ((C / c₁) ^ 2)), hwin_ev] with m hm1 hKhalf hm_m hmC hwin
    refine ⟨hm1, by linarith, hm_m, ?_, hwin⟩
    have hc_lt : C < c₁ * Real.sqrt (m : ℝ) := by
      have := (div_lt_iff₀ hc₁_pos).mp (Real.lt_sqrt_of_sq_lt
        ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hmC))); linarith
    have h1m : (((2 * m : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), inv_le_one_iff₀]; right
      simpa using Real.rpow_le_rpow zero_le_one
        (Nat.one_le_cast.mpr (by omega) : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ)) (by norm_num : (0 : ℝ) ≤ 1/2)
    exact (mul_le_mul_of_nonneg_left h1m hC_pos.le).trans_lt (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC_ev; obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hm_ev
  set m := max N₁ N₂; obtain ⟨hm1, hKhalf, hm_δ, hC_lt, hwin⟩ := hN₂ m (le_max_right _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let Ω := Matrix (Fin m) (Fin 1) ℝ × Matrix (Fin (2 * m - m)) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m)
  let μ := trainMeasureSeq2 m 1 (2 * m) 1
  have hμ_lt : μ.real {ω | C * |((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))| <
      ‖ridgeEstimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) (((2 * m : ℕ) : ℝ) * lam) -
        ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) (((2 * m : ℕ) : ℝ) * (1 - ν + lam))‖} <
      δ₀ / 8 := by
    have h := hN₁ (2 * m) ((le_max_left N₁ N₂).trans (by omega))
    dsimp only [μ]; rwa [show n₀ (2 * m) = m from Nat.mul_div_right m (by decide)] at h
  let A : Set Ω := {ω | |col0Sq ω.1 - (m : ℝ)| ≤ K * Real.sqrt (m : ℝ)}
  let B : Set Ω := {ω | Real.sqrt (m : ℝ) / 4 < col0Sq ω.2.1 - (m : ℝ) ∧
    col0Sq ω.2.1 - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ)}
  let D_noise : Set Ω := {ω | col0Sq ω.1 ≤ 2 * (m : ℝ) ∧ (m : ℝ) / 4 ≤ |⟪col0Vec ω.1, ω.2.2⟫_ℝ|}
  let N_null : Set Ω := {ω |
    ¬ IsUnit ((ω.1ᵀ * ω.1 + ω.2.1ᵀ * ω.2.1 + ((2 * m : ℝ) * lam) • 1).det) ∨
    ¬ IsUnit ((ω.1ᵀ * ω.1 + ((2 * m : ℝ) * (1 - ν + lam)) • 1).det)}
  have hAc_le : μ.real Aᶜ ≤ 8 / K ^ 2 := by
    let SX : Set (Matrix (Fin m) (Fin 1) ℝ) := {X | K * Real.sqrt (m : ℝ) < |col0Sq X - (m : ℝ)|}
    have hmpX : MeasurePreserving (fun ω : Ω ↦ ω.1) μ (stdMat m 1) := by
      dsimp [μ]; rw [trainMeasureSeq2_def]; exact measurePreserving_fst
    have hmsX : MeasurableSet SX := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_col0Sq m).sub_const _))
    rw [show Aᶜ = (fun ω : Ω ↦ ω.1) ⁻¹' SX by ext ω; simp [A, SX], measureReal_mp hmpX hmsX]
    exact chebyshev_sum_sq_stdGaussianMatrix m hm1 hK_pos
  have hB_ge : μ.real B ≥ δ₀ / 2 := by
    let SW (k : ℕ) : Set (Matrix (Fin k) (Fin 1) ℝ) :=
      {W | Real.sqrt (m : ℝ) / 4 < col0Sq W - (m : ℝ) ∧ col0Sq W - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ)}
    have hmpW : MeasurePreserving (fun ω : Ω ↦ ω.2.1) μ (stdMat (2 * m - m) 1) := by
      dsimp [μ]; rw [trainMeasureSeq2_def]; exact measurePreserving_fst.comp measurePreserving_snd
    have hmsW : MeasurableSet (SW (2 * m - m)) :=
      (measurableSet_lt measurable_const ((measurable_col0Sq _).sub_const _)).inter
        (measurableSet_le ((measurable_col0Sq _).sub_const _) measurable_const)
    have hB_win : ∀ k, k = m → (stdMat k 1).real (SW k) ≥ δ₀ / 2 := by rintro k rfl; exact hwin
    rw [show B = (fun ω : Ω ↦ ω.2.1) ⁻¹' SW (2 * m - m) from rfl, measureReal_mp hmpW hmsW]
    exact hB_win (2 * m - m) (by omega)
  have hD_lt : μ.real D_noise < δ₀ / 8 := by
    let φ : Ω → Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) := fun ω ↦ (ω.1, ω.2.2)
    have hmp_Xe : MeasurePreserving φ μ ((stdMat m 1).prod (noiseVecMeasure m 1)) := by
      let swapW : Matrix (Fin m) (Fin 1) ℝ ×
          (Matrix (Fin (2 * m - m)) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m)) →
          Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) := fun ω ↦ (ω.1, ω.2.2)
      have hmp1 : MeasurePreserving swapW μ ((stdMat m 1).prod (noiseVecMeasure m 1)) := by
        dsimp [μ, swapW]; rw [trainMeasureSeq2_def]
        exact (MeasurePreserving.id _).prod measurePreserving_snd
      exact hmp1
    let S_Xe : Set (Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m)) :=
      {p | col0Sq p.1 ≤ 2 * (m : ℝ) ∧ (m : ℝ) / 4 ≤ |⟪col0Vec p.1, p.2⟫_ℝ|}
    have hms_Xe : MeasurableSet S_Xe := by
      have h1 : MeasurableSet {p : Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) |
          col0Sq p.1 ≤ 2 * (m : ℝ)} :=
        measurableSet_le ((measurable_col0Sq m).comp measurable_fst) measurable_const
      have h2 : MeasurableSet {p : Matrix (Fin m) (Fin 1) ℝ × EuclideanSpace ℝ (Fin m) |
          (m : ℝ) / 4 ≤ |⟪col0Vec p.1, p.2⟫_ℝ|} :=
        measurableSet_le measurable_const (continuous_abs.comp
          ((continuous_inner (E := EuclideanSpace ℝ (Fin m)) (𝕜 := ℝ)).comp
            ((continuous_col0Vec.comp continuous_fst).prodMk continuous_snd))).measurable
      exact h1.inter h2
    rw [show D_noise = φ ⁻¹' S_Xe from rfl, measureReal_mp hmp_Xe hms_Xe]
    have hle := cross_tail_prob_stdGaussianMatrix_noise m (by positivity : (0 : ℝ) < 2 * m)
      (by positivity : (0 : ℝ) < (m : ℝ) / 4)
    have hbd : 2 * (m : ℝ) / ((m : ℝ) / 4) ^ 2 < δ₀ / 8 := by
      rw [show 2 * (m : ℝ) / ((m : ℝ) / 4) ^ 2 = 32 / (m : ℝ) by field_simp [hm_pos.ne']; ring,
        div_lt_div_iff₀ hm_pos (by norm_num)]
      linarith [(div_lt_iff₀ hδ₀).mp hm_δ]
    exact hle.trans_lt hbd
  have hN_zero : μ N_null = 0 := by
    have hae : ∀ᵐ ω ∂μ, ω ∉ N_null :=
      (erratum3_ae_unit m hm1).mono fun ω ⟨h2, h3⟩ hmem ↦ by
        rcases hmem with h | h <;> exact absurd (by assumption) h
    rwa [ae_iff, show {ω | ¬ω ∉ N_null} = N_null by ext; simp] at hae
  have hE_ge : μ.real (((A ∩ B) \ D_noise) \ N_null) > δ₀ / 8 := by
    classical
    have h1 : B ⊆ (A ∩ B) ∪ Aᶜ := fun ω hω ↦ if hA : ω ∈ A then Or.inl ⟨hA, hω⟩ else Or.inr hA
    have h2 : A ∩ B ⊆ ((A ∩ B) \ D_noise) ∪ D_noise := fun ω hω ↦
      if hD : ω ∈ D_noise then Or.inr hD else Or.inl ⟨hω, hD⟩
    have h3 : (A ∩ B) \ D_noise ⊆ (((A ∩ B) \ D_noise) \ N_null) ∪ N_null := fun ω hω ↦
      if hN : ω ∈ N_null then Or.inr hN else Or.inl ⟨hω, hN⟩
    have hAB : μ.real (A ∩ B) > 3 * δ₀ / 8 := by
      linarith [(measureReal_mono h1 (measure_ne_top μ _)).trans (measureReal_union_le _ _)]
    have hABD : μ.real ((A ∩ B) \ D_noise) > δ₀ / 4 := by
      linarith [(measureReal_mono h2 (measure_ne_top μ _)).trans (measureReal_union_le _ _)]
    have hN_real : μ.real N_null = 0 := by simp [Measure.real, hN_zero]
    linarith [(measureReal_mono h3 (measure_ne_top μ _)).trans (measureReal_union_le _ _)]
  have hsub_big : ((A ∩ B) \ D_noise) \ N_null ⊆
      {ω | C * |((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))| <
        ‖ridgeEstimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) (((2 * m : ℕ) : ℝ) * lam) -
          ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) (((2 * m : ℕ) : ℝ) * (1 - ν + lam))‖} := by
    rintro ω ⟨⟨⟨hA, hB⟩, hD⟩, hN⟩
    simp only [N_null, Set.mem_ofPred_eq, not_or, not_not] at hN; rcases hN with ⟨hu1, hu2⟩
    have hne1 := (erratum3_det_eq ω.1 ω.2.1).1 ▸ isUnit_iff_ne_zero.mp hu1
    have hne2 := (erratum3_det_eq ω.1 ω.2.1).2 ▸ isUnit_iff_ne_zero.mp hu2
    set S := col0Sq ω.1; set T := col0Sq ω.2.1; set q := ⟪col0Vec ω.1, ω.2.2⟫_ℝ
    rw [Set.mem_ofPred_eq, fin_one_diff_norm_eq ω.1 ω.2.1 ω.2.2 hne1 hne2]
    have hA' : |S - (m : ℝ)| ≤ K * Real.sqrt (m : ℝ) := hA
    have hS_ge : (m : ℝ) / 2 ≤ S := by linarith [(abs_le.mp hA').1]
    have hS_le : S ≤ 2 * (m : ℝ) := by linarith [(abs_le.mp hA').2]
    have hq_lt : |q| < (m : ℝ) / 4 := by
      simp only [D_noise, Set.mem_ofPred_eq, not_and, not_le] at hD; exact hD hS_le
    have hSq_ge : (m : ℝ) / 4 ≤ |S + q| := by
      have := (abs_sub_abs_le_abs_sub S (-q)).trans_eq (by rw [sub_neg_eq_add])
      rw [abs_neg, abs_of_pos (by linarith : 0 < S)] at this; linarith
    have hT_low : Real.sqrt (m : ℝ) / 4 < T - (m : ℝ) := hB.1
    have hT_up : T - (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := hB.2
    have hST_abs : |S + T - 2 * (m : ℝ)| ≤ (K + 2) * Real.sqrt (m : ℝ) := by
      rw [show S + T - 2 * (m : ℝ) = (S - (m : ℝ)) + (T - (m : ℝ)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by linarith [Real.sqrt_pos.mpr hm_pos] : 0 < T - (m : ℝ))]
      linarith [(abs_le.mp hA').2]
    have hnum_ge : (m : ℝ) / 4 * (Real.sqrt (m : ℝ) / 4) < |(S + q) * ((m : ℝ) - T)| := by
      rw [abs_mul, show |(m : ℝ) - T| = T - (m : ℝ) by
        rw [abs_of_neg (by linarith [Real.sqrt_pos.mpr hm_pos])]; ring]
      nlinarith [Real.sqrt_pos.mpr hm_pos]
    have hden_le : |S + T - 2 * (m : ℝ)| * |S - (m : ℝ)| ≤ ((K + 2) * K) * (m : ℝ) :=
      (mul_le_mul hST_abs hA' (abs_nonneg _) (by positivity)).trans_eq
        (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hm_pos.le])
    have hq_bd : c₁ * Real.sqrt (m : ℝ) <
        |(S + q) * ((m : ℝ) - T)| / (((K + 2) * K) * (m : ℝ)) := by
      rw [show c₁ * Real.sqrt (m : ℝ) = ((m : ℝ) / 4 * (Real.sqrt (m : ℝ) / 4)) /
        (((K + 2) * K) * (m : ℝ)) by dsimp [c₁]; field_simp [hm_pos.ne', hK_pos.ne']; ring]
      exact div_lt_div_of_pos_right hnum_ge (by positivity)
    have hnorm_ge : c₁ * Real.sqrt (m : ℝ) <
        |(S + q) * ((m : ℝ) - T) / ((S + T - 2 * (m : ℝ)) * (S - (m : ℝ)))| := by
      rw [abs_div]; nth_rw 2 [abs_mul]
      exact hq_bd.trans_le (div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos (abs_pos.mpr hne1) (abs_pos.mpr hne2)) hden_le)
    rw [abs_of_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < ((2 * m : ℕ) : ℝ)) _)]
    exact hC_lt.trans hnorm_ge
  exact lt_irrefl _ ((hE_ge.trans_le (measureReal_mono hsub_big (measure_ne_top μ _))).trans hμ_lt)

end Erratum3

/-! ### 4. Joint non-vacuity witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness for Section 3.6 at non-degenerate parameters
$n_0 = 2$, $d_0 = 2$, $\boldsymbol{\beta}_0 = (1, 2)^T$, $\sigma = 1$, $\nu = 1/2$, and
$\lambda = -1/4$. -/
theorem negative_ridging_joint_witness :
    let n₀ : ℕ := 2; let d₀ : ℕ := 2
    let β₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let σ : ℝ := 1; let ν : ℝ := 1 / 2; let lam : ℝ := -1 / 4
    let nFloor : ℕ → ℕ := fun n ↦ Nat.floor (ν * (n : ℝ))
    testErrorSeq1 n₀ d₀ 0 β₀ σ = 6 ∧ testErrorENNRealSeq1 n₀ d₀ 2 β₀ σ = ⊤ ∧
      testErrorSeq2 n₀ d₀ 0 β₀ σ = 6 ∧ testErrorENNRealSeq2 n₀ d₀ 2 β₀ σ = ⊤ ∧
      IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (nFloor n) d₀ n σ)
        (fun n ω ↦ ‖(resolventDiffNegRidge ω.1 ω.2.1 ((n : ℝ) * lam)
          ((n : ℝ) * (1 - ν + lam))).toEuclideanLin.toContinuousLinearMap‖)
        (fun n ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (nFloor n) d₀ n σ)
        (fun n ω ↦ ‖ridgeEstimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * lam) -
          ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2.2) ((n : ℝ) * (1 - ν + lam))‖)
        (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      nakkiranOptimalRidge d₀ β₀ σ = 2 / 5 ∧
      (∀ lam' : ℝ, 0 < lam' →
        ridgeTestError n₀ d₀ β₀ σ (2 / 5) ≤ ridgeTestError n₀ d₀ β₀ σ lam') ∧
      (∀ lam' : ℝ, 0 < lam' → lam' ≠ 2 / 5 →
        ridgeTestError n₀ d₀ β₀ σ (2 / 5) < ridgeTestError n₀ d₀ β₀ σ lam') ∧
      optimalRidgePenaltySeq2 10 d₀ β₀ σ ν = -23 / 50 ∧
      optimalRidgePenaltySeq2 10 d₀ β₀ σ ν < 0 ∧ 0 < 1 - ν + lam := by
  intro n₀ d₀ β₀ σ ν lam nFloor
  have hβ_sq : ‖β₀‖ ^ 2 = 5 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [β₀]
  have hβ_ne : β₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hβ_sq; norm_num at hβ_sq
  have hopt_val : nakkiranOptimalRidge d₀ β₀ σ = 2 / 5 := by
    rw [nakkiranOptimalRidge_def, hβ_sq]; norm_num [d₀, σ]
  have hneg_ridge := theorem_3_5_negative_ridge_floor β₀ σ
    (ν := ν) (lam := lam) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hseq2_val : optimalRidgePenaltySeq2 10 d₀ β₀ σ ν = -23 / 50 := by
    rw [optimalRidgePenaltySeq2_def, hβ_sq]; norm_num [d₀, σ, ν]
  refine ⟨?_, ?_, ?_, ?_, hneg_ridge.1, hneg_ridge.2, hopt_val, ?_, ?_, hseq2_val, ?_, ?_⟩
  · rw [testErrorSeq1_zero, hβ_sq]; norm_num [σ]
  · exact testErrorENNRealSeq1_eq_top β₀ (by decide) (by decide) one_ne_zero ⟨by decide, by decide⟩
  · rw [testErrorSeq2_zero, hβ_sq]; norm_num [σ]
  · exact testErrorENNRealSeq2_eq_top β₀ (by decide) (by decide) (by decide) one_ne_zero
      ⟨by decide, by decide⟩
  · exact fun lam' hl ↦ hopt_val ▸ isMinOn_ridgeTestError_Ioi β₀ (by decide) (by decide) hβ_ne
      one_ne_zero lam' hl
  · exact fun lam' hl hne ↦ hopt_val ▸ ridgeTestError_nakkiranOptimalRidge_lt β₀ (by decide)
      (by decide) hβ_ne one_ne_zero hl (by rwa [hopt_val])
  · rw [hseq2_val]; norm_num
  · norm_num [ν, lam]

end NonVacuityWitness

end Papers.arxiv_2408_07914

end
