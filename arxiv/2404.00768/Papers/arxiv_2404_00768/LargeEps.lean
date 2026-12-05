module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00768.AnalyticBounds
public import Papers.arxiv_2404_00768.Defs
public import Papers.arxiv_2404_00768.SmallEps

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Large-`ε` Contraction and Main Semirandom Theorem for Belief Propagation

Formalization of Section 3.2 ("Large-`ε` case") and Theorem 1.2 of
`arXiv:2404.00768v1`, proved under standard Lean axioms:

* `\label{lem:term-der}` (`main.tex:1398-1402`, proof `2110-2144`):
  `lem_term_der_sharp`, `lem_term_der`.
* General child-independent large-`ε` contraction engine:
  `bpSqrtRatio_prod_contract_large_of_child_bound`.
* `\label{lem:contract-unif-large}` (`main.tex:1433-1438`):
  `abs_prod_bpSqrtRatio_sub_le_extremal_trunc`, `lem_contract_unif_large`,
  `lem_contract_unif_large_subtree`, and `errata_lem_contract_unif_large_truncHigh`.
* `\label{lem:contract-large}` (`main.tex:1388-1392`):
  `lem_contract_large`.
* Combined all-`ε` semirandom contraction and `\label{thm:const-corrupt}` (`main.tex:354-361`):
  `expectedAdvMax_bpBelief_le_of_log_div`, `thm_const_corrupt`.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

private lemma abs_bpBelief_sub_le_two {d : ℕ} {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ)
    (σ τ : LeafVec d t) : |bpBelief ε t σ - bpBelief ε t τ| ≤ 2 :=
  abs_le.mpr ⟨by linarith [(bpBelief_mem_Icc hε t σ).1, (bpBelief_mem_Icc hε t τ).2],
    by linarith [(bpBelief_mem_Icc hε t σ).2, (bpBelief_mem_Icc hε t τ).1]⟩

private lemma abs_bpBelief_flip_inv (d t : ℕ) (ε : ℝ) (σ τ : LeafVec d t) :
    |bpBelief ε t (flipConfig σ) - bpBelief ε t (flipConfig τ)| =
      |bpBelief ε t σ - bpBelief ε t τ| := by
  rw [bpBelief_flipConfig, bpBelief_flipConfig, neg_sub_neg, abs_sub_comm]

private lemma mem_bpSqrtRatio_dom_Icc {ε t : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : t ∈ {u : ℝ | -1 < ε * u ∧ ε * u ≤ 1} := by
  have h1 : -ε ≤ ε * t := by nlinarith [ht.1]
  have h2 : ε * t ≤ ε := by nlinarith [ht.2]
  exact ⟨by linarith, by linarith⟩

private lemma integral_child_mul_erase_condTrueSubtree (d : ℕ) (ε ρ : ℝ) (r : ℕ) (i₀ : Fin d)
    (f g : LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, f (childLeafSlice q.1 i₀) (childLeafSlice q.2 i₀) *
          ∏ j ∈ Finset.univ.erase i₀, g (childLeafSlice q.1 j) (childLeafSlice q.2 j)
        ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) =
      (∫ w, f w.1 w.2 ∂(childSubtreeCoinsMeasure d ε ρ r)) *
        (∫ w, g w.1 w.2 ∂(childSubtreeCoinsMeasure d ε ρ r)) ^ (d - 1) := by
  let h : Fin d → LeafVec d r → LeafVec d r → ℝ := fun i σ x ↦ if i = i₀ then f σ x else g σ x
  rw [← map_subtreeLeaves_cond_true_broadcastCoinsMeasure d ε ρ 0 (r + 1) Fin.elim0,
    integral_map (measurable_of_finite _).aemeasurable .of_discrete]
  have hfac (σ x : LeafVec d (r + 1)) : f (childLeafSlice σ i₀) (childLeafSlice x i₀) *
      ∏ j ∈ Finset.univ.erase i₀, g (childLeafSlice σ j) (childLeafSlice x j) =
      ∏ i ∈ Finset.univ, h i (childLeafSlice σ i) (childLeafSlice x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; simp only [h, ↓reduceIte]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
  dsimp only; simp_rw [hfac]
  rw [integral_finset_prod_children_cond_true d ε ρ 0 r Fin.elim0 Finset.univ h,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    Finset.prod_congr rfl fun j hj ↦ show (∫ q, h j q.1 q.2 ∂childSubtreeCoinsMeasure d ε ρ r) =
      ∫ w, g w.1 w.2 ∂childSubtreeCoinsMeasure d ε ρ r by simp [h, Finset.ne_of_mem_erase hj],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Fintype.card_fin]; simp only [h, ↓reduceIte]

private lemma map_fst_childSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    (childSubtreeCoinsMeasure d ε ρ r).map Prod.fst =
      ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)).toMeasure := by
  rw [childSubtreeCoinsMeasure_def, PMF.toMeasure_map _ _ (measurable_of_finite _)]
  congr 1; ext σ
  rw [childSubtreeCoinsPMF_def, PMF.map_apply, tsum_prod', tsum_eq_single σ]
  · simp only [↓reduceIte, PMF.prod_apply, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · intro τ hτ; simp [Ne.symm hτ]

/-! ### 1. Single-child perturbed `bpSqrtRatio` bound (`lem:term-der`) -/

/-- Sharp quantitative single-child contraction bound for `bpSqrtRatio` under perturbations `ξ`
with `|ξ| ≤ largeEpsNu ε ε_star`, yielding both a uniform `< 1` bound and `2 * η ^ (1 / 8)`. -/
theorem lem_term_der_sharp {ε_star ε ρ ξ : ℝ} {d r : ℕ}
    (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ico ε_star 1)
    (hd : 1 + 1024 / ε_star ^ 6 ≤ (d : ℝ)) (hξ : |ξ| ≤ largeEpsNu ε ε_star) :
    ∫ w, bpSqrtRatio ε (min 1 (max (-1) (bpBelief ε r w.1 - ξ)))
        ∂(childSubtreeCoinsMeasure d ε ρ r) ≤
      min (1 - 5 * ε_star ^ 2 / 24) (2 * ((1 - ε) / 2) ^ (1 / 8 : ℝ)) := by
  set η : ℝ := (1 - ε) / 2
  set τ : ℝ := ε_star ^ 2 / 8
  set ν : ℝ := largeEpsNu ε ε_star
  have hε₀ : 0 < ε := lt_of_lt_of_le hεs.1 hε.1
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε.2.le⟩
  have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
  have hη_half : η < 1 / 2 := by dsimp [η]; linarith
  have hτ_pos : 0 < τ := div_pos (sq_pos_of_pos hεs.1) (by norm_num)
  have hν_eq : ν = τ * η ^ (1 / 4 : ℝ) := largeEpsNu_eq_mul_rpow hε.2.le
  have hν_pos : 0 < ν := largeEpsNu_pos hεs.1 hε.2
  have hν_le : ν ≤ 1 / 8 := by
    have hτ_lt : τ < 1 / 8 := by dsimp [τ]; nlinarith [hεs.1, hεs.2]
    have hη14 : η ^ (1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one hη_pos.le (by linarith) (by norm_num)
    rw [hν_eq]
    exact (mul_le_mul hτ_lt.le hη14 (Real.rpow_nonneg hη_pos.le _) (by norm_num)).trans_eq
      (mul_one _)
  have hεs4_pos : 0 < ε_star ^ 4 := pow_pos hεs.1 4
  have hεs6_pos : 0 < ε_star ^ 6 := pow_pos hεs.1 6
  have hε_sq : ε_star ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hεs.1.le hε.1 2
  have hcrit_mul : 512 * (1 + ε) ≤ ε_star ^ 4 * (ε ^ 2 * (d : ℝ) - 1) := by
    have hmul : ε ^ 2 * (1 + 1024 / ε_star ^ 6) ≤ ε ^ 2 * (d : ℝ) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg ε)
    have hdiv : 1024 ≤ ε_star ^ 4 * (ε ^ 2 * (1024 / ε_star ^ 6)) := by
      have : ε_star ^ 4 * (ε ^ 2 * (1024 / ε_star ^ 6)) = 1024 * (ε ^ 2 / ε_star ^ 2) := by
        field_simp [hεs.1.ne']
      rw [this]
      have : 1 ≤ ε ^ 2 / ε_star ^ 2 := (one_le_div (sq_pos_of_pos hεs.1)).mpr hε_sq
      linarith
    have hεs4_le1 : ε_star ^ 4 ≤ 1 := pow_le_one₀ hεs.1.le hεs.2.le
    have h1 : ε_star ^ 4 * (ε ^ 2 * (d : ℝ) - 1) ≥ 1024 - ε_star ^ 4 * (1 - ε ^ 2) := by
      have : ε_star ^ 4 * (ε ^ 2 * (1 + 1024 / ε_star ^ 6) - 1) =
          ε_star ^ 4 * (ε ^ 2 * (1024 / ε_star ^ 6)) - ε_star ^ 4 * (1 - ε ^ 2) := by ring
      nlinarith
    have h1m_sq : ε_star ^ 4 * (1 - ε ^ 2) ≤ 1 - ε ^ 2 :=
      mul_le_of_le_one_left (by nlinarith [hε₀, hε.2]) hεs4_le1
    have hsub : 512 * (1 + ε) ≤ 1024 - ε_star ^ 4 * (1 - ε ^ 2) := by
      nlinarith [h1m_sq, hε.2, hε₀]
    linarith
  have hcrit : 1 < ε ^ 2 * (d : ℝ) := by nlinarith
  let μT := leafBroadcastCondMeasure (Fin d) ε r true
  let E : Set (LeafVec d r) := {σ | bpBelief ε r σ < 1 - ν}
  have hμT_markov : μT.real E ≤ τ * η ^ (3 / 4 : ℝ) := by
    have h1 : ∫ σ, (1 - bpBelief ε r σ) ∂μT ≤ 4 * (1 - ε ^ 2) / (ε ^ 2 * (d : ℝ) - 1) := by
      rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul]
      linarith [integral_bpBelief_cond_true_ge_sharp ⟨hε₀, hε.2⟩ hcrit r]
    have h2 : 4 * (1 - ε ^ 2) / (ε ^ 2 * (d : ℝ) - 1) ≤ τ ^ 2 * η := by
      rw [div_le_iff₀ (sub_pos.mpr hcrit)]
      have hlhs : 4 * (1 - ε ^ 2) = 8 * η * (1 + ε) := by dsimp [η]; ring
      have hrhs : τ ^ 2 * η * (ε ^ 2 * (d : ℝ) - 1) =
          (η / 64) * (ε_star ^ 4 * (ε ^ 2 * (d : ℝ) - 1)) := by dsimp [τ]; ring
      rw [hlhs, hrhs]
      nlinarith
    have hind : ν * μT.real E ≤ ∫ σ, (1 - bpBelief ε r σ) ∂μT := by
      have hpt (σ : LeafVec d r) : E.indicator (fun _ ↦ ν) σ ≤ 1 - bpBelief ε r σ := by
        by_cases hσ : σ ∈ E
        · rw [Set.indicator_of_mem hσ]; simp only [E, Set.mem_ofPred_eq] at hσ; linarith
        · rw [Set.indicator_of_notMem hσ]; linarith [(bpBelief_mem_Icc hε_icc r σ).2]
      have hint := integral_mono (.of_finite : Integrable _ μT) .of_finite hpt
      rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_comm] at hint
      exact hint
    have hη_split : η = η ^ (3 / 4 : ℝ) * η ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hη_pos]; norm_num
    have hmul_le : ν * μT.real E ≤ ν * (τ * η ^ (3 / 4 : ℝ)) := by
      calc
        ν * μT.real E ≤ τ ^ 2 * η := hind.trans (h1.trans h2)
        _ = (τ * η ^ (1 / 4 : ℝ)) * (τ * η ^ (3 / 4 : ℝ)) := by
          conv_lhs => rw [hη_split]
          ring
        _ = ν * (τ * η ^ (3 / 4 : ℝ)) := by rw [← hν_eq]
    exact le_of_mul_le_mul_left hmul_le hν_pos
  let μ := childSubtreeCoinsMeasure d ε ρ r
  let E_bad : Set (LeafVec d r × LeafVec d r) := {w | bpBelief ε r w.1 < 1 - ν}
  have hp_le : μ.real E_bad ≤ τ * η ^ (3 / 4 : ℝ) + η := by
    have hreal : μ.real E_bad = ∫ w, E_bad.indicator (fun _ ↦ (1 : ℝ)) w ∂μ := by
      rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
    rw [hreal, integral_childSubtreeCoinsMeasure d ε ρ r
      (fun σ x ↦ E_bad.indicator (fun _ ↦ (1 : ℝ)) (σ, x))]
    have hfst : ∫ q, E_bad.indicator (fun _ ↦ (1 : ℝ)) (q.1, q.2)
        ∂(condTrueSubtreeCoinsMeasure d ε ρ r) = μT.real E := by
      have hind_eq (σ x : LeafVec d r) :
          E_bad.indicator (fun _ ↦ (1 : ℝ)) (σ, x) = E.indicator (fun _ ↦ (1 : ℝ)) σ := by
        by_cases hσ : bpBelief ε r σ < 1 - ν <;> simp [E_bad, E, hσ]
      simp_rw [hind_eq, integral_fst_condTrueSubtreeCoinsMeasure]
      rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
    have hfalse_le : ∫ q, E_bad.indicator (fun _ ↦ (1 : ℝ)) (q.1, q.2)
        ∂(((leafBroadcastCondPMF (Fin d) ε r false).prod (coinFlipPMF d r ρ)).toMeasure) ≤ 1 :=
      (integral_mono .of_finite .of_finite (g := fun _ ↦ (1 : ℝ)) fun q ↦ by
        by_cases hq : (q.1, q.2) ∈ E_bad <;> simp [hq]).trans_eq (by simp [probReal_univ])
    have hkeep : (edgeKeepProb ε : ℝ) = 1 - η := by
      rw [edgeKeepProb_coe_of_mem_Icc hε_icc]; dsimp [η]; ring
    rw [hfst, hkeep, show 1 - (1 - η) = η by ring]
    have h1mη_le : 1 - η ≤ 1 := by linarith
    have h1mη_nn : 0 ≤ 1 - η := by linarith
    have hprod1 : (1 - η) * μT.real E ≤ 1 * (τ * η ^ (3 / 4 : ℝ)) :=
      mul_le_mul h1mη_le hμT_markov measureReal_nonneg zero_le_one
    nlinarith
  have hY_mem (w : LeafVec d r × LeafVec d r) :
      min 1 (max (-1) (bpBelief ε r w.1 - ξ)) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have h12ν_mem : (1 - 2 * ν) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpt (w : LeafVec d r × LeafVec d r) :
      bpSqrtRatio ε (min 1 (max (-1) (bpBelief ε r w.1 - ξ))) ≤
        E_badᶜ.indicator (fun _ ↦ bpSqrtRatio ε (1 - 2 * ν)) w +
          E_bad.indicator (fun _ ↦ bpSqrtRatio ε (-1)) w := by
    have hanti := antitoneOn_bpSqrtRatio hε₀.le
    by_cases hw : w ∈ E_bad
    · rw [Set.indicator_of_notMem (by simpa using hw), Set.indicator_of_mem hw, zero_add]
      exact hanti (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 ⟨le_rfl, by norm_num⟩)
        (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 (hY_mem w)) (hY_mem w).1
    · rw [Set.indicator_of_mem (by simpa using hw), Set.indicator_of_notMem hw, add_zero]
      simp only [E_bad, Set.mem_ofPred_eq, not_lt] at hw
      have hge : 1 - 2 * ν ≤ min 1 (max (-1) (bpBelief ε r w.1 - ξ)) :=
        le_min (by linarith) (le_max_of_le_right (by linarith [(abs_le.mp hξ).2]))
      exact hanti (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 h12ν_mem)
        (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 (hY_mem w)) hge
  have hint := integral_mono (.of_finite : Integrable _ μ) .of_finite hpt
  rw [integral_add .of_finite .of_finite, integral_indicator_const _ .of_discrete,
    integral_indicator_const _ .of_discrete, smul_eq_mul, smul_eq_mul,
    measureReal_compl .of_discrete, probReal_univ, mul_comm (1 - μ.real E_bad),
    mul_comm (μ.real E_bad)] at hint
  have hmono : bpSqrtRatio ε (1 - 2 * ν) ≤ bpSqrtRatio ε (-1) :=
    antitoneOn_bpSqrtRatio hε₀.le
      (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 ⟨le_rfl, by norm_num⟩)
      (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 h12ν_mem) h12ν_mem.1
  set q : ℝ := τ * η ^ (3 / 4 : ℝ) + η
  set α : ℝ := 1 - τ * η ^ (3 / 4 : ℝ) - η
  have htwo_pt : bpSqrtRatio ε (1 - 2 * ν) * (1 - μ.real E_bad) +
      bpSqrtRatio ε (-1) * μ.real E_bad ≤
      bpSqrtRatio ε (1 - 2 * ν) * max 0 α + bpSqrtRatio ε (-1) * q := by
    have hα_eq : α = 1 - q := by dsimp [α, q]; ring
    rcases le_or_gt q 1 with hq1 | hq1
    · have hmax : max 0 α = 1 - q := (max_eq_right (by linarith)).trans hα_eq
      rw [hmax]
      nlinarith
    · have hmax : max 0 α = 0 := max_eq_left (by linarith)
      rw [hmax, mul_zero, zero_add]
      have h1 : bpSqrtRatio ε (1 - 2 * ν) * (1 - μ.real E_bad) +
          bpSqrtRatio ε (-1) * μ.real E_bad ≤ bpSqrtRatio ε (-1) := by
        have hp1 : μ.real E_bad ≤ 1 := by simp
        nlinarith
      nlinarith [bpSqrtRatio_nonneg ε (-1)]
  exact (hint.trans htwo_pt).trans (bpSqrtRatio_large_eps_term_le hεs hε)

/-- Perturbed single-child `bpSqrtRatio` contraction bound conditioned on `ω(s, u) = true`
for every `ε_star ∈ (0, 1)`, `ε ∈ [ε_star, 1)`, `d ≥ d_star`, and `|ξ| ≤ largeEpsNu ε ε_star`. -/
theorem lem_term_der {ε_star : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d_star : ℕ, ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (d : ℕ) (ε ξ : ℝ), ε ∈ Set.Ico ε_star 1 → d_star ≤ d →
        |ξ| ≤ largeEpsNu ε ε_star →
        ∀ (s k : ℕ) (u : Fin s → Fin d) (i : Fin d), 1 ≤ k →
          ∫ ω, bpSqrtRatio ε (min 1 (max (-1)
              (bpBelief ε k (childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i) - ξ)))
            ∂((treeBroadcastMeasure (Fin d) ε (s + (k + 1)))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = true}]) ≤
          lam := by
  refine ⟨Nat.ceil (1 + 1024 / ε_star ^ 6), 1 - 5 * ε_star ^ 2 / 24,
    ⟨by nlinarith [hεs.1, hεs.2], by nlinarith [sq_pos_of_pos hεs.1]⟩,
    fun d ε ξ hε hd hξ s k u i _hk ↦ ?_⟩
  let f : LeafVec d k → ℝ := fun σ ↦ bpSqrtRatio ε (min 1 (max (-1) (bpBelief ε k σ - ξ)))
  let μ := (treeBroadcastMeasure (Fin d) ε (s + (k + 1)))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = true}]
  have hmap_tree : μ.map (fun ω ↦ childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i) =
      ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε k)).toMeasure := by
    change μ.map ((fun σ ↦ childLeafSlice σ i) ∘ (fun ω ↦ subtreeLeaves (leafConfigOfTree ω) u)) = _
    rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    dsimp [μ]
    rw [map_subtreeLeaves_cond_treeBroadcastMeasure (Fin d) ε s (k + 1) u true,
      leafBroadcastCondMeasure_def, PMF.toMeasure_map _ _ (measurable_of_finite _),
      map_childLeafSlice_leafBroadcastCondPMF]
  have hint_eq : ∫ ω, f (childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i) ∂μ =
      ∫ w, f w.1 ∂(childSubtreeCoinsMeasure d ε 0 k) := by
    have h1 := integral_map (measurable_of_finite
      (fun ω : TreeNode (Fin d) (s + (k + 1)) → Bool ↦
        childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i)).aemeasurable
      (AEStronglyMeasurable.of_discrete) (f := f) (μ := μ)
    have h2 := integral_map
      (measurable_of_finite (Prod.fst : LeafVec d k × LeafVec d k → _)).aemeasurable
      (AEStronglyMeasurable.of_discrete) (f := f) (μ := childSubtreeCoinsMeasure d ε 0 k)
    rw [hmap_tree] at h1
    rw [map_fst_childSubtreeCoinsMeasure] at h2
    exact h1.symm.trans h2
  rw [show (∫ ω, bpSqrtRatio ε (min 1 (max (-1)
      (bpBelief ε k (childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i) - ξ)))
      ∂((treeBroadcastMeasure (Fin d) ε (s + (k + 1)))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = true}])) =
      ∫ w, f w.1 ∂(childSubtreeCoinsMeasure d ε 0 k) from hint_eq]
  have hdr : 1 + 1024 / ε_star ^ 6 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  exact (lem_term_der_sharp hεs hε hdr hξ).trans (min_le_left _ _)

/-! ### 2. General child-independent large-`ε` contraction engine -/

/-- General child-independent large-`ε` contraction engine: for any spin-flip invariant childwise
error bound `M : LeafVec d r → LeafVec d r → ℝ` in `[0, 2]` with mean at most
`(1 - ε) * largeEpsNu ε ε_star / d`, both truncated extremal product deviations contract by
`1 / 100`. -/
theorem bpSqrtRatio_prod_contract_large_of_child_bound {ε_star : ℝ}
    (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ (d r : ℕ) (ε ρ : ℝ), ε ∈ Set.Ico ε_star 1 → C < ε ^ 2 * (d : ℝ) →
      ∀ (M : LeafVec d r → LeafVec d r → ℝ),
        (∀ σ x, M σ x ∈ Set.Icc (0 : ℝ) 2) →
        (∀ σ x, M (flipConfig σ) x = M σ x) →
        (∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) ≤
          (1 - ε) * largeEpsNu ε ε_star / (d : ℝ)) →
        (∫ q, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (max (-1) (bpBelief ε r (childLeafSlice q.1 i) -
              M (childLeafSlice q.1 i) (childLeafSlice q.2 i))))|
            ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
          (1 / 100 : ℝ) * ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)) ∧
        (∫ q, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (min 1 (bpBelief ε r (childLeafSlice q.1 i) +
              M (childLeafSlice q.1 i) (childLeafSlice q.2 i))))|
            ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
          (1 / 100 : ℝ) * ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)) := by
  let γ : ℝ := 5 * ε_star ^ 2 / 48
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity [hεs.1]
  have hγ_lt1 : γ < 1 := by dsimp [γ]; nlinarith [hεs.1, hεs.2]
  let C : ℝ := max (1 + 1024 / ε_star ^ 6) (max 34 (800 * (3 : ℝ) ^ 16 / γ ^ 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 34)
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C, hC_pos, fun d r ε ρ hε hd M hM_bdd hM_flip hξ_le ↦ ?_⟩
  have hε₀ : 0 < ε := lt_of_lt_of_le hεs.1 hε.1
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε.2.le⟩
  have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
  have hC_lt_d : C < (d : ℝ) := by
    have hε_sq_lt1 : ε ^ 2 < 1 := by nlinarith [hε₀, hε.2]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith [sq_pos_of_pos hε₀]
    nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans hC_pos hC_lt_d
  have hd_der : 1 + 1024 / ε_star ^ 6 ≤ (d : ℝ) := (le_max_left _ _).trans hC_lt_d.le
  have hd_34r : (34 : ℝ) ≤ (d : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hC_lt_d.le
  have hd_34 : 34 ≤ d := by exact_mod_cast hd_34r
  have hd_big : 800 * (3 : ℝ) ^ 16 / γ ^ 2 ≤ (d : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hC_lt_d.le
  have hd_2γ : 2 / γ ≤ (d : ℝ) := by
    refine le_trans ?_ hd_big
    rw [div_le_div_iff₀ hγ_pos (sq_pos_of_pos hγ_pos)]
    have : 2 * γ ≤ 800 * (3 : ℝ) ^ 16 := by nlinarith
    nlinarith
  set ξ : ℝ := ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)
  set μ := childSubtreeCoinsMeasure d ε ρ r
  set ν : ℝ := largeEpsNu ε ε_star
  set η : ℝ := (1 - ε) / 2
  set E : ℝ := ∫ w, bpSqrtRatio ε (max (-1) (bpBelief ε r w.1 - M w.1 w.2)) ∂μ
  have hξ_nn : 0 ≤ ξ := integral_nonneg fun q ↦ (hM_bdd q.1 q.2).1
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ bpSqrtRatio_nonneg _ _
  have hν_pos : 0 < ν := largeEpsNu_pos hεs.1 hε.2
  have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
  have hη_half : η < 1 / 2 := by dsimp [η]; linarith
  have hchild_M : ∫ w, M w.1 w.2 ∂μ = ξ :=
    integral_childSubtreeCoins_of_flip_invariant d ε ρ r hM_flip
  have hE_split : E ≤ min (1 - 5 * ε_star ^ 2 / 24) (2 * η ^ (1 / 8 : ℝ)) +
      Real.sqrt ((1 + ε) * (1 - ε)) / (d : ℝ) := by
    let B : Set (LeafVec d r × LeafVec d r) := {w | ν < M w.1 w.2}
    have hpt (w : LeafVec d r × LeafVec d r) :
        bpSqrtRatio ε (max (-1) (bpBelief ε r w.1 - M w.1 w.2)) ≤
          bpSqrtRatio ε (min 1 (max (-1) (bpBelief ε r w.1 - ν))) +
            B.indicator (fun _ ↦ bpSqrtRatio ε (-1)) w := by
      have hanti := antitoneOn_bpSqrtRatio hε₀.le
      have hX_mem := bpBelief_mem_Icc hε_icc r w.1
      have hM_mem := hM_bdd w.1 w.2
      have harg_mem : max (-1) (bpBelief ε r w.1 - M w.1 w.2) ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hX_mem.2, hM_mem.1])⟩
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw]
        have hle := hanti (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 ⟨le_rfl, by norm_num⟩)
          (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 harg_mem) harg_mem.1
        linarith [bpSqrtRatio_nonneg ε (min 1 (max (-1) (bpBelief ε r w.1 - ν)))]
      · rw [Set.indicator_of_notMem hw, add_zero]
        simp only [B, Set.mem_ofPred_eq, not_lt] at hw
        have hmin_mem : min 1 (max (-1) (bpBelief ε r w.1 - ν)) ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
        have hmin_le : min 1 (max (-1) (bpBelief ε r w.1 - ν)) ≤
            max (-1) (bpBelief ε r w.1 - M w.1 w.2) :=
          (min_le_right _ _).trans (max_le_max le_rfl (by linarith))
        exact hanti (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 hmin_mem)
          (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 harg_mem) hmin_le
    have hint := integral_mono (.of_finite : Integrable _ μ) .of_finite hpt
    rw [integral_add .of_finite .of_finite, integral_indicator_const _ .of_discrete,
      smul_eq_mul, mul_comm (μ.real B)] at hint
    have hterm1 : ∫ w, bpSqrtRatio ε (min 1 (max (-1) (bpBelief ε r w.1 - ν))) ∂μ ≤
        min (1 - 5 * ε_star ^ 2 / 24) (2 * η ^ (1 / 8 : ℝ)) :=
      lem_term_der_sharp hεs hε hd_der (by rw [abs_of_pos hν_pos])
    have hmarkov : μ.real B ≤ (1 - ε) / (d : ℝ) := by
      have hind : ν * μ.real B ≤ ∫ w, M w.1 w.2 ∂μ := by
        have hptB (w : LeafVec d r × LeafVec d r) : B.indicator (fun _ ↦ ν) w ≤ M w.1 w.2 := by
          by_cases hw : w ∈ B
          · rw [Set.indicator_of_mem hw]; exact le_of_lt hw
          · rw [Set.indicator_of_notMem hw]; exact (hM_bdd w.1 w.2).1
        have hI := integral_mono (.of_finite : Integrable _ μ) .of_finite hptB
        rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_comm] at hI
        exact hI
      rw [hchild_M] at hind
      have hmul : ν * μ.real B ≤ ν * ((1 - ε) / (d : ℝ)) := by
        calc
          ν * μ.real B ≤ ξ := hind
          _ ≤ (1 - ε) * ν / (d : ℝ) := hξ_le
          _ = ν * ((1 - ε) / (d : ℝ)) := by ring
      exact le_of_mul_le_mul_left hmul hν_pos
    have hterm2_eq : bpSqrtRatio ε (-1) * ((1 - ε) / (d : ℝ)) =
        Real.sqrt ((1 + ε) * (1 - ε)) / (d : ℝ) := by
      rw [bpSqrtRatio_def, show 1 - ε * (-1) = 1 + ε by ring, show 1 + ε * (-1) = 1 - ε by ring,
        Real.sqrt_div (by linarith : (0 : ℝ) ≤ 1 + ε),
        Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + ε)]
      have hsqrt_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1m_pos
      field_simp [hsqrt_pos.ne', hd_pos.ne']
      exact (Real.sq_sqrt h1m_pos.le).symm
    have hterm2 : bpSqrtRatio ε (-1) * μ.real B ≤ Real.sqrt ((1 + ε) * (1 - ε)) / (d : ℝ) :=
      (mul_le_mul_of_nonneg_left hmarkov (bpSqrtRatio_nonneg _ _)).trans_eq hterm2_eq
    linarith
  have hE_lam : E ≤ 1 - γ := by
    have hsq1 : Real.sqrt ((1 + ε) * (1 - ε)) ≤ 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [hε₀, hε.2]⟩
    have hdiv : Real.sqrt ((1 + ε) * (1 - ε)) / (d : ℝ) ≤ γ :=
      (div_le_div_of_nonneg_right hsq1 hd_pos.le).trans
        ((div_le_iff₀ hd_pos).mpr ((div_le_iff₀ hγ_pos).mp hd_2γ |>.trans_eq (mul_comm _ _)))
    have h1 := hE_split.trans (add_le_add (min_le_left _ _) hdiv)
    dsimp [γ] at h1 ⊢; linarith
  have hE_eta : E ≤ 3 * η ^ (1 / 8 : ℝ) := by
    have hsq_eta : Real.sqrt ((1 + ε) * (1 - ε)) ≤ 2 * η ^ (1 / 8 : ℝ) := by
      have hle4 : (1 + ε) * (1 - ε) ≤ 4 * η := by dsimp [η]; nlinarith [hε₀, hε.2]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : Real.sqrt ((1 + ε) * (1 - ε)) ≤ 2 * Real.sqrt η :=
        (Real.sqrt_le_sqrt hle4).trans_eq (by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsq4])
      have h2 : Real.sqrt η ≤ η ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hη_pos (by linarith) (by norm_num)
      linarith
    have hdiv : Real.sqrt ((1 + ε) * (1 - ε)) / (d : ℝ) ≤ η ^ (1 / 8 : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      have hη18_nn : 0 ≤ η ^ (1 / 8 : ℝ) := Real.rpow_nonneg hη_pos.le _
      nlinarith
    exact hE_split.trans ((add_le_add (min_le_right _ _) hdiv).trans_eq (by ring))
  have hfactor : (d : ℝ) * (1 / (1 - ε) ^ (3 / 2 : ℝ)) * E ^ (d - 1) ≤ 1 / 100 := by
    have hpow_split : E ^ (d - 1) = E ^ 16 * E ^ (d - 17) := by
      rw [← pow_add, show 16 + (d - 17) = d - 1 by omega]
    have hE16 : E ^ 16 ≤ (3 : ℝ) ^ 16 * η ^ 2 := by
      have h1 := pow_le_pow_left₀ hE_nn hE_eta 16
      have hη16 : (η ^ (1 / 8 : ℝ)) ^ (16 : ℕ) = η ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le]
        norm_num
      rw [mul_pow, hη16] at h1
      exact h1
    have hlam_nn : 0 ≤ 1 - γ := by linarith
    have hexp_tail : E ^ (d - 17) ≤ 8 / (γ ^ 2 * (d : ℝ) ^ 2) := by
      have h1 : E ^ (d - 17) ≤ Real.exp (-γ * ((d - 17 : ℕ) : ℝ)) := by
        calc
          E ^ (d - 17) ≤ (1 - γ) ^ (d - 17) := pow_le_pow_left₀ hE_nn hE_lam (d - 17)
          _ ≤ (Real.exp (-γ)) ^ (d - 17) :=
            pow_le_pow_left₀ hlam_nn (by linarith [Real.add_one_le_exp (-γ)]) (d - 17)
          _ = Real.exp (-γ * ((d - 17 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
      set x : ℝ := γ * ((d - 17 : ℕ) : ℝ)
      have hx_ge : γ * (d : ℝ) / 2 ≤ x := by
        have hd17 : (d : ℝ) / 2 ≤ ((d - 17 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 17 ≤ d)]; push_cast; linarith
        dsimp [x]; nlinarith
      have hx_nn : 0 ≤ x := by dsimp [x]; positivity
      have hquad : x ^ 2 / 2 ≤ Real.exp x := by
        have hsum := Real.sum_le_exp_of_nonneg hx_nn 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hquad' : γ ^ 2 * (d : ℝ) ^ 2 / 8 ≤ Real.exp x := by
        have hsq : (γ * (d : ℝ) / 2) ^ 2 ≤ x ^ 2 :=
          pow_le_pow_left₀ (by positivity) hx_ge 2
        linarith [show (γ * (d : ℝ) / 2) ^ 2 / 2 = γ ^ 2 * (d : ℝ) ^ 2 / 8 by ring]
      rw [show -γ * ((d - 17 : ℕ) : ℝ) = -x by dsimp [x]; ring, Real.exp_neg] at h1
      exact h1.trans ((inv_le_comm₀ (Real.exp_pos x) (by positivity)).mpr
        (by rw [inv_div]; exact hquad'))
    have hden_ge : 2 * η ^ (3 / 2 : ℝ) ≤ (1 - ε) ^ (3 / 2 : ℝ) := by
      have h2η : 1 - ε = 2 * η := by dsimp [η]; ring
      rw [h2η, Real.mul_rpow (by norm_num) hη_pos.le]
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hη_pos.le _)
    have hη_ratio : η ^ 2 / η ^ (3 / 2 : ℝ) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hη_pos _), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hη_pos (by linarith) (by norm_num)
    have h1m32_pos : 0 < (1 - ε) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h1m_pos _
    have hE_prod : E ^ (d - 1) ≤ (3 : ℝ) ^ 16 * η ^ 2 * (8 / (γ ^ 2 * (d : ℝ) ^ 2)) := by
      rw [hpow_split]
      exact mul_le_mul hE16 hexp_tail (pow_nonneg hE_nn _) (by positivity)
    calc
      (d : ℝ) * (1 / (1 - ε) ^ (3 / 2 : ℝ)) * E ^ (d - 1)
          ≤ (d : ℝ) * (1 / (2 * η ^ (3 / 2 : ℝ))) *
              ((3 : ℝ) ^ 16 * η ^ 2 * (8 / (γ ^ 2 * (d : ℝ) ^ 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) hden_ge) hd_pos.le)
          hE_prod (pow_nonneg hE_nn _) (by positivity)
      _ = (4 * (3 : ℝ) ^ 16 / (γ ^ 2 * (d : ℝ))) * (η ^ 2 / η ^ (3 / 2 : ℝ)) := by
        field_simp [hd_pos.ne', hγ_pos.ne', (Real.rpow_pos_of_pos hη_pos (3 / 2 : ℝ)).ne']
        ring
      _ ≤ 4 * (3 : ℝ) ^ 16 / (γ ^ 2 * (d : ℝ)) :=
        mul_le_of_le_one_right (by positivity) hη_ratio
      _ ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mp hd_big
        nlinarith
  have hsum_bound : ∫ q, (∑ i : Fin d, (1 / (1 - ε) ^ (3 / 2 : ℝ)) *
        M (childLeafSlice q.1 i) (childLeafSlice q.2 i) *
        ∏ j ∈ Finset.univ.erase i, bpSqrtRatio ε (max (-1)
          (bpBelief ε r (childLeafSlice q.1 j) - M (childLeafSlice q.1 j) (childLeafSlice q.2 j))))
      ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤ (1 / 100 : ℝ) * ξ := by
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    have heach (i : Fin d) : ∫ q, (1 / (1 - ε) ^ (3 / 2 : ℝ)) *
        M (childLeafSlice q.1 i) (childLeafSlice q.2 i) *
        ∏ j ∈ Finset.univ.erase i, bpSqrtRatio ε (max (-1)
          (bpBelief ε r (childLeafSlice q.1 j) - M (childLeafSlice q.1 j) (childLeafSlice q.2 j)))
        ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) =
        (1 / (1 - ε) ^ (3 / 2 : ℝ)) * ξ * E ^ (d - 1) := by
      rw [integral_child_mul_erase_condTrueSubtree d ε ρ r i
        (fun σ x ↦ (1 / (1 - ε) ^ (3 / 2 : ℝ)) * M σ x)
        (fun σ x ↦ bpSqrtRatio ε (max (-1) (bpBelief ε r σ - M σ x))),
        integral_const_mul, hchild_M]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * ((1 / (1 - ε) ^ (3 / 2 : ℝ)) * ξ * E ^ (d - 1)) =
        ((d : ℝ) * (1 / (1 - ε) ^ (3 / 2 : ℝ)) * E ^ (d - 1)) * ξ by ring]
    exact mul_le_mul_of_nonneg_right hfactor hξ_nn
  have hpt_general (Y : LeafVec d r → LeafVec d r → ℝ)
      (hY_mem : ∀ σ x, Y σ x ∈ Set.Icc (-1 : ℝ) 1)
      (hY_diff : ∀ σ x, |bpBelief ε r σ - Y σ x| ≤ M σ x)
      (hY_ge : ∀ σ x, max (-1) (bpBelief ε r σ - M σ x) ≤ Y σ x)
      (q : LeafVec d (r + 1) × LeafVec d (r + 1)) :
      |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (Y (childLeafSlice q.1 i) (childLeafSlice q.2 i)))| ≤
        ∑ i : Fin d, (1 / (1 - ε) ^ (3 / 2 : ℝ)) *
          M (childLeafSlice q.1 i) (childLeafSlice q.2 i) *
          ∏ j ∈ Finset.univ.erase i, bpSqrtRatio ε (max (-1)
            (bpBelief ε r (childLeafSlice q.1 j) -
              M (childLeafSlice q.1 j) (childLeafSlice q.2 j))) := by
    refine (abs_prod_sub_prod_le_sum_erase (fun _ ↦ bpSqrtRatio_nonneg _ _)
      (fun _ ↦ bpSqrtRatio_nonneg _ _)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hlip := (abs_bpSqrtRatio_sub_le_large hε₀ hε.2 (bpBelief_mem_Icc hε_icc r _)
      (hY_mem (childLeafSlice q.1 i) (childLeafSlice q.2 i))).trans
      (mul_le_mul_of_nonneg_left (hY_diff _ _) (by positivity))
    refine mul_le_mul hlip (Finset.prod_le_prod₀
      (fun _ _ ↦ le_max_of_le_left (bpSqrtRatio_nonneg _ _)) fun j _ ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left (bpSqrtRatio_nonneg _ _))
      (mul_nonneg (by positivity) (hM_bdd _ _).1)
    have hX := bpBelief_mem_Icc hε_icc r (childLeafSlice q.1 j)
    have hM := hM_bdd (childLeafSlice q.1 j) (childLeafSlice q.2 j)
    have hlo_mem : max (-1) (bpBelief ε r (childLeafSlice q.1 j) -
        M (childLeafSlice q.1 j) (childLeafSlice q.2 j)) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hX.2, hM.1])⟩
    exact max_le
      (antitoneOn_bpSqrtRatio hε₀.le (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 hlo_mem)
        (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 hX) (max_le hX.1 (by linarith [hM.1])))
      (antitoneOn_bpSqrtRatio hε₀.le (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 hlo_mem)
        (mem_bpSqrtRatio_dom_Icc hε₀.le hε.2 (hY_mem _ _)) (hY_ge _ _))
  refine ⟨(integral_mono .of_finite .of_finite (hpt_general
      (fun σ x ↦ max (-1) (bpBelief ε r σ - M σ x))
      (fun σ x ↦ ⟨le_max_left _ _, max_le (by norm_num)
        (by linarith [(bpBelief_mem_Icc hε_icc r σ).2, (hM_bdd σ x).1])⟩)
      (fun σ x ↦ by
        have hle : max (-1) (bpBelief ε r σ - M σ x) ≤ bpBelief ε r σ :=
          max_le (bpBelief_mem_Icc hε_icc r σ).1 (by linarith [(hM_bdd σ x).1])
        have hge : bpBelief ε r σ - M σ x ≤ max (-1) (bpBelief ε r σ - M σ x) := le_max_right _ _
        exact abs_le.mpr ⟨by linarith [(hM_bdd σ x).1], by linarith⟩)
      (fun _ _ ↦ le_rfl))).trans hsum_bound,
    (integral_mono .of_finite .of_finite (hpt_general
      (fun σ x ↦ min 1 (bpBelief ε r σ + M σ x))
      (fun σ x ↦ ⟨le_min (by norm_num) (by linarith [(bpBelief_mem_Icc hε_icc r σ).1,
          (hM_bdd σ x).1]), min_le_left _ _⟩)
      (fun σ x ↦ by
        have hge : bpBelief ε r σ ≤ min 1 (bpBelief ε r σ + M σ x) :=
          le_min (bpBelief_mem_Icc hε_icc r σ).2 (by linarith [(hM_bdd σ x).1])
        have hle : min 1 (bpBelief ε r σ + M σ x) ≤ bpBelief ε r σ + M σ x := min_le_right _ _
        exact abs_le.mpr ⟨by linarith, by linarith [(hM_bdd σ x).1]⟩)
      (fun σ x ↦ max_le (le_min (by norm_num)
        (by linarith [(bpBelief_mem_Icc hε_icc r σ).1, (hM_bdd σ x).1]))
        (le_min (by linarith [(bpBelief_mem_Icc hε_icc r σ).2, (hM_bdd σ x).1])
          (by linarith [(hM_bdd σ x).1]))))).trans hsum_bound⟩

/-! ### 3. Truncated worst-case bracketing and uniform large-`ε` contraction -/

/-- Deterministic truncated worst-case bracketing for `bpSqrtRatio` products on `[-1, 1]` for all
`0 ≤ ε < 1` under coordinatewise error bounds `|z i - x i| ≤ m i`. -/
theorem abs_prod_bpSqrtRatio_sub_le_extremal_trunc {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {x z m : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (hz : ∀ i, |z i - x i| ≤ m i) :
    |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (truncLow (x i) (z i)))| ≤
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (max (-1) (x i - m i)))| ∧
      |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (truncHigh (x i) (z i)))| ≤
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (min 1 (x i + m i)))| := by
  have hanti := antitoneOn_bpSqrtRatio hε₀
  have hdom {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) := mem_bpSqrtRatio_dom_Icc hε₀ hε₁ ht
  have hz_abs (i : ι) : |x i - z i| ≤ m i := by rw [abs_sub_comm]; exact hz i
  have hprod_le {a b : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1)
      (hb : ∀ i, b i ∈ Set.Icc (-1 : ℝ) 1) (hle : ∀ i, a i ≤ b i) :
      ∏ i, bpSqrtRatio ε (b i) ≤ ∏ i, bpSqrtRatio ε (a i) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ bpSqrtRatio_nonneg _ _) fun i _ ↦
      hanti (hdom (ha i)) (hdom (hb i)) (hle i)
  have hlo1 := hprod_le (fun i ↦ truncLow_mem_Icc (hx i)) hx fun i ↦
    (truncLow_def (x i) (z i)).symm ▸ max_le (hx i).1 (sub_le_self _ (abs_nonneg _))
  have hlo2 := hprod_le
    (fun i ↦ ⟨le_max_left _ _, max_le (by norm_num) (by linarith [(hx i).2, hm i])⟩)
    (fun i ↦ truncLow_mem_Icc (hx i))
    fun i ↦ (truncLow_def (x i) (z i)).symm ▸ max_le_max le_rfl (sub_le_sub_left (hz_abs i) (x i))
  have hhi1 := hprod_le (fun i ↦ truncHigh_mem_Icc (hx i))
    (fun i ↦ ⟨le_min (by norm_num) (by linarith [(hx i).1, hm i]), min_le_left _ _⟩)
    fun i ↦ (truncHigh_def (x i) (z i)).symm ▸ min_le_min le_rfl (add_le_add le_rfl (hz_abs i))
  have hhi2 := hprod_le hx (fun i ↦ truncHigh_mem_Icc (hx i)) fun i ↦
    (truncHigh_def (x i) (z i)).symm ▸ le_min (hx i).2 (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo1), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hlo1.trans hlo2))]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hhi2), abs_of_nonneg (sub_nonneg.mpr (hhi1.trans hhi2))]
    linarith

/-- Uniform large-`ε` inductive contraction for truncated extremal BP product deviations. -/
theorem lem_contract_unif_large {ε_star : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ (d r : ℕ) (ε ρ : ℝ), ε ∈ Set.Ico ε_star 1 → C < ε ^ 2 * (d : ℝ) →
      expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) ≤
        (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) →
      (∫ p, advMax (fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice p.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncLow (bpBelief ε r (childLeafSlice p.1 i))
              (bpBelief ε r (childLeafSlice τ' i))))|) p.1 p.2
          ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
        (1 / 100 : ℝ) *
          expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) ∧
      (∫ p, advMax (fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice p.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε r (childLeafSlice p.1 i))
              (bpBelief ε r (childLeafSlice τ' i))))|) p.1 p.2
          ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
        (1 / 100 : ℝ) *
          expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) := by
  obtain ⟨C, hC_pos, hbase⟩ := bpSqrtRatio_prod_contract_large_of_child_bound hεs
  refine ⟨C, hC_pos, fun d r ε ρ hε hd hξ ↦ ?_⟩
  have hε₀ : 0 < ε := lt_of_lt_of_le hεs.1 hε.1
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε.2.le⟩
  let M : LeafVec d r → LeafVec d r → ℝ :=
    fun σ x ↦ advMax (fun τ' ↦ |bpBelief ε r σ - bpBelief ε r τ'|) σ x
  have hM_bdd (σ x : LeafVec d r) : M σ x ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨advMax_nonneg fun _ _ ↦ abs_nonneg _,
      advMax_le fun τ' _ ↦ abs_bpBelief_sub_le_two hε_icc r σ τ'⟩
  have hM_flip (σ x : LeafVec d r) : M (flipConfig σ) x = M σ x := by
    dsimp [M]; rw [show (fun τ' : LeafVec d r ↦ |bpBelief ε r (flipConfig σ) - bpBelief ε r τ'|) =
        fun τ' ↦ |bpBelief ε r σ - bpBelief ε r (flipConfig τ')| from funext fun τ' ↦ by
      simpa [flipConfig_flipConfig] using abs_bpBelief_flip_inv d r ε σ (flipConfig τ')]
    exact advMax_flipConfig (fun τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) σ x
  have hξ_eq : ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) =
      expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) :=
    (expectedAdvMax_eq_condTrue_of_flip d ε ρ r (f := fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)
      (abs_bpBelief_flip_inv d r ε)).symm
  rw [← hξ_eq] at hξ
  have hcontr := hbase d r ε ρ hε hd M hM_bdd hM_flip hξ
  rw [hξ_eq] at hcontr
  have hex (p : LeafVec d (r + 1) × LeafVec d (r + 1)) (τ' : LeafVec d (r + 1))
      (hadm : SemirandomAdmissible p.1 p.2 τ') :=
    abs_prod_bpSqrtRatio_sub_le_extremal_trunc hε₀.le hε.2
      (x := fun i ↦ bpBelief ε r (childLeafSlice p.1 i))
      (z := fun i ↦ bpBelief ε r (childLeafSlice τ' i))
      (m := fun i ↦ M (childLeafSlice p.1 i) (childLeafSlice p.2 i))
      (fun i ↦ bpBelief_mem_Icc hε_icc r _) (fun i ↦ (hM_bdd _ _).1) fun i ↦ by
        rw [abs_sub_comm]
        exact le_advMax (f := fun w ↦ |bpBelief ε r (childLeafSlice p.1 i) - bpBelief ε r w|)
          (semirandomAdmissible_childLeafSlice hadm i)
  exact ⟨(integral_mono .of_finite .of_finite fun p ↦ advMax_le fun _ h ↦ (hex p _ h).1).trans
    hcontr.1, (integral_mono .of_finite .of_finite fun p ↦
      advMax_le fun _ h ↦ (hex p _ h).2).trans hcontr.2⟩

/-- Subtree conditional form of `lem_contract_unif_large` at depth `s + (r + 1)` and vertex
`u : Fin s → Fin d`. -/
theorem lem_contract_unif_large_subtree {ε_star : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ (d s r : ℕ) (u : Fin s → Fin d) (ε ρ : ℝ),
      ε ∈ Set.Ico ε_star 1 → C < ε ^ 2 * (d : ℝ) →
      expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) ≤
        (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) →
      (expectedAdvMaxSubtreeCondTrue d ε ρ s (r + 1) u (fun σ τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncLow (bpBelief ε r (childLeafSlice σ i))
              (bpBelief ε r (childLeafSlice τ' i))))|) ≤
        (1 / 100 : ℝ) *
          expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) ∧
      (expectedAdvMaxSubtreeCondTrue d ε ρ s (r + 1) u (fun σ τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε r (childLeafSlice σ i))
              (bpBelief ε r (childLeafSlice τ' i))))|) ≤
        (1 / 100 : ℝ) *
          expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) := by
  obtain ⟨C, hC_pos, hunif⟩ := lem_contract_unif_large hεs
  refine ⟨C, hC_pos, fun d s r u ε ρ hε hd hξ ↦ ?_⟩
  rw [expectedAdvMaxSubtreeCondTrue_eq_condTrue, expectedAdvMaxSubtreeCondTrue_eq_condTrue]
  exact hunif d r ε ρ hε hd hξ

/-- Source-errata counterexample (`\label{lem:contract-unif-large}`, `main.tex:1433-1438`):
for `r = 0`, any `1 ≤ d`, `ε ∈ (0, 1)`, and `ρ ∈ (0, 1]`, the truncated upper-envelope deviation
satisfies `ξ' = 0` conditioned on `σ_{ui} = +1` (since `X_{ui,0} = +1` a.s. implies
`truncHigh 1 Z = 1`), while the depth-`1` product deviation under `σ_u = +1` is strictly positive.
Consequently, the literal truncated-`Y'` version of `\label{lem:contract-unif-large}` is false
for every `ε_star ∈ (0, 1)` and every `C > 0` (including at `ρ = ε / 4`). -/
theorem errata_lem_contract_unif_large_truncHigh :
    (∀ (d : ℕ) (ε ρ : ℝ), 1 ≤ d → ε ∈ Set.Ioo (0 : ℝ) 1 → ρ ∈ Set.Ioc (0 : ℝ) 1 →
      (∫ p, advMax (fun τ' ↦ |truncHigh (bpBelief ε 0 p.1) (bpBelief ε 0 τ') -
          bpBelief ε 0 p.1|) p.1 p.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ 0) = 0) ∧
      (0 < ∫ p, advMax (fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε 0 (childLeafSlice p.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε 0 (childLeafSlice p.1 i))
              (bpBelief ε 0 (childLeafSlice τ' i))))|) p.1 p.2
          ∂(condTrueSubtreeCoinsMeasure d ε ρ 1))) ∧
    (∀ ε_star ∈ Set.Ioo (0 : ℝ) 1, ¬ ∃ C > 0, ∀ (d r : ℕ) (ε ρ : ℝ),
      ε ∈ Set.Ioo ε_star 1 → C < ε ^ 2 * (d : ℝ) → ρ = ε / 4 →
      (∫ p, advMax (fun τ' ↦ |truncHigh (bpBelief ε r p.1) (bpBelief ε r τ') -
          bpBelief ε r p.1|) p.1 p.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) ≤
        (1 - ε) * largeEpsNu ε ε_star / (d : ℝ)) →
      (∫ p, advMax (fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice p.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε r (childLeafSlice p.1 i))
              (bpBelief ε r (childLeafSlice τ' i))))|) p.1 p.2
          ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
        (1 / 100 : ℝ) *
          ∫ p, advMax (fun τ' ↦ |truncHigh (bpBelief ε r p.1) (bpBelief ε r τ') -
            bpBelief ε r p.1|) p.1 p.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r))) := by
  have hmain (d : ℕ) (ε ρ : ℝ) (hd : 1 ≤ d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
      (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
      (∫ p, advMax (fun τ' ↦ |truncHigh (bpBelief ε 0 p.1) (bpBelief ε 0 τ') -
          bpBelief ε 0 p.1|) p.1 p.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ 0) = 0) ∧
      (0 < ∫ p, advMax (fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε 0 (childLeafSlice p.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε 0 (childLeafSlice p.1 i))
              (bpBelief ε 0 (childLeafSlice τ' i))))|) p.1 p.2
          ∂(condTrueSubtreeCoinsMeasure d ε ρ 1)) := by
    refine ⟨?_, ?_⟩
    · rw [condTrueSubtreeCoinsMeasure_def, PMF.integral_eq_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [PMF.prod_apply, leafBroadcastCondPMF_zero, PMF.pure_apply]
      by_cases hp : p.1 = fun _ ↦ true
      · have hbel : bpBelief ε 0 p.1 = 1 := by
          rw [hp, bpBelief_def, bpFromLeaves_zero]; simp
        have hzero : advMax (fun τ' ↦ |truncHigh (bpBelief ε 0 p.1) (bpBelief ε 0 τ') -
            bpBelief ε 0 p.1|) p.1 p.2 = 0 := by
          refine le_antisymm (advMax_le fun τ' _ ↦ ?_) (advMax_nonneg fun _ _ ↦ abs_nonneg _)
          rw [hbel, truncHigh_def, min_eq_left (by linarith [abs_nonneg (1 - bpBelief ε 0 τ')]),
            sub_self, abs_zero]
        rw [hzero, smul_zero]
      · simp [hp]
    · rw [condTrueSubtreeCoinsMeasure_def, PMF.integral_eq_sum]
      let σ₀ : LeafVec d 1 := fun _ ↦ false
      let x₀ : LeafVec d 1 := fun _ ↦ true
      let τ₀ : LeafVec d 1 := fun _ ↦ true
      let p₀ : LeafVec d 1 × LeafVec d 1 := (σ₀, x₀)
      have hterm_nn (p : LeafVec d 1 × LeafVec d 1) :
          0 ≤ (((leafBroadcastCondPMF (Fin d) ε 1 true).prod (coinFlipPMF d 1 ρ)) p).toReal •
            advMax (fun τ' ↦
              |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε 0 (childLeafSlice p.1 i))) -
                (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε 0 (childLeafSlice p.1 i))
                  (bpBelief ε 0 (childLeafSlice τ' i))))|) p.1 p.2 :=
        smul_nonneg ENNReal.toReal_nonneg (advMax_nonneg fun _ _ ↦ abs_nonneg _)
      have hw_pos : 0 < (((leafBroadcastCondPMF (Fin d) ε 1 true).prod
          (coinFlipPMF d 1 ρ)) p₀).toReal := by
        rw [PMF.prod_apply, ENNReal.toReal_mul]
        have h1 : 0 < (leafBroadcastCondPMF (Fin d) ε 1 true σ₀).toReal :=
          ENNReal.toReal_pos
            (leafBroadcastCondPMF_succ_ne_zero (Fin d) ⟨by linarith [hε.1], hε.2⟩ 0 true σ₀)
            (PMF.apply_ne_top _ _)
        have h2 : 0 < (coinFlipPMF d 1 ρ x₀).toReal := by
          rw [coinFlipPMF_apply, ENNReal.toReal_prod]
          refine Finset.prod_pos fun v _ ↦ ?_
          rw [show x₀ v = true from rfl, toReal_coinFlipBitPMF_true ⟨hρ.1.le, hρ.2⟩]
          exact hρ.1
        exact mul_pos h1 h2
      have hval_pos : 0 < advMax (fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε 0 (childLeafSlice σ₀ i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε 0 (childLeafSlice σ₀ i))
              (bpBelief ε 0 (childLeafSlice τ' i))))|) σ₀ x₀ := by
        have hadm : SemirandomAdmissible σ₀ x₀ τ₀ :=
          (semirandomAdmissible_iff σ₀ x₀ τ₀).mpr fun v hv ↦ by simp [x₀] at hv
        have hlt : (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε 0 (childLeafSlice σ₀ i))
              (bpBelief ε 0 (childLeafSlice τ₀ i)))) <
            ∏ i : Fin d, bpSqrtRatio ε (bpBelief ε 0 (childLeafSlice σ₀ i)) := by
          have hσ (i : Fin d) : bpBelief ε 0 (childLeafSlice σ₀ i) = -1 := by
            rw [bpBelief_def, bpFromLeaves_zero]; simp [σ₀]
          have hτ (i : Fin d) : bpBelief ε 0 (childLeafSlice τ₀ i) = 1 := by
            rw [bpBelief_def, bpFromLeaves_zero]; simp [τ₀]
          have htr (i : Fin d) : truncHigh (bpBelief ε 0 (childLeafSlice σ₀ i))
              (bpBelief ε 0 (childLeafSlice τ₀ i)) = 1 := by
            rw [hσ i, hτ i, truncHigh_def]; norm_num
          simp_rw [htr, hσ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine pow_lt_pow_left₀ ?_ (bpSqrtRatio_nonneg ε 1) (by omega)
          rw [bpSqrtRatio_def, bpSqrtRatio_def]
          refine Real.sqrt_lt_sqrt (div_nonneg (by linarith [hε.2]) (by linarith [hε.1])) ?_
          rw [div_lt_div_iff₀ (by linarith [hε.1]) (by linarith [hε.2])]
          nlinarith [hε.1]
        exact (abs_pos.mpr (sub_ne_zero.mpr hlt.ne')).trans_le (le_advMax (f := fun τ' ↦
          |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε 0 (childLeafSlice σ₀ i))) -
            (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε 0 (childLeafSlice σ₀ i))
              (bpBelief ε 0 (childLeafSlice τ' i))))|) hadm)
      exact (smul_pos hw_pos hval_pos).trans_le
        (Finset.single_le_sum (fun p _ ↦ hterm_nn p) (Finset.mem_univ p₀))
  refine ⟨hmain, fun ε_star hεs ⟨C, hC, h⟩ ↦ ?_⟩
  let ε : ℝ := (ε_star + 1) / 2
  let ρ : ℝ := ε / 4
  let d : ℕ := Nat.floor (C / ε ^ 2) + 1
  have hε_ioo : ε ∈ Set.Ioo ε_star 1 := ⟨by dsimp [ε]; linarith [hεs.2],
    by dsimp [ε]; linarith [hεs.2]⟩
  have hε_01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hεs.1 hε_ioo.1, hε_ioo.2⟩
  have hρ_ioc : ρ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith [hε_01.1],
    by dsimp [ρ]; linarith [hε_01.2]⟩
  have hd_ge1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hCd : C < ε ^ 2 * (d : ℝ) := by
    have hfl : C / ε ^ 2 < (d : ℝ) := by
      simpa [d, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (C / ε ^ 2)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_01.1
    have := (div_lt_iff₀ hε2).mp hfl
    linarith
  obtain ⟨hξ0, hlhs_pos⟩ := hmain d ε ρ hd_ge1 hε_01 hρ_ioc
  have hξ_le : ∫ p, advMax (fun τ' ↦ |truncHigh (bpBelief ε 0 p.1) (bpBelief ε 0 τ') -
        bpBelief ε 0 p.1|) p.1 p.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ 0) ≤
      (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) := by
    rw [hξ0]
    exact div_nonneg (mul_nonneg (by linarith [hε_01.2])
      (largeEpsNu_pos hεs.1 hε_01.2).le) (Nat.cast_nonneg d)
  have hcontra := h d 0 ε ρ hε_ioo hCd rfl hξ_le
  rw [hξ0, mul_zero] at hcontra
  linarith

/-! ### 4. Large-`ε` semirandom contraction (`lem:contract-large`) -/

private lemma pmf_pi_toMeasure_eq_measure_pi {ι α : Type*} [Fintype ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : ι → PMF α) :
    (PMF.pi p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ f .of_discrete, PMF.pi_apply,
    show ({f} : Set (ι → α)) = Set.univ.pi (fun i ↦ {f i}) from by ext g; simp [funext_iff],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (PMF.toMeasure_apply_singleton _ (f i) .of_discrete).symm

private def finOneFunEquiv (d : ℕ) : (Fin 1 → Fin d) ≃ Fin d where
  toFun v := v 0; invFun i _ := i
  left_inv v := funext fun j ↦ (congrArg v (Fin.eq_zero j)).symm; right_inv _ := rfl

private lemma leafBroadcastCondMeasure_one_eq_pi (d : ℕ) (ε : ℝ) :
    leafBroadcastCondMeasure (Fin d) ε 1 true =
      Measure.pi (fun _ : Fin 1 → Fin d ↦ (edgeStepPMF ε true).toMeasure) := by
  rw [leafBroadcastCondMeasure_def, ← pmf_pi_toMeasure_eq_measure_pi]
  refine congrArg PMF.toMeasure (PMF.ext fun σ ↦ ?_)
  rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_apply,
    tsum_eq_single (fun i ↦ childLeafSlice σ i)]
  · rw [show (leafConsEquiv (Fin d) Bool 0).symm (fun i ↦ childLeafSlice σ i) = σ from
      (leafConsEquiv (Fin d) Bool 0).left_inv σ]; simp only [↓reduceIte, PMF.pi_apply]
    refine Fintype.prod_equiv (finOneFunEquiv d).symm _ _ fun i ↦ ?_
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      show childLeafSlice σ i = fun _ ↦ σ (fun _ ↦ i) from
        funext fun _ ↦ congrArg σ (funext fun j ↦ by simp [Fin.eq_zero j])]
    cases h : σ (fun _ ↦ i) <;> simp [finOneFunEquiv, h, funext_iff]
  · intro f hf; rw [ite_eq_right]; exact fun hEq ↦ absurd (funext fun i ↦ funext fun w ↦ by
      simpa using (congrFun (congrArg (fun τ ↦ childLeafSlice τ i) hEq) w).symm) hf

private lemma pi_bool_indep_mean {ι : Type*} [Fintype ι] (p : PMF Bool) :
    let μ := Measure.pi (fun _ : ι ↦ p.toMeasure)
    let X : ι → (ι → Bool) → ℝ := fun i y ↦ if y i then 1 else 0
    iIndepFun X μ ∧ (∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (X i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ y ∂μ, X i y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i ∈ (Finset.univ : Finset ι), μ[X i] = (p true).toReal * (Fintype.card ι : ℝ) := by
  intro μ X
  refine ⟨(iIndepFun_pi (μ := fun _ : ι ↦ p.toMeasure) fun _ ↦ aemeasurable_id).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) fun _ ↦ measurable_of_finite _,
    fun _ _ ↦ (measurable_of_finite _).aemeasurable,
    fun i _ ↦ Filter.Eventually.of_forall fun y ↦ by by_cases hy : y i <;> simp [X, hy], ?_⟩
  have hmean (i : ι) : μ[X i] = (p true).toReal := by
    have himg := integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite
      (fun b : Bool ↦ if b then (1 : ℝ) else 0)).aestronglyMeasurable (μ := μ)
    rw [(measurePreserving_eval (fun _ : ι ↦ p.toMeasure) i).map_eq, PMF.integral_eq_sum,
      Fintype.sum_bool] at himg
    change _ = μ[X i] at himg; simpa [X] using himg.symm
  simp [hmean, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma condTrueSubtreeCoinsMeasure_bpBelief_one_le_exp {d : ℕ} (hd : 1 ≤ d) {ε ρ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ ε / 4) :
    ∫ q, advMax (fun τ' ↦ |bpBelief ε 1 q.1 - bpBelief ε 1 τ'|) q.1 q.2
        ∂(condTrueSubtreeCoinsMeasure d ε ρ 1) ≤ 8 * Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  have hP1 : (leafBroadcastCondMeasure (Fin d) ε 1 true).real
      {σ | leafSpinSum σ ≤ (4 / 5 : ℝ) * ε * (d : ℝ)} ≤ Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) := by
    obtain ⟨hindep, hX, h01, hm_eq⟩ := pi_bool_indep_mean (ι := Fin 1 → Fin d) (edgeStepPMF ε true)
    have hp := toReal_edgeStepPMF_of_mem_Icc hε_icc true true
    simp only [↓reduceIte, Fintype.card_fun, Fintype.card_fin, pow_one] at hp hm_eq
    rw [hp] at hm_eq
    let δ₁ : ℝ := ε / (5 * (1 + ε))
    have hchern := hindep.measureReal_sum_le_one_sub_mul_le_exp (δ := δ₁) hX h01
      (div_nonneg hε.1.le (by linarith [hε.1]))
    rw [hm_eq, ← leafBroadcastCondMeasure_one_eq_pi] at hchern
    have hthresh : (1 - δ₁) * (((1 + ε) / 2) * (d : ℝ)) = ((1 + 4 / 5 * ε) / 2) * (d : ℝ) := by
      dsimp [δ₁]; field_simp [(by linarith [hε.1] : (1 + ε : ℝ) ≠ 0)]; ring
    have hspin (σ : LeafVec d 1) : leafSpinSum σ =
        2 * (∑ v : Fin 1 → Fin d, (if σ v then (1 : ℝ) else 0)) - (d : ℝ) := by
      rw [leafSpinSum_def, eq_sub_iff_add_eq,
        show (d : ℝ) = ∑ _ : Fin 1 → Fin d, (1 : ℝ) by simp, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by cases σ v <;> simp; norm_num
    have hset : {σ : LeafVec d 1 | leafSpinSum σ ≤ (4 / 5 : ℝ) * ε * (d : ℝ)} = {σ |
        ∑ v : Fin 1 → Fin d, (if σ v then (1 : ℝ) else 0) ≤ (1 - δ₁) * (((1 + ε) / 2) * d)} :=
      Set.ext fun σ ↦ by
        simp only [Set.mem_ofPred_eq, hthresh, hspin σ]; constructor <;> intro h <;> linarith
    refine hset ▸ hchern.trans (Real.exp_le_exp.mpr ?_)
    rw [show -(((1 + ε) / 2) * (d : ℝ)) * δ₁ ^ 2 / 2 = -(ε ^ 2 * (d : ℝ)) / (200 * ((1 + ε) / 2))
      from by dsimp [δ₁]; field_simp [(by linarith [hε.1] : (1 + ε : ℝ) ≠ 0)]; ring,
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith [hε.1]) (by linarith [hε.2])
  have hP2 : (coinFlipMeasure d 1 ρ).real {x : LeafVec d 1 |
      (3 / 10 : ℝ) * ε * (d : ℝ) ≤ ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)} ≤
      Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) := by
    have hε_pos : 0 < ε := hε.1
    rcases hρ₀.eq_or_lt with rfl | hρ_pos
    · suffices hzero : coinFlipMeasure d 1 0 {x : LeafVec d 1 | (3 / 10 : ℝ) * ε * (d : ℝ) ≤
          ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)} = 0 by
        rw [measureReal_def, hzero, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
      rw [coinFlipMeasure_def, PMF.toMeasure_apply_fintype]
      refine Finset.sum_eq_zero fun x _ ↦ Set.indicator_apply_eq_zero.mpr fun hx ↦ ?_
      obtain ⟨v, hv⟩ : ∃ v : Fin 1 → Fin d, x v = true := by
        by_contra hall; push Not at hall
        rw [Set.mem_ofPred_eq, Finset.sum_eq_zero fun v _ ↦ by simp [hall v]] at hx
        nlinarith [hε.1]
      exact (coinFlipPMF_apply d 1 0 x).symm ▸
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    obtain ⟨hindep, hX, h01, hm_eq⟩ := pi_bool_indep_mean (ι := Fin 1 → Fin d) (coinFlipBitPMF ρ)
    rw [toReal_coinFlipBitPMF_true ⟨hρ_pos.le, by linarith [hε.2]⟩] at hm_eq
    simp only [Fintype.card_fun, Fintype.card_fin, pow_one] at hm_eq
    let m : ℝ := ρ * (d : ℝ); let T : ℝ := (3 / 10 : ℝ) * ε * (d : ℝ); let δ₂ : ℝ := T / m - 1
    have hm_pos : 0 < m := mul_pos hρ_pos hd_pos
    have hT_pos : 0 < T := by dsimp [T]; positivity
    have hchern := hindep.measureReal_sum_ge_one_add_mul_le_exp (δ := δ₂) hX h01
      (by dsimp [δ₂, T, m]; rw [sub_nonneg, le_div_iff₀ hm_pos]; nlinarith [hε.1])
    rw [hm_eq, ← pmf_pi_toMeasure_eq_measure_pi, ← coinFlipPMF_def, ← coinFlipMeasure_def,
      show (1 + δ₂) * (ρ * (d : ℝ)) = (3 / 10 : ℝ) * ε * (d : ℝ) by
        dsimp [δ₂, T, m]; field_simp [hm_pos.ne']; ring] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have htop : -m * (T / m - 1) ^ 2 = -((T - m) ^ 2 / m) := by field_simp [hm_pos.ne']
    have hbot : 2 + 2 * (T / m - 1) / 3 = ((4 / 3 : ℝ) * m + (2 / 3 : ℝ) * T) / m := by
      field_simp [hm_pos.ne']; ring
    rw [show -(ρ * (d : ℝ)) * δ₂ ^ 2 / (2 + 2 * δ₂ / 3) =
        -((T - m) ^ 2 / ((4 / 3 : ℝ) * m + (2 / 3 : ℝ) * T)) by
      change -m * (T / m - 1) ^ 2 / (2 + 2 * (T / m - 1) / 3) = _
      rw [htop, hbot, neg_div, div_div_div_cancel_right₀ hm_pos.ne'], neg_div, neg_le_neg_iff]
    exact ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      (by nlinarith [show ε ^ 2 ≤ ε by nlinarith [hε.1, hε.2]] : ε ^ 2 * d * (8 / 15 * ε * d) ≤
        ((1 / 20 : ℝ) * ε * d) ^ 2 * 220)).trans
      (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) (by dsimp [T, m]; nlinarith) 2)
        (by positivity) (by dsimp [T, m]; nlinarith))
  have hgood (σ x τ' : LeafVec d 1) (hadm : SemirandomAdmissible σ x τ')
      (hσ : (4 / 5 : ℝ) * ε * (d : ℝ) < leafSpinSum σ)
      (hx : (∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)) < (3 / 10 : ℝ) * ε * (d : ℝ)) :
      |bpBelief ε 1 σ - bpBelief ε 1 τ'| ≤ 4 * Real.exp (-(ε ^ 2 * (d : ℝ)) / 10) := by
    have hdiff : leafSpinSum σ - leafSpinSum τ' ≤
        2 * ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0) := by
      rw [leafSpinSum_def, leafSpinSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      cases hxv : x v
      · rw [(semirandomAdmissible_iff σ x τ').mp hadm v hxv, sub_self]; simp
      · simp only [↓reduceIte, mul_one]
        linarith [abs_le.mp (abs_isingSpin (σ v)).le, abs_le.mp (abs_isingSpin (τ' v)).le]
    let r : ℝ := (1 - ε) / (1 + ε)
    have hr_pos : 0 < r := div_pos (by linarith [hε.2]) (by linarith [hε.1])
    have hr_le : r ≤ Real.exp (-ε) := ((div_le_iff₀ (by linarith [hε.1])).mpr (show 1 - ε ≤
      (1 - ε) * (1 + ε) by nlinarith [hε.1, hε.2])).trans (by linarith [Real.add_one_le_exp (-ε)])
    have hsqrt_bd {S : ℝ} (hS : (1 / 5 : ℝ) * ε * (d : ℝ) ≤ S) :
        Real.sqrt (r ^ S) ≤ Real.exp (-(ε ^ 2 * (d : ℝ)) / 10) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]
      exact (Real.rpow_le_rpow_of_exponent_ge hr_pos ((div_le_one (by linarith [hε.1])).mpr
        (by linarith [hε.1])) (by linarith : (1 / 10 : ℝ) * ε * d ≤ _)).trans
        ((Real.rpow_le_rpow hr_pos.le hr_le (by positivity [hε.1.le])).trans_eq
          (by rw [← Real.exp_mul]; congr 1; ring))
    have hbp1 (υ : LeafVec d 1) : bpBelief ε 1 υ = 2 / (1 + r ^ leafSpinSum υ) - 1 := by
      rw [bpBelief_def, bpFromLeaves_succ,
        show (fun i : Fin d ↦ bpFromLeaves ε 0 (childLeafSlice (fun v ↦ isingSpin (υ v)) i)) =
          fun i ↦ isingSpin (υ (fun _ ↦ i)) from funext fun i ↦ congrArg (fun b ↦ isingSpin (υ b))
            (funext fun j ↦ by simp [Fin.eq_zero j]),
        bpStep_eq_two_div_one_add_prod_sub_one fun i ↦ by
          rw [abs_mul, abs_isingSpin, mul_one, abs_of_pos hε.1]; exact hε.2]
      have hfac (i : Fin d) : (1 - ε * isingSpin (υ (fun _ ↦ i))) /
          (1 + ε * isingSpin (υ (fun _ ↦ i))) = r ^ isingSpin (υ (fun _ ↦ i)) := by
        cases h : υ (fun _ ↦ i) <;> simp [r, Real.rpow_neg_one, inv_div, ← sub_eq_add_neg]
      have hsum : leafSpinSum υ = ∑ i : Fin d, isingSpin (υ (fun _ ↦ i)) :=
        Fintype.sum_equiv (finOneFunEquiv d) _ _ fun v ↦
          congrArg (fun b ↦ isingSpin (υ b))
            (funext fun j ↦ by simp [finOneFunEquiv, Fin.eq_zero j])
      simp_rw [hfac, ← Real.rpow_sum_of_pos hr_pos, ← hsum]
    rw [hbp1 σ, hbp1 τ']
    have ha := hsqrt_bd (by nlinarith [hε.1] : (1 / 5 : ℝ) * ε * (d : ℝ) ≤ leafSpinSum σ)
    have hb := hsqrt_bd (by linarith : (1 / 5 : ℝ) * ε * (d : ℝ) ≤ leafSpinSum τ')
    have hdiff_s : |Real.sqrt (r ^ leafSpinSum σ) - Real.sqrt (r ^ leafSpinSum τ')| ≤
        Real.exp (-(ε ^ 2 * (d : ℝ)) / 10) := abs_sub_le_iff.mpr
      ⟨by linarith [Real.sqrt_nonneg (r ^ leafSpinSum τ')],
        by linarith [Real.sqrt_nonneg (r ^ leafSpinSum σ)]⟩
    linarith [abs_two_div_one_add_sub_le_sqrt (Real.rpow_nonneg hr_pos.le (leafSpinSum σ))
      (Real.rpow_nonneg hr_pos.le (leafSpinSum τ'))]
  let B₁ : Set (LeafVec d 1) := {σ | leafSpinSum σ ≤ (4 / 5 : ℝ) * ε * (d : ℝ)}
  let B₂ : Set (LeafVec d 1) :=
    {x | (3 / 10 : ℝ) * ε * (d : ℝ) ≤ ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)}
  have hpt (q : LeafVec d 1 × LeafVec d 1) :
      advMax (fun τ' ↦ |bpBelief ε 1 q.1 - bpBelief ε 1 τ'|) q.1 q.2 ≤
        4 * Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) + B₁.indicator (fun _ ↦ (2 : ℝ)) q.1 +
          B₂.indicator (fun _ ↦ (2 : ℝ)) q.2 := by
    have hle2 : advMax (fun τ' ↦ |bpBelief ε 1 q.1 - bpBelief ε 1 τ'|) q.1 q.2 ≤ 2 :=
      advMax_le fun τ' _ ↦ abs_bpBelief_sub_le_two hε_icc 1 q.1 τ'
    have hexp_nn : 0 ≤ 4 * Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) := by positivity
    have hnn (S : Set (LeafVec d 1)) (v) : 0 ≤ S.indicator (fun _ ↦ (2 : ℝ)) v :=
      Set.indicator_nonneg (fun _ _ ↦ two_pos.le) v
    by_cases h1 : q.1 ∈ B₁
    · linarith [Set.indicator_of_mem h1 (fun _ ↦ (2 : ℝ)), hnn B₂ q.2]
    · by_cases h2 : q.2 ∈ B₂
      · linarith [Set.indicator_of_mem h2 (fun _ ↦ (2 : ℝ)), hnn B₁ q.1]
      · have hg := advMax_le fun τ' hadm ↦ hgood q.1 q.2 τ' hadm
          (by simpa [B₁] using h1) (by simpa [B₂] using h2)
        have hεd_nn : 0 ≤ ε ^ 2 * (d : ℝ) := by positivity
        linarith [Set.indicator_of_notMem h1 (fun _ ↦ (2 : ℝ)),
          Set.indicator_of_notMem h2 (fun _ ↦ (2 : ℝ)), Real.exp_le_exp.mpr
            (show -(ε ^ 2 * (d : ℝ)) / 10 ≤ -(ε ^ 2 * (d : ℝ)) / 220 by linarith)]
  have hint := integral_mono .of_finite .of_finite hpt (μ := condTrueSubtreeCoinsMeasure d ε ρ 1)
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
    probReal_univ, one_smul, integral_fst_condTrueSubtreeCoinsMeasure,
    integral_snd_condTrueSubtreeCoinsMeasure, integral_indicator_const _ .of_discrete,
    integral_indicator_const _ .of_discrete, smul_eq_mul, smul_eq_mul] at hint
  linarith

private lemma threshold_pow_half_le_delta {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : max 0 (2 * Real.log (1 / δ)) ≤ (k : ℝ)) : (1 / 2 : ℝ) ^ k ≤ δ := by
  rcases le_or_gt 1 δ with h1δ | hδ1
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans h1δ
  · rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k), ← Real.exp_log hδ,
      Real.exp_le_exp, Real.log_pow, one_div, Real.log_inv]
    have hk' := (le_max_right (0 : ℝ) _).trans hk; rw [one_div, Real.log_inv] at hk'
    nlinarith [Real.log_neg hδ hδ1, Real.log_two_gt_d9]

/-- Large-`ε` semirandom contraction: for any `ε_star ∈ (0, 1)`, there exists `C > 0` such that
whenever `ε ∈ [ε_star, 1)`, `-C * log (1 - ε) < ε ^ 2 * d`, `0 ≤ ρ ≤ ε / 4`, and `0 < δ`,
for all `t ≥ t_0` with `t_0 ≤ max 0 (2 * log (1 / δ) + 4)`, the expected adversarial BP error
is at most `δ`. -/
theorem lem_contract_large {ε_star : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ (d : ℕ) (ε ρ δ : ℝ), ε ∈ Set.Ico ε_star 1 →
      -C * Real.log (1 - ε) < ε ^ 2 * (d : ℝ) → 0 ≤ ρ → ρ ≤ ε / 4 → 0 < δ →
      ∃ t_0 : ℕ, (t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) ∧
        ∀ t ≥ t_0,
          expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤ δ := by
  obtain ⟨C_unif, hC_unif_pos, hunif⟩ := lem_contract_unif_large hεs
  let L_star : ℝ := -Real.log (1 - ε_star)
  have hL_star_pos : 0 < L_star := by
    dsimp [L_star]
    linarith [Real.log_neg (by linarith [hεs.2] : 0 < 1 - ε_star)
      (by linarith [hεs.1] : 1 - ε_star < 1)]
  let C : ℝ := max 5280 (max (C_unif / L_star) ((10560 / ε_star ^ 2) ^ 2 / L_star))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5280) (le_max_left _ _)
  refine ⟨C, hC_pos, fun d ε ρ δ hε hd hρ₀ hρ₁ hδ ↦ ?_⟩
  have hε₀ : 0 < ε := lt_of_lt_of_le hεs.1 hε.1
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε.2.le⟩
  have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
  rcases le_or_gt 2 δ with hδ2 | hδ2
  · exact ⟨0, by simp, fun t _ ↦ expectedAdvMax_def _ _ _ _ _ ▸ (integral_mono .of_finite
      .of_finite (g := fun _ ↦ δ) fun p ↦ advMax_le fun τ' _ ↦
        (abs_bpBelief_sub_le_two hε_icc t p.2.1 τ').trans hδ2).trans (by simp [probReal_univ])⟩
  have hlog_ge : L_star ≤ -Real.log (1 - ε) := by
    dsimp [L_star]
    linarith [Real.log_le_log h1m_pos (by linarith [hε.1] : 1 - ε ≤ 1 - ε_star)]
  have hneg_log_pos : 0 < -Real.log (1 - ε) := lt_of_lt_of_le hL_star_pos hlog_ge
  have hCL_lt : C * L_star < ε ^ 2 * (d : ℝ) := by
    have h1 : C * L_star ≤ C * (-Real.log (1 - ε)) := mul_le_mul_of_nonneg_left hlog_ge hC_pos.le
    linarith
  have hd_unif : C_unif < ε ^ 2 * (d : ℝ) := by
    have h1 : C_unif / L_star ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : C_unif ≤ C * L_star := (div_le_iff₀ hL_star_pos).mp h1
    linarith
  have hd_sq_lt : (10560 / ε_star ^ 2) ^ 2 < (d : ℝ) := by
    have h1 : (10560 / ε_star ^ 2) ^ 2 / L_star ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (10560 / ε_star ^ 2) ^ 2 ≤ C * L_star := (div_le_iff₀ hL_star_pos).mp h1
    have hε_sq_lt1 : ε ^ 2 < 1 := by nlinarith [hε₀, hε.2]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith [sq_pos_of_pos hε₀]
    nlinarith
  have hεs_sq_pos : 0 < ε_star ^ 2 := sq_pos_of_pos hεs.1
  have hεs_sq_lt1 : ε_star ^ 2 < 1 := by nlinarith [hεs.1, hεs.2]
  have hd_ge2r : (2 : ℝ) ≤ (d : ℝ) := by
    have h1 : (10560 : ℝ) ≤ 10560 / ε_star ^ 2 :=
      (le_div_iff₀ hεs_sq_pos).mpr (by nlinarith)
    nlinarith
  have hd_ge1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hbase_cond : 2640 * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) := by
    have hpart1 : 2640 * (-Real.log (1 - ε)) ≤ ε ^ 2 * (d : ℝ) / 2 := by
      have hC5280 : (5280 : ℝ) ≤ C := le_max_left _ _
      nlinarith
    have hpart2 : 2640 * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) / 2 := by
      have hlog_sqrt : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
        calc
          Real.log (d : ℝ) = Real.log (Real.sqrt (d : ℝ) ^ 2) := by rw [Real.sq_sqrt hd_pos.le]
          _ = 2 * Real.log (Real.sqrt (d : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.sqrt (d : ℝ) := by linarith [Real.log_le_sub_one_of_pos hs]
      have hsqrt_ge : 10560 / ε_star ^ 2 ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10560 / ε_star ^ 2)]
        exact Real.sqrt_le_sqrt hd_sq_lt.le
      have hε_sq : ε_star ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hεs.1.le hε.1 2
      have hmul : 10560 ≤ ε ^ 2 * Real.sqrt (d : ℝ) := by
        have h1 := (div_le_iff₀ hεs_sq_pos).mp hsqrt_ge
        nlinarith [Real.sqrt_nonneg (d : ℝ)]
      have hmul2 : 10560 * Real.sqrt (d : ℝ) ≤ ε ^ 2 * (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (d : ℝ))
        rw [mul_assoc, Real.mul_self_sqrt hd_pos.le] at this
        exact this
      linarith
    rw [Real.log_div hd_pos.ne' h1m_pos.ne']
    linarith
  have hΦ1 : expectedAdvMax d ε ρ 1 (fun σ τ ↦ |bpBelief ε 1 σ - bpBelief ε 1 τ|) ≤
      (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) := by
    rw [expectedAdvMax_eq_condTrue_of_flip d ε ρ 1 (abs_bpBelief_flip_inv d 1 ε)]
    have hexp := condTrueSubtreeCoinsMeasure_bpBelief_one_le_exp hd_ge1 ⟨hε₀, hε.2⟩ hρ₀ hρ₁
    have hexp_bd : Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) ≤ ((1 - ε) / (d : ℝ)) ^ 12 :=
      (Real.exp_le_exp.mpr (show -(ε ^ 2 * (d : ℝ)) / 220 ≤ 12 * Real.log ((1 - ε) / (d : ℝ)) by
        rw [← inv_div (d : ℝ) (1 - ε), Real.log_inv]; linarith)).trans_eq (by
        rw [mul_comm (12 : ℝ), Real.exp_mul, Real.exp_log (div_pos h1m_pos hd_pos)]; norm_cast)
    have hnu_ge : (ε_star ^ 2 / 16) * (1 - ε) ^ (1 / 4 : ℝ) ≤ largeEpsNu ε ε_star := by
      rw [largeEpsNu_def]
      have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hden_le : 8 * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 16 := by linarith
      have hnum_nn : 0 ≤ ε_star ^ 2 * (1 - ε) ^ (1 / 4 : ℝ) := by positivity
      calc
        (ε_star ^ 2 / 16) * (1 - ε) ^ (1 / 4 : ℝ)
            = (ε_star ^ 2 * (1 - ε) ^ (1 / 4 : ℝ)) / 16 := by ring
        _ ≤ (ε_star ^ 2 * (1 - ε) ^ (1 / 4 : ℝ)) / (8 * (2 : ℝ) ^ (1 / 4 : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
    have h1m_11 : (1 - ε) ^ (11 : ℕ) ≤ (1 - ε) ^ (1 / 4 : ℝ) :=
      (Real.rpow_natCast _ 11).symm ▸
        Real.rpow_le_rpow_of_exponent_ge h1m_pos (by linarith [hε₀]) (by norm_num)
    have hd11_ge : 128 / ε_star ^ 2 ≤ (d : ℝ) ^ (11 : ℕ) := by
      have h1 : 128 / ε_star ^ 2 ≤ (d : ℝ) := by
        have h10560 : 128 / ε_star ^ 2 ≤ 10560 / ε_star ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) hεs_sq_pos.le
        have hgt1 : (1 : ℝ) ≤ 10560 / ε_star ^ 2 :=
          (one_le_div hεs_sq_pos).mpr (by linarith)
        nlinarith
      have h2 : (d : ℝ) ≤ (d : ℝ) ^ (11 : ℕ) := by
        calc
          (d : ℝ) = (d : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (d : ℝ) ^ (11 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact h1.trans h2
    refine hexp.trans ((mul_le_mul_of_nonneg_left hexp_bd (by norm_num)).trans ?_)
    rw [div_pow]
    have hpow12 : (1 - ε) ^ (12 : ℕ) = (1 - ε) * (1 - ε) ^ (11 : ℕ) := by ring
    have hdpow12 : (d : ℝ) ^ (12 : ℕ) = (d : ℝ) * (d : ℝ) ^ (11 : ℕ) := by ring
    rw [hpow12, hdpow12]
    have hstep1 : 8 * ((1 - ε) * (1 - ε) ^ (11 : ℕ) / ((d : ℝ) * (d : ℝ) ^ (11 : ℕ))) ≤
        (1 - ε) * ((ε_star ^ 2 / 16) * (1 - ε) ^ (1 / 4 : ℝ)) / (d : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hd_pos]
      have h1 : 8 * (1 - ε) ^ (11 : ℕ) ≤ (ε_star ^ 2 / 16) * (d : ℝ) ^ (11 : ℕ) *
          (1 - ε) ^ (1 / 4 : ℝ) := by
        have h8 : 8 ≤ (ε_star ^ 2 / 16) * (d : ℝ) ^ (11 : ℕ) := by
          have := (div_le_iff₀ hεs_sq_pos).mp hd11_ge
          linarith
        exact mul_le_mul h8 h1m_11 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h1m_pos.le hd_pos.le)
      linarith
    exact hstep1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnu_ge h1m_pos.le) hd_pos.le)
  have hstep (r : ℕ)
      (hξr : expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) ≤
        (1 - ε) * largeEpsNu ε ε_star / (d : ℝ)) :
      expectedAdvMax d ε ρ (r + 1) (fun σ τ ↦ |bpBelief ε (r + 1) σ - bpBelief ε (r + 1) τ|) ≤
        (1 / 2 : ℝ) *
          expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) := by
    rw [expectedAdvMax_eq_condTrue_of_flip d ε ρ (r + 1) (abs_bpBelief_flip_inv d (r + 1) ε)]
    let L (σ τ' : LeafVec d (r + 1)) : ℝ :=
      |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
        (∏ i : Fin d, bpSqrtRatio ε (truncLow (bpBelief ε r (childLeafSlice σ i))
          (bpBelief ε r (childLeafSlice τ' i))))|
    let H (σ τ' : LeafVec d (r + 1)) : ℝ :=
      |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
        (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε r (childLeafSlice σ i))
          (bpBelief ε r (childLeafSlice τ' i))))|
    have hdom (σ : LeafVec d (r + 1)) (i : Fin d) :
        |ε * bpBelief ε r (childLeafSlice σ i)| < 1 := by
      rw [abs_mul, abs_of_pos hε₀]
      exact (mul_le_of_le_one_right hε₀.le (abs_le.mpr (bpBelief_mem_Icc hε_icc r _))).trans_lt hε.2
    have hprod_nn (σ : LeafVec d (r + 1)) : 0 ≤ ∏ i : Fin d, (1 - ε * bpBelief ε r
        (childLeafSlice σ i)) / (1 + ε * bpBelief ε r (childLeafSlice σ i)) :=
      Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [(abs_lt.mp (hdom σ i)).2])
        (by linarith [(abs_lt.mp (hdom σ i)).1])
    have hpt (p : LeafVec d (r + 1) × LeafVec d (r + 1)) (τ' : LeafVec d (r + 1)) :
        |bpBelief ε (r + 1) p.1 - bpBelief ε (r + 1) τ'| ≤ 4 * L p.1 τ' + 4 * H p.1 τ' := by
      let X (i : Fin d) := bpBelief ε r (childLeafSlice p.1 i)
      let Z (i : Fin d) := bpBelief ε r (childLeafSlice τ' i)
      have hstep1 : |bpBelief ε (r + 1) p.1 - bpBelief ε (r + 1) τ'| ≤
          4 * |(∏ i : Fin d, bpSqrtRatio ε (X i)) - (∏ i : Fin d, bpSqrtRatio ε (Z i))| := by
        change |bpStep ε X - bpStep ε Z| ≤ _
        rw [bpStep_eq_two_div_one_add_prod_sub_one (hdom p.1),
          bpStep_eq_two_div_one_add_prod_sub_one (hdom τ')]
        refine (abs_two_div_one_add_sub_le_sqrt (hprod_nn p.1) (hprod_nn τ')).trans_eq ?_
        have hsq (σ) := prod_bpSqrtRatio_eq_sqrt_prod Finset.univ ε
          (fun i _ ↦ (abs_lt.mp (hdom σ i)).1) (fun i _ ↦ (abs_lt.mp (hdom σ i)).2.le)
        rw [hsq p.1, hsq τ']
      have hstep2 := abs_prod_bpSqrtRatio_sub_le_max_trunc hε₀.le hε.2
        (fun i ↦ bpBelief_mem_Icc hε_icc r (childLeafSlice p.1 i))
        (fun i ↦ bpBelief_mem_Icc hε_icc r (childLeafSlice τ' i))
      simp_rw [← truncLow_def, ← truncHigh_def] at hstep2
      exact hstep1.trans ((mul_le_mul_of_nonneg_left (hstep2.trans (max_le
        (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))))
        (by norm_num)).trans_eq (by ring))
    have hint := integral_mono
      (.of_finite : Integrable _ (condTrueSubtreeCoinsMeasure d ε ρ (r + 1)))
      .of_finite fun p ↦ (advMax_mono fun τ' _ ↦ hpt p τ').trans ((advMax_add_le _ _ p.1 p.2).trans
        (by rw [advMax_const_mul (by norm_num), advMax_const_mul (by norm_num)]))
    rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul] at hint
    dsimp [L, H] at hint
    have hind := hunif d r ε ρ hε hd_unif hξr
    have hnn : 0 ≤ expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) :=
      expectedAdvMax_def _ _ _ _ _ ▸ integral_nonneg fun _ ↦ advMax_nonneg fun _ _ ↦ abs_nonneg _
    linarith [hind.1, hind.2]
  have hΦ_ind (m : ℕ) : expectedAdvMax d ε ρ (1 + m) (fun σ τ ↦ |bpBelief ε (1 + m) σ -
      bpBelief ε (1 + m) τ|) ≤ (1 / 2 : ℝ) ^ m * ((1 - ε) * largeEpsNu ε ε_star / (d : ℝ)) := by
    induction m with
    | zero => simpa using hΦ1
    | succ m ih =>
      have hsub : expectedAdvMax d ε ρ (1 + m) (fun σ τ ↦ |bpBelief ε (1 + m) σ -
          bpBelief ε (1 + m) τ|) ≤ (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) :=
        ih.trans (mul_le_of_le_one_left (div_nonneg (mul_nonneg h1m_pos.le
          (largeEpsNu_pos hεs.1 hε.2).le) hd_pos.le) (pow_le_one₀ (by norm_num) (by norm_num)))
      refine (Nat.add_assoc 1 m 1 ▸ hstep (1 + m) hsub).trans ?_
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring)
  have hscale_le1 : (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) ≤ 1 := by
    have hnu_le : largeEpsNu ε ε_star ≤ 1 := by
      rw [largeEpsNu_eq_mul_rpow hε.2.le]
      have h1 : ε_star ^ 2 / 8 ≤ 1 := by linarith
      have h2 : ((1 - ε) / 2) ^ (1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq (mul_one _)
    rw [div_le_one hd_pos]
    nlinarith [largeEpsNu_pos hεs.1 hε.2]
  let k₀ : ℕ := Nat.ceil (max 0 (2 * Real.log (1 / δ)))
  have ht_0_le : ((1 + k₀ : ℕ) : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) := by
    have hk₀_lt : (k₀ : ℝ) < max 0 (2 * Real.log (1 / δ)) + 1 := Nat.ceil_lt_add_one (by simp)
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) (one_div_lt_one_div_of_lt hδ hδ2)
    rw [one_div, Real.log_inv] at h1
    have hm_le : max (0 : ℝ) (2 * Real.log (1 / δ)) ≤ 2 * Real.log (1 / δ) + 2 :=
      max_le (by linarith [Real.log_two_lt_d9]) (by linarith)
    refine (le_max_right (0 : ℝ) _).trans' (by push_cast; linarith)
  refine ⟨1 + k₀, ht_0_le, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = 1 + k := ⟨t - 1, by omega⟩
  have hpow_le := threshold_pow_half_le_delta hδ
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : k₀ ≤ k)))
  exact ((hΦ_ind k).trans (mul_le_of_le_one_right (pow_nonneg (by norm_num) k) hscale_le1)).trans
    hpow_le

/-! ### 5. Combined all-`ε` semirandom contraction and main theorem (`thm:const-corrupt`) -/

/-- Combined semirandom BP contraction across the full regime `ε ∈ (0, 1)` under
`C * log (d / (1 - ε)) < ε ^ 2 * d` and `0 ≤ ρ ≤ ε / 4`. -/
theorem expectedAdvMax_bpBelief_le_of_log_div :
    ∃ C > 0, ∀ (d : ℕ) (ε ρ δ : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ) →
      0 ≤ ρ → ρ ≤ ε / 4 → 0 < δ →
      ∃ t_0 : ℕ, (t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) ∧
        ∀ t ≥ t_0,
          expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤ δ := by
  obtain ⟨C₁, hC₁, ε_star, hεs, hsmall⟩ := lem_small_eps_of_log_div
  obtain ⟨C₂, hC₂, hlarge⟩ := lem_contract_large hεs
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun d ε ρ δ hε hd hρ₀ hρ₁ hδ ↦ ?_⟩
  have hd_ge1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    simp at hd
  have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
  have hneg_log_pos : 0 < -Real.log (1 - ε) := by
    linarith [Real.log_neg h1m_pos (by linarith [hε.1] : 1 - ε < 1)]
  have hlog_ge : -Real.log (1 - ε) ≤ Real.log ((d : ℝ) / (1 - ε)) := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (one_div_pos.mpr h1m_pos) (div_le_div_of_nonneg_right hd1r h1m_pos.le)
  have hlog_pos : 0 < Real.log ((d : ℝ) / (1 - ε)) := lt_of_lt_of_le hneg_log_pos hlog_ge
  rcases lt_or_ge ε ε_star with hlt | hge
  · have hd₁ : C₁ * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hlog_pos.le).trans hd.le
    exact hsmall d ε ρ δ ⟨hε.1, hlt⟩ hd₁ hρ₀ hρ₁ hδ
  · have hd₂ : -C₂ * Real.log (1 - ε) < ε ^ 2 * (d : ℝ) := by
      have h1 : C₂ * (-Real.log (1 - ε)) ≤ max C₁ C₂ * Real.log ((d : ℝ) / (1 - ε)) :=
        mul_le_mul (le_max_right C₁ C₂) hlog_ge hneg_log_pos.le
          (lt_of_lt_of_le hC₁ (le_max_left _ _)).le
      linarith
    exact hlarge d ε ρ δ ⟨hge, hε.2⟩ hd₂ hρ₀ hρ₁ hδ

/-- Main semirandom robustness theorem for belief propagation: there exists a universal constant
`C > 0` such that whenever `ε ∈ (0, 1)` and `C * log (d / (1 - ε)) < ε ^ 2 * d`, for
`ρ_0 = ε / 4`, every `0 ≤ ρ < ρ_0`, `0 < δ`, every `t ≥ t_0` with
`t_0 ≤ max 0 (2 * log (1 / δ) + 4)`, and every `ρ`-semirandom adversary `A`, the expected TV
error between the true root posterior and BP on corrupted leaves is at most `δ`. -/
theorem thm_const_corrupt :
    ∃ C > 0, ∀ (d : ℕ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ) →
      ∃ ρ_0 > 0, ρ_0 = ε / 4 ∧ ∀ (ρ δ : ℝ), 0 ≤ ρ → ρ < ρ_0 → 0 < δ →
        ∃ t_0 : ℕ, (t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) ∧ ∀ t ≥ t_0,
          ∀ A : LeafVec d t → LeafVec d t → PMF (LeafVec d t), IsSemirandomAdversary A →
            ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2.1)
                (biasMeasure (bpBelief ε t σ_L')) ∂(A p.2.1 p.2.2).toMeasure)
              ∂(rootLeafCoinsMeasure d ε ρ t) ≤ δ := by
  obtain ⟨C, hC, hmain⟩ := expectedAdvMax_bpBelief_le_of_log_div
  refine ⟨C, hC, fun d ε hε hd ↦ ⟨ε / 4, by linarith [hε.1], rfl, fun ρ δ hρ₀ hρ₁ hδ ↦ ?_⟩⟩
  obtain ⟨t_0, ht0, hbound⟩ := hmain d ε ρ δ hε hd hρ₀ hρ₁.le hδ
  refine ⟨t_0, ht0, fun t ht A hA ↦ ?_⟩
  have htv := expectedSemirandomError_bpBelief_le_expectedAdvMax
    ⟨by linarith [hε.1], hε.2⟩ ρ hA
  linarith [hbound t ht]

end Papers.arxiv_2404_00768
