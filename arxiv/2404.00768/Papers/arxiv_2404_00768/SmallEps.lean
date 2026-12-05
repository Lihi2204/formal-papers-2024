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

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Small-`ε` Contraction and Base Case Analysis for Semirandom Belief Propagation

Formalization of Section 3.1 ("Small-`ε` case") of `arXiv:2404.00768v1`:

* `\label{lem:var-majority}` (`main.tex:967-970`) and `\label{lem:36}` (`main.tex:974-995`):
  `var_leafSpinSum_cond_true`, `var_subtree_leafSpinSum_cond_true`,
  `integral_bpBelief_cond_true_ge_sharp`, `integral_bpBelief_cond_true_ge_seven_eighths`,
  `integral_bpBelief_child_cond_true_ge`.
* `\label{lem:contract-small}` (`main.tex:738-741`, `919-940`):
  `lem_contract_small`, `lem_contract_small_subtree`.
* `\label{lem:contract-induct}` (`main.tex:793-797`, `1001-1060`):
  `abs_prod_bpSqrtRatio_sub_le_extremal`, `bpSqrtRatio_prod_contract_small_of_child_bound`,
  `lem_contract_induct`, `lem_contract_induct_subtree`.
* `\label{lem:small-eps}` (`main.tex:667-673`, `823-870`): `lem_small_eps_explicit`,
  `lem_small_eps`, `lem_small_eps_of_log_div`, `lem_small_eps_of_lt_two`.

## Formalization Notes
* `\label{lem:var-majority}` (`main.tex:967-970`) writes `(1 - \varepsilon)^2` instead of
  `(1 - \varepsilon^2)` (`var_leafSpinSum_cond_true` states the exact variance `(1 - ε ^ 2)`).
* `\label{lem:small-eps}` (`main.tex:667-673`) writes `t_0(δ, d)` from `eq:parameter-bounds`
  for all `δ > 0`; `lem_small_eps` uses `max 0 (2 * Real.log (1 / δ) + 4)` for `δ > exp 2`,
  while `lem_small_eps_of_lt_two` gives `2 * Real.log (1 / δ) + 4` for `0 < δ < 2`.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

private lemma abs_bpBelief_sub_le_two {d : ℕ} {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ)
    (σ τ : LeafVec d t) : |bpBelief ε t σ - bpBelief ε t τ| ≤ 2 :=
  abs_le.mpr ⟨by linarith [(bpBelief_mem_Icc hε t σ).1, (bpBelief_mem_Icc hε t τ).2],
    by linarith [(bpBelief_mem_Icc hε t σ).2, (bpBelief_mem_Icc hε t τ).1]⟩

private lemma bpBelief_fin_zero_eq_zero (ε : ℝ) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ σ : LeafVec 0 t, bpBelief ε t σ = 0
  | 0, ht, _ => by omega
  | _ + 1, _, σ => by simp [bpBelief_def, bpFromLeaves_succ, bpStep_def]

private lemma abs_bpBelief_flip_inv (d t : ℕ) (ε : ℝ) (σ τ : LeafVec d t) :
    |bpBelief ε t (flipConfig σ) - bpBelief ε t (flipConfig τ)| =
      |bpBelief ε t σ - bpBelief ε t τ| := by
  rw [bpBelief_flipConfig, bpBelief_flipConfig, neg_sub_neg, abs_sub_comm]

private lemma pmf_measureReal_setOf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    p.toMeasure.real {a | P a} = ∑ a : α, if P a then (p a).toReal else 0 := by
  rw [← integral_indicator_one .of_discrete, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : P a <;> simp [ha]

private lemma mem_bpSqrtRatio_dom {ε t : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 18)
    (ht : t ∈ Set.Icc (-3 : ℝ) 3) : t ∈ {u : ℝ | -1 < ε * u ∧ ε * u ≤ 1} := by
  have h1 : |ε * t| ≤ 1 / 6 := by rw [abs_mul, abs_of_nonneg hε₀]; nlinarith [abs_le.mpr ht]
  obtain ⟨ha, hb⟩ := abs_le.mp h1; exact ⟨by linarith, by linarith⟩

/-! ### 1. Conditional majority variance and MNS lower bound (`lem:var-majority`, `lem:36`) -/

/-- Closed-form variance of the leaf spin sum conditioned on root spin `true`. -/
theorem var_leafSpinSum_cond_true (d r : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hcrit : ε ^ 2 * (d : ℝ) ≠ 1) :
    variance leafSpinSum (leafBroadcastCondMeasure (Fin d) ε r true) =
      (1 - ε ^ 2) * (d : ℝ) ^ r * (((ε ^ 2 * (d : ℝ)) ^ r - 1) / (ε ^ 2 * (d : ℝ) - 1)) := by
  simpa [Fintype.card_fin] using
    variance_leafSpinSum_cond_true (Fin d) hε r (by simpa [Fintype.card_fin] using hcrit)

/-- Subtree conditional variance of the descendant leaf spin sum given `ω(s, u) = true`. -/
theorem var_subtree_leafSpinSum_cond_true (d s r : ℕ) (u : Fin s → Fin d) {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hcrit : ε ^ 2 * (d : ℝ) ≠ 1) :
    variance (fun ω ↦ leafSpinSum (subtreeLeaves (leafConfigOfTree ω) u))
        ((treeBroadcastMeasure (Fin d) ε (s + r))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = true}]) =
      (1 - ε ^ 2) * (d : ℝ) ^ r * (((ε ^ 2 * (d : ℝ)) ^ r - 1) / (ε ^ 2 * (d : ℝ) - 1)) := by
  rw [← var_leafSpinSum_cond_true d r hε hcrit,
    ← map_subtreeLeaves_cond_treeBroadcastMeasure (Fin d) ε s r u true]
  exact (variance_map (X := leafSpinSum) (Y := fun ω ↦ subtreeLeaves (leafConfigOfTree ω) u)
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).symm

/-- **Errata witness for `\label{lem:var-majority}` (`main.tex:967-970`):** the compiled source
writes `(1 - \varepsilon)^2` instead of `(1 - \varepsilon^2)`. At `d = 8`, `ε = 1 / 2`, `r = 1`
(where `ε ^ 2 * d = 2 > 1`), the true conditional variance is `6`, whereas the literal
`(1 - ε) ^ 2` formula evaluates to `2 ≠ 6`. -/
theorem errata_lem_var_majority :
    variance leafSpinSum (leafBroadcastCondMeasure (Fin 8) (1 / 2 : ℝ) 1 true) = 6 ∧
    variance leafSpinSum (leafBroadcastCondMeasure (Fin 8) (1 / 2 : ℝ) 1 true) ≠
      (1 - (1 / 2 : ℝ)) ^ 2 * (8 : ℝ) ^ 1 *
        ((((1 / 2 : ℝ) ^ 2 * (8 : ℝ)) ^ 1 - 1) / ((1 / 2 : ℝ) ^ 2 * (8 : ℝ) - 1)) := by
  have hvar := var_leafSpinSum_cond_true 8 1 (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hvar
  exact ⟨hvar, by rw [hvar]; norm_num⟩

/-- Sharp MNS second-moment lower bound on conditional BP bias above the Kesten–Stigum
threshold (`1 < ε ^ 2 * d`). -/
theorem integral_bpBelief_cond_true_ge_sharp {d : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : 1 < ε ^ 2 * (d : ℝ)) (r : ℕ) :
    1 - 4 * (1 - ε ^ 2) / (ε ^ 2 * (d : ℝ) - 1) ≤
      ∫ σ_L, bpBelief ε r σ_L ∂(leafBroadcastCondMeasure (Fin d) ε r true) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith [sq_pos_of_pos hε.1]
  let νT := leafBroadcastCondMeasure (Fin d) ε r true
  have hmean : ∫ σ_L, leafSpinSum σ_L ∂νT = (ε * (d : ℝ)) ^ r := by
    simpa [Fintype.card_fin] using integral_leafSpinSum_cond_true (Fin d) hε_icc r
  have hcheb : νT.real {σ_L : LeafVec d r | leafSpinSum σ_L ≤ 0} ≤
      (1 - ε ^ 2) / (ε ^ 2 * (d : ℝ) - 1) := by
    have hm2 : νT.real {σ_L : LeafVec d r | leafSpinSum σ_L ≤ 0} ≤
        variance leafSpinSum νT / ((ε * (d : ℝ)) ^ r) ^ 2 := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (by simp) ((measure_mono fun σ_L hσ ↦ ?_).trans
        (meas_ge_le_variance_div_sq .of_discrete (pow_pos (mul_pos hε.1 hd_pos) r)))).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
      rw [Set.mem_ofPred_eq] at hσ ⊢
      rw [hmean, abs_sub_comm]; exact (by linarith : (ε * (d : ℝ)) ^ r ≤ _).trans (le_abs_self _)
    have hedr_pos : 0 < (ε ^ 2 * (d : ℝ)) ^ r := pow_pos (by linarith) r
    rw [show νT = leafBroadcastCondMeasure (Fin d) ε r true from rfl,
      var_leafSpinSum_cond_true d r hε_icc hd.ne',
      show ((ε * (d : ℝ)) ^ r) ^ 2 = (ε ^ 2 * (d : ℝ)) ^ r * (d : ℝ) ^ r by
        rw [← pow_mul, mul_comm r 2, pow_mul, ← mul_pow]; congr 1; ring] at hm2
    refine hm2.trans ((show _ = ((1 - ε ^ 2) / (ε ^ 2 * (d : ℝ) - 1)) *
        (((ε ^ 2 * (d : ℝ)) ^ r - 1) / (ε ^ 2 * (d : ℝ)) ^ r) by
      field_simp [(pow_pos hd_pos r).ne', (sub_pos.mpr hd).ne', hedr_pos.ne']).le.trans
      (mul_le_of_le_one_right (div_nonneg (by nlinarith [hε.1, hε.2]) (sub_pos.mpr hd).le)
        ((div_le_one hedr_pos).mpr (by linarith))))
  let est : LeafVec d r → Bool := fun σ_L ↦ decide (0 < leafSpinSum σ_L)
  have hpos_prob : 1 - (1 - ε ^ 2) / (ε ^ 2 * (d : ℝ) - 1) ≤
      νT.real {σ_L : LeafVec d r | 0 < leafSpinSum σ_L} := by
    rw [show ({σ_L : LeafVec d r | 0 < leafSpinSum σ_L} : Set _) = ({σ_L | leafSpinSum σ_L ≤ 0})ᶜ
      from by ext; simp [not_le], measureReal_compl .of_discrete, probReal_univ]; linarith
  have hflip_prob : νT.real {σ_L : LeafVec d r | 0 < leafSpinSum σ_L} ≤
      (leafBroadcastCondMeasure (Fin d) ε r false).real {σ_L | est σ_L = false} := by
    simp only [νT, leafBroadcastCondMeasure_def, Measure.real]
    rw [← leafBroadcastCondPMF_false_eq_map_flipConfig (Fin d) ε r, ← PMF.toMeasure_map _ _
      (measurable_of_finite _), Measure.map_apply (measurable_of_finite _) .of_discrete]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun σ_L hσ ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, est, decide_eq_false_iff_not,
      leafSpinSum_flipConfig] at hσ ⊢; linarith
  have hjoint_ge : νT.real {σ_L : LeafVec d r | 0 < leafSpinSum σ_L} ≤
      (rootLeafBroadcastMeasure (Fin d) ε r).real {p | est p.2 = p.1} := by
    have hite (b : Bool) : (∑ σ_L : LeafVec d r, if est σ_L = b then
        (rootLeafBroadcastPMF (Fin d) ε r (b, σ_L)).toReal else 0) =
        (1 / 2 : ℝ) * (leafBroadcastCondMeasure (Fin d) ε r b).real {σ_L | est σ_L = b} := by
      rw [leafBroadcastCondMeasure_def, pmf_measureReal_setOf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        split_ifs <;> simp [rootLeafBroadcastPMF_apply, ENNReal.toReal_mul]
    rw [rootLeafBroadcastMeasure_def, pmf_measureReal_setOf, Fintype.sum_prod_type,
      Fintype.sum_bool, hite true, hite false, show {σ_L : LeafVec d r | est σ_L = true} =
        {σ_L | 0 < leafSpinSum σ_L} from by ext; simp [est]]; linarith
  have hquad : 2 * (∫ p, |bpBelief ε r p.2| ∂(rootLeafBroadcastMeasure (Fin d) ε r)) - 1 ≤
      ∫ p, (bpBelief ε r p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε r) := by
    simpa [integral_sub .of_finite .of_finite, integral_const_mul, probReal_univ] using
      integral_mono (.of_finite : Integrable _ (rootLeafBroadcastMeasure (Fin d) ε r)) .of_finite
        fun p ↦ show 2 * |bpBelief ε r p.2| - 1 ≤ (bpBelief ε r p.2) ^ 2 by
          nlinarith [sq_nonneg (|bpBelief ε r p.2| - 1), sq_abs (bpBelief ε r p.2)]
  rw [integral_bpBelief_cond_true_eq_sq (Fin d) hε_icc r]
  linarith [prob_estimator_eq_root_le_bpBelief (Fin d) hε_icc r est,
    mul_div_assoc 2 (1 - ε ^ 2) (ε ^ 2 * d - 1), mul_div_assoc 4 (1 - ε ^ 2) (ε ^ 2 * d - 1)]

/-- Uniform `7 / 8` lower bound on conditional BP expectation when `33 ≤ ε ^ 2 * d`. -/
theorem integral_bpBelief_cond_true_ge_seven_eighths {d : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : 33 ≤ ε ^ 2 * (d : ℝ)) (r : ℕ) :
    (7 / 8 : ℝ) ≤ ∫ σ_L, bpBelief ε r σ_L ∂(leafBroadcastCondMeasure (Fin d) ε r true) := by
  linarith [integral_bpBelief_cond_true_ge_sharp hε (by linarith) r, (div_le_iff₀ (by linarith)).mpr
    (by nlinarith [sq_pos_of_pos hε.1] : 4 * (1 - ε ^ 2) ≤ (1 / 8 : ℝ) * (ε ^ 2 * d - 1))]

/-- One-step child expectation lower bound `(7 / 8) * ε ≤ E[X_{ui,r} | σ_u = +1]` under
`childSubtreeCoinsMeasure`. -/
theorem integral_bpBelief_child_cond_true_ge {d : ℕ} {ε : ℝ} (ρ : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : 33 ≤ ε ^ 2 * (d : ℝ)) (r : ℕ) :
    (7 / 8 : ℝ) * ε ≤ ∫ q, bpBelief ε r q.1 ∂(childSubtreeCoinsMeasure d ε ρ r) := by
  rw [integral_childSubtreeCoins_of_flip_neg d ε ρ r ⟨by linarith [hε.1], hε.2.le⟩
    (f := fun σ _ ↦ bpBelief ε r σ) (fun σ _ ↦ bpBelief_flipConfig ε r σ),
    integral_fst_condTrueSubtreeCoinsMeasure]
  nlinarith [integral_bpBelief_cond_true_ge_seven_eighths hε hd r, hε.1]

/-! ### 2. Depth-`1` base case (`lem:contract-small`) -/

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

private lemma prob_leafSpinSum_one_le_four_fifths {d : ℕ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (leafBroadcastCondMeasure (Fin d) ε 1 true).real {σ | leafSpinSum σ ≤ (4 / 5 : ℝ) * ε * d} ≤
      Real.exp (-(ε ^ 2 * (d : ℝ)) / 200) := by
  obtain ⟨hindep, hX, h01, hm_eq⟩ := pi_bool_indep_mean (ι := Fin 1 → Fin d) (edgeStepPMF ε true)
  have hp := toReal_edgeStepPMF_of_mem_Icc ⟨by linarith [hε.1], hε.2.le⟩ true true
  simp only [↓reduceIte, Fintype.card_fun, Fintype.card_fin, pow_one] at hp hm_eq; rw [hp] at hm_eq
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

private lemma prob_coinFlip_one_sum_ge_three_tenths {d : ℕ} (hd : 1 ≤ d) {ε ρ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ ε / 4) :
    (coinFlipMeasure d 1 ρ).real {x : LeafVec d 1 |
        (3 / 10 : ℝ) * ε * (d : ℝ) ≤ ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)} ≤
      Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have hε_pos := hε.1
  rcases hρ₀.eq_or_lt with rfl | hρ_pos
  · suffices hzero : coinFlipMeasure d 1 0 {x : LeafVec d 1 | (3 / 10 : ℝ) * ε * (d : ℝ) ≤
        ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)} = 0 by
      rw [measureReal_def, hzero, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
    rw [coinFlipMeasure_def, PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ Set.indicator_apply_eq_zero.mpr fun hx ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v : Fin 1 → Fin d, x v = true := by
      by_contra hall; push Not at hall
      rw [Set.mem_ofPred_eq, Finset.sum_eq_zero fun v _ ↦ by simp [hall v]] at hx; nlinarith
    exact (coinFlipPMF_apply d 1 0 x).symm ▸ Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  obtain ⟨hindep, hX, h01, hm_eq⟩ := pi_bool_indep_mean (ι := Fin 1 → Fin d) (coinFlipBitPMF ρ)
  rw [toReal_coinFlipBitPMF_true ⟨hρ_pos.le, by linarith [hε.2]⟩] at hm_eq
  simp only [Fintype.card_fun, Fintype.card_fin, pow_one] at hm_eq
  let m : ℝ := ρ * (d : ℝ); let T : ℝ := (3 / 10 : ℝ) * ε * (d : ℝ); let δ₂ : ℝ := T / m - 1
  have hm_pos : 0 < m := mul_pos hρ_pos hd_pos
  have hchern := hindep.measureReal_sum_ge_one_add_mul_le_exp (δ := δ₂) hX h01
    (by dsimp [δ₂, T, m]; rw [sub_nonneg, le_div_iff₀ hm_pos]; nlinarith)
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

private lemma bpBelief_one_eq_two_div_rpow (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (σ : LeafVec d 1) : bpBelief ε 1 σ = 2 / (1 + ((1 - ε) / (1 + ε)) ^ leafSpinSum σ) - 1 := by
  have hr_pos : 0 < (1 - ε) / (1 + ε) := div_pos (by linarith [hε.2]) (by linarith [hε.1])
  rw [bpBelief_def, bpFromLeaves_succ,
    show (fun i : Fin d ↦ bpFromLeaves ε 0 (childLeafSlice (fun v ↦ isingSpin (σ v)) i)) =
      fun i ↦ isingSpin (σ (fun _ ↦ i)) from funext fun i ↦ congrArg (fun b ↦ isingSpin (σ b))
        (funext fun j ↦ by simp [Fin.eq_zero j]),
    bpStep_eq_two_div_one_add_prod_sub_one fun i ↦ by
      rw [abs_mul, abs_isingSpin, mul_one, abs_of_pos hε.1]; exact hε.2]
  have hfac (i : Fin d) : (1 - ε * isingSpin (σ (fun _ ↦ i))) /
      (1 + ε * isingSpin (σ (fun _ ↦ i))) = ((1 - ε) / (1 + ε)) ^ isingSpin (σ (fun _ ↦ i)) := by
    cases h : σ (fun _ ↦ i) <;> simp [Real.rpow_neg_one, inv_div, ← sub_eq_add_neg]
  have hsum : leafSpinSum σ = ∑ i : Fin d, isingSpin (σ (fun _ ↦ i)) :=
    Fintype.sum_equiv (finOneFunEquiv d) _ _ fun v ↦
      congrArg (fun x ↦ isingSpin (σ x)) (funext fun j ↦ by simp [finOneFunEquiv, Fin.eq_zero j])
  simp_rw [hfac, ← Real.rpow_sum_of_pos hr_pos, ← hsum]

private lemma abs_bpBelief_one_sub_le_on_good {d : ℕ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {σ x τ' : LeafVec d 1} (hadm : SemirandomAdmissible σ x τ')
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
      ((Real.rpow_le_rpow hr_pos.le hr_le (mul_nonneg (mul_nonneg (by norm_num) hε.1.le)
        (Nat.cast_nonneg d))).trans_eq (by rw [← Real.exp_mul]; congr 1; ring))
  rw [bpBelief_one_eq_two_div_rpow d hε σ, bpBelief_one_eq_two_div_rpow d hε τ']
  have ha := hsqrt_bd (by nlinarith [hε.1] : (1 / 5 : ℝ) * ε * (d : ℝ) ≤ leafSpinSum σ)
  have hb := hsqrt_bd (by linarith : (1 / 5 : ℝ) * ε * (d : ℝ) ≤ leafSpinSum τ')
  have hdiff_s : |Real.sqrt (r ^ leafSpinSum σ) - Real.sqrt (r ^ leafSpinSum τ')| ≤
      Real.exp (-(ε ^ 2 * (d : ℝ)) / 10) := abs_sub_le_iff.mpr
    ⟨by linarith [Real.sqrt_nonneg (r ^ leafSpinSum τ')],
      by linarith [Real.sqrt_nonneg (r ^ leafSpinSum σ)]⟩
  linarith [abs_two_div_one_add_sub_le_sqrt (Real.rpow_nonneg hr_pos.le (leafSpinSum σ))
      (Real.rpow_nonneg hr_pos.le (leafSpinSum τ'))]

private lemma condTrueSubtreeCoinsMeasure_bpBelief_one_le_explicit {d : ℕ} {ε ρ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ ε / 4)
    (hd : 2640 * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ)) :
    ∫ q, advMax (fun τ' ↦ |bpBelief ε 1 q.1 - bpBelief ε 1 τ'|) q.1 q.2
        ∂(condTrueSubtreeCoinsMeasure d ε ρ 1) ≤ (1 - ε) ^ (1 / 4 : ℝ) / (100 * (d : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [bpBelief_fin_zero_eq_zero ε (le_refl 1)]
  by_cases hd1 : d = 1
  · subst hd1; exfalso
    have hlog : ε ≤ Real.log ((1 : ℝ) / (1 - ε)) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hε.2] : 0 < 1 - ε)]
    push_cast at hd; nlinarith [hε.1, hε.2]
  have hd_ge1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let B₁ : Set (LeafVec d 1) := {σ | leafSpinSum σ ≤ (4 / 5 : ℝ) * ε * (d : ℝ)}
  let B₂ : Set (LeafVec d 1) :=
    {x | (3 / 10 : ℝ) * ε * (d : ℝ) ≤ ∑ v : Fin 1 → Fin d, (if x v then (1 : ℝ) else 0)}
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  have hεd_nn : 0 ≤ ε ^ 2 * (d : ℝ) := by positivity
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
      · have hgood := advMax_le fun τ' hadm ↦ abs_bpBelief_one_sub_le_on_good hε hadm
          (by simpa [B₁] using h1) (by simpa [B₂] using h2)
        linarith [Set.indicator_of_notMem h1 (fun _ ↦ (2 : ℝ)),
          Set.indicator_of_notMem h2 (fun _ ↦ (2 : ℝ)), Real.exp_le_exp.mpr
            (show -(ε ^ 2 * (d : ℝ)) / 10 ≤ -(ε ^ 2 * (d : ℝ)) / 220 by linarith)]
  have hint := integral_mono .of_finite .of_finite hpt (μ := condTrueSubtreeCoinsMeasure d ε ρ 1)
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
    probReal_univ, one_smul, integral_fst_condTrueSubtreeCoinsMeasure,
    integral_snd_condTrueSubtreeCoinsMeasure, integral_indicator_const _ .of_discrete,
    integral_indicator_const _ .of_discrete, smul_eq_mul, smul_eq_mul] at hint
  have hP1' := (prob_leafSpinSum_one_le_four_fifths hε).trans (Real.exp_le_exp.mpr
    (show -(ε ^ 2 * (d : ℝ)) / 200 ≤ -(ε ^ 2 * (d : ℝ)) / 220 by linarith))
  have hP2 := prob_coinFlip_one_sum_ge_three_tenths hd_ge1 hε hρ₀ hρ₁
  have h1m : 0 < 1 - ε := by linarith [hε.2]
  have hexp_bd : Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) ≤ ((1 - ε) / (d : ℝ)) ^ 12 :=
    (Real.exp_le_exp.mpr (show -(ε ^ 2 * (d : ℝ)) / 220 ≤ 12 * Real.log ((1 - ε) / (d : ℝ)) by
      rw [← inv_div (d : ℝ) (1 - ε), Real.log_inv]; linarith)).trans_eq (by
      rw [mul_comm (12 : ℝ), Real.exp_mul, Real.exp_log (div_pos h1m (by positivity))]; norm_cast)
  have h11 : (2 : ℝ) ^ 11 ≤ (d : ℝ) ^ 11 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd2) 11
  have hd_pow : 800 * (d : ℝ) ≤ (d : ℝ) ^ (12 : ℕ) := by norm_num at h11; nlinarith
  have hrpow : (1 - ε) ^ (12 : ℕ) ≤ (1 - ε) ^ (1 / 4 : ℝ) :=
    (Real.rpow_natCast _ 12).symm ▸ Real.rpow_le_rpow_of_exponent_ge h1m
      (by linarith [hε.1]) (by norm_num)
  refine (show ∫ q, advMax (fun τ' ↦ |bpBelief ε 1 q.1 - bpBelief ε 1 τ'|) q.1 q.2
      ∂(condTrueSubtreeCoinsMeasure d ε ρ 1) ≤ 8 * Real.exp (-(ε ^ 2 * (d : ℝ)) / 220) by
    linarith).trans ((mul_le_mul_of_nonneg_left hexp_bd (by norm_num)).trans ?_)
  rw [div_pow]
  exact (mul_le_mul_of_nonneg_left (div_le_div₀ (Real.rpow_nonneg h1m.le _) hrpow
    (by positivity) hd_pow) (by norm_num)).trans_eq (by ring)

/-- **Height-1 semirandom base case (`lem:contract-small`):** for `d ε^2 ≥ C log(d/(1 - ε))`
and `ρ ≤ ε / 4`, the expected adversarial error at depth `1` is at most `(1 - ε)^(1/4) / (100 d)`.
-/
theorem lem_contract_small :
    ∃ C > 0, ∀ (d : ℕ) (ε ρ : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ ρ → ρ ≤ ε / 4 →
      C * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) →
      ∫ q, advMax (fun τ' ↦ |bpBelief ε 1 q.1 - bpBelief ε 1 τ'|) q.1 q.2
          ∂(condTrueSubtreeCoinsMeasure d ε ρ 1) ≤ (1 - ε) ^ (1 / 4 : ℝ) / (100 * (d : ℝ)) :=
  ⟨2640, by norm_num, fun _ _ _ hε hρ₀ hρ₁ hd ↦
    condTrueSubtreeCoinsMeasure_bpBelief_one_le_explicit hε hρ₀ hρ₁ hd⟩

/-- Subtree conditional form of `lem_contract_small` at vertex `u : Fin s → Fin d` at depth
`s + 1`. -/
theorem lem_contract_small_subtree :
    ∃ C > 0, ∀ (d s : ℕ) (u : Fin s → Fin d) (ε ρ : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ ρ → ρ ≤ ε / 4 →
      C * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) →
      expectedAdvMaxSubtreeCondTrue d ε ρ s 1 u (fun σ τ ↦ |bpBelief ε 1 σ - bpBelief ε 1 τ|) ≤
        (1 - ε) ^ (1 / 4 : ℝ) / (100 * (d : ℝ)) := by
  refine ⟨2640, by norm_num, fun d s u ε ρ hε hρ₀ hρ₁ hd ↦ ?_⟩
  rw [expectedAdvMaxSubtreeCondTrue_eq_condTrue]
  exact condTrueSubtreeCoinsMeasure_bpBelief_one_le_explicit hε hρ₀ hρ₁ hd

/-! ### 3. Child-independent small-`ε` contraction engine (`lem:contract-induct`) -/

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

/-- Deterministic worst-case bracketing for `bpSqrtRatio` products under coordinatewise error
`m i` (`0 ≤ ε ≤ 1 / 18`, `x i ∈ [-1, 1]`, `m i ∈ [0, 2]`, `|z i - x i| ≤ m i`). -/
theorem abs_prod_bpSqrtRatio_sub_le_extremal {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 18) {x z m : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) 2)
    (hz : ∀ i, |z i - x i| ≤ m i) :
    |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (untruncLow (x i) (z i)))| ≤
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (x i - m i))| ∧
      |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (untruncHigh (x i) (z i)))| ≤
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (x i + m i))| ∧
      |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (z i))| ≤
        |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (x i - m i))| +
          |(∏ i, bpSqrtRatio ε (x i)) - (∏ i, bpSqrtRatio ε (x i + m i))| := by
  have hanti := antitoneOn_bpSqrtRatio hε₀
  have hdom {t : ℝ} (ht : t ∈ Set.Icc (-3 : ℝ) 3) := mem_bpSqrtRatio_dom hε₀ hε₁ ht
  have hz_abs (i : ι) : |x i - z i| ≤ m i := by rw [abs_sub_comm]; exact hz i
  have hprod_le {a b : ι → ℝ} (ha : ∀ i, -3 ≤ a i) (hb : ∀ i, b i ≤ 3) (hle : ∀ i, a i ≤ b i) :
      ∏ i, bpSqrtRatio ε (b i) ≤ ∏ i, bpSqrtRatio ε (a i) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ bpSqrtRatio_nonneg _ _) fun i _ ↦ hanti
      (hdom ⟨ha i, (hle i).trans (hb i)⟩) (hdom ⟨(ha i).trans (hle i), hb i⟩) (hle i)
  have hlo1 := hprod_le (fun i ↦ by rw [untruncLow_def]; linarith [(hx i).1, hz_abs i, (hm i).2])
    (fun i ↦ by linarith [(hx i).2])
    fun i ↦ (untruncLow_def (x i) (z i)).symm ▸ sub_le_self _ (abs_nonneg _)
  have hlo2 := hprod_le (fun i ↦ by linarith [(hx i).1, (hm i).2])
    (fun i ↦ by rw [untruncLow_def]; linarith [(hx i).2, abs_nonneg (x i - z i)])
    fun i ↦ (untruncLow_def (x i) (z i)).symm ▸ sub_le_sub_left (hz_abs i) (x i)
  have hhi1 := hprod_le
    (fun i ↦ by rw [untruncHigh_def]; linarith [(hx i).1, abs_nonneg (x i - z i)])
    (fun i ↦ by linarith [(hx i).2, (hm i).2])
    fun i ↦ (untruncHigh_def (x i) (z i)).symm ▸ add_le_add le_rfl (hz_abs i)
  have hhi2 := hprod_le (fun i ↦ by linarith [(hx i).1])
    (fun i ↦ by rw [untruncHigh_def]; linarith [(hx i).2, hz_abs i, (hm i).2])
    fun i ↦ (untruncHigh_def (x i) (z i)).symm ▸ le_add_of_nonneg_right (abs_nonneg _)
  have hz_max := abs_prod_bpSqrtRatio_sub_le_max_of_le hε₀ (x := x) (z := z)
    (y_lo := fun i ↦ x i - m i) (y_hi := fun i ↦ x i + m i)
    (fun i ↦ by linarith [(abs_le.mp (hz i)).1]) (fun i ↦ by linarith [(abs_le.mp (hz i)).2])
    (fun i ↦ (hdom ⟨by linarith [(hx i).1, (hm i).2], by linarith [(hx i).2, (hm i).1]⟩).1)
    (fun i ↦ (hdom ⟨by linarith [(hx i).1, (hm i).1], by linarith [(hx i).2, (hm i).2]⟩).2)
  refine ⟨?_, ?_, hz_max.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo1), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hlo1.trans hlo2))]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hhi2), abs_of_nonneg (sub_nonneg.mpr (hhi1.trans hhi2))]
    linarith

/-- **General child-independent small-`ε` contraction engine:** for any spin-flip invariant
childwise error bound `M : LeafVec d r → LeafVec d r → ℝ` in `[0, 2]` with mean `ξ ≤ ε / 10`,
both extremal product deviations `X - M` and `X + M` contract by `d * exp(-(1/7)*(d-1)*ε^2)`. -/
theorem bpSqrtRatio_prod_contract_small_of_child_bound {d r : ℕ} {ε ρ : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 18) (hd : 33 < ε ^ 2 * (d : ℝ))
    (M : LeafVec d r → LeafVec d r → ℝ) (hM_bdd : ∀ σ x, M σ x ∈ Set.Icc (0 : ℝ) 2)
    (hM_flip : ∀ σ x, M (flipConfig σ) x = M σ x)
    (hξ : ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) ≤ ε / 10) :
    (∫ q, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i))) -
        (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i) -
          M (childLeafSlice q.1 i) (childLeafSlice q.2 i)))|
        ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)) ∧
    (∫ q, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i))) -
        (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i) +
          M (childLeafSlice q.1 i) (childLeafSlice q.2 i)))|
        ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)) := by
  have hε_pos : 0 < ε := lt_of_le_of_ne hε₀ fun h0 ↦ by subst h0; norm_num at hd
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd_ge1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num at hd
  let ξ : ℝ := ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)
  have hξ_nn : 0 ≤ ξ := integral_nonneg fun q ↦ (hM_bdd q.1 q.2).1
  have hchild_M : ∫ w, M w.1 w.2 ∂(childSubtreeCoinsMeasure d ε ρ r) = ξ :=
    integral_childSubtreeCoins_of_flip_invariant d ε ρ r hM_flip
  have hE_le : ∫ w, bpSqrtRatio ε (bpBelief ε r w.1 - M w.1 w.2)
      ∂(childSubtreeCoinsMeasure d ε ρ r) ≤ Real.exp (-(1 / 7 : ℝ) * ε ^ 2) := by
    have hpt (w : LeafVec d r × LeafVec d r) : bpSqrtRatio ε (bpBelief ε r w.1 - M w.1 w.2) ≤
        (1 + (3 / 5 : ℝ) * ε ^ 2) + (-ε * bpBelief ε r w.1) +
          (ε + (12 / 5 : ℝ) * ε ^ 2) * M w.1 w.2 := by
      have hx := bpBelief_mem_Icc hε_icc r w.1; have hm := hM_bdd w.1 w.2
      have habs : |bpBelief ε r w.1 - M w.1 w.2| ≤ 3 :=
        abs_le.mpr ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩
      have hdom : |ε * (bpBelief ε r w.1 - M w.1 w.2)| ≤ 1 / 6 := by
        rw [abs_mul, abs_of_nonneg hε₀]; nlinarith
      have hquad := bpSqrtRatio_one_le_quadratic hdom; rw [← bpSqrtRatio_def, mul_pow] at hquad
      nlinarith [show (bpBelief ε r w.1 - M w.1 w.2) ^ 2 ≤ 1 + 4 * M w.1 w.2 by
        nlinarith [hx.1, hx.2, hm.1, hm.2], show 0 ≤ (3 / 5 : ℝ) * ε ^ 2 by positivity]
    have hint := integral_mono .of_finite .of_finite hpt (μ := childSubtreeCoinsMeasure d ε ρ r)
    have hX := integral_bpBelief_child_cond_true_ge ρ ⟨hε_pos, by linarith⟩ hd.le r
    rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_const_mul, hchild_M] at hint
    exact (hint.trans (by nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_left hX hε₀,
      mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ ε + 12 / 5 * ε ^ 2)] :
      _ ≤ -(1 / 7 : ℝ) * ε ^ 2 + 1)).trans (Real.add_one_le_exp _)
  have hE_nn : 0 ≤ ∫ w, bpSqrtRatio ε (bpBelief ε r w.1 - M w.1 w.2)
      ∂(childSubtreeCoinsMeasure d ε ρ r) := integral_nonneg fun _ ↦ bpSqrtRatio_nonneg _ _
  have hsum_bound : ∫ q, (∑ i : Fin d, 3 * ε * M (childLeafSlice q.1 i) (childLeafSlice q.2 i) *
        ∏ j ∈ Finset.univ.erase i, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 j) -
          M (childLeafSlice q.1 j) (childLeafSlice q.2 j)))
      ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) * ξ := by
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) * ξ)
      fun i _ ↦ ?_).trans_eq (by simp [mul_assoc])
    rw [integral_child_mul_erase_condTrueSubtree d ε ρ r i (fun σ x ↦ 3 * ε * M σ x)
      (fun σ x ↦ bpSqrtRatio ε (bpBelief ε r σ - M σ x)), integral_const_mul, hchild_M]
    have hpow : (∫ w, bpSqrtRatio ε (bpBelief ε r w.1 - M w.1 w.2)
        ∂(childSubtreeCoinsMeasure d ε ρ r)) ^ (d - 1) ≤
        Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) :=
      (pow_le_pow_left₀ hE_nn hE_le (d - 1)).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.exp_mul, Nat.cast_sub hd_ge1, Nat.cast_one]; congr 1; ring)
    linarith [mul_le_mul (by nlinarith : 3 * ε * ξ ≤ ξ) hpow (pow_nonneg hE_nn _) hξ_nn]
  have hmem {t : ℝ} (ht : t ∈ Set.Icc (-3 : ℝ) 3) := mem_bpSqrtRatio_dom hε₀ hε₁ ht
  have hpt_diff (s : ℝ) (hs : s = -1 ∨ s = 1) (q : LeafVec d (r + 1) × LeafVec d (r + 1)) :
      |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 i) +
            s * M (childLeafSlice q.1 i) (childLeafSlice q.2 i)))| ≤
        ∑ i : Fin d, 3 * ε * M (childLeafSlice q.1 i) (childLeafSlice q.2 i) *
          ∏ j ∈ Finset.univ.erase i, bpSqrtRatio ε (bpBelief ε r (childLeafSlice q.1 j) -
            M (childLeafSlice q.1 j) (childLeafSlice q.2 j)) := by
    refine (abs_prod_sub_prod_le_sum_erase (fun _ ↦ bpSqrtRatio_nonneg _ _)
      (fun _ ↦ bpSqrtRatio_nonneg _ _)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    let X j := bpBelief ε r (childLeafSlice q.1 j)
    let Mc j := M (childLeafSlice q.1 j) (childLeafSlice q.2 j)
    have hxk k := bpBelief_mem_Icc hε_icc r (childLeafSlice q.1 k)
    have hmk k := hM_bdd (childLeafSlice q.1 k) (childLeafSlice q.2 k)
    have hyk k : X k + s * Mc k ∈ Set.Icc (-3 : ℝ) 3 := by
      rcases hs with rfl | rfl <;> exact ⟨by linarith [(hxk k).1, (hmk k).1, (hmk k).2],
        by linarith [(hxk k).2, (hmk k).1, (hmk k).2]⟩
    have hlip := abs_bpSqrtRatio_sub_le_small hε₀ (by linarith) (u := X i)
      ⟨by linarith [(hxk i).1], by linarith [(hxk i).2]⟩ (hyk i)
    rw [show X i - (X i + s * Mc i) = -(s * Mc i) by ring, abs_neg, abs_mul,
      abs_of_nonneg (hmk i).1, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num,
      one_mul] at hlip; refine mul_le_mul hlip (Finset.prod_le_prod₀
      (fun _ _ ↦ le_max_of_le_left (bpSqrtRatio_nonneg _ _)) fun j _ ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left (bpSqrtRatio_nonneg _ _))
      (mul_nonneg (by positivity) (hmk i).1)
    have hlo : X j - Mc j ∈ Set.Icc (-3 : ℝ) 3 :=
      ⟨by linarith [(hxk j).1, (hmk j).2], by linarith [(hxk j).2, (hmk j).1]⟩
    exact max_le (antitoneOn_bpSqrtRatio hε₀ (hmem hlo)
        (hmem ⟨by linarith [(hxk j).1], by linarith [(hxk j).2]⟩) (by linarith [(hmk j).1]))
      (antitoneOn_bpSqrtRatio hε₀ (hmem hlo) (hmem (hyk j))
        (by rcases hs with rfl | rfl <;> linarith [(hmk j).1]))
  exact ⟨(integral_mono .of_finite .of_finite fun q ↦ by
      simpa [sub_eq_add_neg] using hpt_diff (-1) (Or.inl rfl) q).trans hsum_bound,
    (integral_mono .of_finite .of_finite fun q ↦ by simpa using hpt_diff 1 (Or.inr rfl) q).trans
      hsum_bound⟩

/-- **Small-`ε` inductive contraction (`lem:contract-induct`):** for `ε ∈ (0, 1 / 18]`,
`33 < ε ^ 2 * d`, and child expected adversarial error `ξ ≤ ε / 10`, both `untruncLow` and
`untruncHigh` product deviations contract by `d * exp(-(1 / 7) * (d - 1) * ε ^ 2)`. -/
theorem lem_contract_induct {d r : ℕ} {ε ρ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 18)) (hd : 33 < ε ^ 2 * (d : ℝ))
    (hξ : expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) ≤ ε / 10) :
    (∫ p, advMax (fun τ' ↦
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice p.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (untruncLow (bpBelief ε r (childLeafSlice p.1 i))
            (bpBelief ε r (childLeafSlice τ' i))))|) p.1 p.2
        ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) ∧
    (∫ p, advMax (fun τ' ↦
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice p.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (untruncHigh (bpBelief ε r (childLeafSlice p.1 i))
            (bpBelief ε r (childLeafSlice τ' i))))|) p.1 p.2
        ∂(condTrueSubtreeCoinsMeasure d ε ρ (r + 1)) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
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
  have hbase := bpSqrtRatio_prod_contract_small_of_child_bound hε.1.le hε.2 hd M hM_bdd hM_flip hξ
  rw [hξ_eq] at hbase
  have hex (p : LeafVec d (r + 1) × LeafVec d (r + 1)) (τ' : LeafVec d (r + 1))
      (hadm : SemirandomAdmissible p.1 p.2 τ') :=
    abs_prod_bpSqrtRatio_sub_le_extremal hε.1.le hε.2
      (x := fun i ↦ bpBelief ε r (childLeafSlice p.1 i)) (z := fun i ↦ bpBelief ε r
        (childLeafSlice τ' i)) (m := fun i ↦ M (childLeafSlice p.1 i) (childLeafSlice p.2 i))
      (fun i ↦ bpBelief_mem_Icc hε_icc r _) (fun i ↦ hM_bdd _ _) fun i ↦ by
        rw [abs_sub_comm]
        exact le_advMax (f := fun w ↦ |bpBelief ε r (childLeafSlice p.1 i) - bpBelief ε r w|)
          (semirandomAdmissible_childLeafSlice hadm i)
  exact ⟨(integral_mono .of_finite .of_finite fun p ↦ advMax_le fun _ h ↦ (hex p _ h).1).trans
    hbase.1, (integral_mono .of_finite .of_finite fun p ↦
      advMax_le fun _ h ↦ (hex p _ h).2.1).trans hbase.2⟩

/-- Subtree conditional form of `lem_contract_induct` at depth `s + (r + 1)` and vertex
`u : Fin s → Fin d`. -/
theorem lem_contract_induct_subtree {d s r : ℕ} (u : Fin s → Fin d) {ε ρ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 18)) (hd : 33 < ε ^ 2 * (d : ℝ))
    (hξ : expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) ≤ ε / 10) :
    (expectedAdvMaxSubtreeCondTrue d ε ρ s (r + 1) u (fun σ τ' ↦
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
          (∏ i : Fin d, bpSqrtRatio ε (untruncLow (bpBelief ε r (childLeafSlice σ i))
            (bpBelief ε r (childLeafSlice τ' i))))|) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) ∧
    (expectedAdvMaxSubtreeCondTrue d ε ρ s (r + 1) u (fun σ τ' ↦
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
          (∏ i : Fin d, bpSqrtRatio ε (untruncHigh (bpBelief ε r (childLeafSlice σ i))
            (bpBelief ε r (childLeafSlice τ' i))))|) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|)) := by
  rw [expectedAdvMaxSubtreeCondTrue_eq_condTrue, expectedAdvMaxSubtreeCondTrue_eq_condTrue]
  exact lem_contract_induct hε hd hξ

/-! ### 4. Small-`ε` semirandom contraction theorem (`lem:small-eps`) -/

private lemma expectedAdvMax_bpBelief_succ_le_small {d r : ℕ} {ε ρ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 18)) (hd : 33 < ε ^ 2 * (d : ℝ))
    (hξ : expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) ≤ ε / 10) :
    expectedAdvMax d ε ρ (r + 1) (fun σ τ ↦ |bpBelief ε (r + 1) σ - bpBelief ε (r + 1) τ|) ≤
      8 * (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedAdvMax d ε ρ r (fun σ τ ↦ |bpBelief ε r σ - bpBelief ε r τ|) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  rw [expectedAdvMax_eq_condTrue_of_flip d ε ρ (r + 1) (abs_bpBelief_flip_inv d (r + 1) ε)]
  let L (σ τ' : LeafVec d (r + 1)) : ℝ :=
    |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
      (∏ i : Fin d, bpSqrtRatio ε (untruncLow (bpBelief ε r (childLeafSlice σ i))
        (bpBelief ε r (childLeafSlice τ' i))))|
  let H (σ τ' : LeafVec d (r + 1)) : ℝ :=
    |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε r (childLeafSlice σ i))) -
      (∏ i : Fin d, bpSqrtRatio ε (untruncHigh (bpBelief ε r (childLeafSlice σ i))
        (bpBelief ε r (childLeafSlice τ' i))))|
  have hdom (σ : LeafVec d (r + 1)) (i : Fin d) :
      |ε * bpBelief ε r (childLeafSlice σ i)| < 1 := by
    rw [abs_mul, abs_of_nonneg hε.1.le]
    exact (mul_le_of_le_one_right hε.1.le (abs_le.mpr (bpBelief_mem_Icc hε_icc r _))).trans_lt
      (by linarith [hε.2])
  have hprod_nn (σ : LeafVec d (r + 1)) : 0 ≤ ∏ i : Fin d, (1 - ε * bpBelief ε r
      (childLeafSlice σ i)) / (1 + ε * bpBelief ε r (childLeafSlice σ i)) :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [(abs_lt.mp (hdom σ i)).2])
      (by linarith [(abs_lt.mp (hdom σ i)).1])
  have h1 (p : LeafVec d (r + 1) × LeafVec d (r + 1)) (τ' : LeafVec d (r + 1)) :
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
    have hbx i := bpBelief_mem_Icc hε_icc r (childLeafSlice p.1 i)
    have hbz i := bpBelief_mem_Icc hε_icc r (childLeafSlice τ' i)
    have hstep2 := abs_prod_bpSqrtRatio_sub_le_max hε.1.le (x := X) (z := Z)
      (fun i ↦ by rw [← untruncLow_def]; nlinarith [hε.1, hε.2, (untruncLow_mem_Icc_three
        (hbx i) (hbz i)).1])
      (fun i ↦ by rw [← untruncHigh_def]; nlinarith [hε.1, hε.2, (untruncHigh_mem_Icc_three
        (hbx i) (hbz i)).2])
    simp_rw [← untruncLow_def, ← untruncHigh_def] at hstep2
    exact hstep1.trans ((mul_le_mul_of_nonneg_left (hstep2.trans (max_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))))
      (by norm_num)).trans_eq (by ring))
  have hint := integral_mono (.of_finite : Integrable _ (condTrueSubtreeCoinsMeasure d ε ρ (r + 1)))
    .of_finite fun p ↦ (advMax_mono fun τ' _ ↦ h1 p τ').trans ((advMax_add_le _ _ p.1 p.2).trans
      (by rw [advMax_const_mul (by norm_num), advMax_const_mul (by norm_num)]))
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul] at hint
  dsimp [L, H] at hint; have hind := lem_contract_induct hε hd hξ; linarith [hind.1, hind.2]

private lemma expectedAdvMax_bpBelief_fin_one_le (t : ℕ) {ε ρ : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    expectedAdvMax 1 ε ρ t (fun σ τ ↦ |bpBelief ε t σ - bpBelief ε t τ|) ≤ 2 * ε ^ t := by
  have hval : ∀ (k : ℕ) (σ : LeafVec 1 k), |bpBelief ε k σ| = ε ^ k := by
    intro k; induction k with
    | zero => intro σ; rw [bpBelief_def, bpFromLeaves_zero, abs_isingSpin, pow_zero]
    | succ k ih =>
      intro σ; set y := bpFromLeaves ε k (childLeafSlice (fun v ↦ isingSpin (σ v)) 0)
      rw [bpBelief_def, bpFromLeaves_succ, bpStep_def, Fin.prod_univ_one, Fin.prod_univ_one,
        show (1 + ε * y) - (1 - ε * y) = 2 * (ε * y) by ring,
        show (1 + ε * y) + (1 - ε * y) = 2 by ring, mul_div_cancel_left₀ _ two_ne_zero,
        abs_mul, abs_of_nonneg hε.1, show y = bpBelief ε k (childLeafSlice σ 0) from rfl,
        ih (childLeafSlice σ 0), pow_succ']
  rw [expectedAdvMax_def]
  exact (integral_mono .of_finite .of_finite (g := fun _ ↦ 2 * ε ^ t) fun p ↦ advMax_le
    fun τ' _ ↦ (abs_sub _ _).trans_eq (by rw [hval t p.2.1, hval t τ']; ring)).trans
    (by simp [probReal_univ])

private lemma threshold_pow_half_le_delta {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : max 0 (2 * Real.log (1 / δ)) ≤ (k : ℝ)) : (1 / 2 : ℝ) ^ k ≤ δ := by
  rcases le_or_gt 1 δ with h1δ | hδ1
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans h1δ
  · rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k), ← Real.exp_log hδ,
      Real.exp_le_exp, Real.log_pow, one_div, Real.log_inv]
    have hk' := (le_max_right (0 : ℝ) _).trans hk; rw [one_div, Real.log_inv] at hk'
    nlinarith [Real.log_neg hδ hδ1, Real.log_two_gt_d9]

/-- Explicit-constant form of `lem_small_eps` (`C = 5280`, `ε_star = 1 / 18`) valid for all
`d : ℕ`, `ε ∈ (0, 1 / 18]`, `0 ≤ ρ ≤ ε / 4`, and `0 < δ`. -/
theorem lem_small_eps_explicit {d : ℕ} {ε ρ δ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 18)) (hd : 5280 * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ))
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ ε / 4) (hδ : 0 < δ) :
    ∃ t_0 : ℕ, (t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) ∧
      ∀ t ≥ t_0, expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤
        δ := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  rcases le_or_gt 2 δ with hδ2 | hδ2
  · exact ⟨0, by simp, fun t _ ↦ expectedAdvMax_def _ _ _ _ _ ▸ (integral_mono .of_finite
      .of_finite (g := fun _ ↦ δ) fun p ↦ advMax_le fun τ' _ ↦
        (abs_bpBelief_sub_le_two hε_icc t p.2.1 τ').trans hδ2).trans (by simp [probReal_univ])⟩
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
  by_cases hd0 : d = 0
  · subst hd0; simp only [bpBelief_fin_zero_eq_zero ε (by omega : 1 ≤ 1 + k), sub_self, abs_zero,
      advMax_const, expectedAdvMax_def, integral_zero, hδ.le]
  by_cases hd1 : d = 1
  · subst hd1
    exact (expectedAdvMax_bpBelief_fin_one_le (1 + k) (ρ := ρ)
      ⟨hε.1.le, by linarith [hε.2]⟩).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      hε.1.le (by linarith [hε.2] : ε ≤ 1 / 2) _) (by norm_num)).trans (le_trans (le_of_eq (by
      rw [pow_add, pow_one]; ring)) hpow_le))
  have hd2 : 2 ≤ d := by omega
  have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have h1m : 0 < 1 - ε := by linarith [hε.2]
  have hlog_div : Real.log ((d : ℝ) / (1 - ε)) ≤ 2 * Real.log (d : ℝ) :=
    (Real.log_le_log (div_pos (by positivity) h1m) ((div_le_iff₀ h1m).mpr
      (by nlinarith [hε.2] : (d : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) * (1 - ε)))).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hd_base : 2640 * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) := by linarith
  have hd_33 : 33 < ε ^ 2 * (d : ℝ) := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hd2r, Real.log_two_gt_d9]
  have hcontr : 8 * (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) ≤ 1 / 2 := by
    have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 :=
      (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hd2r 4)
    have h16 : 16 * (d : ℝ) ≤ Real.exp ((1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) :=
      (by nlinarith : 16 * (d : ℝ) ≤ (d : ℝ) ^ 5).trans
        ((show Real.exp ((5 : ℕ) * Real.log (d : ℝ)) = (d : ℝ) ^ 5 by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]) ▸ Real.exp_le_exp.mpr (by
          norm_num; nlinarith [sq_pos_of_pos hε.1, Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)]))
    rw [show -(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2 = -((1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) by
      ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hΦ1 : expectedAdvMax d ε ρ 1 (fun σ τ ↦ |bpBelief ε 1 σ - bpBelief ε 1 τ|) ≤ ε / 10 := by
    rw [expectedAdvMax_eq_condTrue_of_flip d ε ρ 1 (abs_bpBelief_flip_inv d 1 ε)]
    refine (condTrueSubtreeCoinsMeasure_bpBelief_one_le_explicit ⟨hε.1, by linarith [hε.2]⟩
      hρ₀ hρ₁ hd_base).trans ((div_le_div_of_nonneg_right (Real.rpow_le_one h1m.le
      (by linarith [hε.1]) (by norm_num)) (by positivity)).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show ε ^ 2 ≤ ε by nlinarith [hε.1, hε.2]]
  have hΦ_ind (m : ℕ) : expectedAdvMax d ε ρ (1 + m) (fun σ τ ↦ |bpBelief ε (1 + m) σ -
      bpBelief ε (1 + m) τ|) ≤ (1 / 2 : ℝ) ^ m * (ε / 10) := by
    induction m with
    | zero => simpa using hΦ1
    | succ m ih =>
      refine (Nat.add_assoc 1 m 1 ▸ expectedAdvMax_bpBelief_succ_le_small hε hd_33 (ih.trans
        (mul_le_of_le_one_left (by positivity [hε.1])
          (pow_le_one₀ (by norm_num) (by norm_num))))).trans ?_
      exact (mul_le_mul hcontr ih (expectedAdvMax_def _ _ _ _ _ ▸ integral_nonneg fun _ ↦
        advMax_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)).trans_eq (by rw [pow_succ']; ring)
  exact ((hΦ_ind k).trans (mul_le_of_le_one_right (pow_nonneg (by norm_num) k)
    (by linarith [hε.2]))).trans hpow_le

/-- **Small-`ε` semirandom contraction:** there exist absolute
constants `C > 0` and `ε_star ∈ (0, 1)` such that whenever `ε ∈ (0, ε_star)`,
`C * log d ≤ ε^2 * d`, `0 ≤ ρ ≤ ε / 4`, and `0 < δ`, for all `t ≥ t_0` with
`t_0 ≤ max 0 (2 * log (1 / δ) + 4)`, the expected adversarial BP error is at most `δ`. -/
theorem lem_small_eps :
    ∃ C > 0, ∃ ε_star ∈ Set.Ioo (0 : ℝ) 1, ∀ (d : ℕ) (ε ρ δ : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) ε_star → C * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) →
      0 ≤ ρ → ρ ≤ ε / 4 → 0 < δ → ∃ t_0 : ℕ, (t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) ∧
        ∀ t ≥ t_0, expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤
          δ :=
  ⟨5280, by norm_num, 1 / 18, ⟨by norm_num, by norm_num⟩, fun _ _ _ _ hε hd hρ₀ hρ₁ hδ ↦
    lem_small_eps_explicit ⟨hε.1, hε.2.le⟩ hd hρ₀ hρ₁ hδ⟩

/-- Variant of `lem_small_eps` under the `C * log (d / (1 - ε)) ≤ ε ^ 2 * d` condition used in
`thm:const-corrupt`. -/
theorem lem_small_eps_of_log_div :
    ∃ C > 0, ∃ ε_star ∈ Set.Ioo (0 : ℝ) 1, ∀ (d : ℕ) (ε ρ δ : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) ε_star → C * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) →
      0 ≤ ρ → ρ ≤ ε / 4 → 0 < δ → ∃ t_0 : ℕ, (t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4) ∧
        ∀ t ≥ t_0, expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤
          δ := by
  refine ⟨5280, by norm_num, 1 / 18, ⟨by norm_num, by norm_num⟩, fun d ε ρ δ hε hd hρ₀ hρ₁ hδ ↦ ?_⟩
  have hlog : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) / (1 - ε)) := by
    cases d <;> [simp; exact Real.log_le_log (by positivity)
      ((le_div_iff₀ (by linarith [hε.2])).mpr (by nlinarith [hε.1]))]
  exact lem_small_eps_explicit ⟨hε.1, hε.2.le⟩ (by linarith) hρ₀ hρ₁ hδ

/-- Quantitative `0 < δ < 2` specialization of `lem_small_eps_of_log_div` with
`(t_0 : ℝ) ≤ 2 * Real.log (1 / δ) + 4`. -/
theorem lem_small_eps_of_lt_two :
    ∃ C > 0, ∃ ε_star ∈ Set.Ioo (0 : ℝ) 1, ∀ (d : ℕ) (ε ρ δ : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) ε_star → C * Real.log ((d : ℝ) / (1 - ε)) ≤ ε ^ 2 * (d : ℝ) →
      0 ≤ ρ → ρ ≤ ε / 4 → δ ∈ Set.Ioo (0 : ℝ) 2 →
      ∃ t_0 : ℕ, (t_0 : ℝ) ≤ 2 * Real.log (1 / δ) + 4 ∧
        ∀ t ≥ t_0, expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) ≤
          δ := by
  obtain ⟨C, hC, ε_star, hεs, hmain⟩ := lem_small_eps_of_log_div
  refine ⟨C, hC, ε_star, hεs, fun d ε ρ δ hε hd hρ₀ hρ₁ hδ ↦ ?_⟩
  obtain ⟨t_0, ht0, hbound⟩ := hmain d ε ρ δ hε hd hρ₀ hρ₁ hδ.1
  have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) (one_div_lt_one_div_of_lt hδ.1 hδ.2)
  rw [one_div, Real.log_inv] at h1; exact ⟨t_0, (max_eq_right (by linarith [Real.log_two_lt_d9] :
    0 ≤ 2 * Real.log (1 / δ) + 4)) ▸ ht0, hbound⟩

end Papers.arxiv_2404_00768
