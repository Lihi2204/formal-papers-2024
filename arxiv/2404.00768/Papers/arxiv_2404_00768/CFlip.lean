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

public import Papers.arxiv_2404_00768.NoisyBP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Robustness Against `c`-Flip Adversaries via Noisy Belief Propagation

Formalizes the large-`ε` noisy-BP contraction and `\label{thm:c-flip}` (`main.tex:1709-1712`,
proof `1746-1822`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2404_00768.exists_noisyBp_cFlip_expected_error_le` and
  `Papers.arxiv_2404_00768.thm_c_flip`.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

private lemma exp_nat_le_three_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
  simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n

private lemma three_pow_neg_le_exp_neg (n : ℕ) : (3 : ℝ) ^ (-(n : ℤ)) ≤ Real.exp (-(n : ℝ)) := by
  rw [zpow_neg, zpow_natCast, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (exp_nat_le_three_pow n)

private lemma prod_ratio_nonneg {ι : Type*} [Fintype ι] {ε : ℝ} {x : ι → ℝ}
    (hx : ∀ i, |ε * x i| < 1) : 0 ≤ ∏ i : ι, (1 - ε * x i) / (1 + ε * x i) :=
  Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [(abs_lt.mp (hx i)).2])
    (by linarith [(abs_lt.mp (hx i)).1])

/-! ### 5. Large-`ε` regime (`1 / 8 < ε < 1`): clean concentration and contraction -/

private lemma prob_finset_card_ge_le {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {d : ℕ} (μ_succ : Measure α) [IsProbabilityMeasure μ_succ]
    (μ_child : Measure β) [IsProbabilityMeasure μ_child] (slice : α → Fin d → β)
    (hprod : ∀ g : Fin d → β → ℝ,
      ∫ a, (∏ i : Fin d, g i (slice a i)) ∂μ_succ = ∏ i : Fin d, ∫ b, g i b ∂μ_child)
    (B : β → Prop) [DecidablePred B] {p : ℝ} (hp : μ_child.real {b | B b} ≤ p) : ∀ {m : ℕ},
    μ_succ.real {a | m ≤ (Finset.univ.filter fun i ↦ B (slice a i)).card} ≤
      (2 : ℝ) ^ d * p ^ m := by
  intro m; classical
  let F : Finset (Fin d) → Set α := fun I ↦ {a | ∀ i ∈ I, B (slice a i)}
  have hsub : {a | m ≤ (Finset.univ.filter fun i ↦ B (slice a i)).card} ⊆
      ⋃ I ∈ Finset.univ.powersetCard m, F I := fun a ha ↦ by
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq ha
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩)
      fun i hi ↦ (Finset.mem_filter.mp (hIsub hi)).2
  have hI_meas (I : Finset (Fin d)) (hI : I ∈ Finset.univ.powersetCard m) :
      μ_succ.real (F I) ≤ p ^ m := by
    let g : Fin d → β → ℝ := fun i b ↦ if i ∈ I then (if B b then 1 else 0) else 1
    have hind : μ_succ.real (F I) = ∫ a, (∏ i : Fin d, g i (slice a i)) ∂μ_succ := by
      rw [← integral_indicator_one (MeasurableSet.of_discrete (s := F I))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      by_cases ha : a ∈ F I
      · rw [Set.indicator_of_mem ha, Pi.one_apply]
        exact (Finset.prod_eq_one fun i _ ↦ by
          by_cases hi : i ∈ I <;> [simpa [g, hi] using ha i hi; simp [g, hi]]).symm
      · rw [Set.indicator_of_notMem ha]; simp only [F, Set.mem_ofPred_eq, not_forall] at ha
        obtain ⟨i, hi, hBi⟩ := ha
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi, hBi])).symm
    have hi_val (i : Fin d) :
        ∫ b, g i b ∂μ_child = if i ∈ I then μ_child.real {b | B b} else 1 := by
      by_cases hi : i ∈ I <;> simp [g, hi, ← probReal_eq_integral_ite, probReal_univ]
    rw [hind, hprod g]; simp_rw [hi_val, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      (Finset.mem_powersetCard.mp hI).2]
    exact pow_le_pow_left₀ measureReal_nonneg hp m
  have hcard : ((Finset.univ.powersetCard m : Finset (Finset (Fin d))).card : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Finset.card_le_card fun I h ↦
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1).trans_eq (by simp)
  exact ((ENNReal.toReal_mono (measure_ne_top μ_succ _) (measure_mono hsub)).trans
    (measureReal_biUnion_finset_le _ _)).trans (((Finset.sum_le_sum hI_meas).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard (pow_nonneg (measureReal_nonneg.trans hp) m)))

private lemma bpStep_large_clean_bound {d : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη_lt : (1 - ε) / 2 < (2 : ℝ) ^ (-16 : ℤ))
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hbad : (Finset.univ.filter fun i ↦ x i < 1 - (1 - ε) / 2).card < (d + 2) / 3) :
    1 - bpStep ε x ≤ 2 * (27 * ((1 - ε) / 2)) ^ ((d + 2) / 3) := by
  let η := (1 - ε) / 2; let k₀ := (d + 2) / 3
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_le : η ≤ 1 / 6 := hη_lt.le.trans (by norm_num)
  have hε_eq : ε = 1 - 2 * η := by dsimp [η]; ring
  let B := Finset.univ.filter fun i : Fin d ↦ x i < 1 - η
  let G := Finset.univ.filter fun i : Fin d ↦ ¬ (x i < 1 - η)
  have hBG : B.card + G.card = d := by
    simpa [B, G, Fintype.card_fin] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin d ↦ x i < 1 - η)
  have hB_lt : B.card < k₀ := hbad
  have hk0_le : k₀ ≤ G.card - B.card := by omega
  have hd_le : d ≤ 3 * k₀ := by dsimp [k₀]; omega
  have hgood (i : Fin d) (hi : i ∈ G) : (1 - ε * x i) / (1 + ε * x i) ≤ 3 * η := by
    have hεx : (1 - 2 * η) * (1 - η) ≤ ε * x i := (by rw [hε_eq] :
      (1 - 2 * η) * (1 - η) = ε * (1 - η)).trans_le
      (mul_le_mul_of_nonneg_left (by simpa [G] using (Finset.mem_filter.mp hi).2) hε₀.le)
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hη_pos.le (by linarith : 0 ≤ 3 - 7 * η),
      mul_nonneg (sq_nonneg η) hη_pos.le]
  have hbad_f (i : Fin d) : (1 - ε * x i) / (1 + ε * x i) ≤ 1 / η := by
    have hεx : -(1 - 2 * η) ≤ ε * x i := (by rw [hε_eq]; ring :
      -(1 - 2 * η) = ε * (-1)).trans_le (mul_le_mul_of_nonneg_left (hx i).1 hε₀.le)
    rw [div_le_div_iff₀ (by linarith) hη_pos]; nlinarith [(hx i).1]
  have hnn (i : Fin d) : 0 ≤ (1 - ε * x i) / (1 + ε * x i) := by
    refine div_nonneg ?_ ?_ <;> nlinarith [(hx i).1, (hx i).2]
  have hprod_eq : ∏ i : Fin d, (1 - ε * x i) / (1 + ε * x i) =
      (∏ i ∈ G, (1 - ε * x i) / (1 + ε * x i)) * (∏ i ∈ B, (1 - ε * x i) / (1 + ε * x i)) := by
    simpa [B, G, mul_comm] using (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin d ↦ x i < 1 - η) (fun i ↦ (1 - ε * x i) / (1 + ε * x i))).symm
  have hsplit : (3 * η) ^ G.card * (1 / η) ^ B.card = 3 ^ G.card * η ^ (G.card - B.card) := by
    rw [mul_pow, one_div, inv_pow, show η ^ G.card = η ^ (G.card - B.card) * η ^ B.card by
      rw [← pow_add, Nat.sub_add_cancel (by omega : B.card ≤ G.card)]]
    field_simp [pow_ne_zero B.card hη_pos.ne']
  have hR_le : ∏ i : Fin d, (1 - ε * x i) / (1 + ε * x i) ≤ (27 * η) ^ k₀ := by
    rw [hprod_eq]
    calc (∏ i ∈ G, (1 - ε * x i) / (1 + ε * x i)) * (∏ i ∈ B, (1 - ε * x i) / (1 + ε * x i))
        ≤ (3 * η) ^ G.card * (1 / η) ^ B.card := mul_le_mul
          ((Finset.prod_le_prod₀ (fun i _ ↦ hnn i) hgood).trans_eq (by simp))
          ((Finset.prod_le_prod₀ (fun i _ ↦ hnn i) fun i _ ↦ hbad_f i).trans_eq (by simp))
          (Finset.prod_nonneg fun i _ ↦ hnn i) (by positivity)
      _ = 3 ^ G.card * η ^ (G.card - B.card) := hsplit
      _ ≤ 27 ^ k₀ * η ^ k₀ := mul_le_mul ((pow_le_pow_right₀ (by norm_num) (by omega : G.card ≤
        d)).trans
          ((pow_le_pow_right₀ (by norm_num) hd_le).trans_eq (by rw [pow_mul]; norm_num)))
          (pow_le_pow_of_le_one hη_pos.le (by linarith) hk0_le) (by positivity) (by positivity)
      _ = (27 * η) ^ k₀ := (mul_pow 27 η k₀).symm
  have hxs : ∀ i, |ε * x i| < 1 := fun i ↦
    abs_lt.mpr ⟨by nlinarith [(hx i).1, (hx i).2], by nlinarith [(hx i).1, (hx i).2]⟩
  rw [bpStep_eq_two_div_one_add_prod_sub_one hxs]
  let R := ∏ i : Fin d, (1 - ε * x i) / (1 + ε * x i)
  have hR0 : 0 ≤ R := prod_ratio_nonneg hxs
  rw [show 1 - (2 / (1 + R) - 1) = 2 * R / (1 + R) by field_simp [(by linarith : 1 + R ≠ 0)]; ring]
  exact (div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)).trans
    ((div_one _).trans_le (mul_le_mul_of_nonneg_left hR_le (by norm_num)))

private lemma clean_largeEps_concentration {d : ℕ} (hd : 2 ^ 80 ≤ d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη_lt : (1 - ε) / 2 < (2 : ℝ) ^ (-16 : ℤ)) :
    ∀ k : ℕ,
      (leafBroadcastCondMeasure (Fin d) ε k true).real {σ | bpBelief ε k σ < 1 - (1 - ε) / 2} ≤
          (16 * ((1 - ε) / 2)) ^ ((d + 2) / 3) ∧
        (leafBroadcastCondMeasure (Fin d) ε (k + 1) true).real
            {σ | (d + 2) / 3 ≤ (Finset.univ.filter fun i ↦
              bpBelief ε k (childLeafSlice σ i) < 1 - (1 - ε) / 2).card} ≤
          (16 * ((1 - ε) / 2)) ^ ((d + 2) / 3) ∧
        (1 ≤ k → 1 - ∫ p, (bpBelief ε k p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε k) ≤
          4 * (27 * ((1 - ε) / 2)) ^ ((d + 2) / 3)) := by
  let η := (1 - ε) / 2; let k₀ := (d + 2) / 3
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε₁.le⟩
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hk1 : 1 ≤ k₀ := by dsimp [k₀]; omega
  have h27 : 27 * η ≤ (2 : ℝ) ^ (-11 : ℤ) := by dsimp [η]; norm_num at hη_lt ⊢; linarith
  have h16 : 16 * η ≤ (2 : ℝ) ^ (-12 : ℤ) := by dsimp [η]; norm_num at hη_lt ⊢; linarith
  have htail : 2 * (27 * η) ^ k₀ < η := by
    have hp := (pow_le_pow_left₀ (by positivity) h27 (k₀ - 1)).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp [k₀]; omega : 10 ≤ k₀ - 1))
    calc 2 * (27 * η) ^ k₀ = (2 * 27 * (27 * η) ^ (k₀ - 1)) * η := by
          conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]
          ring
      _ ≤ (2 * 27 * ((2 : ℝ) ^ (-11 : ℤ)) ^ 10) * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hη_pos.le
      _ < η := by linarith [mul_lt_mul_of_pos_right (by norm_num :
          2 * 27 * ((2 : ℝ) ^ (-11 : ℤ)) ^ 10 < (1 : ℝ)) hη_pos]
  have h16_le : (16 * η) ^ k₀ ≤ η := by
    have hp := (pow_le_pow_left₀ (by positivity) h16 (k₀ - 1)).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp [k₀]; omega : 10 ≤ k₀ - 1))
    calc (16 * η) ^ k₀ = (16 * (16 * η) ^ (k₀ - 1)) * η := by
          conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]
          ring
      _ ≤ (16 * ((2 : ℝ) ^ (-12 : ℤ)) ^ 10) * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hη_pos.le
      _ ≤ η := (mul_le_mul_of_nonneg_right (by norm_num :
          (16 : ℝ) * ((2 : ℝ) ^ (-12 : ℤ)) ^ 10 ≤ 1) hη_pos.le).trans_eq (one_mul η)
  have hchild_step (r : ℕ)
      (ih : (leafBroadcastCondMeasure (Fin d) ε r true).real {σ | bpBelief ε r σ < 1 - η} ≤
        (16 * η) ^ k₀) :
      (leafBroadcastCondMeasure (Fin d) ε (r + 1) true).real {σ | k₀ ≤ (Finset.univ.filter fun i ↦
        bpBelief ε r (childLeafSlice σ i) < 1 - η).card} ≤ (16 * η) ^ k₀ := by
    let q := (edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)
    have hq : q.toMeasure.real {σ : LeafVec d r | bpBelief ε r σ < 1 - η} ≤ 2 * η := by
      have hb := prob_edgeStep_bind_le hε_icc (leafBroadcastCondPMF (Fin d) ε r)
        {σ : LeafVec d r | bpBelief ε r σ < 1 - η}
      rw [← leafBroadcastCondMeasure_def] at hb; change _ ≤ _ + η at hb; linarith [ih, h16_le]
    have hprod (g : Fin d → LeafVec d r → ℝ) :
        ∫ σ, (∏ i : Fin d, g i (childLeafSlice σ i))
            ∂(leafBroadcastCondMeasure (Fin d) ε (r + 1) true) =
          ∏ i : Fin d, ∫ τ, g i τ ∂q.toMeasure := by
      have hmap : (leafBroadcastCondPMF (Fin d) ε (r + 1) true).map (leafConsEquiv (Fin d) Bool r) =
          PMF.pi (fun _ : Fin d ↦ q) := by
        rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp,
          show (leafConsEquiv (Fin d) Bool r ∘ (leafConsEquiv (Fin d) Bool r).symm) = id from
            funext (Equiv.apply_symm_apply _), PMF.map_id]
      rw [leafBroadcastCondMeasure_def]
      change ∫ σ, (∏ i : Fin d, g i (leafConsEquiv (Fin d) Bool r σ i))
          ∂(leafBroadcastCondPMF (Fin d) ε (r + 1) true).toMeasure = _
      rw [integral_pushforward_pmf_local _ (leafConsEquiv (Fin d) Bool r) (measurable_of_finite _)
        (fun w ↦ ∏ i : Fin d, g i (w i)), hmap, integral_prod_pi_pmf]
    have hpi := prob_finset_card_ge_le (leafBroadcastCondMeasure (Fin d) ε (r + 1) true) q.toMeasure
      childLeafSlice hprod (fun σ ↦ bpBelief ε r σ < 1 - η) hq (m := k₀)
    have h2d : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (3 * k₀) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [k₀]; omega)
    exact hpi.trans ((mul_le_mul_of_nonneg_right h2d (by positivity)).trans_eq
      (by rw [pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num, ← mul_pow]; ring_nf))
  have hprob : ∀ k : ℕ,
      (leafBroadcastCondMeasure (Fin d) ε k true).real {σ | bpBelief ε k σ < 1 - η} ≤
        (16 * η) ^ k₀ := by
    intro k; induction k with
    | zero =>
      have h0 :
          (leafBroadcastCondMeasure (Fin d) ε 0 true).real {σ | bpBelief ε 0 σ < 1 - η} = 0 := by
        rw [leafBroadcastCondMeasure_def, leafBroadcastCondPMF_zero, PMF.toMeasure_pure,
          Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp [show ¬ bpBelief ε 0 (fun _ ↦ true) < 1 - η by
          simp [bpBelief_def, bpFromLeaves_zero]; linarith]
      rw [h0]; positivity
    | succ r ih =>
      have hsub : {σ : LeafVec d (r + 1) | bpBelief ε (r + 1) σ < 1 - η} ⊆
          {σ | k₀ ≤ (Finset.univ.filter fun i ↦
            bpBelief ε r (childLeafSlice σ i) < 1 - η).card} := by
        intro σ hσ; by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
        have hbd := bpStep_large_clean_bound hε₀ hε₁ hη_lt
          (fun i ↦ bpBelief_mem_Icc hε_icc r (childLeafSlice σ i)) hlt
        change 1 - bpBelief ε (r + 1) σ ≤ 2 * (27 * η) ^ k₀ at hbd
        linarith [show bpBelief ε (r + 1) σ < 1 - η from hσ, htail]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hchild_step r ih)
  refine fun k ↦ ⟨hprob k, hchild_step k (hprob k), fun hk ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  let μ := leafBroadcastCondMeasure (Fin d) ε (r + 1) true
  let Bc : Set (LeafVec d (r + 1)) :=
    {σ | k₀ ≤ (Finset.univ.filter fun i ↦ bpBelief ε r (childLeafSlice σ i) < 1 - η).card}
  rw [← integral_bpBelief_cond_true_eq_sq (Fin d) hε_icc (r + 1), one_sub_integral_eq]
  have hpw (σ : LeafVec d (r + 1)) :
      1 - bpBelief ε (r + 1) σ ≤ 2 * (27 * η) ^ k₀ + if σ ∈ Bc then (2 : ℝ) else 0 := by
    by_cases hσ : σ ∈ Bc
    · simp only [hσ, ↓reduceIte]
      linarith [(bpBelief_mem_Icc hε_icc (r + 1) σ).1,
        show (0 : ℝ) ≤ 2 * (27 * η) ^ k₀ by positivity]
    · simp only [hσ, ↓reduceIte, add_zero]; simp only [Bc, Set.mem_ofPred_eq, not_le] at hσ
      exact bpStep_large_clean_bound hε₀ hε₁ hη_lt
        (fun i ↦ bpBelief_mem_Icc hε_icc r (childLeafSlice σ i)) hσ
  have hint := (integral_mono (μ := μ) .of_finite .of_finite hpw).trans_eq (by
    rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul,
      integral_ite_const μ (· ∈ Bc) (2 : ℝ), Set.ofPred_mem_eq])
  have hbc : μ.real Bc ≤ (16 * η) ^ k₀ := hchild_step r (hprob r)
  have h16_27 : (16 * η) ^ k₀ ≤ (27 * η) ^ k₀ := pow_le_pow_left₀ (by positivity) (by linarith) k₀
  change _ ≤ 4 * (27 * η) ^ k₀; linarith

private lemma largeEps_l1_factor_le {d : ℕ} {ε M : ℝ} (hε₁ : ε < 1) (hd_gt : (2 : ℝ) ^ 80 < d)
    (hM0 : 0 ≤ M)
    (hM_le : M ≤ min (1 - 5 * (1 / 8 : ℝ) ^ 2 / 24) (2 * ((1 - ε) / 2) ^ (1 / 8 : ℝ))) :
    (4 / (1 - ε) ^ (3 / 2 : ℝ)) * (d : ℝ) * M ^ (d - 1) ≤ Real.exp (-4) := by
  let η := (1 - ε) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hexp4 : (1 / 81 : ℝ) ≤ Real.exp (-4) := (three_pow_neg_le_exp_neg 4).trans_eq' (by norm_num)
  have hd_ge : 2 ^ 80 ≤ d := by
    by_contra! h; exact absurd hd_gt (not_lt.mpr (by exact_mod_cast h.le))
  rcases lt_or_ge η ((2 : ℝ) ^ (-12 : ℤ)) with hη_sm | hη_lg
  · have hM_eta : M ≤ 2 * η ^ (1 / 8 : ℝ) := hM_le.trans (min_le_right _ _)
    have hM_34 : 2 * η ^ (1 / 8 : ℝ) ≤ 3 / 4 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by norm_num) ?_
      rw [mul_pow, ← Real.rpow_natCast (η ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hη_pos.le,
        show (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hη_sm.le (by norm_num)).trans (by norm_num)
    have hM_exp : M ^ (d - 13) ≤ Real.exp (-(((d : ℝ) - 13) / 4)) := by
      calc M ^ (d - 13) ≤ (Real.exp (-(1 / 4 : ℝ))) ^ (d - 13) :=
            pow_le_pow_left₀ hM0 (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) (d - 13)
        _ = Real.exp (-(((d : ℝ) - 13) / 4)) := by
            rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 13 ≤ d)]; push_cast; congr 1; ring
    have hM12 : M ^ 12 ≤ (2 : ℝ) ^ 12 * η ^ (3 / 2 : ℝ) :=
      (pow_le_pow_left₀ hM0 hM_eta 12).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (η ^ (1 / 8 : ℝ)) 12, ← Real.rpow_mul hη_pos.le]
        norm_num)
    have htail : Real.exp (-(((d : ℝ) - 13) / 4)) ≤ 256 * 256 / ((d : ℝ) / 2) ^ 4 :=
      ((Real.exp_le_exp.mpr (neg_le_neg (by linarith : (d : ℝ) / 8 ≤ ((d : ℝ) - 13) / 4))).trans
        (exp_neg_le_div_pow_four (by positivity))).trans_eq (by ring)
    have hnum : (4 * (2 : ℝ) ^ 12) * (d : ℝ) * (256 * 256 / ((d : ℝ) / 2) ^ 4) ≤ 1 / 81 := by
      rw [show (4 * (2 : ℝ) ^ 12) * (d : ℝ) * (256 * 256 / ((d : ℝ) / 2) ^ 4) =
        (2 ^ 34 : ℝ) / (d : ℝ) ^ 3 by field_simp [show (d : ℝ) ≠ 0 by positivity]; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hd_gt.le 3)).trans (by norm_num)
    have hcancel : (d : ℝ) * ((4 / η ^ (3 / 2 : ℝ)) * ((2 : ℝ) ^ 12 * η ^ (3 / 2 : ℝ))) *
          (256 * 256 / ((d : ℝ) / 2) ^ 4) =
        (4 * (2 : ℝ) ^ 12) * (d : ℝ) * (256 * 256 / ((d : ℝ) / 2) ^ 4) := by
      field_simp [(Real.rpow_pos_of_pos hη_pos _).ne']
    calc (4 / (1 - ε) ^ (3 / 2 : ℝ)) * (d : ℝ) * M ^ (d - 1)
        = (d : ℝ) * ((4 / (1 - ε) ^ (3 / 2 : ℝ)) * M ^ 12) * M ^ (d - 13) := by
            rw [show M ^ (d - 1) = M ^ 12 * M ^ (d - 13) by
              rw [← pow_add, show 12 + (d - 13) = d - 1 by omega]]; ring
      _ ≤ (d : ℝ) * ((4 / η ^ (3 / 2 : ℝ)) * ((2 : ℝ) ^ 12 * η ^ (3 / 2 : ℝ))) *
            (256 * 256 / ((d : ℝ) / 2) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_left (by norm_num)
            (Real.rpow_pos_of_pos hη_pos _) (Real.rpow_le_rpow hη_pos.le (by dsimp [η]; linarith)
              (by norm_num))) hM12 (by positivity) (by positivity)) (by positivity))
            (hM_exp.trans htail) (by positivity) (by positivity)
      _ ≤ Real.exp (-4) := hcancel.trans_le (hnum.trans hexp4)
  · have hM_le1 : M ≤ 1 - 5 * (1 / 8 : ℝ) ^ 2 / 24 := hM_le.trans (min_le_left _ _)
    have hM_exp : M ^ (d - 1) ≤ Real.exp (-(((d : ℝ) - 1) * (5 / 1536))) := by
      calc M ^ (d - 1) ≤ (Real.exp (-(5 / 1536 : ℝ))) ^ (d - 1) :=
            pow_le_pow_left₀ hM0 (by linarith [Real.add_one_le_exp (-(5 / 1536 : ℝ))]) (d - 1)
        _ = Real.exp (-(((d : ℝ) - 1) * (5 / 1536))) := by
            rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; congr 1; ring
    have htail : Real.exp (-(((d : ℝ) - 1) * (5 / 1536))) ≤ 256 * 1024 ^ 4 / (d : ℝ) ^ 4 :=
      ((Real.exp_le_exp.mpr (neg_le_neg (by linarith :
        (d : ℝ) / 1024 ≤ ((d : ℝ) - 1) * (5 / 1536)))).trans
        (exp_neg_le_div_pow_four (by positivity))).trans_eq (by ring)
    have h2_12 : (2 : ℝ) ^ (-12 : ℝ) ≤ 1 - ε := by
      rw [show (-12 : ℝ) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      dsimp [η] at hη_lg; norm_num at hη_lg ⊢; linarith
    have hden : (2 : ℝ) ^ (-18 : ℤ) ≤ (1 - ε) ^ (3 / 2 : ℝ) := by
      calc (2 : ℝ) ^ (-18 : ℤ) = (2 : ℝ) ^ ((-12 : ℝ) * (3 / 2 : ℝ)) := by
            rw [show (-12 : ℝ) * (3 / 2 : ℝ) = ((-18 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        _ = ((2 : ℝ) ^ (-12 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_mul (by positivity) _ _
        _ ≤ (1 - ε) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2_12 (by norm_num)
    have hnum : (4 / (2 : ℝ) ^ (-18 : ℤ)) * (d : ℝ) * (256 * 1024 ^ 4 / (d : ℝ) ^ 4) ≤ 1 / 81 := by
      rw [show (4 / (2 : ℝ) ^ (-18 : ℤ)) * (d : ℝ) * (256 * 1024 ^ 4 / (d : ℝ) ^ 4) =
        (2 ^ 68 : ℝ) / (d : ℝ) ^ 3 by field_simp [show (d : ℝ) ≠ 0 by positivity]; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hd_gt.le 3)).trans (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) hden) (by positivity)) (hM_exp.trans htail) (by positivity)
      (by positivity)).trans (hnum.trans hexp4)

private lemma largeEps_M_le {d k : ℕ} {ε ψ : ℝ} (hε₀ : 1 / 8 < ε) (hε₁ : ε < 1)
    (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) (hC : (2 : ℝ) ^ 80 < ε ^ 2 * (d : ℝ))
    (hv : cleanNoisyL1 d ε ψ k ≤
      (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8) * ((1 - ε) / 2) ^ (3 / 4 : ℝ) * largeEpsNu ε (1 / 8)) :
    ∫ q, max (bpSqrtRatio ε (bpBelief ε k q.1))
        (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2)) ∂(childCleanNoisyMeasure d ε ψ k) ≤
      min (1 - 5 * (1 / 8 : ℝ) ^ 2 / 24) (2 * ((1 - ε) / 2) ^ (1 / 8 : ℝ)) := by
  have hε_pos : 0 < ε := by linarith
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε₁.le⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], hψ.2.le⟩
  have hd_gt : (2 : ℝ) ^ 80 < d := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd_gt; norm_num at hd_gt
  let η := (1 - ε) / 2; let τ : ℝ := (1 / 8 : ℝ) ^ 2 / 8; let ν := largeEpsNu ε (1 / 8)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hτ_pos : 0 < τ := by norm_num [τ]
  have hν_eq : ν = τ * η ^ (1 / 4 : ℝ) := largeEpsNu_eq_mul_rpow hε₁.le
  have hν_pos : 0 < ν := by rw [hν_eq]; positivity
  have hν_le : ν ≤ 1 / 8 := by
    rw [hν_eq]; nlinarith [Real.rpow_le_one hη_pos.le (by dsimp [η]; linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 4), show τ ≤ 1 / 8 by norm_num [τ]]
  let μ_c := childCleanNoisyMeasure d ε ψ k
  let E : Set (LeafVec d k × LeafVec d k) :=
    {q | min (bpBelief ε k q.1) (noisyBpBelief ε ψ k q.2) < 1 - 2 * ν}
  have hE_sub : E ⊆ {q | bpBelief ε k q.1 < 1 - ν} ∪
      {q | ν < |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2|} := fun q hq ↦ by
    simp only [E, Set.mem_ofPred_eq, Set.mem_union] at hq ⊢; by_contra! h
    rcases min_lt_iff.mp hq with h1 | h2 <;> linarith [h.1, (abs_le.mp h.2).2]
  have hP_clean : (condTrueCleanNoisyMeasure d ε ψ k).real {q | bpBelief ε k q.1 < 1 - ν} ≤
      (1 / 2 : ℝ) * τ * η ^ (3 / 4 : ℝ) := by
    have h1m : ∫ q, (1 - bpBelief ε k q.1) ∂(condTrueCleanNoisyMeasure d ε ψ k) ≤
        32 * η / (ε ^ 2 * (d : ℝ)) := by
      rw [← one_sub_integral_eq, integral_fst_condTrueCleanNoisy,
        integral_bpBelief_cond_true_eq_sq (Fin d) hε_icc k,
        show 32 * η = 16 * (1 - ε) by dsimp [η]; ring]
      exact one_sub_integral_bpBelief_sq_le hd1 ⟨hε_pos, hε₁⟩ (by linarith) k
    have hmarkov := integral_mono (μ := condTrueCleanNoisyMeasure d ε ψ k) .of_finite .of_finite
      fun q ↦ show (if bpBelief ε k q.1 < 1 - ν then ν else 0) ≤ 1 - bpBelief ε k q.1 by
        split_ifs <;> linarith [(bpBelief_mem_Icc hε_icc k q.1).2]
    rw [integral_ite_const _ _ ν] at hmarkov
    have hη_id : η / η ^ (1 / 4 : ℝ) = η ^ (3 / 4 : ℝ) := by
      rw [show η / η ^ (1 / 4 : ℝ) = η ^ (1 : ℝ) / η ^ (1 / 4 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hη_pos]; norm_num
    have hdiv_ν : (condTrueCleanNoisyMeasure d ε ψ k).real {q | bpBelief ε k q.1 < 1 - ν} ≤
        (32 / (τ * (ε ^ 2 * (d : ℝ)))) * η ^ (3 / 4 : ℝ) := by
      have h1 : (condTrueCleanNoisyMeasure d ε ψ k).real {q | bpBelief ε k q.1 < 1 - ν} * ν ≤
          32 * η / (ε ^ 2 * (d : ℝ)) := by linarith [hmarkov.trans h1m]
      calc (condTrueCleanNoisyMeasure d ε ψ k).real {q | bpBelief ε k q.1 < 1 - ν}
          ≤ (32 * η / (ε ^ 2 * (d : ℝ))) / ν := (le_div_iff₀ hν_pos).mpr h1
        _ = (32 / (τ * (ε ^ 2 * (d : ℝ)))) * (η / η ^ (1 / 4 : ℝ)) := by rw [hν_eq]; ring
        _ = (32 / (τ * (ε ^ 2 * (d : ℝ)))) * η ^ (3 / 4 : ℝ) := by rw [hη_id]
    have hcoef : (32 : ℝ) / (τ * (ε ^ 2 * (d : ℝ))) ≤ (1 / 2 : ℝ) * τ := by
      have : (64 : ℝ) ≤ τ ^ 2 * (ε ^ 2 * (d : ℝ)) := by
        nlinarith [show (64 : ℝ) ≤ τ ^ 2 * 2 ^ 80 by norm_num [τ], sq_nonneg τ]
      rw [div_le_iff₀ (mul_pos hτ_pos (by linarith))]; nlinarith
    exact (hdiv_ν.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))).trans_eq (by ring)
  have hP_l1 : μ_c.real {q | ν < |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2|} ≤
      (1 / 2 : ℝ) * τ * η ^ (3 / 4 : ℝ) := by
    have hint := integral_mono (μ := μ_c) .of_finite .of_finite fun q ↦
      show (if ν < |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2| then ν else 0) ≤
          |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2| by
        split_ifs <;> [linarith; exact abs_nonneg _]
    rw [integral_ite_const _ _ ν, child_cleanNoisyL1 hε_icc k] at hint
    exact ((le_div_iff₀ hν_pos).mpr (by linarith)).trans
      ((div_le_div_of_nonneg_right hv hν_pos.le).trans_eq (mul_div_cancel_right₀ _ hν_pos.ne'))
  have hE_prob : μ_c.real E ≤ τ * η ^ (3 / 4 : ℝ) + η := by
    have h3 := prob_childCleanNoisy_le (d := d) (ψ := ψ) hε_icc k
      (fun q : LeafVec d k × LeafVec d k ↦ bpBelief ε k q.1 < 1 - ν)
    change _ ≤ _ + η at h3
    linarith [measureReal_mono (μ := μ_c) hE_sub, measureReal_union_le (μ := μ_c)
      {q | bpBelief ε k q.1 < 1 - ν} {q | ν < |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2|}]
  have hanti := antitoneOn_bpSqrtRatio hε_pos.le
  have hmem_m1 : (-1 : ℝ) ∈ {x : ℝ | -1 < ε * x ∧ ε * x ≤ 1} := ⟨by linarith, by linarith⟩
  have hmem_nu : 1 - 2 * ν ∈ {x : ℝ | -1 < ε * x ∧ ε * x ≤ 1} := ⟨by nlinarith, by nlinarith⟩
  have hpw_M (q : LeafVec d k × LeafVec d k) :
      max (bpSqrtRatio ε (bpBelief ε k q.1)) (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2)) ≤
        bpSqrtRatio ε (1 - 2 * ν) +
          if q ∈ E then bpSqrtRatio ε (-1) - bpSqrtRatio ε (1 - 2 * ν) else 0 := by
    have hmem_ok {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : x ∈ {y : ℝ | -1 < ε * y ∧ ε * y ≤ 1} :=
      ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
    have hbx := bpBelief_mem_Icc hε_icc k q.1; have hbz := noisyBpBelief_mem_Icc hε_icc hψ_icc k q.2
    have hmx := hmem_ok hbx; have hmz := hmem_ok hbz
    have hmax_eq : max (bpSqrtRatio ε (bpBelief ε k q.1)) (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2))
      =
        bpSqrtRatio ε (min (bpBelief ε k q.1) (noisyBpBelief ε ψ k q.2)) := by
      rcases le_total (bpBelief ε k q.1) (noisyBpBelief ε ψ k q.2) with h | h <;>
        [rw [min_eq_left h, max_eq_left (hanti hmx hmz h)];
         rw [min_eq_right h, max_eq_right (hanti hmz hmx h)]]
    have hmin_ge : (-1 : ℝ) ≤ min (bpBelief ε k q.1) (noisyBpBelief ε ψ k q.2) := le_min hbx.1 hbz.1
    have hmem_min := hmem_ok ⟨hmin_ge, (min_le_left _ _).trans hbx.2⟩
    rw [hmax_eq]; by_cases hq : q ∈ E
    · simp only [hq, ↓reduceIte, add_sub_cancel]; exact hanti hmem_m1 hmem_min hmin_ge
    · simp only [hq, ↓reduceIte, add_zero]; simp only [E, Set.mem_ofPred_eq, not_lt] at hq
      exact hanti hmem_nu hmem_min hq
  have hint := (integral_mono (μ := μ_c) .of_finite .of_finite hpw_M).trans_eq (by
    rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul,
      integral_ite_const μ_c (· ∈ E) _, Set.ofPred_mem_eq])
  have h1 : (∫ q, max (bpSqrtRatio ε (bpBelief ε k q.1))
        (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2)) ∂μ_c) ≤
      bpSqrtRatio ε (1 - 2 * ν) * (1 - τ * η ^ (3 / 4 : ℝ) - η) +
        bpSqrtRatio ε (-1) * (τ * η ^ (3 / 4 : ℝ) + η) := by
    have h_ab : bpSqrtRatio ε (1 - 2 * ν) ≤
      bpSqrtRatio ε (-1) := hanti hmem_m1 hmem_nu (by linarith)
    exact (hint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE_prob (sub_nonneg.mpr
      h_ab)))).trans_eq
      (by ring)
  exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) (bpSqrtRatio_nonneg _
    _))
    le_rfl)).trans (bpSqrtRatio_large_eps_term_le (ε_star := 1 / 8) (by norm_num) ⟨hε₀.le, hε₁⟩)

private lemma largeEps_l1_contraction_step {d k : ℕ} {ε ψ : ℝ}
    (hε₀ : 1 / 8 < ε) (hε₁ : ε < 1) (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1)
    (hC : (2 : ℝ) ^ 80 < ε ^ 2 * (d : ℝ))
    (hv : cleanNoisyL1 d ε ψ k ≤
      (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8) * ((1 - ε) / 2) ^ (3 / 4 : ℝ) * largeEpsNu ε (1 / 8)) :
    cleanNoisyL1 d ε ψ (k + 1) ≤ Real.exp (-4) * cleanNoisyL1 d ε ψ k := by
  have hε_pos : 0 < ε := by linarith
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε₁.le⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], hψ.2.le⟩
  have hd_gt : (2 : ℝ) ^ 80 < d := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  let μ_t := condTrueCleanNoisyMeasure d ε ψ (k + 1); let μ_c := childCleanNoisyMeasure d ε ψ k
  let M : ℝ := ∫ q, max (bpSqrtRatio ε (bpBelief ε k q.1))
    (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2)) ∂μ_c
  have hL1_step : cleanNoisyL1 d ε ψ (k + 1) ≤
      (4 / (1 - ε) ^ (3 / 2 : ℝ)) * (d : ℝ) * M ^ (d - 1) * cleanNoisyL1 d ε ψ k := by
    rw [cleanNoisyL1_def, integral_jointCleanNoisy_of_flip_invariant d ε ψ (k + 1)
      (f := fun σ τ ↦ |bpBelief ε (k + 1) σ - noisyBpBelief ε ψ (k + 1) τ|)
      (fun _ _ ↦ by
        rw [bpBelief_flipConfig, noisyBpBelief_flipConfig, sub_neg_eq_add, neg_add_eq_sub,
          abs_sub_comm])]
    have hpw (q : LeafVec d (k + 1) × LeafVec d (k + 1)) :
        |bpBelief ε (k + 1) q.1 - noisyBpBelief ε ψ (k + 1) q.2| ≤
          (4 / (1 - ε) ^ (3 / 2 : ℝ)) * ∑ i : Fin d,
            ∏ j : Fin d, (if j = i then |bpBelief ε k (childLeafSlice q.1 j) -
                noisyBpBelief ε ψ k (childLeafSlice q.2 j)|
              else max (bpSqrtRatio ε (bpBelief ε k (childLeafSlice q.1 j)))
                (bpSqrtRatio ε (noisyBpBelief ε ψ k (childLeafSlice q.2 j)))) := by
      let xs : Fin d → ℝ := fun i ↦ bpBelief ε k (childLeafSlice q.1 i)
      let zs : Fin d → ℝ := fun i ↦ noisyBpBelief ε ψ k (childLeafSlice q.2 i)
      have hxs : ∀ i, |ε * xs i| < 1 := fun i ↦ by
        have h := bpBelief_mem_Icc hε_icc k (childLeafSlice q.1 i)
        exact abs_lt.mpr ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
      have hzs : ∀ i, |ε * zs i| < 1 := fun i ↦ by
        have h := noisyBpBelief_mem_Icc hε_icc hψ_icc k (childLeafSlice q.2 i)
        exact abs_lt.mpr ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
      have h2 := abs_two_div_one_add_sub_le_sqrt (prod_ratio_nonneg hxs) (prod_ratio_nonneg hzs)
      rw [← prod_bpSqrtRatio_eq_sqrt_prod Finset.univ ε (fun i _ ↦ (abs_lt.mp (hxs i)).1)
            (fun i _ ↦ (abs_lt.mp (hxs i)).2.le),
          ← prod_bpSqrtRatio_eq_sqrt_prod Finset.univ ε (fun i _ ↦ (abs_lt.mp (hzs i)).1)
            (fun i _ ↦ (abs_lt.mp (hzs i)).2.le),
          ← bpStep_eq_two_div_one_add_prod_sub_one hxs,
          ← bpStep_eq_two_div_one_add_prod_sub_one hzs] at h2
      have htele := abs_prod_sub_prod_le_sum_erase (a := fun i ↦ bpSqrtRatio ε (xs i))
        (b := fun i ↦ bpSqrtRatio ε (zs i))
        (fun _ ↦ bpSqrtRatio_nonneg _ _) (fun _ ↦ bpSqrtRatio_nonneg _ _)
      have hsum_le : ∑ i : Fin d, |bpSqrtRatio ε (xs i) - bpSqrtRatio ε (zs i)| *
            ∏ j ∈ Finset.univ.erase i, max (bpSqrtRatio ε (xs j)) (bpSqrtRatio ε (zs j)) ≤
          (1 / (1 - ε) ^ (3 / 2 : ℝ)) * ∑ i : Fin d,
            ∏ j : Fin d, (if j = i then |xs j - zs j|
              else max (bpSqrtRatio ε (xs j)) (bpSqrtRatio ε (zs j))) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlip := abs_bpSqrtRatio_sub_le_large hε_pos hε₁
          (bpBelief_mem_Icc hε_icc k (childLeafSlice q.1 i))
          (noisyBpBelief_mem_Icc hε_icc hψ_icc k (childLeafSlice q.2 i))
        have hprod_eq : |xs i - zs i| * ∏ j ∈ Finset.univ.erase i,
              max (bpSqrtRatio ε (xs j)) (bpSqrtRatio ε (zs j)) =
            ∏ j : Fin d, (if j = i then |xs j - zs j|
              else max (bpSqrtRatio ε (xs j)) (bpSqrtRatio ε (zs j))) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceIte]
          exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
        rw [← hprod_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hlip
          (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left (bpSqrtRatio_nonneg _ _))
      exact (h2.trans (mul_le_mul_of_nonneg_left (htele.trans hsum_le) (by norm_num))).trans_eq
        (by ring)
    have hint := integral_mono (μ := μ_t) .of_finite .of_finite hpw
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ .of_finite] at hint
    have hterm (i : Fin d) :
        ∫ q, (∏ j : Fin d, (if j = i then |bpBelief ε k (childLeafSlice q.1 j) -
            noisyBpBelief ε ψ k (childLeafSlice q.2 j)|
          else max (bpSqrtRatio ε (bpBelief ε k (childLeafSlice q.1 j)))
            (bpSqrtRatio ε (noisyBpBelief ε ψ k (childLeafSlice q.2 j))))) ∂μ_t =
          M ^ (d - 1) * cleanNoisyL1 d ε ψ k := by
      rw [integral_prod_children_condTrueCleanNoisy d ε ψ k
        (fun j σ τ ↦ if j = i then |bpBelief ε k σ - noisyBpBelief ε ψ k τ|
          else max (bpSqrtRatio ε (bpBelief ε k σ)) (bpSqrtRatio ε (noisyBpBelief ε ψ k τ))),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [child_cleanNoisyL1 hε_icc k]
      have hprod_j : ∏ j ∈ Finset.univ.erase i, (∫ q, (if j = i then
            |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2|
          else max (bpSqrtRatio ε (bpBelief ε k q.1))
            (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2))) ∂μ_c) = M ^ (d - 1) := by
        calc ∏ j ∈ Finset.univ.erase i, (∫ q, (if j = i then
                |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2|
              else max (bpSqrtRatio ε (bpBelief ε k q.1))
                (bpSqrtRatio ε (noisyBpBelief ε ψ k q.2))) ∂μ_c)
            = ∏ _j ∈ Finset.univ.erase i, M := Finset.prod_congr rfl fun j hj ↦ by
                simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]; rfl
          _ = M ^ (d - 1) := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      rw [hprod_j, mul_comm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint
    exact hint.trans_eq (by ring)
  exact hL1_step.trans (mul_le_mul_of_nonneg_right
    (largeEps_l1_factor_le hε₁ hd_gt (integral_nonneg
      fun _ ↦ le_max_of_le_left (bpSqrtRatio_nonneg _ _))
      (largeEps_M_le hε₀ hε₁ hψ hC hv)) (cleanNoisyL1_nonneg d ε ψ k))

private lemma largeEps_majority_u_step {d k : ℕ} {ε ψ : ℝ} (hd : 2 ^ 80 ≤ d)
    (hε₁ : ε < 1) (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) (hη_lt : (1 - ε) / 2 < (2 : ℝ) ^ (-16 : ℤ))
    (hu : noisyBeliefDefect d ε ψ k ≤ (2 : ℝ) ^ (-10 : ℤ)) :
    noisyBeliefDefect d ε ψ (k + 1) ≤
      max (Real.exp (-7) * noisyBeliefDefect d ε ψ k)
        (40 * (27 * ((1 - ε) / 2)) ^ ((d + 2) / 3)) := by
  have hε_pos : 0 < ε := by linarith [show (2 : ℝ) ^ (-16 : ℤ) < 1 / 2 by norm_num]
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε₁.le⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], hψ.2.le⟩
  let η := (1 - ε) / 2; let k₀ := (d + 2) / 3
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h27η : 27 * η ≤ 1 := by dsimp [η]; norm_num at hη_lt; linarith
  have hclean_conc := clean_largeEps_concentration hd hε_pos hε₁ hη_lt
  let μ_j := jointCleanNoisyBroadcastMeasure (Fin d) ε ψ (k + 1)
  let μ_t := condTrueCleanNoisyMeasure d ε ψ (k + 1)
  let g : LeafVec d (k + 1) → ℝ := fun τ ↦ if (d + 2) / 2 ≤
    (Finset.univ.filter fun i : Fin d ↦ 0 < noisyBpBelief ε ψ k (childLeafSlice τ i)).card
    then 1 else -1
  have hw_le_g : cleanNoisyL2Sq d ε ψ (k + 1) ≤
      ∫ q, (bpBelief ε (k + 1) q.2.1 - g q.2.2) ^ 2 ∂μ_j := by
    have hexp (a b : (Bool × LeafVec d (k + 1) × LeafVec d (k + 1)) → ℝ) :
        ∫ q, (a q - b q) ^ 2 ∂μ_j =
          (∫ q, a q ^ 2 ∂μ_j) - 2 * (∫ q, a q * b q ∂μ_j) + ∫ q, b q ^ 2 ∂μ_j := by
      rw [show (fun q ↦ (a q - b q) ^ 2) = fun q ↦ a q ^ 2 - 2 * (a q * b q) + b q ^ 2 by
        funext q; ring, integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
        integral_const_mul]
    have hdiff : ∫ q, (noisyBpBelief ε ψ (k + 1) q.2.2 - g q.2.2) ^ 2 ∂μ_j =
        (∫ q, (bpBelief ε (k + 1) q.2.1 - g q.2.2) ^ 2 ∂μ_j) - cleanNoisyL2Sq d ε ψ (k + 1) := by
      rw [hexp (fun q ↦ noisyBpBelief ε ψ (k + 1) q.2.2) (fun q ↦ g q.2.2),
        hexp (fun q ↦ bpBelief ε (k + 1) q.2.1) (fun q ↦ g q.2.2), cleanNoisyL2Sq_def,
        hexp (fun q ↦ bpBelief ε (k + 1) q.2.1) (fun q ↦ noisyBpBelief ε ψ (k + 1) q.2.2),
        integral_bpBelief_mul_eq_noisyBpBelief_mul (d := d) hε_icc hψ_icc (k + 1)
          (noisyBpBelief ε ψ (k + 1)),
        integral_bpBelief_mul_eq_noisyBpBelief_mul (d := d) hε_icc hψ_icc (k + 1) g]
      simp_rw [← sq]; ring
    linarith [integral_nonneg (μ := μ_j)
      fun q ↦ sq_nonneg (noisyBpBelief ε ψ (k + 1) q.2.2 - g q.2.2)]
  let B_X : Set (LeafVec d (k + 1) × LeafVec d (k + 1)) :=
    {q | k₀ ≤ (Finset.univ.filter fun i ↦ bpBelief ε k (childLeafSlice q.1 i) < 1 - η).card}
  let B_Z : Set (LeafVec d (k + 1) × LeafVec d (k + 1)) :=
    {q | d / 2 ≤ (Finset.univ.filter fun i ↦ noisyBpBelief ε ψ k (childLeafSlice q.2 i) ≤ 0).card}
  let F : LeafVec d (k + 1) × LeafVec d (k + 1) → ℝ := fun q ↦
    (1 / 2 : ℝ) * ((bpBelief ε (k + 1) q.1 - g q.2) ^ 2 +
      (bpBelief ε (k + 1) (flipConfig q.1) - g (flipConfig q.2)) ^ 2)
  have hF_pw (q : LeafVec d (k + 1) × LeafVec d (k + 1)) :
      F q ≤ 4 * (27 * η) ^ k₀ +
        (if q ∈ B_X then (4 : ℝ) else 0) + (if q ∈ B_Z then (4 : ℝ) else 0) := by
    have h4 : F q ≤ 4 := by
      have hsq (σ τ : LeafVec d (k + 1)) : (bpBelief ε (k + 1) σ - g τ) ^ 2 ≤ 4 := by
        have hb := bpBelief_mem_Icc hε_icc (k + 1) σ
        have ha : |bpBelief ε (k + 1) σ - g τ| ≤ 2 := by
          dsimp [g]; split_ifs <;> exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
        exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) ha 2).trans_eq (by
          norm_num))
      dsimp [F]; linarith [hsq q.1 q.2, hsq (flipConfig q.1) (flipConfig q.2)]
    by_cases hx : q ∈ B_X
    · simp only [hx, ↓reduceIte]; split_ifs <;> linarith [show 0 ≤ 4 * (27 * η) ^ k₀ by positivity]
    · by_cases hz : q ∈ B_Z
      · simp only [hx, hz, ↓reduceIte]; linarith [show 0 ≤ 4 * (27 * η) ^ k₀ by positivity]
      · simp only [hx, hz, ↓reduceIte, add_zero]
        simp only [B_X, B_Z, Set.mem_ofPred_eq, not_le] at hx hz
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin d ↦ noisyBpBelief ε ψ k (childLeafSlice q.2 i) ≤ 0)
        simp_rw [not_le, Finset.card_univ, Fintype.card_fin] at htot
        have hg1 : g q.2 = 1 := by dsimp [g]; split_ifs <;> first | rfl | omega
        have hc2 : (Finset.univ.filter fun i : Fin d ↦
            0 < noisyBpBelief ε ψ k (childLeafSlice (flipConfig q.2) i)).card < (d + 2) / 2 := by
          have hsub : (Finset.univ.filter fun i : Fin d ↦
              0 < noisyBpBelief ε ψ k (childLeafSlice (flipConfig q.2) i)) ⊆
              Finset.univ.filter fun i : Fin d ↦ noisyBpBelief ε ψ k (childLeafSlice q.2 i) ≤ 0 :=
            fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              rw [show childLeafSlice (flipConfig q.2) i = flipConfig (childLeafSlice q.2 i)
                from rfl, noisyBpBelief_flipConfig] at hi
              linarith
          exact (Finset.card_le_card hsub).trans_lt (by omega)
        have hg2 : g (flipConfig q.2) = -1 := by dsimp [g]; split_ifs <;> first | omega | rfl
        have hclean_q := bpStep_large_clean_bound hε_pos hε₁ hη_lt
          (fun i ↦ bpBelief_mem_Icc hε_icc k (childLeafSlice q.1 i)) hx
        have hpow2 : (2 * (27 * η) ^ k₀) ^ 2 ≤ 4 * (27 * η) ^ k₀ := by
          rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h27η (by omega))
            (by norm_num)
        rw [show F q = (1 - bpBelief ε (k + 1) q.1) ^ 2 by
          dsimp [F]; rw [hg1, hg2, bpBelief_flipConfig]; ring]
        exact (pow_le_pow_left₀ (sub_nonneg.mpr (bpBelief_mem_Icc hε_icc (k + 1) q.1).2)
          hclean_q 2).trans hpow2
  have hBX_prob : μ_t.real B_X ≤ (16 * η) ^ k₀ := by
    rw [probReal_eq_integral_ite]
    dsimp [μ_t]
    rw [integral_fst_condTrueCleanNoisy d ε ψ (k + 1)
        (fun σ ↦ if k₀ ≤ (Finset.univ.filter fun i ↦
          bpBelief ε k (childLeafSlice σ i) < 1 - η).card then (1 : ℝ) else 0),
      ← probReal_eq_integral_ite]
    exact (hclean_conc k).2.1
  have hBZ_prob : 4 * μ_t.real B_Z ≤
      Real.exp (-8) * noisyBeliefDefect d ε ψ k + 8 * (27 * η) ^ k₀ := by
    have hchild_Z : (childCleanNoisyMeasure d ε ψ k).real {q | noisyBpBelief ε ψ k q.2 ≤ 0} ≤
        noisyBeliefDefect d ε ψ k + η := by
      have h1 := prob_childCleanNoisy_le (d := d) (ψ := ψ) hε_icc k
        (fun q : LeafVec d k × LeafVec d k ↦ noisyBpBelief ε ψ k q.2 ≤ 0)
      have h2 := integral_mono (μ := condTrueCleanNoisyMeasure d ε ψ k) .of_finite .of_finite
        fun q ↦ show (if noisyBpBelief ε ψ k q.2 ≤ 0 then (1 : ℝ) else 0) ≤
            1 - noisyBpBelief ε ψ k q.2 by
              split_ifs <;> linarith [(noisyBpBelief_mem_Icc hε_icc hψ_icc k q.2).2]
      rw [← probReal_eq_integral_ite, ← one_sub_integral_eq, integral_snd_condTrueCleanNoisy,
        integral_noisyBpBelief_cond_true_eq_sq (Fin d) hε_icc hψ_icc k,
          ← noisyBeliefDefect_def] at h2
      change _ ≤ _ + η at h1; linarith
    have hpi := prob_finset_card_ge_le μ_t (childCleanNoisyMeasure d ε ψ k)
      (fun q i ↦ (childLeafSlice q.1 i, childLeafSlice q.2 i))
      (fun g' ↦ integral_prod_children_condTrueCleanNoisy d ε ψ k (fun i a b ↦ g' i (a, b)))
      (fun q ↦ noisyBpBelief ε ψ k q.2 ≤ 0) hchild_Z (m := d / 2)
    have h0 : 0 ≤ noisyBeliefDefect d ε ψ k + η :=
      add_nonneg (noisyBeliefDefect_nonneg hε_icc hψ_icc k) hη_pos.le
    have hd_pow : (2 : ℝ) ^ d ≤ 2 * (4 : ℝ) ^ (d / 2) :=
      (pow_le_pow_right₀ (by norm_num) (by omega : d ≤ 2 * (d / 2) + 1)).trans_eq
        (by rw [pow_add, pow_one, pow_mul]; norm_num; ring)
    have h4_le : 4 * μ_t.real B_Z ≤ 8 * (4 * (noisyBeliefDefect d ε ψ k + η)) ^ (d / 2) :=
      (mul_le_mul_of_nonneg_left hpi (by norm_num)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_pow (by positivity))
          (by norm_num)).trans_eq (by rw [mul_pow]; ring))
    rcases le_or_gt (noisyBeliefDefect d ε ψ k) η with hle | hlt
    · exact (h4_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) h0) (by linarith) _) (by norm_num))).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h27η
          (by dsimp [k₀]; omega)) (by norm_num)).trans (le_add_of_nonneg_left
            (mul_nonneg (Real.exp_pos _).le (noisyBeliefDefect_nonneg hε_icc hψ_icc k))))
    · have hu_pos : 0 < noisyBeliefDefect d ε ψ k := hη_pos.trans hlt
      have hu8 : 8 * noisyBeliefDefect d ε ψ k ≤ (2 : ℝ) ^ (-7 : ℤ) := by
        have : 8 * (2 : ℝ) ^ (-10 : ℤ) = (2 : ℝ) ^ (-7 : ℤ) := by norm_num
        linarith
      have hpow10 := (pow_le_pow_left₀ (by positivity) hu8 (d / 2 - 1)).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 10 ≤ d / 2 - 1))
      have hexp8 : 64 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 10 ≤ Real.exp (-8) :=
        (by norm_num : 64 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 10 ≤ (3 : ℝ) ^ (-8 : ℤ)).trans
          (three_pow_neg_le_exp_neg 8)
      calc 4 * μ_t.real B_Z ≤ 8 * (8 * noisyBeliefDefect d ε ψ k) ^ (d / 2) :=
            h4_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) h0)
              (by linarith) _) (by norm_num))
        _ = 64 * (8 * noisyBeliefDefect d ε ψ k) ^ (d / 2 - 1) * noisyBeliefDefect d ε ψ k := by
            conv_lhs => rw [show d / 2 = (d / 2 - 1) + 1 by omega, pow_succ]
            ring
        _ ≤ Real.exp (-8) * noisyBeliefDefect d ε ψ k + 8 * (27 * η) ^ k₀ :=
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow10 (by norm_num))
              hu_pos.le).trans (mul_le_mul_of_nonneg_right hexp8 hu_pos.le)).trans
              (le_add_of_nonneg_right (by positivity))
  have hw_bound : cleanNoisyL2Sq d ε ψ (k + 1) ≤
      4 * (27 * η) ^ k₀ + 4 * μ_t.real B_X + 4 * μ_t.real B_Z := by
    have hdec : ∫ q, (bpBelief ε (k + 1) q.2.1 - g q.2.2) ^ 2 ∂μ_j = ∫ q, F q ∂μ_t := by
      dsimp [μ_j, μ_t, F]
      rw [integral_jointCleanNoisy_decompose d ε ψ (k + 1) (fun σ τ ↦ (bpBelief ε (k +
        1) σ - g τ) ^ 2),
        ← integral_const_mul, ← integral_const_mul, ← integral_add .of_finite .of_finite]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hrhs : ∫ q, (4 * (27 * η) ^ k₀ + (if q ∈ B_X then (4 : ℝ) else 0) +
        (if q ∈ B_Z then (4 : ℝ) else 0)) ∂μ_t =
        4 * (27 * η) ^ k₀ + 4 * μ_t.real B_X + 4 * μ_t.real B_Z := by
      simp only [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul,
        integral_ite_const, Set.ofPred_mem_eq]
    exact hw_le_g.trans ((hdec ▸ integral_mono (μ := μ_t) .of_finite .of_finite hF_pw).trans_eq
      hrhs)
  have h16_27 : (16 * η) ^ k₀ ≤ (27 * η) ^ k₀ := pow_le_pow_left₀ (by positivity) (by linarith) k₀
  have hu_eq : noisyBeliefDefect d ε ψ (k + 1) = cleanNoisyL2Sq d ε ψ (k + 1) +
      (1 - ∫ p, (bpBelief ε (k + 1) p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε (k + 1))) := by
    rw [noisyBeliefDefect_def, cleanNoisyL2Sq_def,
      integral_sub_noisyBpBelief_sq (Fin d) hε_icc hψ_icc (k + 1)]; ring
  have hcomb : noisyBeliefDefect d ε ψ (k + 1) ≤
      Real.exp (-8) * noisyBeliefDefect d ε ψ k + 20 * (27 * η) ^ k₀ := by
    linarith [hu_eq, (hclean_conc (k + 1)).2.2 (by omega), hw_bound, hBX_prob, h16_27, hBZ_prob]
  have h2e : 2 * Real.exp (-8) ≤ Real.exp (-7) := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)] :
      (2 : ℝ) ≤ Real.exp 1) (Real.exp_pos (-8)).le
    rwa [← Real.exp_add, show (1 : ℝ) + -8 = -7 by norm_num] at hmul
  rcases le_total (2 * (Real.exp (-8) * noisyBeliefDefect d ε ψ k)) (40 * (27 * η) ^ k₀) with h | h
  · exact hcomb.trans ((by linarith : _ ≤ 40 * (27 * η) ^ k₀).trans (le_max_right _ _))
  · exact hcomb.trans (((by linarith : _ ≤ 2 * Real.exp (-8) * noisyBeliefDefect d ε ψ k).trans
      (mul_le_mul_of_nonneg_right h2e (noisyBeliefDefect_nonneg (d := d) hε_icc hψ_icc k))).trans
      (le_max_left _ _))
/-! ### 6. Main theorems: `exists_noisyBp_cFlip_expected_error_le` and `\label{thm:c-flip}` -/

private lemma expected_abs_bpBelief_sub_expectedNoisy_le_cleanNoisyL1 (d : ℕ) (ε ψ : ℝ) (t : ℕ) :
    ∫ p, |bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t p.2|
        ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤ cleanNoisyL1 d ε ψ t := by
  classical
  have hpw (p : Bool × LeafVec d t) : |bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t p.2| ≤
      ∫ y, |bpBelief ε t p.2 - noisyBpBelief ε ψ t y|
        ∂(noisyLeafChannelPMF (Fin d) ψ t p.2).toMeasure := by
    rw [expectedNoisyBpBelief_def, show bpBelief ε t p.2 - ∫ y, noisyBpBelief ε ψ t y
        ∂(noisyLeafChannelPMF (Fin d) ψ t p.2).toMeasure =
        ∫ y, (bpBelief ε t p.2 - noisyBpBelief ε ψ t y)
          ∂(noisyLeafChannelPMF (Fin d) ψ t p.2).toMeasure by
      rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul]]
    exact abs_integral_le_integral_abs
  have hj (b : Bool) (σ y : LeafVec d t) : jointCleanNoisyBroadcastPMF (Fin d) ε ψ t (b, σ, y) =
      rootLeafBroadcastPMF (Fin d) ε t (b, σ) * noisyLeafChannelPMF (Fin d) ψ t σ y := by
    rw [jointCleanNoisyBroadcastPMF_def, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (b, σ)]
    · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [fun (s : LeafVec d t)
        (hs : s ≠ y) ↦ show (b, σ, y) ≠ (b, σ, s) from fun h ↦ hs (by cases h; rfl)]
    · intro p _ hp; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
      exact fun s _ ↦ by simp [show (b, σ, y) ≠ (p.1, p.2, s) from fun h ↦ hp (by cases h; rfl)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine (integral_mono (μ := rootLeafBroadcastMeasure (Fin d) ε t)
    .of_finite .of_finite hpw).trans_eq ?_
  rw [cleanNoisyL1_def, rootLeafBroadcastMeasure_def, jointCleanNoisyBroadcastMeasure_def,
    PMF.integral_eq_sum, PMF.integral_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, smul_eq_mul, hj, ENNReal.toReal_mul, PMF.integral_eq_sum,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma cleanNoisyL1_le_sqrt_noisyBeliefDefect {d : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    cleanNoisyL1 d ε ψ k ≤ Real.sqrt (noisyBeliefDefect d ε ψ k) :=
  (Real.le_sqrt (cleanNoisyL1_nonneg d ε ψ k) (noisyBeliefDefect_nonneg hε hψ k)).mpr
    ((cleanNoisyL1_sq_le_cleanNoisyL2Sq d ε ψ k).trans
      (cleanNoisyL2Sq_le_noisyBeliefDefect hε hψ k))

private lemma exp_neg_two_mul_log_two_div {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-2 * Real.log (2 * δ⁻¹)) = δ ^ 2 / 4 := by
  rw [show (-2 : ℝ) * Real.log (2 * δ⁻¹) = Real.log ((2 * δ⁻¹) ^ (-2 : ℤ)) by
    rw [Real.log_zpow]; push_cast; ring, Real.exp_log (by positivity)]; field_simp [hδ.ne']; ring

private lemma exp_floor_iter {u : ℕ → ℝ} (hu₀ : ∀ k, 0 ≤ u k) {r B f : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hf₀ : 0 ≤ f) (hfB : f ≤ B)
    (hstep : ∀ k, u k ≤ B → u (k + 1) ≤ max (r * u k) f) {k₀ : ℕ} (hk₀ : u k₀ ≤ B) :
    ∀ j : ℕ, u (k₀ + j) ≤ B ∧ u (k₀ + j) ≤ max (r ^ j * u k₀) f
  | 0 => ⟨hk₀, by simp⟩
  | j + 1 => by
    have ih := exp_floor_iter hu₀ hr₀ hr₁ hf₀ hfB hstep hk₀ j; have hs := hstep (k₀ + j) ih.1
    have h2 : r * u (k₀ + j) ≤ max (r ^ (j + 1) * u k₀) f :=
      (mul_le_mul_of_nonneg_left ih.2 hr₀).trans ((mul_max_of_nonneg _ _ hr₀).trans_le (by
        rw [← mul_assoc, ← pow_succ']
        exact max_le_max_left _ (mul_le_of_le_one_left hf₀ hr₁)))
    exact ⟨hs.trans (max_le ((mul_le_of_le_one_left (hu₀ _) hr₁).trans ih.1) hfB),
      hs.trans (max_le h2 (le_max_right _ _))⟩

private lemma largeEps_l1_finish {d : ℕ} {ε ψ δ : ℝ} (hε₀ : 1 / 8 < ε) (hε₁ : ε < 1)
    (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) (hC : (2 : ℝ) ^ 80 < ε ^ 2 * (d : ℝ)) (hδ : 0 < δ)
    {k₀ t : ℕ} (hk₀_le : k₀ ≤ t) (hk₀ : cleanNoisyL1 d ε ψ k₀ ≤
      (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8) * ((1 - ε) / 2) ^ (3 / 4 : ℝ) * largeEpsNu ε (1 / 8))
    (ht : (1 / 4 : ℝ) * Real.log (2 * δ⁻¹) ≤ ((t - k₀ : ℕ) : ℝ)) :
    cleanNoisyL1 d ε ψ t ≤ δ / 2 := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε₁.le⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], hψ.2.le⟩
  have hB0 : 0 ≤ (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8) * ((1 - ε) / 2) ^ (3 / 4 : ℝ) *
      largeEpsNu ε (1 / 8) := by
    have := largeEpsNu_pos (ε := ε) (ε_star := 1 / 8) (by norm_num) hε₁
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have hind := (exp_floor_iter (cleanNoisyL1_nonneg d ε ψ) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by norm_num)) le_rfl hB0
    (fun _ hk ↦ (largeEps_l1_contraction_step hε₀ hε₁ hψ hC hk).trans (le_max_left _ _)) hk₀
    (t - k₀)).2
  rw [Nat.add_sub_cancel' hk₀_le, max_eq_left (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
    (cleanNoisyL1_nonneg d ε ψ k₀)), ← Real.exp_nat_mul] at hind
  have hv1 : cleanNoisyL1 d ε ψ k₀ ≤ 1 := (cleanNoisyL1_le_sqrt_noisyBeliefDefect
    hε_icc hψ_icc k₀).trans (Real.sqrt_le_one.mpr (noisyBeliefDefect_le_one d ε ψ k₀))
  have hexp : Real.exp (-4 * ((t - k₀ : ℕ) : ℝ)) ≤ δ / 2 :=
    (Real.exp_le_exp.mpr (by linarith : -4 * ((t - k₀ : ℕ) : ℝ) ≤ -Real.log (2 * δ⁻¹))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ.ne'])
  exact (hind.trans_eq (by ring_nf)).trans
    ((mul_le_mul hexp hv1 (cleanNoisyL1_nonneg d ε ψ _) (by positivity)).trans_eq (mul_one _))

/-- Deterministic expected-belief form of `\label{thm:c-flip}`: for `ε ^ 2 * d > C` and
`t ≥ log (K(c) * δ⁻¹)`, there exists `ψ ∈ (0, 1 / 2)` with expected `c`-flip deviation `≤ δ`. -/
theorem exists_noisyBp_cFlip_expected_error_le :
    ∃ C > 0, ∀ c : ℕ, ∃ K > 0, ∀ (d : ℕ) (ε δ : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) 1 → C < ε ^ 2 * (d : ℝ) → 0 < δ →
      ∀ t : ℕ, Real.log (K * δ⁻¹) ≤ t →
      ∃ ψ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∫ p, cFlipAdvMax c (fun σ_L' ↦
            |bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t σ_L'|) p.2
          ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤ δ := by
  refine ⟨(2 : ℝ) ^ 80, by positivity, fun c ↦ ⟨(2 : ℝ) ^ 16 * max (c : ℝ) 1, by positivity, ?_⟩⟩
  intro d ε δ hε hCd hδ t ht; let M : ℝ := max (c : ℝ) 1
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_gt : (2 : ℝ) ^ 80 < d := by nlinarith [hε.1, hε.2, Nat.cast_nonneg (α := ℝ) d]
  have hd_ge : 2 ^ 80 ≤ d := by
    by_contra! hlt; exact absurd hd_gt (not_lt.mpr (by exact_mod_cast hlt.le))
  rcases le_or_gt 2 δ with hδ2 | hδ2
  · refine ⟨1 / 4, by norm_num, (integral_mono .of_finite .of_finite fun p ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])⟩
    rw [cFlipAdvMax_le_iff]; intro σ_L' _
    have hb1 := abs_le.mpr (bpBelief_mem_Icc hε_icc t p.2)
    have hb2 := abs_le.mpr (expectedNoisyBpBelief_mem_Icc
      (d := d) hε_icc (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) σ_L')
    exact (abs_sub _ _).trans (by linarith)
  let ψ : ℝ := δ / (16 * M)
  have hψ_oo : ψ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by
    dsimp [ψ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [le_max_right (c : ℝ) 1]⟩
  have hψ_01 : ψ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hψ_oo.1, by linarith [hψ_oo.2]⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ_01.1], hψ_01.2.le⟩
  refine ⟨ψ, hψ_oo, ?_⟩
  have hred : ∫ p, cFlipAdvMax c (fun σ_L' ↦ |bpBelief ε t p.2 -
        expectedNoisyBpBelief d ε ψ t σ_L'|) p.2 ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤
      cleanNoisyL1 d ε ψ t + δ / 2 := by
    have h1 : ∫ p, cFlipAdvMax c (fun σ_L' ↦ |bpBelief ε t p.2 -
            expectedNoisyBpBelief d ε ψ t σ_L'|) p.2 ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤
        ∫ p, (|bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t p.2| + δ / 2)
          ∂(rootLeafBroadcastMeasure (Fin d) ε t) :=
      integral_mono .of_finite .of_finite fun p ↦ cFlipAdvMax_le_iff.mpr fun σ_L' hdist ↦ by
        have hham := abs_expectedNoisyBpBelief_hamming_le (d := d) (t := t)
          ⟨by linarith [hε.1], hε.2⟩ hψ_oo.1 (by linarith [hψ_oo.2]) hδ le_rfl hdist
        linarith [abs_sub_le (bpBelief ε t p.2) (expectedNoisyBpBelief d ε ψ t p.2)
          (expectedNoisyBpBelief d ε ψ t σ_L')]
    rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul] at h1
    linarith [expected_abs_bpBelief_sub_expectedNoisy_le_cleanNoisyL1 d ε ψ t]
  suffices hL1 : cleanNoisyL1 d ε ψ t ≤ δ / 2 by linarith
  let L : ℝ := Real.log (16 * M * δ⁻¹); let L2 : ℝ := Real.log (2 * δ⁻¹)
  have hL2_pos : 0 < L2 := Real.log_pos (((one_lt_div hδ).mpr hδ2).trans_eq (by ring))
  have hL2_le : L2 ≤ L := Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith [le_max_right (c : ℝ) 1]) (by positivity))
  have hL_pos : 0 < L := hL2_pos.trans_le hL2_le
  have hlog_z : 50 < Real.log (ε ^ 2 * (d : ℝ)) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (((exp_nat_le_three_pow 50).trans_lt (by norm_num : (3 : ℝ) ^ 50 < 2 ^ 80)).trans hCd)
  have ht_gt : 7 + L < (t : ℝ) := by
    have h12 : 7 < Real.log ((2 : ℝ) ^ 12) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
      ((exp_nat_le_three_pow 7).trans_lt (by norm_num))
    have h16 : Real.log ((2 : ℝ) ^ 16 * M * δ⁻¹) = Real.log ((2 : ℝ) ^ 12) + L := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    linarith [h16 ▸ ht]
  let t₁ : ℕ := 1 + Nat.ceil ((1 / 20 : ℝ) * L)
  have hceil_le {x : ℝ} (hx : 0 ≤ x) : (Nat.ceil x : ℝ) ≤ 1 + x := by
    linarith [Nat.ceil_lt_add_one hx]
  have ht₁_le : (t₁ : ℝ) ≤ 2 + (1 / 20 : ℝ) * L := by
    push_cast [t₁]; linarith [hceil_le (show 0 ≤ (1 / 20 : ℝ) * L by positivity)]
  have hbase_t1 : (ε ^ 2 * (d : ℝ)) / ψ ^ 2 ≤ (ε ^ 2 * (d : ℝ)) ^ t₁ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      show (ε ^ 2 * (d : ℝ)) / ψ ^ 2 = (ε ^ 2 * (d : ℝ)) * (16 * M * δ⁻¹) ^ 2 by
        dsimp [ψ]; field_simp [hδ.ne', hM0.ne'],
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hceil : (1 / 20 : ℝ) * L ≤ ((t₁ : ℝ) - 1) := by
      push_cast [t₁]; linarith [Nat.le_ceil ((1 / 20 : ℝ) * L)]
    have hmul : 2 * L ≤ ((t₁ : ℝ) - 1) * Real.log (ε ^ 2 * (d : ℝ)) :=
      (by linarith : 2 * L ≤ ((1 / 20 : ℝ) * L) * 50).trans ((mul_le_mul_of_nonneg_left hlog_z.le
        (by positivity)).trans (mul_le_mul_of_nonneg_right hceil (by linarith)))
    push_cast; linarith
  have hu_t1_small : noisyBeliefDefect d ε ψ t₁ ≤ 12 / (2 : ℝ) ^ 80 := by
    rw [noisyBeliefDefect_def]
    exact (one_sub_integral_noisyBpBelief_sq_le (by omega) hε hψ_01 (by linarith) hbase_t1).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hCd.le)
  have hfin_u {k : ℕ} (hu : noisyBeliefDefect d ε ψ k ≤ δ ^ 2 / 4) : cleanNoisyL1 d ε ψ k ≤ δ / 2 :=
    (cleanNoisyL1_le_sqrt_noisyBeliefDefect hε_icc hψ_icc k).trans ((Real.sqrt_le_sqrt hu).trans_eq
      (by rw [show δ ^ 2 / 4 = (δ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]))
  rcases le_or_gt ε (1 / 8) with hε_sm | hε_lg
  · let m_A : ℕ := Nat.ceil ((1 / 3 : ℝ) * L2)
    have ht_ge : t₁ + m_A ≤ t := by
      have := hceil_le (show 0 ≤ (1 / 3 : ℝ) * L2 by positivity)
      exact_mod_cast (by push_cast; linarith : ((t₁ + m_A : ℕ) : ℝ) ≤ (t : ℝ))
    have hind (j : ℕ) : noisyBeliefDefect d ε ψ (t₁ + j) ≤ 1 / 5 ∧
        cleanNoisyL2Sq d ε ψ (t₁ + j) ≤ Real.exp (-6 * (j : ℝ)) * cleanNoisyL2Sq d ε ψ t₁ := by
      induction j with
      | zero => exact ⟨by simpa using hu_t1_small.trans (by norm_num), by simp⟩
      | succ j ih =>
        obtain ⟨hu_n, hw_n⟩ := smallEps_contraction_step hε.1 hε_sm hψ_icc hCd ih.1
        exact ⟨hu_n, hw_n.trans ((mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le).trans_eq
          (by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring))⟩
    have hw_t := (hind (t - t₁)).2; rw [Nat.add_sub_cancel' (by omega : t₁ ≤ t)] at hw_t
    have hw_t1 : cleanNoisyL2Sq d ε ψ t₁ ≤ 1 :=
      (cleanNoisyL2Sq_le_noisyBeliefDefect hε_icc hψ_icc t₁).trans (noisyBeliefDefect_le_one d ε ψ
        t₁)
    have hexp_le : Real.exp (-6 * ((t - t₁ : ℕ) : ℝ)) ≤ δ ^ 2 / 4 := (Real.exp_le_exp.mpr (by
      linarith [(Nat.le_ceil _).trans (by exact_mod_cast (by omega : m_A ≤ t - t₁) :
        (m_A : ℝ) ≤ ((t - t₁ : ℕ) : ℝ))])).trans_eq (exp_neg_two_mul_log_two_div hδ)
    exact ((Real.le_sqrt (cleanNoisyL1_nonneg d ε ψ t) (by positivity)).mpr
      ((cleanNoisyL1_sq_le_cleanNoisyL2Sq d ε ψ t).trans (hw_t.trans ((mul_le_mul hexp_le hw_t1
        (cleanNoisyL2Sq_nonneg d ε ψ t₁) (by positivity)).trans_eq (mul_one _))))).trans_eq
      (by rw [show δ ^ 2 / 4 = (δ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)])
  · let η : ℝ := (1 - ε) / 2; let τ : ℝ := (1 / 8 : ℝ) ^ 2 / 8; let ν : ℝ := largeEpsNu ε (1 / 8)
    have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
    have hthresh_eq : (1 / 2 : ℝ) * τ * η ^ (3 / 4 : ℝ) * ν = (2 : ℝ) ^ (-19 : ℤ) * η := by
      dsimp [τ, ν]; rw [largeEpsNu_eq_mul_rpow hε.2.le, show (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8) *
          η ^ (3 / 4 : ℝ) * ((1 / 8 : ℝ) ^ 2 / 8 * η ^ (1 / 4 : ℝ)) = ((1 / 2 : ℝ) *
          ((1 / 8 : ℝ) ^ 2 / 8) ^ 2) * (η ^ (3 / 4 : ℝ) * η ^ (1 / 4 : ℝ)) by ring,
        ← Real.rpow_add hη_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]; norm_num
    rcases le_or_gt ((2 : ℝ) ^ (-16 : ℤ)) η with hη_big | hη_sm
    · let m_B1 : ℕ := Nat.ceil ((1 / 4 : ℝ) * L2)
      have ht_ge : t₁ + m_B1 ≤ t := by
        have := hceil_le (show 0 ≤ (1 / 4 : ℝ) * L2 by positivity)
        exact_mod_cast (by push_cast; linarith : ((t₁ + m_B1 : ℕ) : ℝ) ≤ (t : ℝ))
      have hv_t1 : cleanNoisyL1 d ε ψ t₁ ≤ (1 / 2 : ℝ) * τ * η ^ (3 / 4 : ℝ) * ν := by
        rw [hthresh_eq]
        have hsq : noisyBeliefDefect d ε ψ t₁ ≤ ((2 : ℝ) ^ (-19 : ℤ) * η) ^ 2 := hu_t1_small.trans
          ((by norm_num : 12 / (2 : ℝ) ^ 80 ≤ (2 : ℝ) ^ (-38 : ℤ) * (2 ^ (-16 : ℤ)) ^ 2).trans
            ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hη_big 2)
              (by positivity)).trans_eq (by ring_nf)))
        exact (cleanNoisyL1_le_sqrt_noisyBeliefDefect hε_icc hψ_icc t₁).trans
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
      exact largeEps_l1_finish hε_lg hε.2 hψ_01 hCd hδ (by omega) hv_t1
        ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : m_B1 ≤ t - t₁)))
    · let m₁ : ℕ := Nat.ceil ((2 / 7 : ℝ) * L2); let m₂ : ℕ := Nat.ceil ((1 / 4 : ℝ) * L2)
      have ht_ge : t₁ + m₁ + m₂ ≤ t := by
        have := hceil_le (show 0 ≤ (2 / 7 : ℝ) * L2 by positivity)
        have := hceil_le (show 0 ≤ (1 / 4 : ℝ) * L2 by positivity)
        exact_mod_cast (by push_cast; linarith : ((t₁ + m₁ + m₂ : ℕ) : ℝ) ≤ (t : ℝ))
      let k₀ : ℕ := (d + 2) / 3; let floor : ℝ := 40 * (27 * η) ^ k₀
      have hfloor_sq : floor ≤ ((2 : ℝ) ^ (-19 : ℤ) * η) ^ 2 := by
        have h27η : 27 * η ≤ (2 : ℝ) ^ (-11 : ℤ) := by norm_num at hη_sm ⊢; linarith
        have hpow := (pow_le_pow_left₀ (by positivity) h27η (k₀ - 2)).trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp [k₀]; omega : 5 ≤ k₀ - 2))
        have hsplit : (27 * η) ^ k₀ = (27 : ℝ) ^ 2 * η ^ 2 * (27 * η) ^ (k₀ - 2) := by
          rw [← mul_pow 27 η 2, ← pow_add, show 2 + (k₀ - 2) = k₀ by dsimp [k₀]; omega]
        have hnum : 40 * (27 : ℝ) ^ 2 * ((2 : ℝ) ^ (-11 : ℤ)) ^ 5 ≤ (2 : ℝ) ^ (-38 : ℤ) := by
          norm_num
        rw [show ((2 : ℝ) ^ (-19 : ℤ) * η) ^ 2 = (2 : ℝ) ^ (-38 : ℤ) * η ^ 2 by ring_nf]
        dsimp [floor]; rw [hsplit]
        exact (by ring : _ = (40 * (27 : ℝ) ^ 2 * (27 * η) ^ (k₀ - 2)) * η ^ 2).trans_le
          (mul_le_mul_of_nonneg_right (by nlinarith [hpow, hnum]) (sq_nonneg η))
      have hfloor_small : floor ≤ (2 : ℝ) ^ (-10 : ℤ) := hfloor_sq.trans ((pow_le_pow_left₀
        (by positivity) (mul_le_mul_of_nonneg_left hη_sm.le (by positivity)) 2).trans (by norm_num))
      have hexp7 : Real.exp (-7) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hu_k := exp_floor_iter (noisyBeliefDefect_nonneg hε_icc hψ_icc) (Real.exp_pos _).le hexp7
        (by dsimp [floor]; positivity) hfloor_small
        (fun _ hu ↦ largeEps_majority_u_step hd_ge hε.2 hψ_01 hη_sm hu)
        (hu_t1_small.trans (by norm_num)) m₁
      rcases le_or_gt floor ((Real.exp (-7)) ^ m₁ * noisyBeliefDefect d ε ψ t₁) with hfl | hfl
      · have hexp7_m1 : (Real.exp (-7)) ^ m₁ ≤ δ ^ 2 / 4 := by
          rw [← Real.exp_nat_mul]; exact (Real.exp_le_exp.mpr
            (by linarith [Nat.le_ceil ((2 / 7 : ℝ) *
              L2)])).trans_eq (exp_neg_two_mul_log_two_div hδ)
        have hmul_bd : (Real.exp (-7)) ^ m₁ * noisyBeliefDefect d ε ψ t₁ ≤ δ ^ 2 / 4 := by
          nlinarith [hexp7_m1, noisyBeliefDefect_le_one d ε ψ t₁,
            noisyBeliefDefect_nonneg (d := d) hε_icc hψ_icc t₁]
        have hstay := (exp_floor_iter (noisyBeliefDefect_nonneg hε_icc hψ_icc) (Real.exp_pos _).le
          hexp7 (by dsimp [floor]; positivity) hfloor_small
          (fun _ hu ↦ largeEps_majority_u_step hd_ge hε.2 hψ_01 hη_sm hu) hu_k.1
          (t - (t₁ + m₁))).2
        rw [Nat.add_sub_cancel' (by omega : t₁ + m₁ ≤ t)] at hstay
        exact hfin_u (hstay.trans (max_le ((mul_le_of_le_one_left
          (noisyBeliefDefect_nonneg hε_icc hψ_icc _) (pow_le_one₀ (Real.exp_pos _).le hexp7)).trans
          (hu_k.2.trans (max_le hmul_bd (hfl.trans hmul_bd)))) (hfl.trans hmul_bd)))
      · have hv_k : cleanNoisyL1 d ε ψ (t₁ + m₁) ≤ (1 / 2 : ℝ) * τ * η ^ (3 / 4 : ℝ) * ν := by
          rw [hthresh_eq]
          exact (cleanNoisyL1_le_sqrt_noisyBeliefDefect hε_icc hψ_icc (t₁ + m₁)).trans
            ((Real.sqrt_le_sqrt ((hu_k.2.trans (max_le hfl.le le_rfl)).trans hfloor_sq)).trans_eq
              (Real.sqrt_sq (by positivity)))
        exact largeEps_l1_finish hε_lg hε.2 hψ_01 hCd hδ (by omega) hv_k
          ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : m₂ ≤ t - (t₁ + m₁))))

/-- `\label{thm:c-flip}` (`main.tex:1709-1712`, proof `1746-1822`): there exists `C > 0` such that
for every `c : ℕ` there exists `K > 0` for which `noisyBpAlg ε ψ t` achieves expected TV error
`≤ δ` against every `c`-flip adversary when `ε ^ 2 * d > C` and `t ≥ log (K * δ⁻¹)`. -/
theorem thm_c_flip :
    ∃ C > 0, ∀ c : ℕ, ∃ K > 0, ∀ (d : ℕ) (ε δ : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) 1 → C < ε ^ 2 * (d : ℝ) → 0 < δ →
      ∀ t : ℕ, Real.log (K * δ⁻¹) ≤ t →
      ∃ ALG : LeafVec d t → Measure Bool, (∀ σ_L', IsProbabilityMeasure (ALG σ_L')) ∧
        ∀ A : LeafVec d t → PMF (LeafVec d t), IsCFlipAdversary c A →
          ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L')
              ∂(A p.2).toMeasure) ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤ δ := by
  obtain ⟨C, hC0, hC⟩ := exists_noisyBp_cFlip_expected_error_le
  refine ⟨C, hC0, fun c ↦ ?_⟩; obtain ⟨K, hK0, hK⟩ := hC c
  refine ⟨K, hK0, fun d ε δ hε hCd hδ t ht ↦ ?_⟩; obtain ⟨ψ, hψ, hbound⟩ := hK d ε δ hε hCd hδ t ht
  have hε_oo : ε ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2⟩
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨hε_oo.1.le, hε_oo.2.le⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  refine ⟨noisyBpAlg ε ψ t, fun _ ↦ inferInstance, fun A hA ↦
    (expectedCFlipError_le_expectedCFlipAdvMax ε hA (noisyBpAlg ε ψ t)).trans
      ((integral_mono .of_finite .of_finite fun p ↦ ?_).trans hbound)⟩
  rw [cFlipAdvMax_le_iff]; intro σ_L' hdist
  rw [posteriorRootGivenLeaves_eq_biasMeasure (Fin d) hε_oo t p.2,
    noisyBpAlg_eq_biasMeasure hε_icc hψ_icc σ_L',
    probTvDist_biasMeasure (bpBelief_mem_Icc hε_icc t p.2)
      (expectedNoisyBpBelief_mem_Icc hε_icc hψ_icc σ_L')]
  have hhalf : |bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t σ_L'| / 2 ≤
      |bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t σ_L'| := by
    linarith [abs_nonneg (bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t σ_L')]
  exact hhalf.trans (le_cFlipAdvMax
    (f := fun σ_L' ↦ |bpBelief ε t p.2 - expectedNoisyBpBelief d ε ψ t σ_L'|) hdist)

end Papers.arxiv_2404_00768
