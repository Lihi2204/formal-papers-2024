module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import Papers.arxiv_2408_01825.PoissonThinning
public import Papers.arxiv_2408_01825.PoissonThinningCharFun
public import Papers.arxiv_2408_01825.Process
public import Papers.arxiv_2408_01825.TelegraphLaw

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Poisson–Bernoulli Thinning, Marginal Telegraph Laws, and Independence of `U(t)` and `V(t)`

Formalization of the probabilistic decomposition in Section 2, Section 3
(`Theorem 4`), and Section 4 (`Theorem 7`) of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* Exact joint Poisson–Bernoulli thinning distribution of the diagonal switch counts
  `(plusCountAt t, minusCountAt t)` under `motionMeasure lam p t`;
* Exact marginal telegraph laws and mutual independence (`IndepFun`) of the coupled diagonal
  processes `telegraphU c t` and `telegraphV c t`;
* Exact telegraph law of the vertical velocity integral `verticalTelegraph t` (`Section 4`).

## Main declarations

* `Papers.arxiv_2408_01825.prob_no_switches`,
  `Papers.arxiv_2408_01825.motionMeasure_plusCountAt_and_minusCountAt`: Poisson–Bernoulli
  splitting of diagonal switch counts.
* `Papers.arxiv_2408_01825.measurable_telegraphU_and_V`,
  `Papers.arxiv_2408_01825.map_telegraphU_and_telegraphV_eq_prod`,
  `Papers.arxiv_2408_01825.map_telegraphU_eq_telegraphLaw`,
  `Papers.arxiv_2408_01825.map_telegraphV_eq_telegraphLaw`,
  `Papers.arxiv_2408_01825.indepFun_telegraphU_telegraphV`: joint product law, marginal
  telegraph laws, and independence of `U(t)` and `V(t)`.
* `Papers.arxiv_2408_01825.map_verticalTelegraph_eq_telegraphLaw`: exact 1D telegraph law for the
  vertical direction sign integral.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`):
  - Section 2, Theorem 2: `map_telegraphU_and_telegraphV_eq_prod`,
    `map_telegraphU_eq_telegraphLaw`, `map_telegraphV_eq_telegraphLaw`,
    `indepFun_telegraphU_telegraphV`.
  - Section 3: `prob_no_switches`,
    `motionMeasure_plusCountAt_and_minusCountAt`.
  - Section 4: `map_verticalTelegraph_eq_telegraphLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Exact switch-count probabilities under `motionMeasure` -/

/-- **Theorem 3 (`prob_no_switches`)**: the probability that zero direction switches occur during
`[0, t]` equals `e^{-λ t}`. -/
theorem prob_no_switches {lam p t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    motionMeasure lam p t {ω : MotionSampleSpace | ω.2.1 = 0} =
      ENNReal.ofReal (Real.exp (-lam * t)) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  have hset : {ω : MotionSampleSpace | ω.2.1 = 0} = Set.univ ×ˢ ({(0 : ℕ)} ×ˢ Set.univ) := by
    ext ⟨d, n, ub⟩; simp
  rw [motionMeasure_def, hset, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    one_mul, mul_one, poissonMeasure_singleton, Real.coe_toNNReal (lam * t) (mul_nonneg hlam ht.le)]
  simp [neg_mul]

private lemma card_fin_bool_false {n : ℕ} (c : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ !(c i) = true).card =
      n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ c i = true)
  have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬(c i = true)) =
      Finset.univ.filter fun i : Fin n ↦ !(c i) = true := by ext i; simp
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart; omega

private lemma card_fin_bool_eq_choose (n k : ℕ) :
    (Finset.univ.filter fun c : Fin n → Bool ↦
      (Finset.univ.filter fun i : Fin n ↦ c i = true).card = k).card = Nat.choose n k := by
  have hpow : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij
    (fun c _ ↦ Finset.univ.filter fun i : Fin n ↦ c i = true)
    (fun c hc ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2⟩)
    (fun c₁ _ c₂ _ h ↦ by
      ext i; have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : c₁ i <;> cases h2 : c₂ i <;> simp_all)
    (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [hfilt, (Finset.mem_powersetCard.mp hS).2]⟩,
      by ext i; simp⟩)

private lemma coinMeasure_apply_bool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    coinMeasure p {b} = ENNReal.ofReal (if b then p else 1 - p) := by
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hp_clamp : min (max p 0) 1 = p := by rw [max_eq_left hp0, min_eq_left hp1]
  have hp_coe : (⟨min (max p 0) 1,
      ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨p, hp_mem⟩ := Subtype.ext hp_clamp
  rw [coinMeasure_def, hp_coe, bernoulliMeasure_apply _ (measurableSet_singleton b)]
  cases b
  · simp [unitInterval.toNNReal, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
    norm_cast
  · simp [unitInterval.toNNReal, ENNReal.ofReal_eq_coe_nnreal hp0]
    norm_cast

private lemma measure_pi_coin_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (c : Fin n → Bool) :
    (Measure.pi fun _ : Fin n ↦ coinMeasure p) {c} =
      ENNReal.ofReal (p ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card *
        (1 - p) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card)) := by
  have hpi_c : ({c} : Set (Fin n → Bool)) = Set.univ.pi (fun i : Fin n ↦ {c i}) := by
    ext c'; simp [Set.mem_pi, funext_iff]
  rw [hpi_c, Measure.pi_pi]
  simp_rw [coinMeasure_apply_bool hp0 hp1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
    split_ifs
    · exact hp0
    · exact sub_nonneg.mpr hp1)]
  congr 1
  rw [(Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin n ↦ c i = true) (fun i : Fin n ↦ if c i then p else 1 - p)).symm]
  have hp_part : (∏ i ∈ Finset.univ.filter fun i : Fin n ↦ c i = true,
      if c i then p else 1 - p) = p ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card := by
    have heq : (∏ i ∈ Finset.univ.filter fun i : Fin n ↦ c i = true,
        if c i then p else 1 - p) =
        ∏ _ ∈ Finset.univ.filter fun i : Fin n ↦ c i = true, p :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [heq, Finset.prod_const]
  have h1mp_part : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(c i = true)),
      if c i then p else 1 - p) =
      (1 - p) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) := by
    have heq : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(c i = true)),
        if c i then p else 1 - p) =
        ∏ _ ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(c i = true)), (1 - p) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hfalse : c i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp [hfalse]
    have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬(c i = true)) =
        Finset.univ.filter fun i : Fin n ↦ !(c i) = true := by ext i; simp
    rw [heq, Finset.prod_const, hnot, card_fin_bool_false]
  rw [hp_part, h1mp_part]

/-- **Theorem 4 (`motionMeasure_plusCountAt_and_minusCountAt`)**: under `motionMeasure lam p t`,
the diagonal switch counts `plusCountAt t` and `minusCountAt t` are independent Poisson random
variables with means `λ(1 - p)t` and `λ p t`, respectively. -/
theorem motionMeasure_plusCountAt_and_minusCountAt {lam p t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ht : 0 < t) (j k : ℕ) :
    motionMeasure lam p t {ω : MotionSampleSpace | plusCountAt t ω = j ∧ minusCountAt t ω = k} =
      ENNReal.ofReal (poissonPMFReal (lam * (1 - p) * t) j * poissonPMFReal (lam * p * t) k) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  let n : ℕ := j + k
  let coinEvent : Set (Fin n → Bool) :=
    {c : Fin n → Bool | (Finset.univ.filter fun i : Fin n ↦ c i = true).card = k}
  let resCoin : (ℕ → ℝ × Bool) → (Fin n → Bool) := fun ub i ↦ (ub i.val).2
  have hresCoin_meas : Measurable resCoin :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i.val)
  let targetSet : Set MotionSampleSpace := Set.univ ×ˢ ({n} ×ˢ (resCoin ⁻¹' coinEvent))
  have hae_event : {ω : MotionSampleSpace | plusCountAt t ω = j ∧ minusCountAt t ω = k}
      =ᵐ[motionMeasure lam p t] targetSet := by
    let goodSet : Set MotionSampleSpace :=
      {ω : MotionSampleSpace | ∀ m < ω.2.1, (ω.2.2 m).1 ∈ Ioc 0 t}
    have hgood_null : motionMeasure lam p t goodSetᶜ = 0 := by
      have hsub : goodSetᶜ ⊆
          ⋃ m : ℕ, Set.univ ×ˢ (Set.univ ×ˢ
            ((fun ub : ℕ → ℝ × Bool ↦ ub m) ⁻¹' ((Ioc 0 t)ᶜ ×ˢ Set.univ))) := by
        intro ω hω; simp only [goodSet, mem_compl_iff, mem_ofPred_eq, not_forall] at hω
        rcases hω with ⟨m, hm⟩; exact mem_iUnion.mpr ⟨m, ⟨trivial, trivial, hm.2, trivial⟩⟩
      refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
      rw [motionMeasure_def, Measure.prod_prod, Measure.prod_prod]
      have heval_map :
          ((Measure.infinitePi fun _ : ℕ ↦
              (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)).map
            (fun ub : ℕ → ℝ × Bool ↦ ub m)) =
          (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p) :=
        Measure.infinitePi_map_eval _ m
      rw [← Measure.map_apply (measurable_pi_apply m)
          (measurableSet_Ioc.compl.prod MeasurableSet.univ),
        heval_map, Measure.prod_prod]
      have hu_compl : TauCeti.Probability.uniformMeasure 0 t ((Ioc 0 t)ᶜ) = 0 := by
        rw [prob_compl_eq_zero_iff measurableSet_Ioc,
          TauCeti.Probability.uniformMeasure_apply, inter_self, Real.volume_Ioc, sub_zero,
          ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
      simp [hu_compl]
    have hdiff_sub : symmDiff {ω : MotionSampleSpace | plusCountAt t ω = j ∧ minusCountAt t ω = k}
        targetSet ⊆ goodSetᶜ := by
      intro ω hω; by_contra hgood
      rw [mem_compl_iff, not_not] at hgood; simp only [goodSet, mem_ofPred_eq] at hgood
      have hsum_counts : plusCountAt t ω + minusCountAt t ω = ω.2.1 := by
        simp only [plusCountAt_def, minusCountAt_def]
        have hpart := Finset.card_filter_add_card_filter_not
          (s := Finset.range ω.2.1) (p := fun m ↦ (ω.2.2 m).2 ∧ (ω.2.2 m).1 ≤ t)
        have hneg_eq : ((Finset.range ω.2.1).filter fun m ↦
            ¬((ω.2.2 m).2 ∧ (ω.2.2 m).1 ≤ t)) =
            (Finset.range ω.2.1).filter fun m ↦ !(ω.2.2 m).2 ∧ (ω.2.2 m).1 ≤ t := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
          intro hm; have hle := (hgood m hm).2; cases (ω.2.2 m).2 <;> simp [hle]
        rw [hneg_eq, add_comm, Finset.card_range] at hpart; exact hpart
      have hagree : (plusCountAt t ω = j ∧ minusCountAt t ω = k) ↔ ω ∈ targetSet := by
        simp only [targetSet, mem_prod, mem_univ, true_and, mem_singleton_iff, mem_preimage,
          coinEvent, mem_ofPred_eq, resCoin]
        have hbij_card : ω.2.1 = n →
            (Finset.univ.filter fun i : Fin n ↦ (ω.2.2 i.val).2 = true).card =
              minusCountAt t ω := by
          intro hn_eq; rw [minusCountAt_def]
          have hlt : ∀ i : Fin n, i.val < ω.2.1 := fun i ↦ by rw [hn_eq]; exact i.2
          refine Finset.card_bij (fun i _ ↦ i.val)
            (fun i hi ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hlt i), (Finset.mem_filter.mp hi).2,
                (hgood i.val (hlt i)).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ?_)
          rcases Finset.mem_filter.mp hm with ⟨hmr, hmb, _⟩
          have hmn : m < n := by rw [← hn_eq]; exact Finset.mem_range.mp hmr
          exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmb⟩, rfl⟩
        constructor
        · rintro ⟨hj, hk⟩; have hn_eq : ω.2.1 = n := by dsimp only [n]; omega
          exact ⟨hn_eq, (hbij_card hn_eq).trans hk⟩
        · rintro ⟨hn_eq, hcard⟩
          have hminus : minusCountAt t ω = k := (hbij_card hn_eq).symm.trans hcard
          refine ⟨?_, hminus⟩; dsimp only [n] at hn_eq; omega
      rcases mem_symmDiff.mp hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hagree.mp h1)
      · exact h2 (hagree.mpr h1)
    refine ae_eq_set.mpr
      ⟨measure_mono_null (fun x hx ↦ Or.inl hx) (measure_mono_null hdiff_sub hgood_null),
       measure_mono_null (fun x hx ↦ Or.inr hx) (measure_mono_null hdiff_sub hgood_null)⟩
  rw [measure_congr hae_event, motionMeasure_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul]
  have hcoin_map :
      ((Measure.infinitePi fun _ : ℕ ↦
          (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)).map resCoin) =
      Measure.pi fun _ : Fin n ↦ coinMeasure p := by
    have hm1 : Measurable (fun ub : ℕ → ℝ × Bool ↦ fun i : Fin n ↦ ub i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hm2 : Measurable (fun w : Fin n → ℝ × Bool ↦ fun i : Fin n ↦ (w i).2) :=
      measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    rw [show resCoin = (fun w : Fin n → ℝ × Bool ↦ fun i : Fin n ↦ (w i).2) ∘
        (fun ub : ℕ → ℝ × Bool ↦ fun i : Fin n ↦ ub i.val) from rfl,
      ← Measure.map_map hm2 hm1, infinitePi_map_fin]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm2 (MeasurableSet.univ_pi hs)]
    have hpre : (fun w : Fin n → ℝ × Bool ↦ fun i : Fin n ↦ (w i).2) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : Fin n ↦ Set.univ ×ˢ s i) := by ext w; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [← Measure.map_apply hresCoin_meas MeasurableSet.of_discrete, hcoin_map]
  have hcoin_val : (Measure.pi fun _ : Fin n ↦ coinMeasure p) coinEvent =
      ENNReal.ofReal ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ j) := by
    have hunion : coinEvent =
        ⋃ c ∈ (Finset.univ.filter fun c : Fin n → Bool ↦
          (Finset.univ.filter fun i : Fin n ↦ c i = true).card = k),
          ({c} : Set (Fin n → Bool)) := by
      ext c; simp [coinEvent]
    rw [hunion, measure_biUnion_finset
      (fun c₁ _ c₂ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun c _ ↦ measurableSet_singleton c)]
    have hsingle : ∀ c ∈ (Finset.univ.filter fun c : Fin n → Bool ↦
        (Finset.univ.filter fun i : Fin n ↦ c i = true).card = k),
        (Measure.pi fun _ : Fin n ↦ coinMeasure p) {c} = ENNReal.ofReal (p ^ k * (1 - p) ^ j) := by
      intro c hc; have hcard_c := (Finset.mem_filter.mp hc).2
      rw [measure_pi_coin_singleton hp0 hp1 c, hcard_c, show n - k = j by dsimp only [n]; omega]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, card_fin_bool_eq_choose, nsmul_eq_mul,
      mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [poissonMeasure_singleton, Real.coe_toNNReal (lam * t) (mul_nonneg hlam ht.le),
    hcoin_val, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hchoose : (Nat.choose (j + k) k : ℝ) =
      ((j + k).factorial : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left k j), Nat.add_sub_cancel_right]
  have hexp : Real.exp (-(lam * t)) =
      Real.exp (-(lam * (1 - p) * t)) * Real.exp (-(lam * p * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac_jk : ((j + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp1_pow : (lam * (1 - p) * t) ^ j = lam ^ j * (1 - p) ^ j * t ^ j := by rw [mul_pow, mul_pow]
  have hp2_pow : (lam * p * t) ^ k = lam ^ k * p ^ k * t ^ k := by rw [mul_pow, mul_pow]
  dsimp only [n] at hchoose ⊢
  rw [poissonPMFReal_def, poissonPMFReal_def, hchoose, hexp, pow_add, mul_pow, hp1_pow, hp2_pow]
  field_simp [hfac_jk, hfac_j, hfac_k]; ring

/-! ### 2. Joint product law, marginal telegraph laws, and independence of `U(t)` and `V(t)` -/

/-- Joint measurability of `(telegraphU c t, telegraphV c t)` on `MotionSampleSpace`. -/
theorem measurable_telegraphU_and_V (c t : ℝ) :
    Measurable fun ω : MotionSampleSpace ↦ (telegraphU c t ω, telegraphV c t ω) := by
  have huncurry : Measurable fun p : (Fin 4 × ℕ) × (ℕ → ℝ × Bool) ↦
      (telegraphU c t (p.1.1, p.1.2, p.2), telegraphV c t (p.1.1, p.1.2, p.2)) := by
    refine measurable_from_prod_countable_right fun ⟨d, n⟩ ↦ ?_
    have hU : Measurable fun ub : ℕ → ℝ × Bool ↦ telegraphU c t (d, n, ub) := by
      have heq : (fun ub : ℕ → ℝ × Bool ↦ telegraphU c t (d, n, ub)) =
          fun ub ↦ ((c / 2) * signVal (dirToSigns d).1) *
            ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ ((Finset.range n).filter fun k ↦ !(ub k).2 ∧ (ub k).1 ≤ s).card := by
        ext ub; simp only [telegraphU_def, plusSign_def, plusCountAt_def,
          intervalIntegral.integral_const_mul]; ring
      rw [heq]; refine measurable_const.mul ?_
      convert measurable_intervalIntegral_card (Finset.range n)
        (fun (ub : ℕ → ℝ × Bool) k s ↦ !(ub k).2 ∧ (ub k).1 ≤ s) (fun k ↦ ?_) t
      exact (measurableSet_eq_fun ((Measurable.of_discrete (f := Bool.not)).comp
          (measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)))
          measurable_const).inter
        (measurableSet_le (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst))
          measurable_snd)
    have hV : Measurable fun ub : ℕ → ℝ × Bool ↦ telegraphV c t (d, n, ub) := by
      have heq : (fun ub : ℕ → ℝ × Bool ↦ telegraphV c t (d, n, ub)) =
          fun ub ↦ ((c / 2) * signVal (dirToSigns d).2) *
            ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ ((Finset.range n).filter fun k ↦ (ub k).2 ∧ (ub k).1 ≤ s).card := by
        ext ub; simp only [telegraphV_def, minusSign_def, minusCountAt_def,
          intervalIntegral.integral_const_mul]; ring
      rw [heq]; refine measurable_const.mul ?_
      convert measurable_intervalIntegral_card (Finset.range n)
        (fun (ub : ℕ → ℝ × Bool) k s ↦ (ub k).2 ∧ (ub k).1 ≤ s) (fun k ↦ ?_) t
      exact (measurableSet_eq_fun
          (measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst))
          measurable_const).inter
        (measurableSet_le (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst))
          measurable_snd)
    exact hU.prodMk hV
  exact huncurry.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

private lemma measurePreserving_arrowProd_pi {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n))
      (Measure.pi fun _ : Fin n ↦ μ.prod ν)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) := by
  let e_arr := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
  refine ⟨e_arr.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply e_arr.measurable (hA.prod hB)]
  symm
  have hslice_c : ∀ c : Fin n → β,
      (Measure.pi fun _ : Fin n ↦ μ.prod ν) (e_arr ⁻¹' (A ×ˢ {c})) =
        (Measure.pi fun _ : Fin n ↦ ν) {c} * (Measure.pi fun _ : Fin n ↦ μ) A := by
    intro c
    have hpre_c : ∀ S : Set (Fin n → α),
        e_arr ⁻¹' (S ×ˢ {c}) = (fun wb : Fin n → α × β ↦ fun i ↦ (wb i).1) ⁻¹' S ∩
          (fun wb : Fin n → α × β ↦ fun i ↦ (wb i).2) ⁻¹' {c} := by
      intro S; ext wb; simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_inter_iff, e_arr,
        MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have hm1 : Measurable (fun wb : Fin n → α × β ↦ fun i ↦ (wb i).1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    have hpi_c : ({c} : Set (Fin n → β)) = Set.univ.pi (fun i : Fin n ↦ {c i}) := by
      ext c'; simp [Set.mem_pi, funext_iff]
    have hrect_all : ∀ s : Fin n → Set α,
        e_arr ⁻¹' ((Set.univ.pi s) ×ˢ {c}) =
          Set.univ.pi (fun i : Fin n ↦ s i ×ˢ {c i}) := by
      intro s; ext wb; simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_true_left,
        mem_singleton_iff, funext_iff, e_arr, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    have hμ_res :
        (((Measure.pi fun _ : Fin n ↦ μ.prod ν).restrict
          ((fun wb : Fin n → α × β ↦ fun i ↦ (wb i).2) ⁻¹' {c})).map
          (fun wb : Fin n → α × β ↦ fun i ↦ (wb i).1)) =
        ((Measure.pi fun _ : Fin n ↦ ν) {c}) • (Measure.pi fun _ : Fin n ↦ μ) := by
      have hc_lt : (Measure.pi fun _ : Fin n ↦ ν) {c} < ⊤ := measure_lt_top _ _
      by_cases hc0 : (Measure.pi fun _ : Fin n ↦ ν) {c} = 0
      · have htot : ((Measure.pi fun _ : Fin n ↦ μ.prod ν).restrict
            ((fun wb : Fin n → α × β ↦ fun i ↦ (wb i).2) ⁻¹' {c})) Set.univ = 0 := by
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          have hpre_u : (fun wb : Fin n → α × β ↦ fun i ↦ (wb i).2) ⁻¹' {c} =
              e_arr ⁻¹' (Set.univ ×ˢ {c}) := by
            ext wb; simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_singleton_iff,
              e_arr, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
              MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          have hu_pi : (Set.univ : Set (Fin n → α)) = Set.univ.pi (fun _ ↦ Set.univ) := by
            ext; simp
          rw [hpre_u, hu_pi, hrect_all, Measure.pi_pi]
          have hprod : ∏ i : Fin n, (μ.prod ν) (Set.univ ×ˢ {c i}) =
              (Measure.pi fun _ : Fin n ↦ ν) {c} := by
            rw [hpi_c, Measure.pi_pi]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Measure.prod_prod, measure_univ, one_mul]
          rw [hprod, hc0]
        rw [hc0, zero_smul]
        ext s hs
        rw [Measure.map_apply hm1 hs, FunLike.coe_zero, Pi.zero_apply]
        exact measure_mono_null (Set.subset_univ _) htot
      · let α0 : ℝ≥0∞ := (Measure.pi fun _ : Fin n ↦ ν) {c}
        have hsmul : Measure.pi (fun _ : Fin n ↦ μ) =
            (α0⁻¹ • (((Measure.pi fun _ : Fin n ↦ μ.prod ν).restrict
              ((fun wb : Fin n → α × β ↦ fun i ↦ (wb i).2) ⁻¹' {c})).map
              (fun wb : Fin n → α × β ↦ fun i ↦ (wb i).1))) := by
          refine Measure.pi_eq fun s hs ↦ ?_
          rw [smul_apply, Measure.map_apply hm1 (MeasurableSet.univ_pi hs),
            Measure.restrict_apply ((MeasurableSet.univ_pi hs).preimage hm1), ← hpre_c,
            hrect_all, Measure.pi_pi, smul_eq_mul]
          have hprod : ∏ i : Fin n, (μ.prod ν) (s i ×ˢ {c i}) =
              α0 * ∏ i : Fin n, μ (s i) := by
            dsimp only [α0]
            rw [hpi_c, Measure.pi_pi, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Measure.prod_prod, mul_comm]
          rw [hprod, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_lt.ne, one_mul]
        have hsmul_lhs := congrArg (α0 • ·) hsmul
        rw [smul_smul, ENNReal.mul_inv_cancel hc0 hc_lt.ne, one_smul] at hsmul_lhs
        exact hsmul_lhs.symm
    have hval := congrArg (fun m : Measure (Fin n → α) ↦ m A) hμ_res
    rwa [Measure.map_apply hm1 hA, Measure.restrict_apply (hA.preimage hm1), ← hpre_c, smul_apply,
      smul_eq_mul] at hval
  have hB_fin : B.Finite := Set.toFinite B
  have hpre_union : e_arr ⁻¹' (A ×ˢ B) = ⋃ c ∈ hB_fin.toFinset, e_arr ⁻¹' (A ×ˢ {c}) := by
    ext wb; simp [Set.Finite.mem_toFinset]
  rw [hpre_union, measure_biUnion_finset
    (fun c₁ _ c₂ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro wb h1 h2
      simp only [mem_preimage, mem_prod, mem_singleton_iff] at h1 h2
      exact hne (h1.2.symm.trans h2.2))
    (fun c _ ↦ (hA.prod (measurableSet_singleton c)).preimage e_arr.measurable)]
  simp_rw [hslice_c]; rw [← Finset.sum_mul, mul_comm]; congr 1
  have hB_eq : B = ⋃ c ∈ hB_fin.toFinset, ({c} : Set (Fin n → β)) := by
    ext c; simp [Set.Finite.mem_toFinset]
  rw [← measure_biUnion_finset
    (fun c₁ _ c₂ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun c _ ↦ measurableSet_singleton c),
    ← hB_eq]

private lemma integral_fin_split_by_coins {t : ℝ} (ht : 0 < t) (r₁ r₂ : ℝ) (n : ℕ)
    (c : Fin n → Bool) :
    (∫ w : Fin n → ℝ,
        Complex.exp ((Complex.I * r₁) * ∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ !c i ∧ w i ≤ s).card) *
        Complex.exp ((Complex.I * r₂) * ∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ c i ∧ w i ≤ s).card)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t)) =
      let k := (Finset.univ.filter fun i : Fin n ↦ c i = true).card
      (((n - k).factorial : ℂ) / (t : ℂ) ^ (n - k) * simplexIter (Complex.I * r₁) (n - k) t) *
        ((k.factorial : ℂ) / (t : ℂ) ^ k * simplexIter (Complex.I * r₂) k t) := by
  dsimp only
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  let k := (Finset.univ.filter fun i : Fin n ↦ c i = true).card
  let P_minus := {i : Fin n // c i = true}
  let P_plus := {i : Fin n // ¬(c i = true)}
  have hcard_minus : Fintype.card P_minus = k := by rw [Fintype.card_subtype]
  have hcard_plus : Fintype.card P_plus = n - k := by
    rw [Fintype.card_subtype]
    have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬(c i = true)) =
        Finset.univ.filter fun i : Fin n ↦ !(c i) = true := by ext i; simp
    rw [hnot, card_fin_bool_false]
  let e_minus : P_minus ≃ Fin k := Fintype.equivFinOfCardEq hcard_minus
  let e_plus : P_plus ≃ Fin (n - k) := Fintype.equivFinOfCardEq hcard_plus
  let e_idx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    (e_minus.symm.sumCongr e_plus.symm).trans (Equiv.sumCompl fun i : Fin n ↦ c i = true)
  let e_pi : (Fin n → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (n - k) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e_idx).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin (n - k) ↦ ℝ)
  have he_mp : MeasurePreserving e_pi
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t)
      ((Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 t).prod
        (Measure.pi fun _ : Fin (n - k) ↦ TauCeti.Probability.uniformMeasure 0 t)) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin k ⊕ Fin (n - k) ↦ TauCeti.Probability.uniformMeasure 0 t)).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t) e_idx).symm
  let g₁ : (Fin k → ℝ) → ℝ := fun w₁ ↦
    (∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin k ↦ w₁ j ≤ s).card) * r₂
  let g₂ : (Fin (n - k) → ℝ) → ℝ := fun w₂ ↦
    (∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin (n - k) ↦ w₂ j ≤ s).card) * r₁
  let f₁ : (Fin k → ℝ) → ℂ := fun w₁ ↦ Complex.exp ((g₁ w₁ : ℂ) * Complex.I)
  let f₂ : (Fin (n - k) → ℝ) → ℂ := fun w₂ ↦ Complex.exp ((g₂ w₂ : ℂ) * Complex.I)
  have hfactor : ∀ w : Fin n → ℝ,
      Complex.exp ((Complex.I * r₁) * ∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ !c i ∧ w i ≤ s).card) *
      Complex.exp ((Complex.I * r₂) * ∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ c i ∧ w i ≤ s).card) =
      f₁ (e_pi w).1 * f₂ (e_pi w).2 := by
    intro w
    have h1_apply : ∀ j : Fin k, (e_pi w).1 j = w (e_idx (Sum.inl j)) := fun j ↦ by
      simp [e_pi, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have h2_apply : ∀ j : Fin (n - k), (e_pi w).2 j = w (e_idx (Sum.inr j)) := fun j ↦ by
      simp [e_pi, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    dsimp only [f₁, f₂, g₁, g₂]; push_cast; rw [mul_comm]
    congr 2
    · have hint1 : (∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ c i ∧ w i ≤ s).card) =
          ∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin k ↦ (e_pi w).1 j ≤ s).card :=
        intervalIntegral.integral_congr fun s _ ↦ by
          congr 1; refine (Finset.card_bij (fun j _ ↦ e_idx (Sum.inl j))
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e_minus.symm j).2,
              by have hwj := (Finset.mem_filter.mp hj).2; rw [h1_apply] at hwj; exact hwj⟩)
            (fun _ _ _ _ h ↦ Sum.inl.inj (e_idx.injective h))
            (fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨_, hci, hwi⟩
              have heq_idx : e_idx (Sum.inl (e_minus ⟨i, hci⟩)) = i := by
                simp only [e_idx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
                  Equiv.symm_apply_apply]
                exact Equiv.sumCompl_apply_inl ⟨i, hci⟩
              refine ⟨e_minus ⟨i, hci⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq_idx⟩
              rw [h1_apply, heq_idx]; exact hwi)).symm
      rw [hint1]; ring
    · have hint2 : (∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ !c i ∧ w i ≤ s).card) =
          ∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin (n - k) ↦ (e_pi w).2 j ≤ s).card :=
        intervalIntegral.integral_congr fun s _ ↦ by
          congr 1; refine (Finset.card_bij (fun j _ ↦ e_idx (Sum.inr j))
            (fun j hj ↦ by
              have hp : ¬(c (e_plus.symm j).1 = true) := (e_plus.symm j).2
              have hnot : !(c (e_plus.symm j).1) = true := by
                cases hcj : c (e_plus.symm j).1 <;> simp_all
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, ?_⟩
              have hwj := (Finset.mem_filter.mp hj).2; rw [h2_apply] at hwj; exact hwj)
            (fun _ _ _ _ h ↦ Sum.inr.inj (e_idx.injective h))
            (fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨_, hnot, hwi⟩
              have hp : ¬(c i = true) := by cases hci : c i <;> simp_all
              have heq_idx : e_idx (Sum.inr (e_plus ⟨i, hp⟩)) = i := by
                simp only [e_idx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
                  Equiv.symm_apply_apply]
                exact Equiv.sumCompl_apply_inr ⟨i, hp⟩
              refine ⟨e_plus ⟨i, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq_idx⟩
              rw [h2_apply, heq_idx]; exact hwi)).symm
      rw [hint2]; ring
  simp_rw [hfactor]
  have hg1_meas : Measurable g₁ := by
    refine Measurable.mul ?_ measurable_const
    convert measurable_intervalIntegral_card Finset.univ (fun (w₁ : Fin k → ℝ) j s ↦ w₁ j ≤ s)
      (fun j ↦ measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_snd) t
  have hg2_meas : Measurable g₂ := by
    refine Measurable.mul ?_ measurable_const
    convert measurable_intervalIntegral_card Finset.univ
      (fun (w₂ : Fin (n - k) → ℝ) j s ↦ w₂ j ≤ s)
      (fun j ↦ measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_snd) t
  have hprod_eq : (fun q : (Fin k → ℝ) × (Fin (n - k) → ℝ) ↦ f₁ q.1 * f₂ q.2) =
      fun q ↦ Complex.exp (((g₁ q.1 + g₂ q.2 : ℝ) : ℂ) * Complex.I) := by
    ext q; dsimp only [f₁, f₂]; push_cast; rw [← Complex.exp_add]; congr 1; ring
  have hprod_int : Integrable (fun q : (Fin k → ℝ) × (Fin (n - k) → ℝ) ↦ f₁ q.1 * f₂ q.2)
      ((Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 t).prod
        (Measure.pi fun _ : Fin (n - k) ↦ TauCeti.Probability.uniformMeasure 0 t)) := by
    rw [hprod_eq]; exact integrable_cexp_ofReal_mul_I
      ((hg1_meas.comp measurable_fst).add (hg2_meas.comp measurable_snd))
  have hint_prod :
      (∫ w : Fin n → ℝ, f₁ (e_pi w).1 * f₂ (e_pi w).2
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t)) =
      ∫ q : (Fin k → ℝ) × (Fin (n - k) → ℝ), f₁ q.1 * f₂ q.2
        ∂((Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 t).prod
          (Measure.pi fun _ : Fin (n - k) ↦ TauCeti.Probability.uniformMeasure 0 t)) := by
    rw [← he_mp.map_eq]
    exact (integral_map he_mp.measurable.aemeasurable
      (he_mp.map_eq ▸ hprod_int.aestronglyMeasurable)).symm
  rw [hint_prod, MeasureTheory.integral_prod
    (fun q : (Fin k → ℝ) × (Fin (n - k) → ℝ) ↦ f₁ q.1 * f₂ q.2) hprod_int]
  simp_rw [MeasureTheory.integral_const_mul]; rw [MeasureTheory.integral_mul_const]
  have hf1_eq : (∫ w₁ : Fin k → ℝ, f₁ w₁
      ∂(Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 t)) =
      (k.factorial : ℂ) / (t : ℂ) ^ k * simplexIter (Complex.I * r₂) k t := by
    have hrew : f₁ = fun w₁ ↦ Complex.exp ((Complex.I * r₂) *
        ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin k ↦ w₁ j ≤ s).card) := by
      ext w₁; dsimp only [f₁, g₁]; push_cast; congr 1; ring
    rw [hrew]; exact integral_cexp_finPathIntegral_pi_uniform (Complex.I * r₂) k ht
  have hf2_eq : (∫ w₂ : Fin (n - k) → ℝ, f₂ w₂
      ∂(Measure.pi fun _ : Fin (n - k) ↦ TauCeti.Probability.uniformMeasure 0 t)) =
      ((n - k).factorial : ℂ) / (t : ℂ) ^ (n - k) * simplexIter (Complex.I * r₁) (n - k) t := by
    have hrew : f₂ = fun w₂ ↦ Complex.exp ((Complex.I * r₁) *
        ∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin (n - k) ↦ w₂ j ≤ s).card) := by
      ext w₂; dsimp only [f₂, g₂]; push_cast; congr 1; ring
    rw [hrew]; exact integral_cexp_finPathIntegral_pi_uniform (Complex.I * r₁) (n - k) ht
  rw [hf1_eq, hf2_eq, mul_comm]

/-- **Theorem 5 (`map_telegraphU_and_telegraphV_eq_prod`)**: under `motionMeasure lam p t`, the
joint law of `(U(t), V(t))` is the product of two independent 1D telegraph laws with switching
rates `λ(1 - p)` and `λ p` and speed `c / 2`. -/
theorem map_telegraphU_and_telegraphV_eq_prod {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) :
    (motionMeasure lam p t).map (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) =
      (telegraphLaw (lam * (1 - p)) (c / 2) t).prod (telegraphLaw (lam * p) (c / 2) t) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlam1 : 0 ≤ lam * (1 - p) := mul_nonneg hlam (sub_nonneg.mpr hp1)
  have hlam2 : 0 ≤ lam * p := mul_nonneg hlam hp0
  have _ : IsProbabilityMeasure (motionMeasure lam p t) :=
    isProbabilityMeasure_motionMeasure lam p ht
  have _ : IsProbabilityMeasure
      ((motionMeasure lam p t).map (fun ω ↦ (telegraphU c t ω, telegraphV c t ω))) :=
    ⟨by rw [Measure.map_apply (measurable_telegraphU_and_V c t) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (telegraphLaw (lam * (1 - p)) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw hlam1 hc2 ht
  have _ : IsProbabilityMeasure (telegraphLaw (lam * p) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw hlam2 hc2 ht
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  refine MeasureTheory.charFun_eq_prod_iff.mp fun tLp ↦ ?_
  let ξ : ℝ := (ofLp tLp).1
  let η : ℝ := (ofLp tLp).2
  have htoLp_meas : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable
  rw [charFun_telegraphLaw hlam1 hc2 ht ξ, charFun_telegraphLaw hlam2 hc2 ht η,
    show (↑ξ * ↑(c / 2) : ℂ) = ↑(ξ * (c / 2)) by push_cast; rfl,
    show (↑η * ↑(c / 2) : ℂ) = ↑(η * (c / 2)) by push_cast; rfl,
    ← half_simplexSeriesAux_add_neg (lam * (1 - p)) (ξ * (c / 2)) t,
    ← half_simplexSeriesAux_add_neg (lam * p) (η * (c / 2)) t,
    Measure.map_map htoLp_meas (measurable_telegraphU_and_V c t), charFun_apply,
    integral_map (htoLp_meas.comp (measurable_telegraphU_and_V c t)).aemeasurable
      (by fun_prop : Continuous fun x : WithLp 2 (ℝ × ℝ) ↦
        Complex.exp ((inner ℝ x tLp : ℂ) * Complex.I)).aestronglyMeasurable]
  let g : MotionSampleSpace → ℂ := fun ω ↦
    Complex.exp (((telegraphU c t ω) * ξ + (telegraphV c t ω) * η : ℝ) * Complex.I)
  have hinner_lp : (fun ω : MotionSampleSpace ↦
      Complex.exp ((inner ℝ ((toLp 2 ∘ fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ω) tLp : ℂ) *
        Complex.I)) = g := by
    ext ω; simp only [g, Function.comp_apply, WithLp.prod_inner_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, ξ, η]; congr 1; push_cast; ring
  rw [hinner_lp]
  have hg_int : Integrable g (motionMeasure lam p t) := integrable_cexp_ofReal_mul_I
    (((measurable_fst.comp (measurable_telegraphU_and_V c t)).mul measurable_const).add
      ((measurable_snd.comp (measurable_telegraphU_and_V c t)).mul measurable_const))
  rw [motionMeasure_def] at hg_int ⊢
  rw [MeasureTheory.integral_prod (fun x ↦ g x) hg_int]
  have hinner_d : ∀ d : Fin 4,
      (∫ q : ℕ × (ℕ → ℝ × Bool), g (d, q)
        ∂((poissonMeasure (lam * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)))) =
      (Complex.exp (-(lam * (1 - p) : ℂ) * t) *
          simplexSeriesAux (lam * (1 - p)) (ξ * (c / 2) * signVal (dirToSigns d).1) t) *
        (Complex.exp (-(lam * p : ℂ) * t) *
          simplexSeriesAux (lam * p) (η * (c / 2) * signVal (dirToSigns d).2) t) := by
    intro d
    let r₁ : ℝ := ξ * (c / 2) * signVal (dirToSigns d).1
    let r₂ : ℝ := η * (c / 2) * signVal (dirToSigns d).2
    have hg_d : Integrable (fun q : ℕ × (ℕ → ℝ × Bool) ↦ g (d, q))
        ((poissonMeasure (lam * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))) :=
      integrable_cexp_ofReal_mul_I
        ((((measurable_fst.comp (measurable_telegraphU_and_V c t)).mul measurable_const).add
          ((measurable_snd.comp (measurable_telegraphU_and_V c t)).mul measurable_const)).comp
          (measurable_const.prodMk measurable_id))
    rw [MeasureTheory.integral_prod (fun q ↦ g (d, q)) hg_d]
    have hinner_n : ∀ n : ℕ,
        (∫ ub : ℕ → ℝ × Bool, g (d, n, ub)
          ∂(Measure.infinitePi fun _ : ℕ ↦
            (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (p : ℂ) ^ k * (1 - (p : ℂ)) ^ (n - k) *
            (((n - k).factorial : ℂ) / (t : ℂ) ^ (n - k) * simplexIter (Complex.I * r₁) (n - k) t) *
            ((k.factorial : ℂ) / (t : ℂ) ^ k * simplexIter (Complex.I * r₂) k t) := by
      intro n
      let res : (ℕ → ℝ × Bool) → (Fin n → ℝ × Bool) := fun ub i ↦ ub i.val
      have hres_meas : Measurable res := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
      let e_arr := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (Fin n)
      have he_arr_mp := measurePreserving_arrowProd_pi
        (TauCeti.Probability.uniformMeasure 0 t) (coinMeasure p) n
      let hfin : (Fin n → ℝ) × (Fin n → Bool) → ℂ := fun q ↦
        Complex.exp ((Complex.I * r₁) * ∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ !q.2 i ∧ q.1 i ≤ s).card) *
        Complex.exp ((Complex.I * r₂) * ∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ q.2 i ∧ q.1 i ≤ s).card)
      have hcomp : (fun ub : ℕ → ℝ × Bool ↦ g (d, n, ub)) = fun ub ↦ (hfin ∘ e_arr) (res ub) := by
        ext ub
        dsimp only [g, hfin, res, Function.comp_apply]
        simp only [telegraphU_def, telegraphV_def, plusSign_def, minusSign_def,
          plusCountAt_def, minusCountAt_def, intervalIntegral.integral_const_mul]
        have harr1 : ∀ i : Fin n, (e_arr fun j : Fin n ↦ ub j.val).1 i = (ub i.val).1 := fun _ ↦ rfl
        have harr2 : ∀ i : Fin n, (e_arr fun j : Fin n ↦ ub j.val).2 i = (ub i.val).2 := fun _ ↦ rfl
        have hi1 : (∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ ((Finset.range n).filter fun m ↦ !(ub m).2 ∧ (ub m).1 ≤ s).card) =
            ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦
                !(e_arr fun j : Fin n ↦ ub j.val).2 i ∧
                  (e_arr fun j : Fin n ↦ ub j.val).1 i ≤ s).card :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [card_range_filter_eq_fin_filter n (fun m ↦ !(ub m).2 ∧ (ub m).1 ≤ s)]
            simp only [harr1, harr2]
        have hi2 : (∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ ((Finset.range n).filter fun m ↦ (ub m).2 ∧ (ub m).1 ≤ s).card) =
            ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦
                (e_arr fun j : Fin n ↦ ub j.val).2 i ∧
                  (e_arr fun j : Fin n ↦ ub j.val).1 i ≤ s).card :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [card_range_filter_eq_fin_filter n (fun m ↦ (ub m).2 ∧ (ub m).1 ≤ s)]
            simp only [harr1, harr2]
        rw [hi1, hi2, ← Complex.exp_add]; congr 1
        dsimp only [r₁, r₂]; push_cast; ring
      have hfin_meas : Measurable hfin := by
        have hm1 : Measurable fun q : (Fin n → ℝ) × (Fin n → Bool) ↦
            ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ !q.2 i ∧ q.1 i ≤ s).card := by
          convert measurable_intervalIntegral_card Finset.univ
            (fun (q : (Fin n → ℝ) × (Fin n → Bool)) i s ↦ !q.2 i ∧ q.1 i ≤ s)
            (fun i ↦ (measurableSet_eq_fun ((Measurable.of_discrete (f := Bool.not)).comp
                ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
                measurable_const).inter
              (measurableSet_le ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
                measurable_snd)) t
        have hm2 : Measurable fun q : (Fin n → ℝ) × (Fin n → Bool) ↦
            ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ q.2 i ∧ q.1 i ≤ s).card := by
          convert measurable_intervalIntegral_card Finset.univ
            (fun (q : (Fin n → ℝ) × (Fin n → Bool)) i s ↦ q.2 i ∧ q.1 i ≤ s)
            (fun i ↦ (measurableSet_eq_fun
                ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
                measurable_const).inter
              (measurableSet_le ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
                measurable_snd)) t
        exact (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp hm1))).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp hm2)))
      have hfin_int : Integrable hfin
          ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t).prod
            (Measure.pi fun _ : Fin n ↦ coinMeasure p)) :=
        Integrable.of_bound hfin_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
          dsimp only [hfin]; rw [norm_mul]
          have h1 : ‖Complex.exp ((Complex.I * r₁) * ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ !q.2 i ∧ q.1 i ≤ s).card)‖ ≤ 1 := by
            rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_; simp
          have h2 : ‖Complex.exp ((Complex.I * r₂) * ∫ s in (0 : ℝ)..t,
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ q.2 i ∧ q.1 i ≤ s).card)‖ ≤ 1 := by
            rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_; simp
          exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (by simpa using h1))
      have hstep1 :
          (∫ ub : ℕ → ℝ × Bool, g (d, n, ub)
            ∂(Measure.infinitePi fun _ : ℕ ↦
              (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))) =
          ∫ w : Fin n → ℝ × Bool, (hfin ∘ e_arr) w
            ∂(Measure.pi fun _ : Fin n ↦
              (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)) := by
        rw [hcomp, ← integral_map hres_meas.aemeasurable
          ((hfin_meas.comp e_arr.measurable).aestronglyMeasurable)]
        have hpi_fin := infinitePi_map_fin
          ((TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)) n
        change (∫ w : Fin n → ℝ × Bool, (hfin ∘ e_arr) w ∂((Measure.infinitePi _).map res)) = _
        rw [show (Measure.infinitePi fun _ : ℕ ↦
              (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p)).map res =
            Measure.pi fun _ : Fin n ↦
              (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p) from hpi_fin]
      have hstep2 :
          (∫ w : Fin n → ℝ × Bool, (hfin ∘ e_arr) w
            ∂(Measure.pi fun _ : Fin n ↦
              (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))) =
          ∫ q : (Fin n → ℝ) × (Fin n → Bool), hfin q
            ∂((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t).prod
              (Measure.pi fun _ : Fin n ↦ coinMeasure p)) := by
        rw [← he_arr_mp.map_eq]
        exact (integral_map he_arr_mp.measurable.aemeasurable
          (he_arr_mp.map_eq ▸ hfin_int.aestronglyMeasurable)).symm
      rw [hstep1, hstep2, MeasureTheory.integral_prod_symm _ hfin_int,
        integral_fintype (Integrable.of_finite)]
      have hcoin_term : ∀ c : Fin n → Bool,
          (Measure.pi fun _ : Fin n ↦ coinMeasure p).real {c} •
            (∫ w : Fin n → ℝ, hfin (w, c)
              ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t)) =
          (p : ℂ) ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card *
            (1 - (p : ℂ)) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) *
            (((n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card).factorial : ℂ) /
              (t : ℂ) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) *
              simplexIter (Complex.I * r₁)
                (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) t) *
            (((Finset.univ.filter fun i : Fin n ↦ c i = true).card.factorial : ℂ) /
              (t : ℂ) ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card *
              simplexIter (Complex.I * r₂)
                (Finset.univ.filter fun i : Fin n ↦ c i = true).card t) := by
        intro c
        have hmeas_c : (Measure.pi fun _ : Fin n ↦ coinMeasure p).real {c} =
            p ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card *
              (1 - p) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) := by
          rw [Measure.real, measure_pi_coin_singleton hp0 hp1 c,
            ENNReal.toReal_ofReal (by positivity)]
        rw [Complex.real_smul, hmeas_c]
        have hsplit := integral_fin_split_by_coins ht r₁ r₂ n c
        dsimp only at hsplit
        change _ * (∫ w : Fin n → ℝ, _ ∂_) = _
        rw [hsplit]; push_cast; ring
      simp_rw [hcoin_term]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun c : Fin n → Bool ↦ (Finset.univ.filter fun i : Fin n ↦ c i = true).card)
        (t := Finset.range (n + 1))
        (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ c i = true)).trans
            (by rw [Finset.card_univ, Fintype.card_fin]))))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsum_eq :
          (∑ c ∈ (Finset.univ : Finset (Fin n → Bool)).filter
              (fun c ↦ (Finset.univ.filter fun i : Fin n ↦ c i = true).card = k),
            (p : ℂ) ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card *
              (1 - (p : ℂ)) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) *
              (((n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card).factorial : ℂ) /
                (t : ℂ) ^ (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) *
                simplexIter (Complex.I * r₁)
                  (n - (Finset.univ.filter fun i : Fin n ↦ c i = true).card) t) *
              (((Finset.univ.filter fun i : Fin n ↦ c i = true).card.factorial : ℂ) /
                (t : ℂ) ^ (Finset.univ.filter fun i : Fin n ↦ c i = true).card *
                simplexIter (Complex.I * r₂)
                  (Finset.univ.filter fun i : Fin n ↦ c i = true).card t)) =
          ∑ _ ∈ (Finset.univ : Finset (Fin n → Bool)).filter
              (fun c ↦ (Finset.univ.filter fun i : Fin n ↦ c i = true).card = k),
            ((p : ℂ) ^ k * (1 - (p : ℂ)) ^ (n - k) *
              (((n - k).factorial : ℂ) / (t : ℂ) ^ (n - k) *
                simplexIter (Complex.I * r₁) (n - k) t) *
              ((k.factorial : ℂ) / (t : ℂ) ^ k * simplexIter (Complex.I * r₂) k t)) :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hk := (Finset.mem_filter.mp hc).2
          rw [hk]
      rw [hsum_eq, Finset.sum_const, card_fin_bool_eq_choose n k, nsmul_eq_mul]; ring
    simp_rw [hinner_n]
    rw [integral_poissonMeasure, Real.coe_toNNReal (lam * t) (mul_nonneg hlam ht.le)]
    let a : ℕ → ℂ := fun k ↦
      Complex.exp (-(lam * p : ℂ) * t) * ((lam * p : ℂ) ^ k * simplexIter (Complex.I * r₂) k t)
    let b : ℕ → ℂ := fun j ↦
      Complex.exp (-(lam * (1 - p) : ℂ) * t) *
        ((lam * (1 - p) : ℂ) ^ j * simplexIter (Complex.I * r₁) j t)
    have hterm_n : ∀ n : ℕ,
        (Real.exp (-(lam * t)) * (lam * t) ^ n / (n.factorial : ℝ)) •
          (∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℂ) * (p : ℂ) ^ k * (1 - (p : ℂ)) ^ (n - k) *
              (((n - k).factorial : ℂ) / (t : ℂ) ^ (n - k) *
                simplexIter (Complex.I * r₁) (n - k) t) *
              ((k.factorial : ℂ) / (t : ℂ) ^ k * simplexIter (Complex.I * r₂) k t)) =
        ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
      intro n; rw [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (Nat.choose n k : ℂ) =
          (n.factorial : ℂ) / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by
        rw [Nat.cast_choose ℂ hk_le]
      have hfac_n : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_nk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hexp_split : Complex.exp (-((lam : ℂ) * t)) =
          Complex.exp (-(lam * p : ℂ) * t) * Complex.exp (-(lam * (1 - p) : ℂ) * t) := by
        rw [← Complex.exp_add]; congr 1; ring
      dsimp only [a, b]; push_cast
      rw [hexp_split, hchoose, mul_pow, mul_pow, mul_pow,
        show (t : ℂ) ^ n = (t : ℂ) ^ k * (t : ℂ) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_of_le hk_le],
        show (lam : ℂ) ^ n = (lam : ℂ) ^ k * (lam : ℂ) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_of_le hk_le]]
      field_simp [hfac_n, hfac_k, hfac_nk, htC]
    simp_rw [hterm_n]
    have ha_norm : Summable fun k : ℕ ↦ ‖a k‖ := by
      rw [show (fun k : ℕ ↦ ‖a k‖) = fun k : ℕ ↦ ‖Complex.exp (-(lam * p : ℂ) * t)‖ *
        ‖((lam * p : ℝ) : ℂ) ^ k * simplexIter (Complex.I * r₂) k t‖ by ext k; simp [a]]
      exact (summable_norm_simplexSeriesAux (lam * p) r₂ t).mul_left _
    have hb_norm : Summable fun j : ℕ ↦ ‖b j‖ := by
      rw [show (fun j : ℕ ↦ ‖b j‖) = fun j : ℕ ↦ ‖Complex.exp (-(lam * (1 - p) : ℂ) * t)‖ *
        ‖((lam * (1 - p) : ℝ) : ℂ) ^ j * simplexIter (Complex.I * r₁) j t‖ by ext j; simp [b]]
      exact (summable_norm_simplexSeriesAux (lam * (1 - p)) r₁ t).mul_left _
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm, mul_comm]
    dsimp only [a, b, r₁, r₂]; rw [tsum_mul_left, tsum_mul_left]
    simp only [simplexSeriesAux_def]; push_cast; rfl
  simp_rw [hinner_d]
  rw [initDirMeasure_def, integral_smul_measure, integral_fintype (Integrable.of_finite)]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    Complex.real_smul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  let F : Bool → ℂ := fun b ↦
    Complex.exp (-(lam * (1 - p) : ℂ) * t) *
      simplexSeriesAux (lam * (1 - p)) (ξ * (c / 2) * signVal b) t
  let G : Bool → ℂ := fun b ↦
    Complex.exp (-(lam * p : ℂ) * t) * simplexSeriesAux (lam * p) (η * (c / 2) * signVal b) t
  have hsum4 : (∑ d : Fin 4, F (dirToSigns d).1 * G (dirToSigns d).2) =
      (F true + F false) * (G true + G false) := by
    have hbij : (∑ s : Bool × Bool, F s.1 * G s.2) =
        ∑ d : Fin 4, F (dirToSigns d).1 * G (dirToSigns d).2 :=
      (Equiv.sum_comp dirToSigns (fun s : Bool × Bool ↦ F s.1 * G s.2)).symm
    rw [← hbij, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; ring
  have hgoal_eq : (1 / 4 : ℂ) * (∑ d : Fin 4, F (dirToSigns d).1 * G (dirToSigns d).2) =
      ((1 / 2 : ℂ) * (F true + F false)) * ((1 / 2 : ℂ) * (G true + G false)) := by
    rw [hsum4]; ring
  dsimp only [F, G] at hgoal_eq
  simp only [signVal_true, signVal_false, mul_one, mul_neg] at hgoal_eq
  push_cast
  rw [show (4⁻¹ : ℂ) = 1 / 4 by norm_num, hgoal_eq]
  ring

/-- **Theorem 6 (`map_telegraphU_eq_telegraphLaw`)**: under `motionMeasure lam p t`, the diagonal
process `U(t)` has Kac's 1D telegraph law `telegraphLaw (lam * (1 - p)) (c / 2) t`. -/
theorem map_telegraphU_eq_telegraphLaw {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) :
    (motionMeasure lam p t).map (telegraphU c t) = telegraphLaw (lam * (1 - p)) (c / 2) t := by
  have _ : IsProbabilityMeasure (telegraphLaw (lam * p) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw (mul_nonneg hlam hp0) (half_pos hc) ht
  have hcomp : telegraphU c t = Prod.fst ∘ (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_telegraphU_and_V c t),
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- **Theorem 7 (`map_telegraphV_eq_telegraphLaw`)**: under `motionMeasure lam p t`, the diagonal
process `V(t)` has Kac's 1D telegraph law `telegraphLaw (lam * p) (c / 2) t`. -/
theorem map_telegraphV_eq_telegraphLaw {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) :
    (motionMeasure lam p t).map (telegraphV c t) = telegraphLaw (lam * p) (c / 2) t := by
  have _ : IsProbabilityMeasure (telegraphLaw (lam * (1 - p)) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw (mul_nonneg hlam (sub_nonneg.mpr hp1)) (half_pos hc) ht
  have _ : IsProbabilityMeasure (telegraphLaw (lam * p) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw (mul_nonneg hlam hp0) (half_pos hc) ht
  have hcomp : telegraphV c t = Prod.snd ∘ (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_telegraphU_and_V c t),
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- **Theorem 8 (`indepFun_telegraphU_telegraphV`)**: under `motionMeasure lam p t`, the diagonal
telegraph processes `U(t)` and `V(t)` are mutually independent. -/
theorem indepFun_telegraphU_telegraphV {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) :
    IndepFun (telegraphU c t) (telegraphV c t) (motionMeasure lam p t) := by
  have _ : IsProbabilityMeasure (motionMeasure lam p t) :=
    isProbabilityMeasure_motionMeasure lam p ht
  have hmeas := measurable_telegraphU_and_V c t
  change IndepFun (Prod.fst ∘ fun ω ↦ (telegraphU c t ω, telegraphV c t ω))
    (Prod.snd ∘ fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) (motionMeasure lam p t)
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.comp hmeas).aemeasurable (measurable_snd.comp hmeas).aemeasurable]
  dsimp only [Function.comp_def]
  rw [map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht,
    map_telegraphU_eq_telegraphLaw hlam hp0 hp1 hc ht,
    map_telegraphV_eq_telegraphLaw hlam hp0 hp1 hc ht]

/-! ### 3. Exact 1D telegraph law of the vertical velocity integral -/

private lemma verticalTelegraph_eq_telegraph1DPath (t : ℝ) (ω : MotionSampleSpace) :
    verticalTelegraph t ω =
      telegraph1DPath 1 t
        (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2, ω.2.1, fun k ↦ (ω.2.2 k).1) := by
  rw [verticalTelegraph_def, telegraph1DPath_def, one_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [plusSign_def, minusSign_def]
  have hsign : -(signVal (dirToSigns ω.1).1 * signVal (dirToSigns ω.1).2) =
      signVal (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2) := by
    cases h1 : (dirToSigns ω.1).1 <;> cases h2 : (dirToSigns ω.1).2 <;> simp
  have hcount : plusCountAt s ω + minusCountAt s ω =
      ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).card := by
    rw [plusCountAt_def, minusCountAt_def, add_comm]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s) (p := fun k ↦ (ω.2.2 k).2)
    have hpos : (((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).filter
        fun k ↦ (ω.2.2 k).2) =
        (Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s := by
      ext k; simp only [Finset.mem_filter]; tauto
    have hneg : (((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).filter
        fun k ↦ ¬(ω.2.2 k).2) =
        (Finset.range ω.2.1).filter fun k ↦ !(ω.2.2 k).2 ∧ (ω.2.2 k).1 ≤ s := by
      ext k; simp only [Finset.mem_filter, Bool.not_eq_true, Bool.not_eq_true']; tauto
    rw [hpos, hneg] at hpart; exact hpart
  calc -(signVal (dirToSigns ω.1).1 * (-1 : ℝ) ^ plusCountAt s ω *
          (signVal (dirToSigns ω.1).2 * (-1 : ℝ) ^ minusCountAt s ω))
      = -(signVal (dirToSigns ω.1).1 * signVal (dirToSigns ω.1).2) *
          ((-1 : ℝ) ^ plusCountAt s ω * (-1 : ℝ) ^ minusCountAt s ω) := by ring
    _ = signVal (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2) *
          (-1 : ℝ) ^ (plusCountAt s ω + minusCountAt s ω) := by rw [hsign, ← pow_add]
    _ = signVal (xor (dirToSigns ω.1).1 (dirToSigns ω.1).2) *
          (-1 : ℝ) ^ ((Finset.range ω.2.1).filter fun k ↦ (ω.2.2 k).1 ≤ s).card := by rw [hcount]

/-- **Theorem 9 (`map_verticalTelegraph_eq_telegraphLaw`)**: under `motionMeasure lam p t`, the
alternating velocity sign integral `verticalTelegraph t` has Kac's 1D telegraph law
`telegraphLaw lam 1 t` with intensity `λ` and unit speed (`Section 4`). -/
theorem map_verticalTelegraph_eq_telegraphLaw {lam p t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    (motionMeasure lam p t).map (verticalTelegraph t) = telegraphLaw lam 1 t := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  let f1 : Fin 4 → Bool := fun d ↦ xor (dirToSigns d).1 (dirToSigns d).2
  let g2 : (ℕ → ℝ × Bool) → (ℕ → ℝ) := fun ub k ↦ (ub k).1
  let f2 : ℕ × (ℕ → ℝ × Bool) → ℕ × (ℕ → ℝ) := Prod.map id g2
  let projVert : MotionSampleSpace → Bool × ℕ × (ℕ → ℝ) := Prod.map f1 f2
  have hf1_meas : Measurable f1 := Measurable.of_discrete
  have hg2_meas : Measurable g2 :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hf2_meas : Measurable f2 := measurable_id.prodMap hg2_meas
  have hproj_meas : Measurable projVert := hf1_meas.prodMap hf2_meas
  have hcomp : verticalTelegraph t = (telegraph1DPath 1 t) ∘ projVert :=
    funext (verticalTelegraph_eq_telegraph1DPath t)
  have hmap_proj : (motionMeasure lam p t).map projVert = poissonUniformLaw lam t := by
    rw [motionMeasure_def, poissonUniformLaw_def]
    have hf1_map : initDirMeasure.map f1 = (1 / 2 : ℝ≥0∞) • Measure.count := by
      refine Measure.ext_of_singleton fun b ↦ ?_
      rw [Measure.map_apply hf1_meas (measurableSet_singleton b), initDirMeasure_def, smul_apply,
        smul_apply, Measure.count_singleton, smul_eq_mul, smul_eq_mul, mul_one]
      have h2inv : (4 : ℝ≥0∞)⁻¹ * 2 = 1 / 2 := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]
      cases b
      · have hpre : f1 ⁻¹' {false} = ({0} : Set (Fin 4)) ∪ {2} := by
          ext d; fin_cases d <;> simp [f1]
        rw [hpre, measure_union (Set.disjoint_singleton.mpr (by decide))
            (measurableSet_singleton _),
          Measure.count_singleton, Measure.count_singleton, one_add_one_eq_two, h2inv]
      · have hpre : f1 ⁻¹' {true} = ({1} : Set (Fin 4)) ∪ {3} := by
          ext d; fin_cases d <;> simp [f1]
        rw [hpre, measure_union (Set.disjoint_singleton.mpr (by decide))
            (measurableSet_singleton _),
          Measure.count_singleton, Measure.count_singleton, one_add_one_eq_two, h2inv]
    have hf2_map :
        ((poissonMeasure (lam * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))).map f2 =
        (poissonMeasure (lam * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t) := by
      rw [← Measure.map_prod_map _ _ measurable_id hg2_meas, Measure.map_id]
      congr 1
      have hg2_eq : g2 = fun ub k ↦ (ub k).1 := rfl
      rw [hg2_eq, Measure.infinitePi_map_pi
        (fun _ : ℕ ↦ (TauCeti.Probability.uniformMeasure 0 t).prod (coinMeasure p))
        (fun _ : ℕ ↦ (measurable_fst : Measurable fun p : ℝ × Bool ↦ p.1))]
      congr 1 with k; rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← Measure.map_prod_map _ _ hf1_meas hf2_meas, hf1_map, hf2_map]
  rw [hcomp, ← Measure.map_map (measurable_telegraph1DPath 1 t) hproj_meas, hmap_proj]
  exact map_telegraph1DPath_eq_telegraphLaw hlam zero_lt_one ht

end Papers.arxiv_2408_01825

end
