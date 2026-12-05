module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.MainTheorems
public import Papers.arxiv_2408_11178.PowerLawGraph

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Chung--Lu Power-Law Counterexamples (`arXiv:2408.11178v2`, Items 2c and 4--5)

Constructs compiling counterexamples on the canonical Chung--Lu power-law expected degree sequence
`powerLawWeight`, graph probability measure `ProbabilityTheory.chungLuMeasure` on
`SimpleGraph (Fin n)`, and coupled circle dynamics `exampleHubFluctuation` under
`exampleProbMeasure (Fin n)` under standard Lean axioms, corresponding to Items 2c, 4, and 5 of
`README.md#formalization-notes` (see `ErrataCounterexamples` for Items 1--3 and 6):

* **Item 2c (`errata_item2c_unbounded_w_long_window_counterexample`)**: for `β = 3`,
  `λ_ldn = 3 / 4`, `λ_hub = 1 / 2`, `m n = n ^ (1 / 2)`, `w n = 2 * n ^ (5 / 16) =
  o(n ^ (λ_ldn / (β - 1)))`, and `κ = 7 / 32 ∈ (0, 1 / 4)`, all Theorem B + Theorem C(ii)
  hypotheses hold while non-low-degree drift at hub `0` has order `n ^ (-1 / 16) ≫ Δ_n ^ (-κ)`,
  forcing `Prob(|ξ_0^0| ≤ 3 * Δ_n ^ (-κ)) ≤ 15 / 16 < 1 - exp(-Δ_n ^ (1 - 2 * κ))` at `t_0 = 0,
  T = 1` on `≥ 1 - 2 * n ^ (-1 / 5)` of Chung--Lu graphs and refuting Theorem C(ii) without a
  growth restriction on `w n`.
* **Item 4a (`errata_item4a_heavy_tail_not_locallyStarLike`)**: for `β = 16 / 5 > 3` and
  `λ_ldn = 19 / 20` (`λ_ldn * (β - 2) = 57 / 50 > 1`), an edge between vertices `0` and `1` occurs
  with probability `≥ (1 / 12) * n ^ (-1 / 11)` and forces `1 - ν_0 ≥ (1 / 2) * n ^ (-5 / 11)`,
  exceeding `O(n ^ (-λ_ldn * (β - 2) / (β - 1)) * w ^ (β - 2))` in Theorem B (line 582) and
  Theorem 3.7 (`thm:loc_starlike_PL`, line 1445).
* **Item 4b (`errata_item4b_hubCount_not_asymptotic_w_pow`)**: for `β = 3`, `c_hub = 1`,
  `λ_hub = 1 / 2`, `m n = n ^ (1 / 2)`, and `w n = n ^ (1 / 8)`, Step I's prefactor is `3 / 4 < 1`,
  so `(#H_Δ) / w ^ (β - 1) ≤ 7 / 8` holds with probability `≥ 1 - n ^ (-1 / 5)`, refuting
  `M ~ w ^ (β - 1)` in Theorem B (line 582) vs. `M ≍ w ^ (β - 1)` in Theorem 3.7 (lines 1445,
  1474).
* **Item 4c (`errata_item4c_sum_weights_not_asymptotic_nw`)**: without `w ≥ w_0 > 0` or
  `m = o(n * w)`, taking `β = 3`, `m n = n ^ (1 / 2)`, and `w n = n ^ (-1)` satisfies the explicit
  hypotheses of `thm:loc_starlike_PL` while `(∑ i, w_i) / (n * w) → +∞`, refuting Lemma 3.9
  (`lemma:nw`, line 1503).
* **Item 5 (`errata_item5_exponent_not_bigO`)**: for `β = 3`, `λ_ldn = 1 / 4`, and `w = 2`, both
  the non-low-degree rate `2 * n ^ (-1 / 8)` and the Chung--Lu hub error bound on line 1714 (with
  probability `≥ 1 - 2 * n ^ (-1 / 5)`) fail to be `O(n ^ (-3 / 8) + 2 * n ^ (-1 / 2))` due to the
  inverted exponent `(β - 1) / (β - 2)` in Theorem C(iii) (lines 620 and 1716).
-/

public section

open scoped Real NNReal ENNReal Topology Asymptotics

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter ProbabilityTheory SimpleGraph

/-! ## Shared Asymptotic and Concentration Helpers -/

private lemma eventually_mul_rpow_lt {A B a b : ℝ} (hab : a < b) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a < B * (n : ℝ) ^ b := by
  have ht : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ (-(b - a))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).const_mul A
  filter_upwards [eventually_ge_atTop 1, ht.eventually (Iio_mem_nhds hB)] with n hn1 hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmul := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hn_pos b)
  rwa [mul_assoc, ← Real.rpow_add hn_pos, show -(b - a) + b = a by ring] at hmul

private lemma tendsto_const_div_rpow_natCast {c r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ r) atTop (𝓝 0) := by
  refine (show Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-r)) atTop (𝓝 0) by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul c).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

private lemma eventually_log_le_mul_rpow {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ c * (n : ℝ) ^ r := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ r) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hc)] with n hn1 hlt
  exact ((div_lt_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) r)).mp hlt).le

private lemma concErr_le_mul_of_log_le {x L c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hL : L ≤ c ^ 2 * x) : 2 * (√(x * L) + L) ≤ 2 * (c + c ^ 2) * x := by
  have hsq : √(x * L) ≤ c * x := by
    calc √(x * L) ≤ √(x * (c ^ 2 * x)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL hx)
      _ = √((c * x) ^ 2) := by ring_nf
      _ = c * x := Real.sqrt_sq (by positivity)
  linarith

private lemma powerLawShift_three_eq {n : ℕ} (hn1 : 1 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    powerLawShift n 3 w ((n : ℝ) ^ (1 / 2 : ℝ)) = (1 / 4 : ℝ) * w ^ (2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [powerLawShift_def, show (3 - 1 : ℝ) = 2 by norm_num,
    show w * (3 - 2) / ((n : ℝ) ^ (1 / 2 : ℝ) * 2) = ((1 / 2 : ℝ) * w) / (n : ℝ) ^ (1 / 2 : ℝ) by
      ring,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hw,
    ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    mul_div_cancel₀ _ hn_pos.ne']
  norm_num

private lemma eventually_admissible_and_sum_two {β : ℝ} (hβ3 : 3 ≤ β) (m : ℕ → ℝ)
    (hm_eq : ∀ n : ℕ, m n = (n : ℝ) ^ (1 / (β - 1))) :
    (∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (powerLawWeight n β 2 (m n))) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < ∑ k : Fin n, powerLawWeight n β 2 (m n) k ∧
        ∑ k : Fin n, powerLawWeight n β 2 (m n) k ≤ 3 * (n : ℝ) := by
  have hβ : 2 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hwo : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) / (β - 1))) atTop (𝓝 0) :=
    tendsto_const_div_rpow_natCast (by positivity)
  have hm_ev : ∀ᶠ n : ℕ in atTop, m n = 1 * (n : ℝ) ^ (1 / (β - 1)) :=
    Eventually.of_forall fun n ↦ by rw [hm_eq n, one_mul]
  have hw_ge : ∀ᶠ _ : ℕ in atTop, (2 : ℝ) ≤ 2 := Eventually.of_forall fun _ ↦ le_rfl
  have hadm := eventually_isChungLuAdmissible_powerLawWeight_of_three_le hβ3 zero_lt_one
    (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_two (by norm_num) hw_ge hm_ev hwo
  obtain ⟨hwm, hmnw⟩ := tendsto_div_mul_zero_of_cHub hβ zero_lt_one (by norm_num) zero_lt_two
    hw_ge hm_ev hwo
  have hm_pos : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [hm_eq n]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have hsum_lim := tendsto_sum_powerLawWeight_div hβ (Eventually.of_forall fun _ ↦ zero_lt_two)
    hm_pos hwm hmnw
  refine ⟨hadm, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hsum_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hsum_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))] with n hn1 hlo hhi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  exact ⟨lt_of_lt_of_le (by positivity) ((lt_div_iff₀ (by positivity)).mp hlo).le,
    by linarith [(div_lt_iff₀ (by positivity : 0 < (n : ℝ) * 2)).mp hhi]⟩

private lemma not_isBigO_of_eventually_ge_rpow {f : ℕ → ℝ} {c a b : ℝ} (hc : 0 < c)
    (hab : b < a) (hf : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ f n) :
    ¬ (f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ b) := by
  intro hO
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨n, ⟨⟨⟨hn1, hfn⟩, hCn⟩, hlt⟩⟩ :=
    (eventually_ge_atTop 1 |>.and hf |>.and hC |>.and (eventually_mul_rpow_lt hab hc)).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfn_pos : 0 < f n := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hn_pos a)) hfn
  rw [Real.norm_of_nonneg hfn_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le b)] at hCn
  linarith

private lemma card_filter_val_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  refine (Finset.card_bij (fun i _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_).trans (Finset.card_range k)
  exact ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩

/-! ## Item 4a: Heavy-Tailed `β > 3` Counterexample to Single-Term Star-Like Rate -/

private lemma item4a_second_weight_ge {n : ℕ} (hn2 : 2 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 11 : ℝ) ≤
      powerLawWeight n (16 / 5) 2 ((n : ℝ) ^ (5 / 11 : ℝ)) ⟨1, by omega⟩ := by
  set m : ℝ := (n : ℝ) ^ (5 / 11 : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < m := by positivity
  have hshift_ge : (1 : ℝ) ≤ powerLawShift n (16 / 5) 2 m := by
    rw [powerLawShift_def, show 2 * (16 / 5 - 2) / (m * (16 / 5 - 1)) = (12 / 11 : ℝ) / m by ring,
      Real.div_rpow (by norm_num) hm_pos.le,
      show m ^ (16 / 5 - 1 : ℝ) = (n : ℝ) by
        dsimp only [m]; rw [← Real.rpow_mul hn_pos.le]; norm_num,
      mul_div_cancel₀ _ hn_pos.ne']
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  rw [powerLawWeight_eq_mul_one_add_div_rpow (by norm_num) zero_lt_two hm_pos ⟨1, by omega⟩]
  have hdiv_le : ((1 : ℕ) : ℝ) / powerLawShift n (16 / 5) 2 m ≤ 1 := by
    simpa using (div_le_one (lt_of_lt_of_le zero_lt_one hshift_ge)).mpr hshift_ge
  have hrpow_ge : (1 / 2 : ℝ) ≤
      (1 + ((1 : ℕ) : ℝ) / powerLawShift n (16 / 5) 2 m) ^ (-(1 / (16 / 5 - 1 : ℝ))) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-(1 / (16 / 5 - 1 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (1 + ((1 : ℕ) : ℝ) / powerLawShift n (16 / 5) 2 m) ^ (-(1 / (16 / 5 - 1 : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  nlinarith

private lemma setOf_forall_decidableRel {n : ℕ}
    (P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop)
    [inst₀ : ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj], P G} =
      {G : SimpleGraph (Fin n) | @P G (inst₀ G)} := by
  ext G
  exact ⟨fun h ↦ @h (inst₀ G), fun h inst ↦ Subsingleton.elim inst (inst₀ G) ▸ h⟩

/-- Heavy-tailed `β > 3` counterexample to the single-term star-like rate (`sec:intro_informa_PL`
line 582 and `thm:loc_starlike_PL` line 1445 of `arXiv:2408.11178v2`): at `β = 16 / 5 > 3`,
`w = 2`, `m n = n ^ (5 / 11)`, `Δ n = ⌈(1 / 2) * m n⌉₊`, and `δ n = ⌊(m n) ^ (19 / 20)⌋₊`
(`λ_ldn = 19 / 20`), `powerLawWeight n (16 / 5) 2 (m n)` is eventually Chung--Lu admissible, yet
for every `ν : ℕ → ℝ` satisfying `1 - ν n = O(n ^ (-λ_ldn * (β - 2) / (β - 1)) * w ^ (β - 2))`,
`IsLocallyStarLike G (Δ n) (δ n) (ν n)` fails with probability at least
`(1 / 12) * n ^ (-1 / 11)`, which is not `O(n ^ (-1 / 5))`. -/
theorem errata_item4a_heavy_tail_not_locallyStarLike :
    let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (5 / 11 : ℝ)
    let Δ : ℕ → ℕ := fun n ↦ ⌈(1 / 2 : ℝ) * m n⌉₊
    let δ : ℕ → ℕ := fun n ↦ ⌊(m n) ^ (19 / 20 : ℝ)⌋₊
    let wSeq : ∀ n : ℕ, Fin n → ℝ := fun n ↦ powerLawWeight n (16 / 5) 2 (m n)
    (∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (wSeq n)) ∧
      ∀ ν : ℕ → ℝ,
        ((fun n : ℕ ↦ 1 - ν n) =O[atTop] fun n : ℕ ↦
          (n : ℝ) ^ (-(19 / 20 : ℝ) * ((16 / 5 - 2 : ℝ) / (16 / 5 - 1 : ℝ))) *
            (2 : ℝ) ^ (16 / 5 - 2 : ℝ)) →
        (∀ᶠ n : ℕ in atTop,
          (1 / 12 : ℝ) * (n : ℝ) ^ (-(1 / 11 : ℝ)) ≤
            (chungLuMeasure (wSeq n)).real
              {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
                ¬ IsLocallyStarLike G (Δ n) (δ n) (ν n)}) ∧
        ¬ ((fun n : ℕ ↦
            1 - (chungLuMeasure (wSeq n)).real
              {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
                IsLocallyStarLike G (Δ n) (δ n) (ν n)}) =O[atTop]
            fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 5 : ℝ))) := by
  classical
  intro m Δ δ wSeq
  simp_rw [setOf_forall_decidableRel]
  obtain ⟨hadm, hsum_ev⟩ := eventually_admissible_and_sum_two (by norm_num : (3 : ℝ) ≤ 16 / 5) m
    fun n ↦ by dsimp only [m]; rw [show (1 / (16 / 5 - 1 : ℝ)) = 5 / 11 by norm_num]
  have hm_top : Tendsto m atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 11)).comp tendsto_natCast_atTop_atTop
  refine ⟨hadm, fun ν hνO ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := hνO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hν_small : ∀ᶠ n : ℕ in atTop, 1 - ν n < (1 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 11 : ℝ)) := by
    filter_upwards [hC, eventually_mul_rpow_lt (A := C * (2 : ℝ) ^ (16 / 5 - 2 : ℝ))
      (by norm_num : -(57 / 110 : ℝ) < -(5 / 11 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)] with
      n hCn hlt
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      show -(19 / 20 : ℝ) * ((16 / 5 - 2 : ℝ) / (16 / 5 - 1 : ℝ)) = -(57 / 110 : ℝ) by norm_num]
      at hCn
    linarith [le_abs_self (1 - ν n)]
  have hδ_ev : ∀ᶠ n : ℕ in atTop, (m n) ^ (19 / 20 : ℝ) < (3 / 8 : ℝ) * m n := by
    filter_upwards [eventually_ge_atTop 1, eventually_mul_rpow_lt (A := 1)
      (by norm_num : (19 / 44 : ℝ) < 5 / 11) (by norm_num : (0 : ℝ) < 3 / 8)] with n hn1 hlt
    have hpow : (m n) ^ (19 / 20 : ℝ) = 1 * (n : ℝ) ^ (19 / 44 : ℝ) := by
      dsimp only [m]; rw [one_mul, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    rwa [hpow]
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (1 / 12 : ℝ) * (n : ℝ) ^ (-(1 / 11 : ℝ)) := by
    filter_upwards [eventually_mul_rpow_lt (A := 1)
      (by norm_num : -(1 / 5 : ℝ) < -(1 / 11 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 12)] with n hlt
    linarith
  have hev_prob : ∀ᶠ n : ℕ in atTop,
      (1 / 12 : ℝ) * (n : ℝ) ^ (-(1 / 11 : ℝ)) ≤
        (chungLuMeasure (wSeq n)).real
          {G : SimpleGraph (Fin n) | ¬ IsLocallyStarLike G (Δ n) (δ n) (ν n)} := by
    filter_upwards [eventually_ge_atTop 2, hadm, hsum_ev, hm_top.eventually_ge_atTop 8,
      eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 5 / 11)
        (by norm_num : (0 : ℝ) < (1 / 20 : ℝ) ^ 2),
      hδ_ev, hν_small, htail_ev] with
      n hn2 hadm_n ⟨hsum_pos, hsum_le⟩ hm8 hlog_n hδ_n hν_n htail_n
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hm_pos : 0 < m n := by positivity
    have hβ : (2 : ℝ) < 16 / 5 := by norm_num
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let Good : Set (SimpleGraph (Fin n)) :=
      {G | ∀ i : Fin n, |(G.degree i : ℝ) - wSeq n i| ≤ 2 * (√(wSeq n i * Real.log n) + Real.log n)}
    let Bad : Set (SimpleGraph (Fin n)) := {G | ¬ IsLocallyStarLike G (Δ n) (δ n) (ν n)}
    have hw0 : wSeq n v0 = m n := powerLawWeight_zero hn1 hβ zero_lt_two hm_pos
    have hw1_ge : (1 / 2 : ℝ) * m n ≤ wSeq n v1 := item4a_second_weight_ge hn2
    have hadj_sub : {G : SimpleGraph (Fin n) | G.Adj v0 v1} ⊆ Bad ∪ Goodᶜ := fun G hadj ↦ by
      by_cases hG : G ∈ Good
      · refine Or.inl fun hlsl ↦ ?_
        have herr : ∀ i : Fin n, 2 * (√(wSeq n i * Real.log n) + Real.log n) ≤
            (1 / 8 : ℝ) * m n := fun i ↦ by
          have hbase := concErr_le_mul_of_log_le hm_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 20) hlog_n
          have hmono := Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_right (powerLawWeight_le_max hβ zero_lt_two hm_pos i) hlog_nn)
          linarith
        have hd0_lo : (7 / 8 : ℝ) * m n ≤ (G.degree v0 : ℝ) := by
          linarith [(abs_le.mp (hG v0)).1, herr v0, hw0]
        have hd0_hi : (G.degree v0 : ℝ) ≤ 2 * m n := by
          linarith [(abs_le.mp (hG v0)).2, herr v0, hw0]
        have hd1_lo : (3 / 8 : ℝ) * m n ≤ (G.degree v1 : ℝ) := by
          linarith [(abs_le.mp (hG v1)).1, herr v1, hw1_ge]
        have hΔ_le : Δ n ≤ G.degree v0 := by
          have hceil : (Δ n : ℝ) < (1 / 2 : ℝ) * m n + 1 := Nat.ceil_lt_add_one (by positivity)
          exact Nat.cast_le.mp (by linarith : (Δ n : ℝ) ≤ (G.degree v0 : ℝ))
        have hv1_not_low : v1 ∉ lowDegSet G (δ n) := by
          rw [mem_lowDegSet, not_le]
          have hfl : (δ n : ℝ) ≤ (m n) ^ (19 / 20 : ℝ) := Nat.floor_le (by positivity)
          exact Nat.cast_lt.mp (by linarith : (δ n : ℝ) < (G.degree v1 : ℝ))
        have hsub : G.neighborFinset v0 ∩ lowDegSet G (δ n) ⊆
            (G.neighborFinset v0).erase v1 := fun j hj ↦ by
          rw [Finset.mem_inter] at hj
          exact Finset.mem_erase.mpr ⟨fun hjeq ↦ hv1_not_low (hjeq ▸ hj.2), hj.1⟩
        have hdeg0_pos : 1 ≤ G.degree v0 :=
          Nat.one_le_cast.mp (by linarith : (1 : ℝ) ≤ (G.degree v0 : ℝ))
        have hcard_le : ((G.neighborFinset v0 ∩ lowDegSet G (δ n)).card : ℝ) ≤
            (G.degree v0 : ℝ) - 1 := by
          have hnat : (G.neighborFinset v0 ∩ lowDegSet G (δ n)).card ≤ G.degree v0 - 1 :=
            (Finset.card_le_card hsub).trans_eq
              ((Finset.card_erase_of_mem ((G.mem_neighborFinset v0 v1).mpr hadj)).trans
                (congrArg (· - 1) (G.card_neighborFinset_eq_degree v0)))
          exact (Nat.cast_le.mpr hnat).trans_eq (by rw [Nat.cast_sub hdeg0_pos, Nat.cast_one])
        have hd0_pos_r : (0 : ℝ) < G.degree v0 := Nat.cast_pos.mpr hdeg0_pos
        have hidx_le : starLikeIndexAt G (δ n) v0 ≤ 1 - 1 / (G.degree v0 : ℝ) := by
          rw [starLikeIndexAt_def, one_sub_div hd0_pos_r.ne']
          exact (div_le_div_iff_of_pos_right hd0_pos_r).mpr hcard_le
        have hinv_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 11 : ℝ)) ≤ 1 / (G.degree v0 : ℝ) := by
          calc (1 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 11 : ℝ))
              = 1 / (2 * m n) := by dsimp only [m]; rw [Real.rpow_neg hn_pos.le]; ring
            _ ≤ 1 / (G.degree v0 : ℝ) := one_div_le_one_div_of_le hd0_pos_r hd0_hi
        linarith [isLocallyStarLike_iff.mp hlsl v0 hΔ_le]
      · exact Or.inr hG
    have hgood_compl : (chungLuMeasure (wSeq n)).real Goodᶜ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [probReal_compl_eq_one_sub (Set.toFinite Good).measurableSet]
      have hconc : 1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (chungLuMeasure (wSeq n)).real Good :=
        (powerLaw_degree_concentration hadm_n hn1).trans
          (measureReal_mono fun G hG ↦ @hG inferInstance)
      linarith
    have hadj_prob : (1 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 11 : ℝ)) ≤
        (chungLuMeasure (wSeq n)).real {G : SimpleGraph (Fin n) | G.Adj v0 v1} := by
      have hv01 : v0 ≠ v1 := fun h ↦ by simpa [v0, v1] using congrArg Fin.val h
      rw [chungLuMeasure_real_adj hadm_n hv01, chungLuEdgeProb_eq_div_of_sum_ne_zero hsum_pos.ne',
        powerLawWeight_zero hn1 hβ zero_lt_two hm_pos]
      have hnum : (1 / 2 : ℝ) * (n : ℝ) ^ (10 / 11 : ℝ) ≤
          m n * powerLawWeight n (16 / 5) 2 (m n) v1 := by
        have hsq : m n * m n = (n : ℝ) ^ (10 / 11 : ℝ) := by
          dsimp only [m]; rw [← Real.rpow_add hn_pos]; norm_num
        dsimp only [wSeq] at hw1_ge; nlinarith
      have hdiv_eq : (1 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 11 : ℝ)) =
          ((1 / 2 : ℝ) * (n : ℝ) ^ (10 / 11 : ℝ)) / (3 * (n : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        calc (1 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 11 : ℝ)) * (3 * (n : ℝ))
            = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 11 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      exact hdiv_eq.trans_le (div_le_div₀ (le_trans (by positivity) hnum) hnum hsum_pos hsum_le)
    have hunion := (measureReal_mono (μ := chungLuMeasure (wSeq n)) hadj_sub).trans
      (measureReal_union_le Bad Goodᶜ)
    linarith
  refine ⟨hev_prob, not_isBigO_of_eventually_ge_rpow (by norm_num : (0 : ℝ) < 1 / 12)
    (by norm_num : -(1 / 5 : ℝ) < -(1 / 11 : ℝ)) (hev_prob.mono fun n hn ↦ ?_)⟩
  have hcompl : (chungLuMeasure (wSeq n)).real
      {G : SimpleGraph (Fin n) | ¬ IsLocallyStarLike G (Δ n) (δ n) (ν n)} =
      1 - (chungLuMeasure (wSeq n)).real
        {G : SimpleGraph (Fin n) | IsLocallyStarLike G (Δ n) (δ n) (ν n)} :=
    probReal_compl_eq_one_sub
      (Set.toFinite {G : SimpleGraph (Fin n) | IsLocallyStarLike G (Δ n) (δ n) (ν n)}).measurableSet
  rwa [← hcompl]

/-! ## Item 4b: Hub-Count Prefactor `M ~ w ^ (β - 1)` vs. `M ≍ w ^ (β - 1)` -/

/-- **Item 4b (hub-count prefactor `M ~ w ^ (β - 1)` in Theorem B, line 582, vs. `M ≍ w ^ (β - 1)`
in Theorem 3.7, lines 1445 and 1474 of `arXiv:2408.11178v2`)**:
For `β = 3`, `c_hub = 1`, `λ_hub = 1 / 2`, `λ_ldn = 1 / 2`, `m n = n ^ (1 / 2)`,
`w n = n ^ (1 / 8)`, and `Δ n = ⌊(1 / 2) * m n⌋₊`, Step I's asymptotic prefactor is `3 / 4 < 1`:
`(#hubSet G (Δ n)) / (w n) ^ (3 - 1) ≤ 7 / 8` holds with `chungLuMeasure` probability at least
`1 - n ^ (-1 / 5)`, so no graph sequence eventually belonging to that high-probability event has
`(#hubSet (G n) (Δ n)) / (w n) ^ (3 - 1) → 1`. -/
theorem errata_item4b_hubCount_not_asymptotic_w_pow :
    let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ)
    let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 8 : ℝ)
    let Δ : ℕ → ℕ := fun n ↦ ⌊(1 / 2 : ℝ) * m n⌋₊
    (∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (powerLawWeight n 3 (w n) (m n))) ∧
      (∀ᶠ n : ℕ in atTop,
        1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (powerLawWeight n 3 (w n) (m n))).real
            {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
              ((hubSet G (Δ n)).card : ℝ) / (w n) ^ (3 - 1 : ℝ) ≤ 7 / 8}) ∧
      ∀ (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n : ℕ, DecidableRel (G n).Adj],
        (∀ᶠ n : ℕ in atTop, ((hubSet (G n) (Δ n)).card : ℝ) / (w n) ^ (3 - 1 : ℝ) ≤ 7 / 8) →
        ¬ Tendsto (fun n : ℕ ↦ ((hubSet (G n) (Δ n)).card : ℝ) / (w n) ^ (3 - 1 : ℝ))
          atTop (𝓝 1) := by
  classical
  intro m w Δ
  simp_rw [setOf_forall_decidableRel]
  have hw_top : Tendsto w atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hm_top : Tendsto m atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hwo : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ ((1 / 2 : ℝ) / (3 - 1))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [Function.comp_def, w]
    symm; rw [div_eq_iff (by positivity), ← Real.rpow_add hn_pos]; norm_num
  have hm_eq : ∀ᶠ n : ℕ in atTop, m n = 1 * (n : ℝ) ^ (1 / (3 - 1 : ℝ)) :=
    Eventually.of_forall fun n ↦ by
      dsimp only [m]; rw [one_mul, show (1 / (3 - 1 : ℝ)) = 1 / 2 by norm_num]
  have hadm : ∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (powerLawWeight n 3 (w n) (m n)) :=
    eventually_isChungLuAdmissible_powerLawWeight_of_three_le le_rfl zero_lt_one
      (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_two (by norm_num) (hw_top.eventually_ge_atTop 2)
      hm_eq hwo
  have hw2_top : Tendsto (fun n : ℕ ↦ (w n) ^ (2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hw_top
  refine ⟨hadm, ?_, fun G _ hG hlim ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hadm, hm_top.eventually_ge_atTop 100,
      hw2_top.eventually_ge_atTop 50,
      eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < (1 / 250 : ℝ) ^ 2)] with n hn1 hadm_n hm100 hw50 hlog_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hm_pos : 0 < m n := by positivity
    have hw_pos : 0 < w n := Real.rpow_pos_of_pos hn_pos _
    have hβ : (2 : ℝ) < 3 := by norm_num
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1_r
    have hw2_le_n : (w n) ^ (2 : ℝ) ≤ (n : ℝ) := by
      dsimp only [w]
      rw [← Real.rpow_mul hn_pos.le, show (1 / 8 : ℝ) * 2 = 1 / 4 by norm_num]
      simpa using Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num : (1 / 4 : ℝ) ≤ 1)
    let K₂ : ℕ := ⌈(341 / 400 : ℝ) * (w n) ^ (2 : ℝ)⌉₊
    have hK₂_r : (K₂ : ℝ) ≤ (7 / 8 : ℝ) * (w n) ^ (2 : ℝ) := by
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (341 / 400 : ℝ) * (w n) ^ (2 : ℝ))).le]
    have hK₂_le_n : K₂ ≤ n :=
      Nat.cast_le.mp (hK₂_r.trans (by linarith : (7 / 8 : ℝ) * (w n) ^ (2 : ℝ) ≤ (n : ℝ)))
    let wSeq : Fin n → ℝ := powerLawWeight n 3 (w n) (m n)
    refine (powerLaw_degree_concentration hadm_n hn1).trans (measureReal_mono fun G hG_all ↦ ?_)
    have hG := @hG_all inferInstance
    have hsub : hubSet G (Δ n) ⊆ Finset.univ.filter (fun i : Fin n ↦ i.1 < K₂) := fun i hi ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hnot
      have hi_ge : (341 / 400 : ℝ) * (w n) ^ (2 : ℝ) ≤ (i.1 : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_not_lt hnot))
      have hthresh : powerLawShift n 3 (w n) (m n) * ((10 / 21 : ℝ) ^ (-(3 - 1 : ℝ)) - 1) ≤
          (i.1 : ℝ) := by
        rw [powerLawShift_three_eq hn1 hw_pos.le,
          show (10 / 21 : ℝ) ^ (-(3 - 1 : ℝ)) - 1 = 341 / 100 by norm_num]
        linarith
      have hwi_le : wSeq i ≤ (10 / 21 : ℝ) * m n :=
        (powerLawWeight_le_mul_iff hβ hw_pos hm_pos (by norm_num) i).mpr hthresh
      have herr_i : 2 * (√(wSeq i * Real.log n) + Real.log n) ≤ (1 / 100 : ℝ) * m n := by
        have hbase := concErr_le_mul_of_log_le hm_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 250) hlog_n
        have hmono := Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right (powerLawWeight_le_max hβ hw_pos hm_pos i) hlog_nn)
        linarith
      have hΔ_gt : (1 / 2 : ℝ) * m n - 1 < (Δ n : ℝ) := Nat.sub_one_lt_floor _
      have hdeg_ge : (Δ n : ℝ) ≤ (G.degree i : ℝ) := Nat.cast_le.mpr (mem_hubSet.mp hi)
      linarith [(abs_le.mp (hG i)).2]
    have hcard : ((hubSet G (Δ n)).card : ℝ) ≤ (K₂ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_filter_val_lt_eq hK₂_le_n)
    rw [Set.mem_ofPred_eq, show (w n) ^ (3 - 1 : ℝ) = (w n) ^ (2 : ℝ) by norm_num]
    exact (div_le_iff₀ (by positivity)).mpr (hcard.trans hK₂_r)
  · obtain ⟨n, hn_le, hn_gt⟩ :=
      (hG.and (hlim.eventually (Ioi_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1)))).exists
    linarith

/-! ## Item 4c: Missing `m = o(n * w)` / `w ≥ w_0 > 0` in Lemma 3.9 (`lemma:nw`) -/

/-- **Item 4c (omitted `w ≥ w_0 > 0` or `m = o(n * w)` hypothesis in Lemma 3.9, `lemma:nw`,
line 1503 of `arXiv:2408.11178v2`)**:
Taking `β = 3`, `m n = n ^ (1 / 2)`, and `w n = n ^ (-1)` (`λ_ldn = 1 / 2`) satisfies positivity
`0 < w n` for `1 ≤ n` and `w n = o(n ^ (λ_ldn / (β - 1)))` from Theorem 3.7 (lines 1440--1441),
yet `(∑ i, powerLawWeight n 3 (w n) (m n) i) / (n * w n) → +∞` rather than `1`. -/
theorem errata_item4c_sum_weights_not_asymptotic_nw :
    let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ)
    let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 : ℝ)
    (∀ n : ℕ, 1 ≤ n → 0 < w n) ∧
      Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ ((1 / 2 : ℝ) / (3 - 1))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (∑ i : Fin n, powerLawWeight n 3 (w n) (m n) i) / ((n : ℝ) * w n))
        atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦ (∑ i : Fin n, powerLawWeight n 3 (w n) (m n) i) / ((n : ℝ) * w n))
        atTop (𝓝 1) := by
  intro m w
  have hw_pos : ∀ n : ℕ, 1 ≤ n → 0 < w n := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-1)
  have hwo : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ ((1 / 2 : ℝ) / (3 - 1))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [Function.comp_def, w]
    symm; rw [div_eq_iff (by positivity), ← Real.rpow_add hn_pos]; norm_num
  have htop : Tendsto (fun n : ℕ ↦
      (∑ i : Fin n, powerLawWeight n 3 (w n) (m n) i) / ((n : ℝ) * w n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hwn : 0 < w n := hw_pos n hn1
    have hmn : 0 < m n := Real.rpow_pos_of_pos hn_pos _
    have hnw : (n : ℝ) * w n = 1 := by
      dsimp only [w]; rw [Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
    rw [hnw, div_one]
    exact (powerLawWeight_zero hn1 (by norm_num) hwn hmn).symm.trans_le
      (Finset.single_le_sum (fun i _ ↦ (powerLawWeight_pos (by norm_num) hwn hmn i).le)
        (Finset.mem_univ _))
  refine ⟨hw_pos, hwo, htop, fun hlim ↦ ?_⟩
  obtain ⟨n, hn_gt, hn_lt⟩ :=
    ((htop.eventually_gt_atTop 2).and
      (hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  linarith

/-! ## Item 5: Inverted Exponent `(β - 1) / (β - 2)` vs. `(β - 2) / (β - 1)` in Theorem C(iii) -/

private lemma card_filter_one_le_lt {n K : ℕ} (hK2 : 2 ≤ K) (hKn : K ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < K).card = K - 1 := by
  refine (Finset.card_bij (fun j _ ↦ j.1 - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
    fun t ht ↦ ?_).trans (Finset.card_range (K - 1))
  have htK : t < K - 1 := Finset.mem_range.mp ht
  exact ⟨⟨t + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, by simp⟩

private lemma item5_weight_and_subset_expected {n : ℕ} (hn1 : 1 ≤ n)
    (hn64 : (64 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (hsum_pos : 0 < ∑ k : Fin n, powerLawWeight n 3 2 ((n : ℝ) ^ (1 / 2 : ℝ)) k)
    (hsum_le : ∑ k : Fin n, powerLawWeight n 3 2 ((n : ℝ) ^ (1 / 2 : ℝ)) k ≤ 3 * (n : ℝ)) :
    let S' : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < ⌊(1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)⌋₊
    (∀ j ∈ S', 4 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ powerLawWeight n 3 2 ((n : ℝ) ^ (1 / 2 : ℝ)) j) ∧
      (1 / 24 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) ≤
        ∑ j ∈ S'.erase ⟨0, hn1⟩,
          chungLuEdgeProb (powerLawWeight n 3 2 ((n : ℝ) ^ (1 / 2 : ℝ))) ⟨0, hn1⟩ j := by
  intro S'
  set m : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  set K' : ℕ := ⌊(1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hm_pos : 0 < m := by positivity
  have hβ : (2 : ℝ) < 3 := by norm_num
  have hshift : powerLawShift n 3 2 m = 1 := by
    rw [powerLawShift_three_eq hn1 (by norm_num)]; norm_num
  have hK'_le_r : (K' : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hK'_gt_r : (1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) - 1 < (K' : ℝ) := Nat.sub_one_lt_floor _
  have hK'2 : 2 ≤ K' := by
    have h2 : ((2 : ℕ) : ℝ) ≤ (K' : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h2
  have hK'_le_n : K' ≤ n := by
    have hrpow : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num : (3 / 4 : ℝ) ≤ 1)
    exact Nat.cast_le.mp (hK'_le_r.trans (by linarith : (1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ n))
  have hwj_ge : ∀ j ∈ S', 4 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ powerLawWeight n 3 2 m j := fun j hj ↦ by
    have hj_lt : j.1 < K' := (Finset.mem_filter.mp hj).2.2
    have hj1_le : 1 + (j.1 : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) :=
      (by exact_mod_cast (by omega : 1 + j.1 ≤ K') : 1 + (j.1 : ℝ) ≤ (K' : ℝ)).trans hK'_le_r
    rw [powerLawWeight_eq_mul_one_add_div_rpow hβ zero_lt_two hm_pos j, hshift, div_one,
      show -(1 / (3 - 1 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hj1_le
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    calc 4 * (n : ℝ) ^ (1 / 8 : ℝ)
        = m * ((1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
            dsimp only [m]
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le,
              show (1 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) = 4 by norm_num, mul_left_comm,
              ← Real.rpow_add hn_pos]
            norm_num
      _ ≤ m * (1 + (j.1 : ℝ)) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrpow hm_pos.le
  refine ⟨hwj_ge, ?_⟩
  let v0 : Fin n := ⟨0, hn1⟩
  have hv0_not_mem : v0 ∉ S' := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; simp [v0] at this
  rw [Finset.erase_eq_of_notMem hv0_not_mem]
  have hcard_ge : (1 / 32 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (S'.card : ℝ) := by
    have hc : (S'.card : ℝ) = (K' : ℝ) - 1 := by
      rw [card_filter_one_le_lt hK'2 hK'_le_n, Nat.cast_sub (by omega : 1 ≤ K'), Nat.cast_one]
    linarith
  have hsum_S' : (1 / 8 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) ≤ ∑ j ∈ S', powerLawWeight n 3 2 m j := by
    have hnsmul : (S'.card : ℝ) * (4 * (n : ℝ) ^ (1 / 8 : ℝ)) ≤
        ∑ j ∈ S', powerLawWeight n 3 2 m j := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum S' _ _ hwj_ge
    calc (1 / 8 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)
        = ((1 / 32 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) * (4 * (n : ℝ) ^ (1 / 8 : ℝ)) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (S'.card : ℝ) * (4 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ ≤ ∑ j ∈ S', powerLawWeight n 3 2 m j := hnsmul
  rw [Finset.sum_congr rfl fun j _ ↦ chungLuEdgeProb_eq_div_of_sum_ne_zero hsum_pos.ne' v0 j,
    ← Finset.sum_div, ← Finset.mul_sum, powerLawWeight_zero hn1 hβ zero_lt_two hm_pos]
  have hnum : (1 / 8 : ℝ) * (n : ℝ) ^ (11 / 8 : ℝ) ≤ m * ∑ j ∈ S', powerLawWeight n 3 2 m j := by
    calc (1 / 8 : ℝ) * (n : ℝ) ^ (11 / 8 : ℝ)
        = m * ((1 / 8 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)) := by
            dsimp only [m]; rw [mul_left_comm, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ m * ∑ j ∈ S', powerLawWeight n 3 2 m j := mul_le_mul_of_nonneg_left hsum_S' hm_pos.le
  have hdiv_eq : (1 / 24 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) =
      ((1 / 8 : ℝ) * (n : ℝ) ^ (11 / 8 : ℝ)) / (3 * (n : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    calc (1 / 24 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) * (3 * (n : ℝ))
        = (1 / 8 : ℝ) * ((n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (1 / 8 : ℝ) * (n : ℝ) ^ (11 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  exact hdiv_eq.trans_le (div_le_div₀ (le_trans (by positivity) hnum) hnum hsum_pos hsum_le)

/-- **Item 5 (inverted exponent `(β - 1) / (β - 2)` vs. `(β - 2) / (β - 1)` in Theorem C(iii),
lines 620 and 1716 of `arXiv:2408.11178v2`)**:
At `β = 3`, `λ_ldn = 1 / 4`, `w = 2`, `m n = n ^ (1 / 2)`, `Δ n = ⌊(1 / 2) * m n⌋₊`,
`δ n = ⌊(m n) ^ (1 / 4)⌋₊`, and `α = 1`:
1. The non-low-degree rate `n ^ (-λ_ldn * (β - 2) / (β - 1)) * w ^ (β - 2) = 2 * n ^ (-1 / 8)` is
   not `O(n ^ (-(1 - λ_ldn) / (β - 1)) + n ^ (-λ_ldn * (β - 1) / (β - 2)) * w ^ (β - 2))`.
2. On `SimpleGraph (Fin n)` under `chungLuMeasure (powerLawWeight n 3 2 (m n))`, there exists
   `c > 0` such that eventually with probability `≥ 1 - 2 * n ^ (-1 / 5)`, vertex `0` lies in
   `hubSet G (Δ n)` and the line 1714 bound at vertex `0` is at least `c * n ^ (-1 / 8)`, so no
   sequence dominating that hub error bound is `O` of the printed line 620 / line 1716 rate. -/
theorem errata_item5_exponent_not_bigO :
    let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ)
    let Δ : ℕ → ℕ := fun n ↦ ⌊(1 / 2 : ℝ) * m n⌋₊
    let δ : ℕ → ℕ := fun n ↦ ⌊(m n) ^ (1 / 4 : ℝ)⌋₊
    let wSeq : ∀ n : ℕ, Fin n → ℝ := fun n ↦ powerLawWeight n 3 2 (m n)
    let printedRate : ℕ → ℝ := fun n ↦
      (n : ℝ) ^ (-((1 - 1 / 4 : ℝ) / (3 - 1 : ℝ))) +
        (n : ℝ) ^ (-(1 / 4 : ℝ) * ((3 - 1 : ℝ) / (3 - 2 : ℝ))) * (2 : ℝ) ^ (3 - 2 : ℝ)
    ¬ ((fun n : ℕ ↦
          (n : ℝ) ^ (-(1 / 4 : ℝ) * ((3 - 2 : ℝ) / (3 - 1 : ℝ))) * (2 : ℝ) ^ (3 - 2 : ℝ))
        =O[atTop] printedRate) ∧
      (∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (wSeq n)) ∧
      ∃ c : ℝ, 0 < c ∧
        (∀ᶠ n : ℕ in atTop, ∃ hn : 1 ≤ n,
          1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
            (chungLuMeasure (wSeq n)).real
              {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
                ⟨0, hn⟩ ∈ hubSet G (Δ n) ∧
                c * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
                  effCoupling G (δ n) 1 ⟨0, hn⟩ * (2 * Real.pi) * (17 / 3) *
                      ((δ n : ℝ) / (Δ n : ℝ)) +
                    (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G (δ n) ⟨0, hn⟩) *
                      (G.degree ⟨0, hn⟩ : ℝ) * (17 / 6)}) ∧
        ∀ s₁ : ℕ → ℝ,
          (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ s₁ n) →
          ¬ (s₁ =O[atTop] printedRate) := by
  classical
  intro m Δ δ wSeq printedRate
  simp_rw [setOf_forall_decidableRel]
  have hpr_bigO : printedRate =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hle : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by norm_num)
    have hpr_nn : 0 ≤ printedRate n := by dsimp only [printedRate]; positivity
    rw [Real.norm_of_nonneg hpr_nn, Real.norm_of_nonneg (by positivity)]
    dsimp only [printedRate]
    rw [show -((1 - 1 / 4 : ℝ) / (3 - 1 : ℝ)) = -(3 / 8 : ℝ) by norm_num,
      show -(1 / 4 : ℝ) * ((3 - 1 : ℝ) / (3 - 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
      show (2 : ℝ) ^ (3 - 2 : ℝ) = 2 by norm_num]
    linarith
  have hnot_bigO_of_ge : ∀ {f : ℕ → ℝ} {c : ℝ}, 0 < c →
      (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ f n) →
      ¬ (f =O[atTop] printedRate) := fun hc hf hO ↦
    not_isBigO_of_eventually_ge_rpow hc (by norm_num : -(3 / 8 : ℝ) < -(1 / 8 : ℝ)) hf
      (hO.trans hpr_bigO)
  have halg : ¬ ((fun n : ℕ ↦
        (n : ℝ) ^ (-(1 / 4 : ℝ) * ((3 - 2 : ℝ) / (3 - 1 : ℝ))) * (2 : ℝ) ^ (3 - 2 : ℝ))
      =O[atTop] printedRate) := by
    refine hnot_bigO_of_ge zero_lt_two ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [show -(1 / 4 : ℝ) * ((3 - 2 : ℝ) / (3 - 1 : ℝ)) = -(1 / 8 : ℝ) by norm_num,
      show (2 : ℝ) ^ (3 - 2 : ℝ) = 2 by norm_num, mul_comm]
  obtain ⟨hadm, hsum_ev⟩ := eventually_admissible_and_sum_two le_rfl m
    fun n ↦ by dsimp only [m]; rw [show (1 / (3 - 1 : ℝ)) = 1 / 2 by norm_num]
  have hn34_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨halg, hadm, 17 / 576, by norm_num, ?_, fun _ hs₁ ↦ hnot_bigO_of_ge (by norm_num) hs₁⟩
  filter_upwards [eventually_ge_atTop 1, hadm, hsum_ev, hn34_top.eventually_ge_atTop 64,
    eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (0 : ℝ) < (1 / 8 : ℝ) ^ 2),
    eventually_mul_rpow_lt (A := 192) (by norm_num : -(3 / 8 : ℝ) < -(1 / 5 : ℝ))
      zero_lt_one] with n hn1 hadm_n ⟨hsum_pos, hsum_le⟩ hn64 hlog_n hexp_n
  obtain ⟨hwj_ge, hμ_ge⟩ := item5_weight_and_subset_expected hn1 hn64 hsum_pos hsum_le
  refine ⟨hn1, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1_r
  have hm_pos : 0 < m n := by positivity
  have hβ : (2 : ℝ) < 3 := by norm_num
  have hn18_pos : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hn18_le_m : (n : ℝ) ^ (1 / 8 : ℝ) ≤ m n :=
    Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
  let v0 : Fin n := ⟨0, hn1⟩
  let S' : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < ⌊(1 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)⌋₊
  set μ : ℝ := ∑ j ∈ S'.erase v0, chungLuEdgeProb (wSeq n) v0 j
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | ∀ i : Fin n, |(G.degree i : ℝ) - wSeq n i| ≤ 2 * (√(wSeq n i * Real.log n) + Real.log n)}
  let LowSub : Set (SimpleGraph (Fin n)) :=
    {G | (subsetDegree G v0 S' : ℝ) ≤ μ - (1 / 2 : ℝ) * μ}
  have hlow_prob : (chungLuMeasure (wSeq n)).real LowSub ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    refine (chungLuMeasure_real_subsetDegree_le_le_exp hadm_n v0 S'
      (by positivity : 0 ≤ (1 / 2 : ℝ) * μ) hμ_pos).trans ?_
    have hexp_le : -(((1 / 2 : ℝ) * μ) ^ 2) / (2 * μ) ≤
        -((1 / 192 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ)) := by
      have hsimp : -(((1 / 2 : ℝ) * μ) ^ 2) / (2 * μ) = -(1 / 8 : ℝ) * μ := by
        field_simp [hμ_pos.ne']; ring
      rw [hsimp]; linarith
    set x : ℝ := (1 / 192 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ)
    have hinv : Real.exp (-x) ≤ 192 * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [Real.exp_neg]
      calc (Real.exp x)⁻¹ ≤ x⁻¹ := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
        _ = 192 * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
            dsimp only [x]; rw [mul_inv, Real.rpow_neg hn_pos.le]; ring
    exact (Real.exp_le_exp.mpr hexp_le).trans (hinv.trans (by linarith))
  have hgood_compl : (chungLuMeasure (wSeq n)).real Goodᶜ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [probReal_compl_eq_one_sub (Set.toFinite Good).measurableSet]
    have hconc : 1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (chungLuMeasure (wSeq n)).real Good :=
      (powerLaw_degree_concentration hadm_n hn1).trans
        (measureReal_mono fun G hG ↦ @hG inferInstance)
    linarith
  have hinter_prob : 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure (wSeq n)).real (Good ∩ LowSubᶜ) := by
    have hcompl : (chungLuMeasure (wSeq n)).real (Good ∩ LowSubᶜ)ᶜ ≤
        2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [Set.compl_inter, compl_compl]
      exact (measureReal_union_le _ _).trans (by linarith)
    linarith [probReal_compl_eq_one_sub (μ := chungLuMeasure (wSeq n))
      (Set.toFinite (Good ∩ LowSubᶜ)).measurableSet]
  refine hinter_prob.trans (measureReal_mono fun G ⟨hG_good, hG_sub⟩ ↦ ?_)
  have herr_of_ge : ∀ i : Fin n, (n : ℝ) ^ (1 / 8 : ℝ) ≤ wSeq n i →
      2 * (√(wSeq n i * Real.log n) + Real.log n) ≤ (3 / 8 : ℝ) * wSeq n i := fun i hwi ↦ by
    have hLi : Real.log n ≤ (1 / 8 : ℝ) ^ 2 * wSeq n i :=
      hlog_n.trans (mul_le_mul_of_nonneg_left hwi (by positivity))
    linarith [concErr_le_mul_of_log_le (hadm_n.1 i) (by norm_num : (0 : ℝ) ≤ 1 / 8) hLi]
  have hw0 : wSeq n v0 = m n := powerLawWeight_zero hn1 hβ zero_lt_two hm_pos
  have hd0_lo : (5 / 8 : ℝ) * m n ≤ (G.degree v0 : ℝ) := by
    linarith [(abs_le.mp (hG_good v0)).1, herr_of_ge v0 (hw0 ▸ hn18_le_m), hw0]
  have hv0_hub : v0 ∈ hubSet G (Δ n) := by
    rw [mem_hubSet]
    have hfl : (Δ n : ℝ) ≤ (1 / 2 : ℝ) * m n := Nat.floor_le (by positivity)
    exact Nat.cast_le.mp (by linarith : (Δ n : ℝ) ≤ (G.degree v0 : ℝ))
  have hd0_pos : 0 < G.degree v0 := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd0_lo)
  have hmax_pos : 0 < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hd0_pos (G.degree_le_maxDegree v0))
  have hmax_le : (G.maxDegree : ℝ) ≤ 2 * m n := by
    have hall : ∀ i : Fin n, G.degree i ≤ ⌊2 * m n⌋₊ := fun i ↦ by
      have hwi_le : wSeq n i ≤ m n := powerLawWeight_le_max hβ zero_lt_two hm_pos i
      have hLm : Real.log n ≤ (1 / 8 : ℝ) ^ 2 * m n :=
        hlog_n.trans (mul_le_mul_of_nonneg_left hn18_le_m (by positivity))
      have hbase := concErr_le_mul_of_log_le hm_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 8) hLm
      have hmono := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hwi_le hlog_nn)
      exact Nat.le_floor (by linarith [(abs_le.mp (hG_good i)).2] : (G.degree i : ℝ) ≤ 2 * m n)
    exact (Nat.cast_le.mpr (maxDegree_le_of_forall_degree_le G _ hall)).trans
      (Nat.floor_le (by positivity))
  have hj_not_low : ∀ j ∈ S', j ∉ lowDegSet G (δ n) := fun j hj ↦ by
    rw [mem_lowDegSet, not_le]
    have hwj := hwj_ge j hj
    have herrj := herr_of_ge j (by linarith)
    have hdj : (5 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤ (G.degree j : ℝ) := by
      linarith [(abs_le.mp (hG_good j)).1, herrj, hwj]
    have hδ_le : (δ n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      (Nat.floor_le (by positivity)).trans_eq
        (by dsimp only [m]; rw [← Real.rpow_mul hn_pos.le]; norm_num)
    exact Nat.cast_lt.mp (by linarith : (δ n : ℝ) < (G.degree j : ℝ))
  have hsdiff_ge : (subsetDegree G v0 S' : ℝ) ≤
      (1 - starLikeIndexAt G (δ n) v0) * (G.degree v0 : ℝ) := by
    have hpart : ((G.neighborFinset v0 ∩ lowDegSet G (δ n)).card : ℝ) +
        ((G.neighborFinset v0 \ lowDegSet G (δ n)).card : ℝ) = (G.degree v0 : ℝ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff _ _).trans
        (G.card_neighborFinset_eq_degree v0)
    have hsub_sdiff : S'.filter (G.Adj v0) ⊆ G.neighborFinset v0 \ lowDegSet G (δ n) :=
      fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v0 j).mpr hj.2, hj_not_low j hj.1⟩
    have hcard_sub : (subsetDegree G v0 S' : ℝ) ≤
        ((G.neighborFinset v0 \ lowDegSet G (δ n)).card : ℝ) := by
      rw [subsetDegree_def]; exact_mod_cast Finset.card_le_card hsub_sdiff
    rw [sub_mul, one_mul, starLikeIndexAt_mul_degree hd0_pos]; linarith
  have hnonlow_ge : (1 / 48 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) ≤
      (1 - starLikeIndexAt G (δ n) v0) * (G.degree v0 : ℝ) := by
    have hgt : μ - (1 / 2 : ℝ) * μ < (subsetDegree G v0 S' : ℝ) :=
      lt_of_not_ge (show ¬ (subsetDegree G v0 S' : ℝ) ≤ μ - (1 / 2 : ℝ) * μ from hG_sub)
    linarith
  have hmax_inv_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (G.maxDegree : ℝ)⁻¹ := by
    calc (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (2 * m n)⁻¹ := by dsimp only [m]; rw [mul_inv, Real.rpow_neg hn_pos.le]; ring
      _ ≤ (G.maxDegree : ℝ)⁻¹ := inv_anti₀ hmax_pos hmax_le
  have hterm1_nn : 0 ≤ effCoupling G (δ n) 1 v0 * (2 * Real.pi) * (17 / 3) *
      ((δ n : ℝ) / (Δ n : ℝ)) := by rw [effCoupling_def]; positivity
  have hterm2_ge : (17 / 576 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G (δ n) v0) * (G.degree v0 : ℝ) * (17 / 6) := by
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul hmax_inv_ge hnonlow_ge (by positivity) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 17 / 6)
    calc (17 / 576 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ))
        = ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((1 / 48 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ)) * (17 / 6) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]; norm_num; ring
      _ ≤ (G.maxDegree : ℝ)⁻¹ * ((1 - starLikeIndexAt G (δ n) v0) * (G.degree v0 : ℝ)) *
            (17 / 6) := hprod
      _ = (G.maxDegree : ℝ)⁻¹ * (1 - starLikeIndexAt G (δ n) v0) * (G.degree v0 : ℝ) *
            (17 / 6) := by ring
  exact ⟨hv0_hub, by linarith⟩

/-! ## Item 2c: Unbounded Mean Expected Degree `w_n` in Theorem C(ii) -/

private lemma circleSin_add_half (z : UnitAddCircle) :
    circleSin (z + ((1 / 2 : ℝ) : UnitAddCircle)) = -circleSin z := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add, circleSin_coe, circleSin_coe,
    show 2 * Real.pi * (u + 1 / 2) = 2 * Real.pi * u + Real.pi by ring, Real.sin_add_pi]

private lemma haarAddCircle_real_circleSin_nonneg_ge_half :
    1 / 2 ≤ AddCircle.haarAddCircle.real {z : UnitAddCircle | 0 ≤ circleSin z} := by
  have hpi := Real.pi_pos
  have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) AddCircle.haarAddCircle := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    simpa [hvol, zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hmeas_set : MeasurableSet {z : UnitAddCircle | 0 ≤ circleSin z} :=
    (isClosed_le continuous_const continuous_circleSin).measurableSet
  have hpre : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
      ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' {z | 0 ≤ circleSin z}) =
      AddCircle.haarAddCircle.real {z : UnitAddCircle | 0 ≤ circleSin z} := by
    simp only [Measure.real, hmp.measure_preimage hmeas_set.nullMeasurableSet]
  rw [← hpre, measureReal_restrict_apply
    (hmeas_set.preimage QuotientAddGroup.continuous_mk.measurable)]
  have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
      ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' {z | 0 ≤ circleSin z}) ∩ Set.Ioc 0 1 := by
    intro t ⟨ht0, ht1⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, circleSin_coe, Set.mem_Ioc]
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith),
      ⟨ht0, by linarith⟩⟩
  have hval : volume.real (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 := by
    rw [Real.volume_real_Ioo]; norm_num
  exact hval.symm.trans_le (measureReal_mono hsub
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne)

private lemma exampleHubFluctuation_zero_prob_le_fifteen_sixteenths {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (δ : ℕ) (i : Fin n) {ε : ℝ}
    (hmax : 0 < G.maxDegree)
    (hε : ε < (5 / 6 : ℝ) * (((G.neighborFinset i \ lowDegSet G δ).card : ℝ) /
      (G.maxDegree : ℝ))) :
    (exampleProbMeasure (Fin n)).real
      {p | |exampleHubFluctuation G δ 1 0 p.1 p.2 i| ≤ ε} ≤ 15 / 16 := by
  have hmax_r : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hmax
  let shiftVec : Fin n → UnitAddCircle := fun j ↦ if j = i then 0 else ((1 / 2 : ℝ) : UnitAddCircle)
  let τx : (Fin n → UnitAddCircle) → (Fin n → UnitAddCircle) := fun x ↦ x + shiftVec
  let τ : (((Fin n × ℕ) → Fin 4) × (Fin n → UnitAddCircle)) →
      (((Fin n × ℕ) → Fin 4) × (Fin n → UnitAddCircle)) := fun p ↦ (p.1, τx p.2)
  have hmp_τx : MeasurePreserving τx
      (Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have hEq : τx = fun (x : Fin n → UnitAddCircle) (j : Fin n) ↦ x j + shiftVec j := rfl
    rw [hEq]
    simpa using MeasureTheory.measurePreserving_pi
      (μ := fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (ν := fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (fun j ↦ measurePreserving_add_right AddCircle.haarAddCircle (shiftVec j))
  have hmp_τ : MeasurePreserving τ (exampleProbMeasure (Fin n)) (exampleProbMeasure (Fin n)) := by
    rw [exampleProbMeasure_def]
    exact (MeasurePreserving.id (exampleNoiseMeasure (Fin n))).prod hmp_τx
  have hsum_fluct (ω : (Fin n × ℕ) → Fin 4) (x : Fin n → UnitAddCircle) :
      exampleHubFluctuation G δ 1 0 ω x i + exampleHubFluctuation G δ 1 0 ω (τx x) i =
        -2 * (((G.neighborFinset i \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ)) *
          (circleSin (x i) + (ω (i, 0) : ℝ) / (18 / 5)) := by
    have hτ_i : τx x i = x i := by simp [τx, shiftVec]
    have hτ_nb : ∀ j ∈ G.neighborFinset i, circleSin (τx x j) = -circleSin (x j) := fun j hj ↦ by
      have hj_ne : j ≠ i := ((G.mem_neighborFinset i j).mp hj).ne'
      dsimp only [τx, shiftVec, Pi.add_apply]
      simp only [hj_ne, ↓reduceIte, circleSin_add_half]
    have hpart : ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) +
        ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) = (G.neighborFinset i).card := by
      exact_mod_cast Finset.card_inter_add_card_sdiff _ _
    simp only [exampleHubFluctuation_def, hubFluctuation_def, effCoupling_def,
      exampleNetworkOrbit_zero, Function.iterate_zero, id_eq,
      integral_exampleCoupling_haarAddCircle, hτ_i]
    have hsum1 : ∑ j ∈ G.neighborFinset i, exampleCoupling (ω (i, 0)) (x i) (x j) =
        (∑ j ∈ G.neighborFinset i, circleSin (x j)) -
          (G.neighborFinset i).card * (circleSin (x i) + (ω (i, 0) : ℝ) / (18 / 5)) := by
      simp_rw [exampleCoupling_def]
      have hrew : ∀ j : Fin n,
          circleSin (x j) - circleSin (x i) - (ω (i, 0) : ℝ) / (18 / 5) =
            circleSin (x j) - (circleSin (x i) + (ω (i, 0) : ℝ) / (18 / 5)) := fun _ ↦ by ring
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ j ∈ G.neighborFinset i, exampleCoupling (ω (i, 0)) (x i) (τx x j) =
        -(∑ j ∈ G.neighborFinset i, circleSin (x j)) -
          (G.neighborFinset i).card * (circleSin (x i) + (ω (i, 0) : ℝ) / (18 / 5)) := by
      have hcongr : ∑ j ∈ G.neighborFinset i, exampleCoupling (ω (i, 0)) (x i) (τx x j) =
          ∑ j ∈ G.neighborFinset i,
            (-circleSin (x j) - (circleSin (x i) + (ω (i, 0) : ℝ) / (18 / 5))) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [exampleCoupling_def, hτ_nb j hj]; ring
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2, ← hpart]
    ring
  let Nset : Set ((Fin n × ℕ) → Fin 4) :=
    (({(i, (0 : ℕ))} : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)).pi fun _ ↦ {(3 : Fin 4)}
  let Spos : Set UnitAddCircle := {z : UnitAddCircle | 0 ≤ circleSin z}
  let Xset : Set (Fin n → UnitAddCircle) :=
    Set.univ.pi fun j : Fin n ↦ if j = i then Spos else Set.univ
  have hmeas_Spos : MeasurableSet Spos :=
    (isClosed_le continuous_const continuous_circleSin).measurableSet
  have hN_prob : (exampleNoiseMeasure (Fin n)).real Nset = 1 / 4 := by
    rw [exampleNoiseMeasure_def, measureReal_def,
      Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet,
      Finset.prod_singleton, ProbabilityTheory.uniformOn_univ, Measure.count_singleton'
        ((Set.toFinite {(3 : Fin 4)}).measurableSet), Fintype.card_fin]
    norm_num
  have hX_prob : (Measure.pi fun _ : Fin n ↦
      (AddCircle.haarAddCircle : Measure UnitAddCircle)).real Xset ≥ 1 / 2 := by
    have heq : (Measure.pi fun _ : Fin n ↦
        (AddCircle.haarAddCircle : Measure UnitAddCircle)).real Xset =
        AddCircle.haarAddCircle.real Spos := by
      rw [measureReal_def, Measure.pi_pi]
      simp_rw [apply_ite (AddCircle.haarAddCircle : Measure UnitAddCircle), measure_univ]
      rw [Finset.prod_ite_eq' Finset.univ i]
      simp [measureReal_def]
    exact heq ▸ haarAddCircle_real_circleSin_nonneg_ge_half
  have hE_prob : 1 / 8 ≤ (exampleProbMeasure (Fin n)).real (Nset ×ˢ Xset) := by
    have hprod : (exampleProbMeasure (Fin n)).real (Nset ×ˢ Xset) =
        (exampleNoiseMeasure (Fin n)).real Nset *
          (Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)).real
            Xset := by
      rw [exampleProbMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
    rw [hprod, hN_prob]
    linarith
  let A : Set (((Fin n × ℕ) → Fin 4) × (Fin n → UnitAddCircle)) :=
    {p | |exampleHubFluctuation G δ 1 0 p.1 p.2 i| ≤ ε}
  have hmeas_fluct : Measurable fun p : ((Fin n × ℕ) → Fin 4) × (Fin n → UnitAddCircle) ↦
      exampleHubFluctuation G δ 1 0 p.1 p.2 i := by
    simp only [exampleHubFluctuation_def, hubFluctuation_def, effCoupling_def,
      exampleNetworkOrbit_zero, Function.iterate_zero, id_eq,
      integral_exampleCoupling_haarAddCircle]
    simp only [exampleCoupling_def]
    have hm_ω : Measurable fun p : ((Fin n × ℕ) → Fin 4) × (Fin n → UnitAddCircle) ↦
        ((p.1 (i, 0) : ℝ)) :=
      (Measurable.of_discrete (f := fun c : Fin 4 ↦ (c : ℝ))).comp
        ((measurable_pi_apply (i, 0)).comp measurable_fst)
    have hm_x (j : Fin n) : Measurable fun p : ((Fin n × ℕ) → Fin 4) × (Fin n → UnitAddCircle) ↦
        circleSin (p.2 j) :=
      continuous_circleSin.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
    refine (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      ((hm_x j).sub (hm_x i)).sub (hm_ω.div_const _))).sub
      (measurable_const.mul (((hm_x i).neg).sub (hm_ω.div_const _)))
  have hmeas_A : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp hmeas_fluct) measurable_const
  have hsub_compl : Nset ×ˢ Xset ⊆ Aᶜ ∪ τ ⁻¹' Aᶜ := by
    rintro ⟨ω, x⟩ ⟨hω, hx⟩
    by_cases hA1 : (ω, x) ∈ A
    · refine Or.inr fun hA2 ↦ ?_
      have hω3 : ω (i, 0) = 3 := by
        simpa [Nset] using hω (i, 0) (Finset.mem_singleton_self _)
      have hxi : 0 ≤ circleSin (x i) := by
        simpa [Xset, Spos] using hx i (Set.mem_univ i)
      have h1 : -ε ≤ exampleHubFluctuation G δ 1 0 ω x i := (abs_le.mp hA1).1
      have h2 : -ε ≤ exampleHubFluctuation G δ 1 0 ω (τx x) i := (abs_le.mp hA2).1
      have hsum_eq := hsum_fluct ω x
      rw [hω3, show ((3 : Fin 4) : ℝ) / (18 / 5) = 5 / 6 by norm_num] at hsum_eq
      have hratio_nn : 0 ≤ ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hmax_r.le
      have hsum_le : exampleHubFluctuation G δ 1 0 ω x i +
          exampleHubFluctuation G δ 1 0 ω (τx x) i ≤
          -(5 / 3 : ℝ) * (((G.neighborFinset i \ lowDegSet G δ).card : ℝ) /
            (G.maxDegree : ℝ)) := by
        nlinarith
      linarith
    · exact Or.inl hA1
  have hpre_eq : (exampleProbMeasure (Fin n)).real (τ ⁻¹' Aᶜ) =
      (exampleProbMeasure (Fin n)).real Aᶜ := by
    simp only [Measure.real, hmp_τ.measure_preimage hmeas_A.compl.nullMeasurableSet]
  have hcompl_ge : 1 / 16 ≤ (exampleProbMeasure (Fin n)).real Aᶜ := by
    have hu : (exampleProbMeasure (Fin n)).real (Nset ×ˢ Xset) ≤
        (exampleProbMeasure (Fin n)).real Aᶜ + (exampleProbMeasure (Fin n)).real (τ ⁻¹' Aᶜ) :=
      (measureReal_mono hsub_compl).trans (measureReal_union_le _ _)
    linarith
  have hprob_A : (exampleProbMeasure (Fin n)).real Aᶜ = 1 - (exampleProbMeasure (Fin n)).real A :=
    probReal_compl_eq_one_sub hmeas_A
  linarith

private lemma item2c_weight_and_subset_expected {n : ℕ} (hn1 : 1 ≤ n)
    (hn_rpow : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hsum_pos : 0 < ∑ k : Fin n,
      powerLawWeight n 3 (2 * (n : ℝ) ^ (5 / 16 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)) k)
    (hsum_le : ∑ k : Fin n,
      powerLawWeight n 3 (2 * (n : ℝ) ^ (5 / 16 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)) k ≤
        3 * (n : ℝ) ^ (21 / 16 : ℝ)) :
    let w : ℝ := 2 * (n : ℝ) ^ (5 / 16 : ℝ)
    let m : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
    let S' : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < ⌊(1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)⌋₊
    (∀ j ∈ S', 4 * (n : ℝ) ^ (3 / 8 : ℝ) ≤ powerLawWeight n 3 w m j) ∧
      (1 / 48 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) ≤
        ∑ j ∈ S'.erase ⟨0, hn1⟩, chungLuEdgeProb (powerLawWeight n 3 w m) ⟨0, hn1⟩ j := by
  intro w m S'
  set K' : ℕ := ⌊(1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hβ : (2 : ℝ) < 3 := by norm_num
  have hn78_ge : (128 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 : (32 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := hn_rpow.trans
      (Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num : (1 / 4 : ℝ) ≤ 7 / 8))
    have h2 : (32 : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hn_rpow (by norm_num)
    rw [← Real.rpow_mul hn_pos.le, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at h2
    have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    norm_num at h2
    linarith
  have hshift : powerLawShift n 3 w m = (n : ℝ) ^ (5 / 8 : ℝ) := by
    dsimp only [w, m]
    rw [powerLawShift_three_eq hn1 (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hn_pos.le]
    norm_num
    ring
  have hK'_le_r : (K' : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hK'_gt_r : (1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) - 1 < (K' : ℝ) := Nat.sub_one_lt_floor _
  have hK'2 : 2 ≤ K' := Nat.cast_le.mp (by push_cast; linarith : ((2 : ℕ) : ℝ) ≤ (K' : ℝ))
  have hK'_le_n : K' ≤ n := by
    have hrpow : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num : (7 / 8 : ℝ) ≤ 1)
    exact Nat.cast_le.mp (hK'_le_r.trans (by linarith : (1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) ≤ n))
  have hwj_ge : ∀ j ∈ S', 4 * (n : ℝ) ^ (3 / 8 : ℝ) ≤ powerLawWeight n 3 w m j := fun j hj ↦ by
    have hj_lt : j.1 < K' := (Finset.mem_filter.mp hj).2.2
    have hj_le_r : (j.1 : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) :=
      (Nat.cast_le.mpr hj_lt.le).trans hK'_le_r
    have hdiv_le : (j.1 : ℝ) / powerLawShift n 3 w m ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hshift, div_le_iff₀ (by positivity)]
      calc (j.1 : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) := hj_le_r
        _ = (1 / 32 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    have hj1_le : 1 + (j.1 : ℝ) / powerLawShift n 3 w m ≤
        (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    rw [powerLawWeight_eq_mul_one_add_div_rpow hβ hw_pos hm_pos j,
      show -(1 / (3 - 1 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    have hpos_lhs : 0 < 1 + (j.1 : ℝ) / powerLawShift n 3 w m := by
      rw [hshift]; positivity
    have hrpow := Real.rpow_le_rpow_of_nonpos hpos_lhs hj1_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    calc 4 * (n : ℝ) ^ (3 / 8 : ℝ)
        = m * ((1 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
            dsimp only [m]
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le,
              show (1 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) = 4 by norm_num, mul_left_comm,
              ← Real.rpow_add hn_pos]
            norm_num
      _ ≤ m * (1 + (j.1 : ℝ) / powerLawShift n 3 w m) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow hm_pos.le
  refine ⟨hwj_ge, ?_⟩
  let v0 : Fin n := ⟨0, hn1⟩
  have hv0_not_mem : v0 ∉ S' := fun h ↦ by have := (Finset.mem_filter.mp h).2.1; simp [v0] at this
  rw [Finset.erase_eq_of_notMem hv0_not_mem]
  have hcard_ge : (1 / 64 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) ≤ (S'.card : ℝ) := by
    have hc : (S'.card : ℝ) = (K' : ℝ) - 1 := by
      rw [card_filter_one_le_lt hK'2 hK'_le_n, Nat.cast_sub (by omega : 1 ≤ K'), Nat.cast_one]
    linarith
  have hsum_S' : (1 / 16 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) ≤ ∑ j ∈ S', powerLawWeight n 3 w m j := by
    have hnsmul : (S'.card : ℝ) * (4 * (n : ℝ) ^ (3 / 8 : ℝ)) ≤
        ∑ j ∈ S', powerLawWeight n 3 w m j := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum S' _ _ hwj_ge
    calc (1 / 16 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)
        = ((1 / 64 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)) * (4 * (n : ℝ) ^ (3 / 8 : ℝ)) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (S'.card : ℝ) * (4 * (n : ℝ) ^ (3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ ≤ ∑ j ∈ S', powerLawWeight n 3 w m j := hnsmul
  rw [Finset.sum_congr rfl fun j _ ↦ chungLuEdgeProb_eq_div_of_sum_ne_zero hsum_pos.ne' v0 j,
    ← Finset.sum_div, ← Finset.mul_sum, powerLawWeight_zero hn1 hβ hw_pos hm_pos]
  have hnum : (1 / 16 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) ≤ m * ∑ j ∈ S', powerLawWeight n 3 w m j := by
    calc (1 / 16 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ)
        = m * ((1 / 16 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)) := by
            dsimp only [m]; rw [mul_left_comm, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ m * ∑ j ∈ S', powerLawWeight n 3 w m j := mul_le_mul_of_nonneg_left hsum_S' hm_pos.le
  have hdiv_eq : (1 / 48 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) =
      ((1 / 16 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ)) / (3 * (n : ℝ) ^ (21 / 16 : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    calc (1 / 48 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) * (3 * (n : ℝ) ^ (21 / 16 : ℝ))
        = (1 / 16 : ℝ) * ((n : ℝ) ^ (7 / 16 : ℝ) * (n : ℝ) ^ (21 / 16 : ℝ)) := by ring
      _ = (1 / 16 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  exact hdiv_eq.trans_le (div_le_div₀ (le_trans (by positivity) hnum) hnum hsum_pos hsum_le)

private lemma tendsto_floor_div_rpow {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ((⌊c * (n : ℝ) ^ r⌋₊ : ℕ) : ℝ) / (c * (n : ℝ) ^ r)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 - (1 / c) / (n : ℝ) ^ r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_rpow_natCast (c := 1 / c) hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hx : 0 < c * (n : ℝ) ^ r := mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) r)
    have hgt : c * (n : ℝ) ^ r - 1 ≤ (⌊c * (n : ℝ) ^ r⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hrew : 1 - (1 / c) / (n : ℝ) ^ r = (c * (n : ℝ) ^ r - 1) / (c * (n : ℝ) ^ r) := by
      field_simp [hx.ne', hc.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hgt hx.le
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hx : 0 < c * (n : ℝ) ^ r := mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) r)
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

private lemma item2c_bad_graph_event_prob {n : ℕ} (hn1 : 1 ≤ n)
    (hadm_n : IsChungLuAdmissible
      (powerLawWeight n 3 (2 * (n : ℝ) ^ (5 / 16 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ))))
    (hsum_pos : 0 < ∑ k : Fin n,
      powerLawWeight n 3 (2 * (n : ℝ) ^ (5 / 16 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)) k)
    (hsum_le : ∑ k : Fin n,
      powerLawWeight n 3 (2 * (n : ℝ) ^ (5 / 16 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)) k ≤
        3 * (n : ℝ) ^ (21 / 16 : ℝ))
    (hn32 : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hlog_n : Real.log n ≤ (1 / 8 : ℝ) ^ 2 * (n : ℝ) ^ (3 / 8 : ℝ))
    (hexp_n : 384 * (n : ℝ) ^ (-(7 / 16 : ℝ)) < 1 * (n : ℝ) ^ (-(1 / 5 : ℝ)))
    (hgap_n : 12 * (n : ℝ) ^ (-(7 / 64 : ℝ)) < (5 / 2304 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ))) :
    let m : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
    let w : ℝ := 2 * (n : ℝ) ^ (5 / 16 : ℝ)
    let Δ : ℕ := ⌊(1 / 2 : ℝ) * m⌋₊
    let δ : ℕ := ⌊m ^ (3 / 4 : ℝ)⌋₊
    let wSeq : Fin n → ℝ := powerLawWeight n 3 w m
    let κ : ℝ := 7 / 32
    1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure wSeq).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          ⟨0, hn1⟩ ∈ hubSet G Δ ∧
          (1 : ℝ) ≤ Real.exp ((Δ : ℝ) ^ (1 - 2 * κ)) ∧
          (exampleProbMeasure (Fin n)).real
            {p | ∀ i ∈ hubSet G Δ, ∀ t ∈ Finset.Ico 0 (0 + 1),
              |exampleHubFluctuation G δ 1 t p.1 p.2 i| ≤
                3 * 1 * (Δ : ℝ) ^ (-κ)} ≤ 15 / 16 ∧
          (15 / 16 : ℝ) < 1 - Real.exp (-(Δ : ℝ) ^ (1 - 2 * κ))} := by
  classical
  intro m w Δ δ wSeq κ
  obtain ⟨hwj_ge, hμ_ge⟩ := item2c_weight_and_subset_expected hn1 hn32 hsum_pos hsum_le
  rw [setOf_forall_decidableRel]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1_r
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hβ : (2 : ℝ) < 3 := by norm_num
  have hn38_le_m : (n : ℝ) ^ (3 / 8 : ℝ) ≤ m :=
    Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
  let v0 : Fin n := ⟨0, hn1⟩
  let S' : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < ⌊(1 / 32 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ)⌋₊
  set μ : ℝ := ∑ j ∈ S'.erase v0, chungLuEdgeProb wSeq v0 j
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | ∀ i : Fin n, |(G.degree i : ℝ) - wSeq i| ≤ 2 * (√(wSeq i * Real.log n) + Real.log n)}
  let LowSub : Set (SimpleGraph (Fin n)) :=
    {G | (subsetDegree G v0 S' : ℝ) ≤ μ - (1 / 2 : ℝ) * μ}
  have hlow_prob : (chungLuMeasure wSeq).real LowSub ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    refine (chungLuMeasure_real_subsetDegree_le_le_exp hadm_n v0 S'
      (by positivity : 0 ≤ (1 / 2 : ℝ) * μ) hμ_pos).trans ?_
    have hexp_le : -(((1 / 2 : ℝ) * μ) ^ 2) / (2 * μ) ≤
        -((1 / 384 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ)) := by
      have hsimp : -(((1 / 2 : ℝ) * μ) ^ 2) / (2 * μ) = -(1 / 8 : ℝ) * μ := by
        field_simp [hμ_pos.ne']; ring
      rw [hsimp]; linarith
    set x : ℝ := (1 / 384 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ)
    have hinv : Real.exp (-x) ≤ 384 * (n : ℝ) ^ (-(7 / 16 : ℝ)) := by
      rw [Real.exp_neg]
      calc (Real.exp x)⁻¹ ≤ x⁻¹ := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
        _ = 384 * (n : ℝ) ^ (-(7 / 16 : ℝ)) := by
            dsimp only [x]; rw [mul_inv, Real.rpow_neg hn_pos.le]; ring
    exact (Real.exp_le_exp.mpr hexp_le).trans (hinv.trans (by linarith))
  have hgood_compl : (chungLuMeasure wSeq).real Goodᶜ ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [probReal_compl_eq_one_sub (Set.toFinite Good).measurableSet]
    have hconc : 1 - (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (chungLuMeasure wSeq).real Good :=
      (powerLaw_degree_concentration hadm_n hn1).trans
        (measureReal_mono fun G hG ↦ @hG inferInstance)
    linarith
  have hinter_prob : 1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (chungLuMeasure wSeq).real (Good ∩ LowSubᶜ) := by
    have hcompl : (chungLuMeasure wSeq).real (Good ∩ LowSubᶜ)ᶜ ≤
        2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [Set.compl_inter, compl_compl]
      exact (measureReal_union_le _ _).trans (by linarith)
    linarith [probReal_compl_eq_one_sub (μ := chungLuMeasure wSeq)
      (Set.toFinite (Good ∩ LowSubᶜ)).measurableSet]
  refine hinter_prob.trans (measureReal_mono fun G ⟨hG_good, hG_sub⟩ ↦ ?_)
  have herr_of_ge : ∀ i : Fin n, (n : ℝ) ^ (3 / 8 : ℝ) ≤ wSeq i →
      2 * (√(wSeq i * Real.log n) + Real.log n) ≤ (3 / 8 : ℝ) * wSeq i := fun i hwi ↦ by
    have hLi : Real.log n ≤ (1 / 8 : ℝ) ^ 2 * wSeq i :=
      hlog_n.trans (mul_le_mul_of_nonneg_left hwi (by positivity))
    linarith [concErr_le_mul_of_log_le (hadm_n.1 i) (by norm_num : (0 : ℝ) ≤ 1 / 8) hLi]
  have hw0 : wSeq v0 = m := powerLawWeight_zero hn1 hβ hw_pos hm_pos
  have hd0_lo : (5 / 8 : ℝ) * m ≤ (G.degree v0 : ℝ) := by
    linarith [(abs_le.mp (hG_good v0)).1, herr_of_ge v0 (hw0 ▸ hn38_le_m), hw0]
  have hv0_hub : v0 ∈ hubSet G Δ := by
    rw [mem_hubSet]
    have hfl : (Δ : ℝ) ≤ (1 / 2 : ℝ) * m := Nat.floor_le (by positivity)
    exact Nat.cast_le.mp (by linarith : (Δ : ℝ) ≤ (G.degree v0 : ℝ))
  have hd0_pos : 0 < G.degree v0 := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd0_lo)
  have hmax_pos : 0 < G.maxDegree := lt_of_lt_of_le hd0_pos (G.degree_le_maxDegree v0)
  have hmax_le : (G.maxDegree : ℝ) ≤ 2 * m := by
    have hall : ∀ i : Fin n, G.degree i ≤ ⌊2 * m⌋₊ := fun i ↦ by
      have hwi_le : wSeq i ≤ m := powerLawWeight_le_max hβ hw_pos hm_pos i
      have hLm : Real.log n ≤ (1 / 8 : ℝ) ^ 2 * m :=
        hlog_n.trans (mul_le_mul_of_nonneg_left hn38_le_m (by positivity))
      have hbase := concErr_le_mul_of_log_le hm_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 8) hLm
      have hmono := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hwi_le hlog_nn)
      exact Nat.le_floor (by linarith [(abs_le.mp (hG_good i)).2] : (G.degree i : ℝ) ≤ 2 * m)
    exact (Nat.cast_le.mpr (maxDegree_le_of_forall_degree_le G _ hall)).trans
      (Nat.floor_le (by positivity))
  have hj_not_low : ∀ j ∈ S', j ∉ lowDegSet G δ := fun j hj ↦ by
    rw [mem_lowDegSet, not_le]
    have hwj : 4 * (n : ℝ) ^ (3 / 8 : ℝ) ≤ wSeq j := hwj_ge j hj
    have herrj := herr_of_ge j (by linarith)
    have hdj : (5 / 2 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) ≤ (G.degree j : ℝ) := by
      linarith [(abs_le.mp (hG_good j)).1, herrj, hwj]
    have hδ_le : (δ : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
      (Nat.floor_le (by positivity)).trans_eq
        (by dsimp only [m]; rw [← Real.rpow_mul hn_pos.le]; norm_num)
    exact Nat.cast_lt.mp
      (by linarith [Real.rpow_pos_of_pos hn_pos (3 / 8)] : (δ : ℝ) < (G.degree j : ℝ))
  have hsdiff_ge : (1 / 96 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) ≤
      ((G.neighborFinset v0 \ lowDegSet G δ).card : ℝ) := by
    have hsub_sdiff : S'.filter (G.Adj v0) ⊆ G.neighborFinset v0 \ lowDegSet G δ :=
      fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v0 j).mpr hj.2, hj_not_low j hj.1⟩
    have hcard_sub : (subsetDegree G v0 S' : ℝ) ≤
        ((G.neighborFinset v0 \ lowDegSet G δ).card : ℝ) := by
      rw [subsetDegree_def]; exact_mod_cast Finset.card_le_card hsub_sdiff
    have hgt : μ - (1 / 2 : ℝ) * μ < (subsetDegree G v0 S' : ℝ) :=
      lt_of_not_ge (show ¬ (subsetDegree G v0 S' : ℝ) ≤ μ - (1 / 2 : ℝ) * μ from hG_sub)
    linarith
  have hratio_ge : (1 / 192 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤
      ((G.neighborFinset v0 \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ) := by
    have hmax_inv_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (G.maxDegree : ℝ)⁻¹ := by
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          = (2 * m)⁻¹ := by dsimp only [m]; rw [mul_inv, Real.rpow_neg hn_pos.le]; ring
        _ ≤ (G.maxDegree : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hmax_pos) hmax_le
    rw [div_eq_mul_inv]
    calc (1 / 192 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ))
        = ((1 / 96 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ)) *
            ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ ((G.neighborFinset v0 \ lowDegSet G δ).card : ℝ) * (G.maxDegree : ℝ)⁻¹ :=
          mul_le_mul hsdiff_ge hmax_inv_ge (by positivity) (Nat.cast_nonneg _)
  have hm_ge : (1024 : ℝ) ≤ m := by
    have h2 : (32 : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hn32 (by norm_num)
    dsimp only [m]
    rw [← Real.rpow_mul hn_pos.le, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at h2
    norm_num at h2
    linarith
  have hΔ_ge_quarter : (1 / 4 : ℝ) * m ≤ (Δ : ℝ) := by
    have hgt : (1 / 2 : ℝ) * m - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hΔ_ge_256 : (256 : ℝ) ≤ (Δ : ℝ) := by linarith
  have hε_le : 3 * 1 * (Δ : ℝ) ^ (-κ) ≤ 12 * (n : ℝ) ^ (-(7 / 64 : ℝ)) := by
    dsimp only [κ]
    have hrpow_le : (Δ : ℝ) ^ (-(7 / 32 : ℝ)) ≤ ((1 / 4 : ℝ) * m) ^ (-(7 / 32 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hΔ_ge_quarter (by norm_num)
    have h4_le : (1 / 4 : ℝ) ^ (-(7 / 32 : ℝ)) ≤ 4 := by
      rw [show (1 / 4 : ℝ) ^ (-(7 / 32 : ℝ)) = (4 : ℝ) ^ (7 / 32 : ℝ) by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (by norm_num : (7 / 32 : ℝ) ≤ 1)
    have hmul_eq : ((1 / 4 : ℝ) * m) ^ (-(7 / 32 : ℝ)) =
        (1 / 4 : ℝ) ^ (-(7 / 32 : ℝ)) * (n : ℝ) ^ (-(7 / 64 : ℝ)) := by
      dsimp only [m]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]
      norm_num
    nlinarith [Real.rpow_pos_of_pos hn_pos (-(7 / 64 : ℝ))]
  have hε_lt : 3 * 1 * (Δ : ℝ) ^ (-κ) <
      (5 / 6 : ℝ) * (((G.neighborFinset v0 \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ)) := by
    calc 3 * 1 * (Δ : ℝ) ^ (-κ)
        ≤ 12 * (n : ℝ) ^ (-(7 / 64 : ℝ)) := hε_le
      _ < (5 / 2304 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) := hgap_n
      _ ≤ (5 / 1152 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
          nlinarith [Real.rpow_pos_of_pos hn_pos (-(1 / 16 : ℝ))]
      _ = (5 / 6 : ℝ) * ((1 / 192 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ))) := by ring
      _ ≤ (5 / 6 : ℝ) * (((G.neighborFinset v0 \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_ge (by norm_num)
  have hprob_le : (exampleProbMeasure (Fin n)).real
      {p | ∀ i ∈ hubSet G Δ, ∀ t ∈ Finset.Ico 0 (0 + 1),
        |exampleHubFluctuation G δ 1 t p.1 p.2 i| ≤ 3 * 1 * (Δ : ℝ) ^ (-κ)} ≤ 15 / 16 := by
    refine (measureReal_mono fun p hp ↦ ?_).trans
      (exampleHubFluctuation_zero_prob_le_fifteen_sixteenths G δ v0 hmax_pos hε_lt)
    exact hp v0 hv0_hub 0 (by simp)
  have hΔ_pow_ge : (4 : ℝ) ≤ (Δ : ℝ) ^ (1 - 2 * κ) := by
    dsimp only [κ]
    calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (256 : ℝ) ^ (1 - 2 * (7 / 32 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (Δ : ℝ) ^ (1 - 2 * (7 / 32 : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hΔ_ge_256 (by norm_num)
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp ((Δ : ℝ) ^ (1 - 2 * κ)) :=
    Real.one_le_exp (by linarith)
  have hexp_neg_lt : Real.exp (-(Δ : ℝ) ^ (1 - 2 * κ)) < 1 / 16 := by
    have hexp4 : (16 : ℝ) < Real.exp 4 := by
      have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have h8 : (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 2)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) hhalf 8
      rw [← Real.exp_nat_mul] at h8
      norm_num at h8
      linarith
    rw [Real.exp_neg]
    calc (Real.exp ((Δ : ℝ) ^ (1 - 2 * κ)))⁻¹
        ≤ (Real.exp 4)⁻¹ := inv_anti₀ (Real.exp_pos 4) (Real.exp_le_exp.mpr hΔ_pow_ge)
      _ < (16 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp4
      _ = 1 / 16 := by norm_num
  exact ⟨hv0_hub, hexp_ge_one, hprob_le, by linarith⟩

/-- **Item 2c (unbounded mean expected degree `w_n` counterexample for Theorem C(ii), lines 595–617
of `arXiv:2408.11178v2`)**:
Fix `β = 3`, `c_hub = 1`, `λ_hub = 1 / 2`, `c_ldn = 1`, `λ_ldn = 3 / 4`, `w_0 = 2`, `α = 1`,
`m n = n ^ (1 / 2)`, `w n = 2 * n ^ (5 / 16)`, `Δ n = ⌊(1 / 2) * m n⌋₊`, `δ n = ⌊(m n) ^ (3 / 4)⌋₊`,
and `κ = 7 / 32`.
1. Every standing hypothesis of Theorem B and Theorem C(ii) (`theoremC_powerLaw_network`) holds,
   while `w n → +∞` (`w n = o(n ^ (λ_ldn / (β - 1))) = o(n ^ (3 / 8))`).
2. Eventually with `chungLuMeasure` probability `≥ 1 - 2 * n ^ (-1 / 5)`, vertex `0` lies in
   `hubSet G (Δ n)` and at `t₀ = 0, T = 1` (`1 ≤ exp(Δ_n ^ (1 - 2 * κ))`),
   `Prob(∀ i ∈ hubSet G (Δ n), ∀ t ∈ Ico 0 1, |ξ_i^t| ≤ 3 * Δ_n ^ (-κ)) ≤ 15 / 16 <
   1 - exp(-Δ_n ^ (1 - 2 * κ))`.
3. Consequently, for ANY sequence of graph events `E n` of `chungLuMeasure` probability
   `≥ 1 - 2 * n ^ (-1 / 5)`, the Theorem C(ii) conclusion fails without bounding `w n`. -/
theorem errata_item2c_unbounded_w_long_window_counterexample :
    let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ)
    let w : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) ^ (5 / 16 : ℝ)
    let Δ : ℕ → ℕ := fun n ↦ ⌊(1 / 2 : ℝ) * m n⌋₊
    let δ : ℕ → ℕ := fun n ↦ ⌊(m n) ^ (3 / 4 : ℝ)⌋₊
    let wSeq : ∀ n : ℕ, Fin n → ℝ := fun n ↦ powerLawWeight n 3 (w n) (m n)
    let κ : ℝ := 7 / 32
    (∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ w n) ∧
      Tendsto w atTop atTop ∧
      Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ ((3 / 4 : ℝ) / (3 - 1 : ℝ))) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (wSeq n)) ∧
      Tendsto (fun n : ℕ ↦ (Δ n : ℝ) / ((1 / 2 : ℝ) * m n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (δ n : ℝ) / (1 * (m n) ^ (3 / 4 : ℝ))) atTop (𝓝 1) ∧
      κ ∈ Set.Ioo (0 : ℝ) (min (1 / 2) (min (1 - 3 / 4) ((3 / 4) * (3 - 2) / (3 - 1)))) ∧
      (∀ᶠ n : ℕ in atTop, ∃ hn : 1 ≤ n,
        1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          (chungLuMeasure (wSeq n)).real
            {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
              ⟨0, hn⟩ ∈ hubSet G (Δ n) ∧
              (1 : ℝ) ≤ Real.exp ((Δ n : ℝ) ^ (1 - 2 * κ)) ∧
              (exampleProbMeasure (Fin n)).real
                {p | ∀ i ∈ hubSet G (Δ n), ∀ t ∈ Finset.Ico 0 (0 + 1),
                  |exampleHubFluctuation G (δ n) 1 t p.1 p.2 i| ≤
                    3 * 1 * (Δ n : ℝ) ^ (-κ)} ≤ 15 / 16 ∧
              (15 / 16 : ℝ) < 1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ))}) ∧
      ∀ E : ∀ n : ℕ, Set (SimpleGraph (Fin n)),
        (∀ᶠ n : ℕ in atTop,
          1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (chungLuMeasure (wSeq n)).real (E n)) →
        ¬ (∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G ∈ E n →
          ∀ t₀ T : ℕ, (T : ℝ) ≤ Real.exp ((Δ n : ℝ) ^ (1 - 2 * κ)) →
            1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ)) ≤
              (exampleProbMeasure (Fin n)).real
                {p | ∀ i ∈ hubSet G (Δ n), ∀ t ∈ Finset.Ico t₀ (t₀ + T),
                  |exampleHubFluctuation G (δ n) 1 t p.1 p.2 i| ≤
                    3 * 1 * (Δ n : ℝ) ^ (-κ)}) := by
  classical
  intro m w Δ δ wSeq κ
  have hw_ge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ w n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    dsimp only [w]
    linarith [Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num : (0 : ℝ) ≤ 5 / 16)]
  have hw_top : Tendsto w atTop atTop := by
    dsimp only [w]
    exact Tendsto.const_mul_atTop zero_lt_two
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hw_o : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ ((3 / 4 : ℝ) / (3 - 1 : ℝ))) atTop (𝓝 0) := by
    refine (tendsto_const_div_rpow_natCast (c := 2) (r := 1 / 16) (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [w]
    rw [show (3 / 4 : ℝ) / (3 - 1 : ℝ) = 3 / 8 by norm_num, div_eq_div_iff (by positivity)
      (by positivity), mul_assoc, ← Real.rpow_add hn_pos]
    norm_num
  have hm_ev : ∀ᶠ n : ℕ in atTop, m n = 1 * (n : ℝ) ^ (1 / (3 - 1 : ℝ)) :=
    Eventually.of_forall fun n ↦ by dsimp only [m]; norm_num
  have hadm : ∀ᶠ n : ℕ in atTop, IsChungLuAdmissible (wSeq n) :=
    eventually_isChungLuAdmissible_powerLawWeight_of_three_le le_rfl zero_lt_one
      (by norm_num : (3 / 4 : ℝ) ≤ 1) zero_lt_two (by norm_num) hw_ge hm_ev hw_o
  have hΔ_lim : Tendsto (fun n : ℕ ↦ (Δ n : ℝ) / ((1 / 2 : ℝ) * m n)) atTop (𝓝 1) :=
    tendsto_floor_div_rpow (by norm_num) (by norm_num)
  have hδ_lim : Tendsto (fun n : ℕ ↦ (δ n : ℝ) / (1 * (m n) ^ (3 / 4 : ℝ))) atTop (𝓝 1) := by
    refine (tendsto_floor_div_rpow (c := 1) (r := 3 / 8) zero_lt_one (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [δ, m]
    rw [← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * (3 / 4 : ℝ) = 3 / 8 by norm_num, one_mul]
  have hκ_mem : κ ∈ Set.Ioo (0 : ℝ) (min (1 / 2) (min (1 - 3 / 4) ((3 / 4) * (3 - 2) / (3 - 1)))) :=
    by dsimp only [κ]; norm_num
  obtain ⟨hwm, hmnw⟩ := tendsto_div_mul_zero_of_cHub (by norm_num : (2 : ℝ) < 3) zero_lt_one
    (by norm_num) zero_lt_two hw_ge hm_ev hw_o
  have hw_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < w n := hw_ge.mono fun _ h ↦ lt_of_lt_of_le zero_lt_two h
  have hm_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    dsimp only [m]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have hsum_lim := tendsto_sum_powerLawWeight_div (by norm_num : (2 : ℝ) < 3) hw_pos_ev
    hm_pos_ev hwm hmnw
  have hsum_ev : ∀ᶠ n : ℕ in atTop,
      0 < ∑ k : Fin n, wSeq n k ∧ ∑ k : Fin n, wSeq n k ≤ 3 * (n : ℝ) ^ (21 / 16 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      hsum_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hsum_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))] with n hn1 hlo hhi
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnw_pos : 0 < (n : ℝ) * w n := by dsimp only [w]; positivity
    have hnw_eq : (n : ℝ) * w n = 2 * (n : ℝ) ^ (21 / 16 : ℝ) := by
      calc (n : ℝ) * w n
          = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (5 / 16 : ℝ)) := by
              dsimp only [w]; rw [Real.rpow_one]; ring
        _ = 2 * (n : ℝ) ^ (21 / 16 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    refine ⟨lt_of_lt_of_le (by positivity) ((lt_div_iff₀ hnw_pos).mp hlo).le, ?_⟩
    have hlt := (div_lt_iff₀ hnw_pos).mp hhi
    linarith
  have hn14_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hbad_ev : ∀ᶠ n : ℕ in atTop, ∃ hn : 1 ≤ n,
      1 - 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
        (chungLuMeasure (wSeq n)).real
          {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
            ⟨0, hn⟩ ∈ hubSet G (Δ n) ∧
            (1 : ℝ) ≤ Real.exp ((Δ n : ℝ) ^ (1 - 2 * κ)) ∧
            (exampleProbMeasure (Fin n)).real
              {p | ∀ i ∈ hubSet G (Δ n), ∀ t ∈ Finset.Ico 0 (0 + 1),
                |exampleHubFluctuation G (δ n) 1 t p.1 p.2 i| ≤
                  3 * 1 * (Δ n : ℝ) ^ (-κ)} ≤ 15 / 16 ∧
            (15 / 16 : ℝ) < 1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ))} := by
    filter_upwards [eventually_ge_atTop 1, hadm, hsum_ev, hn14_top.eventually_ge_atTop 32,
      eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 3 / 8)
        (by norm_num : (0 : ℝ) < (1 / 8 : ℝ) ^ 2),
      eventually_mul_rpow_lt (A := 384) (by norm_num : -(7 / 16 : ℝ) < -(1 / 5 : ℝ))
        zero_lt_one,
      eventually_mul_rpow_lt (A := 12) (B := 5 / 2304)
        (by norm_num : -(7 / 64 : ℝ) < -(1 / 16 : ℝ)) (by norm_num)] with
      n hn1 hadm_n ⟨hsum_pos, hsum_le⟩ hn32 hlog_n hexp_n hgap_n
    exact ⟨hn1, item2c_bad_graph_event_prob hn1 hadm_n hsum_pos hsum_le hn32 hlog_n hexp_n hgap_n⟩
  refine ⟨hw_ge, hw_top, hw_o, hadm, hΔ_lim, hδ_lim, hκ_mem, hbad_ev, ?_⟩
  intro E hE hCii
  have hn_inv : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (-(1 / 5 : ℝ)) < 1 :=
    eventually_mul_rpow_lt (A := 4) (B := 1) (by norm_num : -(1 / 5 : ℝ) < 0) zero_lt_one
      |>.mono fun n h ↦ by simpa using h
  obtain ⟨n, ⟨⟨⟨hn, hbad_n⟩, hE_n⟩, hCii_n⟩, hinv_n⟩ :=
    (hbad_ev.and hE |>.and hCii |>.and hn_inv).exists
  set BadG : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
      ⟨0, hn⟩ ∈ hubSet G (Δ n) ∧
      (1 : ℝ) ≤ Real.exp ((Δ n : ℝ) ^ (1 - 2 * κ)) ∧
      (exampleProbMeasure (Fin n)).real
        {p | ∀ i ∈ hubSet G (Δ n), ∀ t ∈ Finset.Ico 0 (0 + 1),
          |exampleHubFluctuation G (δ n) 1 t p.1 p.2 i| ≤
            3 * 1 * (Δ n : ℝ) ^ (-κ)} ≤ 15 / 16 ∧
      (15 / 16 : ℝ) < 1 - Real.exp (-(Δ n : ℝ) ^ (1 - 2 * κ))}
  have hinter_pos : 0 < (chungLuMeasure (wSeq n)).real (E n ∩ BadG) := by
    have hcompl_le : (chungLuMeasure (wSeq n)).real (E n ∩ BadG)ᶜ ≤
        4 * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [Set.compl_inter]
      have h1 : (chungLuMeasure (wSeq n)).real (E n)ᶜ =
          1 - (chungLuMeasure (wSeq n)).real (E n) :=
        probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
      have h2 : (chungLuMeasure (wSeq n)).real BadGᶜ =
          1 - (chungLuMeasure (wSeq n)).real BadG :=
        probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
      exact (measureReal_union_le _ _).trans (by linarith [h1, h2, hE_n, hbad_n])
    have h3 : (chungLuMeasure (wSeq n)).real (E n ∩ BadG)ᶜ =
        1 - (chungLuMeasure (wSeq n)).real (E n ∩ BadG) :=
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
    linarith [hcompl_le, h3, hinv_n]
  have hne : (E n ∩ BadG).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hinter_pos
    exact lt_irrefl 0 hinter_pos
  obtain ⟨G, hGE, hGBad⟩ := hne
  let instG : DecidableRel G.Adj := inferInstance
  obtain ⟨_, hT1, hle15, hlt15⟩ := @hGBad instG
  have hge := @hCii_n G instG hGE 0 1 (by simpa using hT1)
  exact not_lt_of_ge (hge.trans hle15) hlt15

end Papers.arxiv_2408_11178
