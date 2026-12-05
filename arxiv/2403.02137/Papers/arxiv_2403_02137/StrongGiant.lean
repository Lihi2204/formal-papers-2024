module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.LocalConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Strong Giant Is 'Almost' Local (Theorems 1.1 & 1.2, Lemma 3.1, Remark 1.5)

This module formalizes all main theorems of Section 1.3.1 and Section 3 of `arXiv:2403.02137v1`
(*Are giants in random digraphs `almost' local?* by Remco van der Hofstad and Manish Pandey):

1. **Generic upper bound (Theorem 1.1)**:
   `maxSCCSize_prop_prob_ge_add_tendsto_zero` proves
   `P(|\mathscr{C}_{\max}| / n ≥ ζ + ε) → 0` under forward-backward local convergence in
   probability, yielding `|\mathscr{C}_{\max}| / n →_{\mathbb{P}} 0` and
   `|\mathscr{C}_{(2)}| / n →_{\mathbb{P}} 0` whenever `ζ = 0`.
2. **Cluster-square asymptotics (Lemma 3.1)**:
   `largePairCount_prop_isLittleOInProbK` (`N_n^k = o_{k, \mathbb{P}}(n^2)`) and
   `largeClusterSqSum_isLittleOInProbK_sub` (`n^{-2} ∑ |C_i|^2 1_{|C_i^\pm| ≥ k} = ζ^2 +
   o_{k, \mathbb{P}}(1)`).
3. **Necessary and sufficient almost-local condition (Theorem 1.2 & Remark 1.5)**:
   - Sufficiency: `maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond` (`|\mathscr{C}_{\max}| / n
     →_{\mathbb{P}} ζ`) and `secondSCCSize_prop_tendstoInProb_zero_of_almostLocalGiantCond`
     (`|\mathscr{C}_{(2)}| / n →_{\mathbb{P}} 0`).
   - Necessity: `almostLocalGiantCond_of_maxSCCSize_tendstoInProb` via a diagonal subsequence
     `n_l` along which `n_l^{-2} \mathbb{E}[N_{n_l}^k] ≥ κ / 2` for all `l ≥ k`.
   - Equivalence: `strongGiant_iff_almostLocalGiantCond` and
     `strongGiant_iff_oneWayAlmostLocalGiantCond`.

## Main declarations

- `Papers.«arxiv-2403.02137».maxSCCSize_prop_prob_ge_add_tendsto_zero`
- `Papers.«arxiv-2403.02137».largeClusterSqSum_isLittleOInProbK_sub`
- `Papers.«arxiv-2403.02137».maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond`
- `Papers.«arxiv-2403.02137».secondSCCSize_prop_tendstoInProb_zero_of_almostLocalGiantCond`
- `Papers.«arxiv-2403.02137».almostLocalGiantCond_of_maxSCCSize_tendstoInProb`
- `Papers.«arxiv-2403.02137».strongGiant_iff_almostLocalGiantCond`
- `Papers.«arxiv-2403.02137».strongGiant_iff_oneWayAlmostLocalGiantCond`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `thm: Upper bound strong giant` (lines 315-320, 586-603):
    `maxSCCSize_prop_prob_ge_add_tendsto_zero`.
  - `lem: sum of squares cluster sizes` (lines 614-642):
    `largeClusterSqSum_isLittleOInProbK_sub`.
  - `thm: strong giant is local` (lines 330-342, 644-688):
    `strongGiant_iff_almostLocalGiantCond`, `strongGiant_iff_oneWayAlmostLocalGiantCond`.

## Formalization notes

- In the necessity proof of `thm: strong giant is local` (line 665), the text writes
  `\lim_{l\to\infty}\limsup_{k\to\infty} n_l^{-2} \mathbb{E}[N_{n_l}^k] = \kappa > 0`, whereas
  for any fixed `n_l` we have `N_{n_l}^k = 0` for all `k > n_l`, making the inner `limsup_{k→∞}`
  identically `0`. `almostLocalGiantCond_of_maxSCCSize_tendstoInProb` avoids this slip by
  diagonalization: choosing `n_l > n_{l-1}` with `n_l^{-2}\mathbb{E}[N_{n_l}^l] > κ/2` and using
  antitonicity in `k` yields `n_l^{-2}\mathbb{E}[N_{n_l}^k] > κ/2` for all `l ≥ k`. See
  `README.md#formalization-notes`.
-/

public section

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2403_02137

section UpperBoundAndSquareSum

/-- **Theorem 1.1** (`thm: Upper bound strong giant`): under forward-backward local convergence in
probability of `(G_n)` to `(G, o) \sim \mu`, `\mathbb{P}(|\mathscr{C}_{\max}| / n ≥ \zeta + ε)
→ 0` for every `ε > 0`. -/
theorem maxSCCSize_prop_prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω | survivalProb μ + ε ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_truncSurvivalProb μ) (ε / 2) (half_pos hε)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hzk : truncSurvivalProb μ k < survivalProb μ + ε / 2 := by
    have hk' := hK k (le_max_left K 1)
    rw [Real.dist_eq, abs_lt] at hk'
    linarith [hk'.2]
  have hZprob := (hconv.largeInOutProp_tendstoInProb k).prob_ge_add_tendsto_zero (half_pos hε)
  let N : ℕ := Nat.ceil ((k : ℝ) / (ε / 2)) + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_le_en : (k : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have hceil : (k : ℝ) / (ε / 2) ≤ (n : ℝ) := by
      calc (k : ℝ) / (ε / 2) ≤ (Nat.ceil ((k : ℝ) / (ε / 2)) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀' (half_pos hε)).mp hceil
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hge_half : truncSurvivalProb μ k + ε / 2 ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ) := by
    linarith
  have hk_le_max : k ≤ maxSCCSize (G n ω) := by
    have hnonneg : 0 ≤ truncSurvivalProb μ k := truncSurvivalProb_nonneg μ k
    have hdiv : ε / 2 ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ) := by linarith
    have hmul : (k : ℝ) ≤ (maxSCCSize (G n ω) : ℝ) :=
      hk_le_en.trans ((le_div_iff₀ hn_r).mp hdiv)
    exact_mod_cast hmul
  have hmax_le_Z : maxSCCSize (G n ω) ≤ largeInOutCount (G n ω) k :=
    maxSCCSize_le_largeInOutCount hk1 hk_le_max
  have hdiv_le : (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hmax_le_Z) hn_r.le
  exact hge_half.trans hdiv_le

/-- When `\zeta = 0`, Theorem 1.1 immediately yields `|\mathscr{C}_{\max}| / n →_{\mathbb{P}} 0`.
-/
theorem maxSCCSize_prop_tendstoInProb_zero_of_survivalProb_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : (n : ℕ) → Ω → Digraph (Fin n)} {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hζ : survivalProb μ = 0) :
    TendstoInProb P (fun n ω ↦ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 0) := by
  rw [tendstoInProb_iff_measureReal]
  intro ε hε
  have hup := maxSCCSize_prop_prob_ge_add_tendsto_zero hconv hε
  rw [hζ, zero_add] at hup
  refine hup.congr' (Eventually.of_forall fun n ↦ ?_)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, sub_zero]
  have hnonneg : 0 ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hnonneg]

theorem secondSCCSize_prop_tendstoInProb_zero_of_survivalProb_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : (n : ℕ) → Ω → Digraph (Fin n)} {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hζ : survivalProb μ = 0) :
    TendstoInProb P (fun n ω ↦ (secondSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 0) := by
  refine TendstoInProb.squeeze (Eventually.of_forall fun _ _ ↦ by positivity)
    (Eventually.of_forall fun n ω ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (secondSCCSize_le_maxSCCSize (G n ω))) (Nat.cast_nonneg n))
    (tendstoInProb_const P 0)
    (maxSCCSize_prop_tendstoInProb_zero_of_survivalProb_eq_zero hconv hζ)

private lemma limsup_const_mul_le {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hub : IsBoundedUnder (· ≤ ·) atTop u)
    (hcb : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ c * u n)) :
    limsup (fun n : ℕ ↦ c * u n) atTop ≤ c * limsup u atTop := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (2 * c) := div_pos hε (by linarith)
    have hev := eventually_lt_add_pos_of_limsup_le hub le_rfl hδ
    have hle : limsup (fun n : ℕ ↦ c * u n) atTop ≤ c * limsup u atTop + ε / 2 := by
      refine limsup_le_of_le hcb ?_
      filter_upwards [hev] with n hn
      have hm : c * u n ≤ c * (limsup u atTop + ε / (2 * c)) :=
        mul_le_mul_of_nonneg_left hn.le hc
      have heq : c * (limsup u atTop + ε / (2 * c)) = c * limsup u atTop + ε / 2 := by
        field_simp
      exact hm.trans_eq heq
    linarith

private lemma limsup_add_le_of_bdd {u v : ℕ → ℝ}
    (hu_bdd : IsBoundedUnder (· ≤ ·) atTop u) (hv_bdd : IsBoundedUnder (· ≤ ·) atTop v)
    (huv_cob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ u n + v n)) :
    limsup (fun n : ℕ ↦ u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hevu :=
    eventually_lt_add_pos_of_limsup_le hu_bdd le_rfl (div_pos hε (by norm_num : (0 : ℝ) < 4))
  have hevv :=
    eventually_lt_add_pos_of_limsup_le hv_bdd le_rfl (div_pos hε (by norm_num : (0 : ℝ) < 4))
  have hle : limsup (fun n : ℕ ↦ u n + v n) atTop ≤ limsup u atTop + limsup v atTop + ε / 2 := by
    refine limsup_le_of_le huv_cob ?_
    filter_upwards [hevu, hevv] with n hnu hnv
    linarith
  linarith

/-- Under `AlmostLocalGiantCond P G`, `N_n^k = o_{k, \mathbb{P}}(n^2)` (`eq: okp`, Lemma 3.1). -/
theorem largePairCount_prop_isLittleOInProbK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) (hcond : AlmostLocalGiantCond P G) :
    IsLittleOInProbK P (fun n k ω ↦ (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2)
      (fun _ _ ↦ 1) := by
  rw [isLittleOInProbK_def]
  intro ε hε
  let u : ℕ → ℕ → ℝ := fun k n ↦
    P.real {ω | ε * |(1 : ℝ)| < (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2}
  let a : ℕ → ℕ → ℝ := fun k n ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
  have ha_nonneg : ∀ k n, 0 ≤ a k n := fun k n ↦
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have ha_le : ∀ k n, a k n ≤ 1 := fun k n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · have hint : ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P ≤ (n : ℝ) ^ 2 := by
        calc ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
            ≤ ∫ _ : Ω, (n : ℝ) ^ 2 ∂P := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
              have hle := largePairCount_le_card_sq (G n ω) k
              rw [Fintype.card_fin] at hle
              dsimp only
              exact_mod_cast hle
          _ = (n : ℝ) ^ 2 := by simp
      calc a k n ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
  have hu_le : ∀ k : ℕ, ∀ᶠ n in atTop, u k n ≤ ε⁻¹ * a k n := fun k ↦ by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
    have hInt : Integrable (fun ω ↦ (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2) P := by
      refine Integrable.of_bound
        ((measurable_of_isRandomDigraph (hGm n)
          fun D ↦ (largePairCount D k : ℝ) / (n : ℝ) ^ 2).aestronglyMeasurable)
        1 (Eventually.of_forall fun ω ↦ ?_)
      have hle := largePairCount_le_card_sq (G n ω) k
      rw [Fintype.card_fin] at hle
      have hle_r : (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2 ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast hle)
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
      exact hle_r
    have hmarkov := markov_prob_ge_le (Eventually.of_forall fun ω ↦
      div_nonneg (Nat.cast_nonneg (largePairCount (G n ω) k)) hn_pos.le) hInt hε.le
    have hdiv_int : ∫ ω, (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2 ∂P = a k n := by
      simp only [a, div_eq_inv_mul, integral_const_mul]
    rw [hdiv_int] at hmarkov
    have hprob_le :
        P.real {ω | ε ≤ (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2} ≤ ε⁻¹ * a k n := by
      rw [← mul_le_mul_iff_right₀ hε, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      linarith [hmarkov]
    exact (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
      exact hω.le).trans hprob_le
  have hlim_le : ∀ k, limsup (u k) atTop ≤ ε⁻¹ * limsup (a k) atTop := fun k ↦ by
    have hu_cob : IsCoboundedUnder (· ≤ ·) atTop (u k) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact measureReal_nonneg.trans hn⟩
    have ha_bdd : IsBoundedUnder (· ≤ ·) atTop (a k) := Filter.isBoundedUnder_of ⟨1, ha_le k⟩
    have hca_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ε⁻¹ * a k n) :=
      Filter.isBoundedUnder_of
        ⟨ε⁻¹, fun n ↦ mul_le_of_le_one_right (inv_nonneg.mpr hε.le) (ha_le k n)⟩
    have hca_cob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ε⁻¹ * a k n) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (mul_nonneg (inv_nonneg.mpr hε.le) (ha_nonneg k n)).trans hn⟩
    have h1 : limsup (u k) atTop ≤ limsup (fun n : ℕ ↦ ε⁻¹ * a k n) atTop :=
      limsup_le_limsup (hu_le k) hu_cob hca_bdd
    exact h1.trans (limsup_const_mul_le (inv_nonneg.mpr hε.le) ha_bdd hca_cob)
  have hu_nonneg : ∀ k, 0 ≤ limsup (u k) atTop := fun k ↦
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.isBoundedUnder_of ⟨P.real Set.univ, fun _ ↦ measureReal_mono (Set.subset_univ _)⟩)
  have htop : Tendsto (fun k ↦ ε⁻¹ * limsup (a k) atTop) atTop (𝓝 0) := by
    rw [almostLocalGiantCond_def] at hcond
    simpa using hcond.const_mul ε⁻¹
  have hres : Tendsto (fun k ↦ limsup (u k) atTop) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hu_nonneg hlim_le
  refine hres.congr fun k ↦ congr_arg (fun f : ℕ → ℝ ↦ limsup f atTop) (funext fun n ↦ ?_)
  refine congr_arg P.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq, abs_one, mul_one]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]

/-- **Lemma 3.1** (`lem: sum of squares cluster sizes`): under forward-backward local convergence
in probability and `AlmostLocalGiantCond P G`,
`n^{-2} ∑ |C_i|^2 1_{|C_i^-| ≥ k, |C_i^+| ≥ k} - \zeta^2 = o_{k, \mathbb{P}}(1)`. -/
theorem largeClusterSqSum_isLittleOInProbK_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G) :
    IsLittleOInProbK P
      (fun n k ω ↦ (largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2)
      (fun _ _ ↦ 1) := by
  have hZsq : ∀ k, TendstoInProb P
      (fun n ω ↦ ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2)
      (fun _ ↦ (truncSurvivalProb μ k) ^ 2) := fun k ↦ by
    refine (hconv.largeInOutProp_tendstoInProb k).sq_of_bounded zero_le_one
      (fun n ω ↦ ?_) (fun _ ↦ ?_)
    · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by
          exact_mod_cast (largeInOutCount_le_card (G n ω) k).trans_eq (Fintype.card_fin n))
    · rw [abs_of_nonneg (truncSurvivalProb_nonneg μ k)]
      exact truncSurvivalProb_le_one μ k
  have hζsq :
      TendstoInProb P (fun k _ ↦ (truncSurvivalProb μ k) ^ 2) (fun _ ↦ (survivalProb μ) ^ 2) :=
    tendstoInProb_of_tendsto_const P ((tendsto_truncSurvivalProb μ).pow 2)
  have h1 := isLittleOInProbK_of_tendstoInProb hZsq hζsq
  have h2 := largePairCount_prop_isLittleOInProbK hGm hcond
  rw [isLittleOInProbK_def] at h1 h2 ⊢
  intro ε hε
  have h1_ev := h1 (ε / 2) (half_pos hε)
  have h2_ev := h2 (ε / 2) (half_pos hε)
  let a : ℕ → ℕ → ℝ := fun k n ↦
    P.real {ω | (ε / 2) * |(1 : ℝ)| <
      |((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 - (survivalProb μ) ^ 2|}
  let b : ℕ → ℕ → ℝ := fun k n ↦
    P.real {ω | (ε / 2) * |(1 : ℝ)| < |(largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2|}
  let c : ℕ → ℕ → ℝ := fun k n ↦
    P.real {ω | ε * |(1 : ℝ)| <
      |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2|}
  have hc_le : ∀ k n, c k n ≤ a k n + b k n := fun k n ↦ by
    have hsub : {ω | ε * |(1 : ℝ)| <
        |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2|} ⊆
        {ω | (ε / 2) * |(1 : ℝ)| <
          |((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 - (survivalProb μ) ^ 2|} ∪
        {ω | (ε / 2) * |(1 : ℝ)| < |(largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω
      have hsq : ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 =
          (largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 +
            (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2 := by
        have hnat : ((largeInOutCount (G n ω) k : ℝ) ^ 2) =
            (largeClusterSqSum (G n ω) k : ℝ) + (largePairCount (G n ω) k : ℝ) := by
          exact_mod_cast largeInOutCount_sq_eq (G n ω) k
        rw [div_pow, hnat, add_div]
      have hdiff : (largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2 =
          (((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 - (survivalProb μ) ^ 2) -
            (largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2 := by linarith
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one, not_or, not_lt] at hnot
      have htri : |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2| ≤
          |((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 - (survivalProb μ) ^ 2| +
            |(largePairCount (G n ω) k : ℝ) / (n : ℝ) ^ 2| := by
        rw [hdiff]; exact abs_sub _ _
      linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hlim_le : ∀ k, limsup (c k) atTop ≤ limsup (a k) atTop + limsup (b k) atTop := fun k ↦ by
    have hcob_c : IsCoboundedUnder (· ≤ ·) atTop (c k) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact measureReal_nonneg.trans hn⟩
    have hbdd_a : IsBoundedUnder (· ≤ ·) atTop (a k) :=
      Filter.isBoundedUnder_of ⟨P.real Set.univ, fun _ ↦ measureReal_mono (Set.subset_univ _)⟩
    have hbdd_b : IsBoundedUnder (· ≤ ·) atTop (b k) :=
      Filter.isBoundedUnder_of ⟨P.real Set.univ, fun _ ↦ measureReal_mono (Set.subset_univ _)⟩
    have hbdd_ab : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ a k n + b k n) :=
      Filter.isBoundedUnder_of ⟨2, fun n ↦ by
        have ha1 : a k n ≤ 1 := measureReal_le_one
        have hb1 : b k n ≤ 1 := measureReal_le_one
        linarith⟩
    have hcob_ab : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ a k n + b k n) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (add_nonneg measureReal_nonneg measureReal_nonneg).trans hn⟩
    have hca : limsup (c k) atTop ≤ limsup (fun n : ℕ ↦ a k n + b k n) atTop :=
      limsup_le_limsup (Eventually.of_forall (hc_le k)) hcob_c hbdd_ab
    exact hca.trans (limsup_add_le_of_bdd hbdd_a hbdd_b hcob_ab)
  have hc_nonneg : ∀ k, 0 ≤ limsup (c k) atTop := fun k ↦
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.isBoundedUnder_of ⟨P.real Set.univ, fun _ ↦ measureReal_mono (Set.subset_univ _)⟩)
  have hsum : Tendsto (fun k ↦ limsup (a k) atTop + limsup (b k) atTop) atTop (𝓝 0) := by
    simpa [a, b] using h1_ev.add h2_ev
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hc_nonneg hlim_le

theorem largeClusterSqSum_sub_sq_prob_ge_limsup_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun k ↦ limsup (fun n : ℕ ↦
        P.real {ω | ε ≤ |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2|})
        atTop)
      atTop (𝓝 0) := by
  have h := (isLittleOInProbK_def _ _ _).mp
    (largeClusterSqSum_isLittleOInProbK_sub hGm hconv hcond) (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k ↦ le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.isBoundedUnder_of ⟨P.real Set.univ, fun _ ↦ measureReal_mono (Set.subset_univ _)⟩))
    fun k ↦ ?_
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      P.real {ω | ε ≤ |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2|}) :=
    ⟨0, fun x hx ↦ by
      obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
      exact measureReal_nonneg.trans hn⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      P.real {ω | (ε / 2) * |(1 : ℝ)| <
        |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - (survivalProb μ) ^ 2|}) :=
    Filter.isBoundedUnder_of ⟨P.real Set.univ, fun _ ↦ measureReal_mono (Set.subset_univ _)⟩
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_) hcob hbdd
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  linarith

end UpperBoundAndSquareSum

section StrongGiantEquivalence

/-- **Theorem 1.2 (sufficiency, giant size)** (`thm: strong giant is local`): under
forward-backward local convergence in probability and `AlmostLocalGiantCond P G`,
`|\mathscr{C}_{\max}| / n →_{\mathbb{P}} \zeta`. -/
theorem maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (hcond : AlmostLocalGiantCond P G) :
    TendstoInProb P (fun n ω ↦ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ survivalProb μ) := by
  rcases eq_or_lt_of_le (survivalProb_nonneg μ) with hζ0 | hζpos
  · rw [← hζ0]
    exact maxSCCSize_prop_tendstoInProb_zero_of_survivalProb_eq_zero hconv hζ0.symm
  · set ζ : ℝ := survivalProb μ
    rw [tendstoInProb_iff_measureReal]
    intro ε hε
    have hup := maxSCCSize_prop_prob_ge_add_tendsto_zero hconv hε
    let ε₀ : ℝ := min ε (ζ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hζpos)
    have hε₀_le : ε₀ ≤ ε := min_le_left ε (ζ / 2)
    have hε₀_lt_ζ : ε₀ < ζ := (min_le_right ε (ζ / 2)).trans_lt (half_lt_self hζpos)
    let δ : ℝ := ε₀ * ζ / (2 * (ζ + 1))
    have hδ_pos : 0 < δ := div_pos (mul_pos hε₀_pos hζpos) (by linarith)
    have halg : (ζ - ε₀) * (ζ + δ) < ζ ^ 2 - δ := by
      have hmul : (ζ + 1) * δ = ε₀ * ζ / 2 := by
        simp only [δ]; field_simp
      nlinarith [hε₀_pos, hζpos, hε₀_lt_ζ]
    have hdown : Tendsto
        (fun n : ℕ ↦ P.real {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ ζ - ε₀}) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (tendsto_truncSurvivalProb μ)
        (δ / 2) (half_pos hδ_pos)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
        (largeClusterSqSum_sub_sq_prob_ge_limsup_tendsto hGm hconv hcond hδ_pos)
        (η / 3) (by positivity)
      let k : ℕ := max K₁ K₂
      have hzk : truncSurvivalProb μ k ≤ ζ + δ / 2 := by
        have hk := hK₁ k (le_max_left K₁ K₂)
        rw [Real.dist_eq, abs_lt] at hk
        linarith [hk.2]
      have hlimsup_lt : limsup (fun n : ℕ ↦
          P.real {ω | δ ≤ |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - ζ ^ 2|}) atTop <
          η / 2 := by
        have hk := hK₂ k (le_max_right K₁ K₂)
        rw [Real.dist_eq, sub_zero, abs_lt] at hk
        linarith [hk.2]
      have hev₁ : ∀ᶠ n in atTop, P.real
          {ω | δ ≤ |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - ζ ^ 2|} < η / 2 :=
        eventually_lt_of_limsup_lt hlimsup_lt
          (Filter.isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩)
      have hev₂ : ∀ᶠ n in atTop,
          P.real {ω | δ / 2 ≤ |(largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k|} <
            η / 2 := by
        have ht := tendstoInProb_iff_measureReal.mp (hconv.largeInOutProp_tendstoInProb k)
          (δ / 2) (half_pos hδ_pos)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht (η / 2) (half_pos hη)
        refine eventually_atTop.mpr ⟨N₂, fun n hn ↦ ?_⟩
        have h' := hN₂ n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h'
      have hev_all : ∀ᶠ n in atTop, 1 ≤ n ∧
          P.real {ω | δ ≤ |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - ζ ^ 2|} < η / 2 ∧
          P.real {ω | δ / 2 ≤ |(largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k|} <
            η / 2 :=
        (eventually_ge_atTop 1).and (hev₁.and hev₂)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hn1, h1, h2⟩ := hN n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsub : {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ ζ - ε₀} ⊆
          {ω | δ ≤ |(largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 - ζ ^ 2|} ∪
          {ω | δ / 2 ≤ |(largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k|} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_le] at hω hnot
        have hS_ge : ζ ^ 2 - δ ≤ (largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 := by
          linarith [(abs_lt.mp hnot.1).1]
        have hZ_le : (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) ≤ ζ + δ := by
          linarith [(abs_lt.mp hnot.2).2, hzk]
        have hprod : (largeClusterSqSum (G n ω) k : ℝ) / (n : ℝ) ^ 2 ≤
            ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) *
              ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) := by
          have hnat : (largeClusterSqSum (G n ω) k : ℝ) ≤
              (maxSCCSize (G n ω) : ℝ) * (largeInOutCount (G n ω) k : ℝ) := by
            exact_mod_cast largeClusterSqSum_le_maxSCCSize_mul_largeInOutCount (G n ω) k
          rw [div_mul_div_comm, ← sq]
          exact div_le_div_of_nonneg_right hnat (sq_nonneg _)
        have hZ_nonneg : 0 ≤ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hn_pos.le
        have hmz_le : ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) *
            ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ≤ (ζ - ε₀) * (ζ + δ) :=
          mul_le_mul hω hZ_le hZ_nonneg (by linarith)
        linarith [hS_ge.trans (hprod.trans hmz_le), halg]
      have hprob_lt : P.real {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ ζ - ε₀} < η :=
        ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsum : Tendsto (fun n : ℕ ↦
        P.real {ω | ζ + ε ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)} +
        P.real {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ ζ - ε₀}) atTop (𝓝 0) := by
      simpa using hup.add hdown
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hsub : {ω | ε ≤ |(maxSCCSize (G n ω) : ℝ) / (n : ℝ) - ζ|} ⊆
        {ω | ζ + ε ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)} ∪
        {ω | (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ ζ - ε₀} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases le_abs.mp hω with h1 | h2
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Theorem 1.2 (second-largest SCC)** (`thm: strong giant is local`): under forward-backward
local convergence in probability and `AlmostLocalGiantCond P G`, `|\mathscr{C}_{(2)}| / n
→_{\mathbb{P}} 0`. -/
theorem secondSCCSize_prop_tendstoInProb_zero_of_almostLocalGiantCond {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : (n : ℕ) → Ω → Digraph (Fin n)} (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hcond : AlmostLocalGiantCond P G) :
    TendstoInProb P (fun n ω ↦ (secondSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 0) := by
  have hmax := maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv hcond
  rw [tendstoInProb_iff_measureReal]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_truncSurvivalProb μ) (ε / 3) (by positivity)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hzk : truncSurvivalProb μ k < survivalProb μ + ε / 3 := by
    have hk := hK k (le_max_left K 1)
    rw [Real.dist_eq, abs_lt] at hk
    linarith [hk.2]
  have hZ := tendstoInProb_iff_measureReal.mp (hconv.largeInOutProp_tendstoInProb k)
    (ε / 3) (by positivity)
  have hM := tendstoInProb_iff_measureReal.mp hmax (ε / 3) (by positivity)
  have hsum : Tendsto (fun n : ℕ ↦
      P.real {ω | ε / 3 ≤ |(largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k|} +
      P.real {ω | ε / 3 ≤ |(maxSCCSize (G n ω) : ℝ) / (n : ℝ) - survivalProb μ|}) atTop (𝓝 0) := by
    simpa using hZ.add hM
  let N : ℕ := Nat.ceil ((k : ℝ) / ε) + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_lt : (k : ℝ) < ε * (n : ℝ) := by
    have hceil : (k : ℝ) / ε < (n : ℝ) := by
      calc (k : ℝ) / ε ≤ (Nat.ceil ((k : ℝ) / ε) : ℝ) := Nat.le_ceil _
        _ < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hceil
  have hsub : {ω | ε ≤ |(secondSCCSize (G n ω) : ℝ) / (n : ℝ) - 0|} ⊆
      {ω | ε / 3 ≤ |(largeInOutCount (G n ω) k : ℝ) / (n : ℝ) - truncSurvivalProb μ k|} ∪
      {ω | ε / 3 ≤ |(maxSCCSize (G n ω) : ℝ) / (n : ℝ) - survivalProb μ|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le),
      Set.mem_union, not_or, not_le] at hω hnot
    have hk_le_sec : k ≤ secondSCCSize (G n ω) := by
      have hmul : (k : ℝ) < (secondSCCSize (G n ω) : ℝ) :=
        hk_lt.trans_le ((le_div_iff₀ hn_pos).mp hω)
      exact Nat.le_of_lt (by exact_mod_cast hmul)
    have hle_Z : maxSCCSize (G n ω) + secondSCCSize (G n ω) ≤ largeInOutCount (G n ω) k :=
      maxSCCSize_add_secondSCCSize_le_largeInOutCount hk1 hk_le_sec
    have hle_Z_r : (maxSCCSize (G n ω) : ℝ) / (n : ℝ) +
        (secondSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle_Z) hn_pos.le
    have h1 := (abs_lt.mp hnot.1).2
    have h2 := (abs_lt.mp hnot.2).1
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Theorem 1.2 (necessity)** (`thm: strong giant is local`): under forward-backward local
convergence in probability, convergence `|\mathscr{C}_{\max}| / n →_{\mathbb{P}} \zeta` implies
`AlmostLocalGiantCond P G`. -/
theorem almostLocalGiantCond_of_maxSCCSize_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ)
    (hmax : TendstoInProb P (fun n ω ↦ (maxSCCSize (G n ω) : ℝ) / (n : ℝ))
      (fun _ ↦ survivalProb μ)) :
    AlmostLocalGiantCond P G := by
  let a : ℕ → ℕ → ℝ := fun k n ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
  let L : ℕ → ℝ := fun k ↦ limsup (a k) atTop
  have ha_nonneg : ∀ k n, 0 ≤ a k n := fun k n ↦
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have ha_le : ∀ k n, a k n ≤ 1 := fun k n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · have hint : ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P ≤ (n : ℝ) ^ 2 := by
        calc ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
            ≤ ∫ _ : Ω, (n : ℝ) ^ 2 ∂P := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
              have hle := largePairCount_le_card_sq (G n ω) k
              rw [Fintype.card_fin] at hle
              dsimp only
              exact_mod_cast hle
          _ = (n : ℝ) ^ 2 := by simp
      calc a k n ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
  have ha_anti : ∀ n k₁ k₂, k₁ ≤ k₂ → a k₂ n ≤ a k₁ n := fun n k₁ k₂ hk ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    have hInt : ∀ k, Integrable (fun ω ↦ (largePairCount (G n ω) k : ℝ)) P := fun k ↦ by
      refine Integrable.of_bound
        (measurable_of_isRandomDigraph (hGm n)
          fun D ↦ (largePairCount D k : ℝ)).aestronglyMeasurable
        ((n : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
      have hle := (largePairCount_le_card_sq (G n ω) k).trans_eq (by rw [Fintype.card_fin])
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle
    exact integral_mono (hInt k₂) (hInt k₁) fun ω ↦ by
      exact_mod_cast largePairCount_anti (G n ω) hk
  have hL_anti : Antitone L := fun k₁ k₂ hk ↦ by
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (a k₂) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (ha_nonneg k₂ n).trans hn⟩
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (a k₁) := Filter.isBoundedUnder_of ⟨1, ha_le k₁⟩
    exact limsup_le_limsup (Eventually.of_forall fun n ↦ ha_anti n k₁ k₂ hk) hcob hbdd
  have hL_nonneg : ∀ k, 0 ≤ L k := fun k ↦
    le_limsup_of_frequently_le (Frequently.of_forall (ha_nonneg k))
      (Filter.isBoundedUnder_of ⟨1, ha_le k⟩)
  let κ : ℝ := ⨅ k, L k
  have hL_tend : Tendsto L atTop (𝓝 κ) :=
    tendsto_atTop_ciInf hL_anti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ hL_nonneg k⟩
  have hκ_nonneg : 0 ≤ κ := le_ciInf hL_nonneg
  by_contra hnot
  have hκ_ne : κ ≠ 0 := fun h0 ↦ hnot (by
    rw [almostLocalGiantCond_def]
    simpa [L, a, h0] using hL_tend)
  have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nonneg hκ_ne.symm
  have hκ_le : ∀ k, κ ≤ L k := fun k ↦ ciInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ hL_nonneg j⟩ k
  have hstep : ∀ (l N : ℕ), ∃ n ≥ N, κ / 2 < a l n := fun l N ↦ by
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (a l) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (ha_nonneg l n).trans hn⟩
    have hlt : κ / 2 < L l := lt_of_lt_of_le (half_lt_self hκ_pos) (hκ_le l)
    have hfreq := Filter.frequently_lt_of_lt_limsup hcob hlt
    exact (Filter.frequently_atTop.mp hfreq) N
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 1))
    (fun l prev ↦ Classical.choose (hstep (l + 1) (prev + 1)))
  have hstep_gt : ∀ l, l + 1 ≤ step l ∧ κ / 2 < a l (step l) := by
    intro l
    induction l with
    | zero =>
      exact Classical.choose_spec (hstep 0 1)
    | succ l ih =>
      have hdef : step (l + 1) = Classical.choose (hstep (l + 1) (step l + 1)) := rfl
      have hsp := Classical.choose_spec (hstep (l + 1) (step l + 1))
      rw [hdef]
      exact ⟨by omega, hsp.2⟩
  have hstep_strict : StrictMono step := strictMono_nat_of_lt_succ fun l ↦
    (Classical.choose_spec (hstep (l + 1) (step l + 1))).1
  have hstep_tend : Tendsto step atTop atTop := hstep_strict.tendsto_atTop
  let m_int : ℕ → ℝ := fun n ↦ ∫ ω, ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2 ∂P
  let z_int : ℕ → ℕ → ℝ := fun k n ↦ ∫ ω, ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 ∂P
  have hmax_sq : Tendsto (fun l ↦ m_int (step l)) atTop (𝓝 ((survivalProb μ) ^ 2)) := by
    have hsq : TendstoInProb P
        (fun n ω ↦ ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2) (fun _ ↦ (survivalProb μ) ^ 2) := by
      refine hmax.sq_of_bounded zero_le_one (fun n ω ↦ ?_) (fun _ ↦ ?_)
      · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by
            exact_mod_cast (maxSCCSize_le_card (G n ω)).trans_eq (Fintype.card_fin n))
      · rw [abs_of_nonneg (survivalProb_nonneg μ)]
        exact survivalProb_le_one μ
    have hint : Tendsto m_int atTop (𝓝 (∫ _ : Ω, (survivalProb μ) ^ 2 ∂P)) := by
      refine integral_tendsto_of_tendstoInProb zero_le_one (fun n ↦ ?_)
        aestronglyMeasurable_const (fun n ↦ Eventually.of_forall fun ω ↦ ?_) hsq
      · exact (measurable_of_isRandomDigraph (hGm n)
          fun D ↦ ((maxSCCSize D : ℝ) / (n : ℝ)) ^ 2).aestronglyMeasurable
      · rw [abs_of_nonneg (sq_nonneg _)]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hle1 : (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ 1 :=
            (div_le_one (Nat.cast_pos.mpr hn)).mpr (by
              exact_mod_cast (maxSCCSize_le_card (G n ω)).trans_eq (Fintype.card_fin n))
          have hnn : 0 ≤ (maxSCCSize (G n ω) : ℝ) / (n : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at hint
    exact hint.comp hstep_tend
  have hk_bound : ∀ k : ℕ, (survivalProb μ) ^ 2 ≤ (truncSurvivalProb μ k) ^ 2 - κ / 2 := by
    intro k
    have hZsq : Tendsto (fun l ↦ z_int k (step l)) atTop (𝓝 ((truncSurvivalProb μ k) ^ 2)) := by
      have hsq : TendstoInProb P
          (fun n ω ↦ ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2)
          (fun _ ↦ (truncSurvivalProb μ k) ^ 2) := by
        refine (hconv.largeInOutProp_tendstoInProb k).sq_of_bounded zero_le_one
          (fun n ω ↦ ?_) (fun _ ↦ ?_)
        · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by
              exact_mod_cast (largeInOutCount_le_card (G n ω) k).trans_eq (Fintype.card_fin n))
        · rw [abs_of_nonneg (truncSurvivalProb_nonneg μ k)]
          exact truncSurvivalProb_le_one μ k
      have hint : Tendsto (z_int k) atTop (𝓝 (∫ _ : Ω, (truncSurvivalProb μ k) ^ 2 ∂P)) := by
        refine integral_tendsto_of_tendstoInProb zero_le_one (fun n ↦ ?_)
          aestronglyMeasurable_const (fun n ↦ Eventually.of_forall fun ω ↦ ?_) hsq
        · exact (measurable_of_isRandomDigraph (hGm n)
            fun D ↦ ((largeInOutCount D k : ℝ) / (n : ℝ)) ^ 2).aestronglyMeasurable
        · rw [abs_of_nonneg (sq_nonneg _)]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have hle1 : (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr hn)).mpr (by
                exact_mod_cast (largeInOutCount_le_card (G n ω) k).trans_eq (Fintype.card_fin n))
            have hnn : 0 ≤ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) :=
              div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at hint
      exact hint.comp hstep_tend
    let k_tail : ℕ → ℝ := fun n ↦ ((k : ℝ) / (n : ℝ)) ^ 2
    have hk_tail : Tendsto (fun l ↦ k_tail (step l)) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [k_tail, Function.comp_def] using (hdiv0.pow 2).comp hstep_tend
    have hrhs_tend : Tendsto (fun l ↦ z_int k (step l) - κ / 2 + k_tail (step l))
        atTop (𝓝 ((truncSurvivalProb μ k) ^ 2 - κ / 2)) := by
      simpa using (hZsq.sub_const (κ / 2)).add hk_tail
    have hstep_ineq : ∀ n : ℕ, 1 ≤ n → κ / 2 < a k n →
        m_int n ≤ z_int k n - κ / 2 + k_tail n := by
      intro n hn1 ha_big
      dsimp only [m_int, z_int, k_tail]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hIntM : Integrable (fun ω ↦ ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2) P := by
        refine Integrable.of_bound
          (measurable_of_isRandomDigraph (hGm n)
            fun D ↦ ((maxSCCSize D : ℝ) / (n : ℝ)) ^ 2).aestronglyMeasurable
          1 (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle1 : (maxSCCSize (G n ω) : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by
            exact_mod_cast (maxSCCSize_le_card (G n ω)).trans_eq (Fintype.card_fin n))
        nlinarith [div_nonneg (Nat.cast_nonneg (maxSCCSize (G n ω))) hn_pos.le]
      have hIntZ : Integrable (fun ω ↦ ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2) P := by
        refine Integrable.of_bound
          (measurable_of_isRandomDigraph (hGm n)
            fun D ↦ ((largeInOutCount D k : ℝ) / (n : ℝ)) ^ 2).aestronglyMeasurable
          1 (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle1 : (largeInOutCount (G n ω) k : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by
            exact_mod_cast (largeInOutCount_le_card (G n ω) k).trans_eq (Fintype.card_fin n))
        nlinarith [div_nonneg (Nat.cast_nonneg (largeInOutCount (G n ω) k)) hn_pos.le]
      have hIntN : Integrable (fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ)) P := by
        refine Integrable.of_bound
          (measurable_of_isRandomDigraph (hGm n)
            fun D ↦ ((n : ℝ) ^ 2)⁻¹ * (largePairCount D k : ℝ)).aestronglyMeasurable
          1 (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Nat.cast_nonneg _))]
        have hle1 : (largePairCount (G n ω) k : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast (largePairCount_le_card_sq (G n ω) k).trans_eq (by rw [Fintype.card_fin])
        calc ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ)
            ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (sq_nonneg _))
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hn_pos.ne')
      have hpt : ∀ ω, ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2 ≤
          ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 -
            ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 := by
        intro ω
        have h1 : (maxSCCSize (G n ω)) ^ 2 ≤ largeClusterSqSum (G n ω) k + k ^ 2 :=
          maxSCCSize_sq_le_largeClusterSqSum_add_sq (G n ω) k
        have h2 : (largeInOutCount (G n ω) k) ^ 2 =
            largeClusterSqSum (G n ω) k + largePairCount (G n ω) k :=
          largeInOutCount_sq_eq (G n ω) k
        have hnat : (maxSCCSize (G n ω) : ℝ) ^ 2 + (largePairCount (G n ω) k : ℝ) ≤
            (largeInOutCount (G n ω) k : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
          exact_mod_cast (show (maxSCCSize (G n ω)) ^ 2 + largePairCount (G n ω) k ≤
              (largeInOutCount (G n ω) k) ^ 2 + k ^ 2 by omega)
        have hdiv : ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2 +
            ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ) ≤
            ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 + ((k : ℝ) / (n : ℝ)) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hnat (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
          calc ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2 +
                ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ)
              = ((n : ℝ) ^ 2)⁻¹ *
                  ((maxSCCSize (G n ω) : ℝ) ^ 2 + (largePairCount (G n ω) k : ℝ)) := by ring
            _ ≤ ((n : ℝ) ^ 2)⁻¹ *
                  ((largeInOutCount (G n ω) k : ℝ) ^ 2 + (k : ℝ) ^ 2) := hmul
            _ = ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 +
                  ((k : ℝ) / (n : ℝ)) ^ 2 := by ring
        linarith
      have hInt_rhs : Integrable (fun ω ↦
          ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 -
            ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2) P :=
        (hIntZ.sub hIntN).add (integrable_const _)
      have hint_le : ∫ ω, ((maxSCCSize (G n ω) : ℝ) / (n : ℝ)) ^ 2 ∂P ≤
          (∫ ω, ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2 ∂P) - a k n +
            ((k : ℝ) / (n : ℝ)) ^ 2 := by
        let f₁ : Ω → ℝ := fun ω ↦ ((largeInOutCount (G n ω) k : ℝ) / (n : ℝ)) ^ 2
        let f₂ : Ω → ℝ := fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (largePairCount (G n ω) k : ℝ)
        let f₃ : Ω → ℝ := fun _ ↦ ((k : ℝ) / (n : ℝ)) ^ 2
        have hm := integral_mono hIntM hInt_rhs hpt
        have heq : ∫ ω, (f₁ ω - f₂ ω + f₃ ω) ∂P =
            (∫ ω, f₁ ω ∂P) - a k n + ((k : ℝ) / (n : ℝ)) ^ 2 := by
          have hadd := integral_add (f := fun ω ↦ f₁ ω - f₂ ω) (g := f₃)
            (hIntZ.sub hIntN) (integrable_const _)
          have hsub := integral_sub (f := f₁) (g := f₂) hIntZ hIntN
          have hconst : ∫ ω, f₃ ω ∂P = ((k : ℝ) / (n : ℝ)) ^ 2 := by simp [f₃]
          have hmulN : ∫ ω, f₂ ω ∂P = a k n := integral_const_mul (((n : ℝ) ^ 2)⁻¹) _
          calc ∫ ω, (f₁ ω - f₂ ω + f₃ ω) ∂P
              = ∫ ω, (f₁ ω - f₂ ω) ∂P + ∫ ω, f₃ ω ∂P := hadd
            _ = (∫ ω, f₁ ω ∂P - ∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P := by rw [hsub]
            _ = (∫ ω, f₁ ω ∂P) - a k n + ((k : ℝ) / (n : ℝ)) ^ 2 := by rw [hconst, hmulN]
        exact hm.trans_eq heq
      linarith
    have hle_ev : ∀ᶠ l in atTop,
        m_int (step l) ≤ z_int k (step l) - κ / 2 + k_tail (step l) :=
      eventually_atTop.mpr ⟨k, fun l hl ↦ hstep_ineq (step l)
        (le_trans (Nat.le_add_left 1 l) (hstep_gt l).1)
        (lt_of_lt_of_le (hstep_gt l).2 (ha_anti (step l) k l hl))⟩
    exact le_of_tendsto_of_tendsto hmax_sq hrhs_tend hle_ev
  have hk_lim : Tendsto (fun k ↦ (truncSurvivalProb μ k) ^ 2 - κ / 2) atTop
      (𝓝 ((survivalProb μ) ^ 2 - κ / 2)) :=
    ((tendsto_truncSurvivalProb μ).pow 2).sub_const (κ / 2)
  have hcontra : (survivalProb μ) ^ 2 ≤ (survivalProb μ) ^ 2 - κ / 2 :=
    ge_of_tendsto hk_lim (Eventually.of_forall hk_bound)
  linarith

/-- **Theorem 1.2** (`thm: strong giant is local`): under forward-backward local convergence in
probability, `|\mathscr{C}_{\max}| / n →_{\mathbb{P}} \zeta` and `|\mathscr{C}_{(2)}| / n
→_{\mathbb{P}} 0` hold if and only if `AlmostLocalGiantCond P G`. -/
theorem strongGiant_iff_almostLocalGiantCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) :
    (TendstoInProb P (fun n ω ↦ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ survivalProb μ) ∧
      TendstoInProb P (fun n ω ↦ (secondSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 0)) ↔
      AlmostLocalGiantCond P G := by
  refine ⟨fun h ↦ almostLocalGiantCond_of_maxSCCSize_tendstoInProb hGm hconv h.1, fun h ↦ ?_⟩
  exact ⟨maxSCCSize_prop_tendstoInProb_of_almostLocalGiantCond hGm hconv h,
    secondSCCSize_prop_tendstoInProb_zero_of_almostLocalGiantCond hGm hconv h⟩

/-- **Theorem 1.2 & Remark 1.5**: equivalent characterization in terms of the one-way pair-count
condition `OneWayAlmostLocalGiantCond P G` (`N_n^k(2)`). -/
theorem strongGiant_iff_oneWayAlmostLocalGiantCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) :
    (TendstoInProb P (fun n ω ↦ (maxSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ survivalProb μ) ∧
      TendstoInProb P (fun n ω ↦ (secondSCCSize (G n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 0)) ↔
      OneWayAlmostLocalGiantCond P G :=
  (strongGiant_iff_almostLocalGiantCond hGm hconv).trans
    (@almostLocalGiantCond_iff_oneWay Ω _ P _ G hGm)

end StrongGiantEquivalence

end Papers.arxiv_2403_02137
