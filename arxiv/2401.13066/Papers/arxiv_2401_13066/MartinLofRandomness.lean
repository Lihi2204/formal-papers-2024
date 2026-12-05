module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13066.Defs
public import Papers.arxiv_2401_13066.WeightedTestPredictors

import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2401_13066.Predictors

/-!
# Section 3 (Part II): Quasipredictability, Martin-Löf Randomness, and Theorems 5–7

Formalizes all main results of Section 3 (before Lemma 1 / Theorem 8) of Lenhart K. Schubert,
*Predictability and Randomness* (`arXiv:2401.13066v1`):

- **Theorem 5** (Levin; `isMLRandomRel_iff_isOptimalFor`): for any recursive sequential
  probability distribution `p` and infinite binary sequence `z`, `z` is Martin-Löf random
  relative to `p` iff `p` is optimal for `z`.
- **Corollary 1** (`isMLRandom_iff_not_isQuasipredictable`): `z` is Martin-Löf random iff `z` is
  not quasipredictable.
- **Universal Martin-Löf sequential test** (`IsUniversalMLSeqTest`,
  `isUniversalMLSeqTest_universalWordTest`, `exists_universalMLSeqTest`): characterization and
  existence of a Martin-Löf sequential test `U` dominating every Martin-Löf sequential test `V`
  up to an additive constant (`m_V(x) ≤ m_U(x) + a`).
- **Corollary 2** (`universalPredictor_of_isUniversalMLSeqTest`, `exists_universalPredictor`): for
  any universal Martin-Löf sequential test `U`,
  `p(x) = lim_{n → ∞} 2⁻ⁿ ∑_{y ⊒ x, |y| = n} m_U(y)` defines a universal incrementable predictor
  (`rp'(z) = ∞ → rp(z) = ∞` for every `z` and every incrementable predictor `p'`), and hence such
  universal predictors exist.
- **Corollary 3** (`IsUniversalPredictor.pos`): every universal predictor `p` satisfies `0 < p x`
  for all `x : List Bool`.
- **Theorem 6** (`not_exists_recursive_universalPredictor`): there is no recursive universal
  predictor.
- **Corollary of Theorem 6** (`not_exists_incrementable_universal_seqDist`): there is no
  incrementable universal sequential probability distribution.
- **Theorem 7** (`exists_additive_near_optimal_predictor`): for
  `f(m) = 2ᵐ / ((m + 2) log₂²(m + 5))` (satisfying `f(m) > 0` and
  `log₂ f(m) = m - log₂(m + 2) - 2 log₂ log₂(m + 5)`) and any universal Martin-Löf sequential
  test `U`, `p(x) = lim_{n → ∞} 2⁻ⁿ ∑_{y ⊒ x, |y| = n} f(m_U(y))` is an additive incrementable
  predictor such that `rp'(x) - rp(x) < c * log₂ rp'(x)` for all `x` with sufficiently large
  `rp'(x)` whenever `p'` is incrementable and `c > 1`.

## Source correspondence

- `main.tex`:
  - Theorem 5 (`main.tex:781-856`)
  - Corollary 1 (`main.tex:879-883`)
  - Corollary 2 (`main.tex:891-897`)
  - Corollary 3 (`main.tex:900-909`)
  - Theorem 6 (`main.tex:916-947`)
  - Corollary of Theorem 6 (`main.tex:950-957`)
  - Theorem 7 (`main.tex:977-1017`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology

/-! ### Theorem 5: Levin's Equivalence (`main.tex:781-856`) -/

/-- **Theorem 5** (Levin; `main.tex:781-856`): For any recursive sequential probability
distribution `p` and any infinite binary sequence `z`, `z` is Martin-Löf random relative to `p`
iff `p` is optimal for `z`. -/
theorem isMLRandomRel_iff_isOptimalFor {p : List Bool → ℝ} (hp : IsRecursiveSeqDist p)
    (z : ℕ → Bool) : IsMLRandomRel p z ↔ IsOptimalFor p z := by
  obtain ⟨hp_dist, hp_rec⟩ := isRecursiveSeqDist_iff.mp hp
  have hp_pred := hp_dist.isPredictor
  have hp_inc : IsIncrementablePredictor p :=
    isIncrementablePredictor_iff.mpr ⟨hp_pred, isIncrementable_of_isRecursiveRealFn hp_pred hp_rec⟩
  have hpos_of_ml : IsMLRandomRel p z → ∀ n : ℕ, 0 < p (Computability.prefixWord z n) := by
    intro hML n₀; by_contra hle
    have h0 : p (Computability.prefixWord z n₀) = 0 :=
      le_antisymm (not_lt.mp hle) (hp_pred.nonneg _)
    let W : Set (List Bool × ℕ) :=
      {xm : List Bool × ℕ | Computability.prefixWord z n₀ <+: xm.1 ∧ xm.2 ≤ xm.1.length}
    have hW : IsMLSeqTestFor p W := by
      refine isMLSeqTestFor_iff.mpr ⟨?_, fun _ _ ⟨h, hm⟩ ↦ ⟨h, Nat.le_of_succ_le hm⟩, ?_,
        fun x w _ ⟨h, hm⟩ ↦ ⟨h.trans (List.prefix_append x w), hm.trans (by simp)⟩⟩
      · exact ((List.primrecRel_isPrefix.comp (Primrec.const _) Primrec.fst).and
          (Primrec.nat_le.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))).computablePred
          |>.to_re
      · intro m n
        have hzero : ∀ y : {x : List Bool // x.length = n ∧ (x, m) ∈ W}, p y.1 = 0 := fun y ↦
          le_antisymm ((hp_pred.mono_prefix y.2.2.1).trans h0.le) (hp_pred.nonneg _)
        simp [hzero]
    have htend :
        Tendsto (fun n : ℕ ↦ criticalLevel W (Computability.prefixWord z n)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun M ↦ ⟨max n₀ M, fun n hn ↦ ?_⟩
      have hset : {m : ℕ | (Computability.prefixWord z n, m) ∈ W} = Set.Iic n := by
        ext m; simp only [W, Set.mem_ofPred_eq, Set.mem_Iic, Computability.length_prefixWord]
        refine ⟨fun h ↦ h.2, fun hm ↦ ⟨?_, hm⟩⟩
        rw [← Computability.take_prefixWord z ((le_max_left n₀ M).trans hn)]
        exact List.take_prefix n₀ _
      rw [criticalLevel_def, hset, csSup_Iic]; exact (le_max_right n₀ M).trans hn
    exact isMLRandomRel_iff.mp hML W hW htend
  refine ⟨fun hML ↦ ?_, fun hopt ↦ ?_⟩
  · by_contra hnot; rw [isOptimalFor_iff, not_and] at hnot
    have hex := hnot hp_inc; push Not at hex; obtain ⟨p', hp', hunb⟩ := hex
    let V : Set (List Bool × ℕ) :=
      {xm : List Bool × ℕ | ∃ y : List Bool, y <+: xm.1 ∧ (2 : ℝ) ^ xm.2 * p y < p' y}
    have hV : IsMLSeqTestFor p V := mlSeqTestFor_of_predictor_ratio hp hp'
    have hpos := hpos_of_ml hML
    have hmono : Monotone (fun n : ℕ ↦ criticalLevel V (Computability.prefixWord z n)) :=
      monotone_nat_of_le_succ fun n ↦ criticalLevel_mono_of_pos hp_pred hV
        (by rw [← Computability.take_prefixWord z (Nat.le_succ n)]; exact List.take_prefix n _)
        (hpos (n + 1))
    have htend :
        Tendsto (fun n : ℕ ↦ criticalLevel V (Computability.prefixWord z n)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun M ↦ ?_; obtain ⟨n, hn⟩ := hunb (M : ℝ)
      refine ⟨n, fun k hk ↦ le_trans ?_ (hmono hk)⟩
      have hmem : (Computability.prefixWord z n, M) ∈ V := by
        refine ⟨Computability.prefixWord z n, List.prefix_refl _, ?_⟩
        by_cases hp'0 : 0 < p' (Computability.prefixWord z n)
        · rw [wordRedundancyEReal_eq_coe_of_pos hp'0,
            wordRedundancyEReal_eq_coe_of_pos (hpos n)] at hn
          simp only [← EReal.coe_add, EReal.coe_lt_coe_iff] at hn
          have hlog : (M : ℝ) < Real.logb 2 (p' (Computability.prefixWord z n)) -
              Real.logb 2 (p (Computability.prefixWord z n)) := by linarith
          rwa [← Real.logb_div hp'0.ne' (hpos n).ne',
            Real.lt_logb_iff_rpow_lt one_lt_two (div_pos hp'0 (hpos n)),
            Real.rpow_natCast, lt_div_iff₀ (hpos n)] at hlog
        · have h0 : p' (Computability.prefixWord z n) ≤ 0 := not_lt.mp hp'0
          rw [wordRedundancyEReal_def (p := p'),
            ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hn
          exact absurd bot_le hn.not_ge
      dsimp only; rw [criticalLevel_def]
      exact le_csSup (mlSeqTestFor_bddAbove hp_pred hV (hpos n)) hmem
    exact isMLRandomRel_iff.mp hML V hV htend
  · by_cases hpos : ∀ n : ℕ, 0 < p (Computability.prefixWord z n)
    · rw [isMLRandomRel_iff]; intro V hV htend
      obtain ⟨hp'_add, hp'_inc, hge_all⟩ := weightedTestPredictor_nat_props hp hV
      let p' := weightedTestPredictor p V (fun m : ℕ ↦ (m : ℝ))
      obtain ⟨c, hc⟩ := (isOptimalFor_iff.mp hopt).2 p'
        (isIncrementablePredictor_iff.mpr ⟨(isAdditivePredictor_iff.mp hp'_add).1, hp'_inc⟩)
      obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ c + 1)
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend K; let n := max N 1
      have hcrit : (2 : ℝ) ^ c < (criticalLevel V (Computability.prefixWord z n) : ℝ) := by
        have h1 : (K : ℝ) ≤ (criticalLevel V (Computability.prefixWord z n) : ℝ) :=
          Nat.cast_le.mpr (hN n (le_max_left _ _))
        linarith
      have hge := hge_all (Computability.prefixWord z n)
      have hp'_pos : 0 < p' (Computability.prefixWord z n) :=
        lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos zero_lt_two c) (hpos n))
          ((mul_le_mul_of_nonneg_right hcrit.le (hpos n).le).trans hge)
      have hcn := hc n
      simp only [wordRedundancyEReal_eq_coe_of_pos hp'_pos,
        wordRedundancyEReal_eq_coe_of_pos (hpos n),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hcn
      have hlog : Real.logb 2 (p' (Computability.prefixWord z n)) -
          Real.logb 2 (p (Computability.prefixWord z n)) ≤ c := by linarith
      rw [← Real.logb_div hp'_pos.ne' (hpos n).ne',
        Real.logb_le_iff_le_rpow one_lt_two (div_pos hp'_pos (hpos n)),
        div_le_iff₀ (hpos n)] at hlog
      have hlt_mul := mul_lt_mul_of_pos_right hcrit (hpos n); linarith
    · push Not at hpos; obtain ⟨n₀, hn₀⟩ := hpos
      obtain ⟨_, hc⟩ := (isOptimalFor_iff.mp hopt).2 uniformDistribution incPred_uniform
      have hcn := hc n₀
      rw [wordRedundancyEReal_uniform, wordRedundancyEReal_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hn₀ h), EReal.bot_add] at hcn
      exact absurd hcn (by simp)

/-! ### Corollaries 1, 2, and 3 of Theorem 5 (`main.tex:879-909`) -/

/-- **Corollary 1** (`main.tex:879-883`): An infinite binary sequence `z` is Martin-Löf random iff
it is not quasipredictable. -/
theorem isMLRandom_iff_not_isQuasipredictable (z : ℕ → Bool) :
    IsMLRandom z ↔ ¬ IsQuasipredictable z := by
  rw [isMLRandom_iff, isMLRandomRel_iff_isOptimalFor recSeqDist_uniform z, isOptimalFor_iff,
    isQuasipredictable_iff, not_exists]
  simp only [incPred_uniform, true_and, wordRedundancyEReal_uniform, zero_add, not_and]
  refine ⟨fun h p' hp' htop ↦ ?_, fun h p' hp' ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h p' hp'
    have hsup : seqRedundancy p' z ≤ (c : EReal) := by
      rw [seqRedundancy_def]; exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hc)
    rw [htop] at hsup; exact absurd hsup (by simp)
  · have hlt : seqRedundancy p' z < ⊤ := lt_top_iff_ne_top.mpr (h p' hp')
    have hle_c : ∃ c : ℝ, seqRedundancy p' z < (c : EReal) := by
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ seqRedundancy p' z) with hbot | hbot
      · exact ⟨0, hbot ▸ EReal.bot_lt_coe 0⟩
      · obtain ⟨c, hc, _⟩ := EReal.exists_between_coe_real hlt; exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hle_c; rw [seqRedundancy_def] at hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc)
    refine ⟨max c (N : ℝ), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).le.trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    · push Not at hn
      refine (wordRedundancyEReal_le_length (isIncrementablePredictor_iff.mp hp').1
        (Computability.prefixWord z n)).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [Computability.length_prefixWord]; exact (Nat.cast_le.mpr hn.le).trans (le_max_right _ _)

/-- A Martin-Löf sequential test `U` is universal iff every Martin-Löf sequential test `V`
satisfies `m_V(x) ≤ m_U(x) + a` for some constant `a : ℕ` (Martin-Löf 1966). -/
def IsUniversalMLSeqTest (U : Set (List Bool × ℕ)) : Prop :=
  IsMLSeqTest U ∧
    ∀ V : Set (List Bool × ℕ), IsMLSeqTest V →
      ∃ a : ℕ, ∀ x : List Bool, criticalLevel V x ≤ criticalLevel U x + a

lemma isUniversalMLSeqTest_def (U : Set (List Bool × ℕ)) :
    IsUniversalMLSeqTest U = (IsMLSeqTest U ∧
      ∀ V : Set (List Bool × ℕ), IsMLSeqTest V →
        ∃ a : ℕ, ∀ x : List Bool, criticalLevel V x ≤ criticalLevel U x + a) := by rfl

lemma isUniversalMLSeqTest_iff {U : Set (List Bool × ℕ)} :
    IsUniversalMLSeqTest U ↔ IsMLSeqTest U ∧
      ∀ V : Set (List Bool × ℕ), IsMLSeqTest V →
        ∃ a : ℕ, ∀ x : List Bool, criticalLevel V x ≤ criticalLevel U x + a := by rfl

/-- `universalWordTest` is a universal Martin-Löf sequential test. -/
lemma isUniversalMLSeqTest_universalWordTest : IsUniversalMLSeqTest universalWordTest := by
  refine isUniversalMLSeqTest_iff.mpr ⟨isMLSeqTest_universalWordTest, fun V hV ↦ ?_⟩
  obtain ⟨a, ha⟩ := universalWordTest_dominates hV
  have hV_for : IsMLSeqTestFor uniformDistribution V := isMLSeqTest_iff.mp hV
  have hU_for : IsMLSeqTestFor uniformDistribution universalWordTest :=
    isMLSeqTest_iff.mp isMLSeqTest_universalWordTest
  refine ⟨a, fun x ↦ ?_⟩
  by_cases hle : criticalLevel V x ≤ a
  · exact hle.trans (Nat.le_add_left a _)
  · push Not at hle
    have hmemV : (x, criticalLevel V x) ∈ V :=
      mem_of_le_criticalLevel isSeqDistribution_uniformDistribution.isPredictor hV_for
        (by simp) (by omega) le_rfl
    have hmemU : (x, criticalLevel V x - a) ∈ universalWordTest :=
      ha x (criticalLevel V x - a) (by rwa [Nat.sub_add_cancel hle.le])
    have hsub : criticalLevel V x - a ≤ criticalLevel universalWordTest x := by
      rw [criticalLevel_def universalWordTest x]
      exact le_csSup
        (mlSeqTestFor_bddAbove isSeqDistribution_uniformDistribution.isPredictor hU_for (by simp))
        hmemU
    omega

/-- Existence of a universal Martin-Löf sequential test (Martin-Löf 1966). -/
theorem exists_universalMLSeqTest : ∃ U : Set (List Bool × ℕ), IsUniversalMLSeqTest U :=
  ⟨universalWordTest, isUniversalMLSeqTest_universalWordTest⟩

/-- Explicit construction for **Corollary 2** (`main.tex:891-897`): For any universal Martin-Löf
sequential test `U`, `p(x) = lim_{n → ∞} 2⁻ⁿ ∑_{y ⊒ x, |y| = n} m_U(y)` is a universal
incrementable predictor. -/
theorem universalPredictor_of_isUniversalMLSeqTest {U : Set (List Bool × ℕ)}
    (hU : IsUniversalMLSeqTest U) :
    IsUniversalPredictor (weightedTestPredictor uniformDistribution U (fun m : ℕ ↦ (m : ℝ))) ∧
      ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n *
        ∑ y ∈ (Computability.stringsOfLength n).filter (fun y ↦ x <+: y),
          (criticalLevel U y : ℝ))
        atTop (𝓝 (weightedTestPredictor uniformDistribution U (fun m : ℕ ↦ (m : ℝ)) x)) := by
  obtain ⟨hU_ml, hU_dom⟩ := isUniversalMLSeqTest_iff.mp hU
  have hU_for : IsMLSeqTestFor uniformDistribution U := isMLSeqTest_iff.mp hU_ml
  obtain ⟨hp_add, hp_inc, hge_all⟩ := weightedTestPredictor_nat_props recSeqDist_uniform hU_for
  let p := weightedTestPredictor uniformDistribution U (fun m : ℕ ↦ (m : ℝ))
  refine ⟨isUniversalPredictor_iff.mpr
    ⟨isIncrementablePredictor_iff.mpr ⟨(isAdditivePredictor_iff.mp hp_add).1, hp_inc⟩, ?_⟩, ?_⟩
  · intro z p' hp' hrp'
    have hnot_ml : ¬ IsMLRandom z := by
      rw [isMLRandom_iff_not_isQuasipredictable, not_not]
      exact isQuasipredictable_iff.mpr ⟨p', hp', hrp'⟩
    rw [isMLRandom_iff, isMLRandomRel_iff, not_forall] at hnot_ml
    obtain ⟨V, hV_not⟩ := hnot_ml; rw [not_imp, not_not] at hV_not; obtain ⟨hV, htendV⟩ := hV_not
    obtain ⟨a, ha⟩ := hU_dom V (isMLSeqTest_iff.mpr hV)
    have htendU :
        Tendsto (fun n : ℕ ↦ criticalLevel U (Computability.prefixWord z n)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun M ↦ ?_
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htendV (M + a)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdom := ha (Computability.prefixWord z n)
      have hMn := hN n hn
      omega
    rw [seqRedundancy_def]; refine limsup_eq_top_of_forall_coe fun r ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ r + 1)
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htendU K; refine ⟨N, fun n hn ↦ ?_⟩
    have hcrit : (2 : ℝ) ^ r < (criticalLevel U (Computability.prefixWord z n) : ℝ) := by
      have h1 : (K : ℝ) ≤ (criticalLevel U (Computability.prefixWord z n) : ℝ) :=
        Nat.cast_le.mpr (hN n hn)
      linarith
    have hunif_pos : 0 < uniformDistribution (Computability.prefixWord z n) := by simp
    have hratio : (2 : ℝ) ^ r * uniformDistribution (Computability.prefixWord z n) ≤
        p (Computability.prefixWord z n) :=
      (mul_le_mul_of_nonneg_right hcrit.le hunif_pos.le).trans
        (hge_all (Computability.prefixWord z n))
    have hp_pos : 0 < p (Computability.prefixWord z n) :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos zero_lt_two r) hunif_pos) hratio
    have hlog : r ≤ Real.logb 2 (p (Computability.prefixWord z n)) -
        Real.logb 2 (uniformDistribution (Computability.prefixWord z n)) := by
      rwa [← Real.logb_div hp_pos.ne' hunif_pos.ne',
        Real.le_logb_iff_rpow_le one_lt_two (div_pos hp_pos hunif_pos), le_div_iff₀ hunif_pos]
    have hunif_zero : ((Computability.prefixWord z n).length : ℝ) +
        Real.logb 2 (uniformDistribution (Computability.prefixWord z n)) = 0 := by
      have := wordRedundancyEReal_uniform (Computability.prefixWord z n)
      rw [wordRedundancyEReal_eq_coe_of_pos hunif_pos] at this; exact EReal.coe_eq_zero.mp this
    rw [wordRedundancyEReal_eq_coe_of_pos hp_pos]; exact EReal.coe_le_coe_iff.mpr (by linarith)
  · intro x
    have htend := tendsto_weightedTestPredictor isSeqDistribution_uniformDistribution hU_for
      (fun _ _ hab ↦ Nat.cast_le.mpr hab) (by simp)
      tsum_nat_mul_two_inv_pow.1 tsum_nat_mul_two_inv_pow.2 x
    refine htend.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_filter, Computability.mem_stringsOfLength] at hy
    rw [uniformDistribution_apply, hy.1, mul_comm]

/-- **Corollary 2** (universal predictor; `main.tex:891-897`): There exists a universal
incrementable predictor `p` (`rp'(z) = ∞ → rp(z) = ∞` for every `z` and every incrementable
predictor `p'`), and for any universal Martin-Löf sequential test `U`,
`p(x) = lim_{n → ∞} 2⁻ⁿ ∑_{y ⊒ x, |y| = n} m_U(y)` defines such a universal predictor. -/
theorem exists_universalPredictor :
    (∃ p : List Bool → ℝ, IsUniversalPredictor p) ∧
      (∃ U : Set (List Bool × ℕ), IsUniversalMLSeqTest U) ∧
      ∀ U : Set (List Bool × ℕ), IsUniversalMLSeqTest U →
        ∃ p : List Bool → ℝ, IsUniversalPredictor p ∧
          ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n *
            ∑ y ∈ (Computability.stringsOfLength n).filter (fun y ↦ x <+: y),
              (criticalLevel U y : ℝ)) atTop (𝓝 (p x)) :=
  ⟨⟨_, (universalPredictor_of_isUniversalMLSeqTest isUniversalMLSeqTest_universalWordTest).1⟩,
    exists_universalMLSeqTest, fun _ hU ↦ ⟨_, universalPredictor_of_isUniversalMLSeqTest hU⟩⟩

/-- **Corollary 3** (`main.tex:900-909`): Every universal predictor `p` is strictly positive on
every finite binary sequence (`0 < p x` for all `x`). -/
theorem IsUniversalPredictor.pos {p : List Bool → ℝ} (hp : IsUniversalPredictor p)
    (x : List Bool) : 0 < p x := by
  obtain ⟨hp_inc, huniv⟩ := isUniversalPredictor_iff.mp hp
  have hp_pred := (isIncrementablePredictor_iff.mp hp_inc).1
  let z : ℕ → Bool := PiNat.prependWord x (fun _ ↦ false)
  have hz_comp : Computable z := by
    have hcond : Computable (fun n : ℕ ↦ if n < x.length then x.getD n false else false) :=
      (Computable.cond (Primrec.nat_lt.comp Primrec.id (Primrec.const x.length)).decide.to_comp
        (primrec_list_getD.to_comp.comp
          (((Computable.const x).pair Computable.id).pair (Computable.const false)))
        (Computable.const false)).of_eq fun n ↦ by by_cases h : n < x.length <;> simp [h]
    refine hcond.of_eq fun n ↦ ?_
    by_cases hn : n < x.length
    · simp [z, hn, PiNat.prependWord_apply_of_lt hn]
    · simp [z, hn, PiNat.prependWord_apply_of_le (not_lt.mp hn)]
  have htop := huniv z _ (incPred_singleton_branch hz_comp) (seqRedundancy_singleton_branch z)
  by_contra hle
  have h0 : p x = 0 := le_antisymm (not_lt.mp hle) (hp_pred.nonneg x)
  have hbot : seqRedundancy p z = ⊥ := by
    rw [seqRedundancy_def]
    refine eq_bot_iff.mpr (limsup_le_of_le (by isBoundedDefault)
      (eventually_atTop.mpr ⟨x.length, fun n hn ↦ ?_⟩))
    have hpref : x <+: Computability.prefixWord z n := by
      rw [← Computability.prefixWord_prependWord x (fun _ ↦ false),
        ← Computability.take_prefixWord z hn]
      exact List.take_prefix x.length _
    have hpn : p (Computability.prefixWord z n) ≤ 0 := (hp_pred.mono_prefix hpref).trans h0.le
    rw [wordRedundancyEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpn h)]
  rw [hbot] at htop; exact absurd htop (by simp)

/-! ### Theorem 6 and Corollary (`main.tex:916-957`) -/

private def dyadicStepRatio (n : ℕ) : ℚ := (1 / 2 : ℚ) * (1 + (2 : ℚ)⁻¹ ^ (n + 1))

private lemma one_half_lt_dyadicStepRatio (n : ℕ) : (1 / 2 : ℝ) < (dyadicStepRatio n : ℝ) := by
  dsimp [dyadicStepRatio]; push_cast; have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  linarith

private lemma dyadicStepRatio_le_rpow (n : ℕ) :
    (dyadicStepRatio n : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n - 1) := by
  have hexp : (1 + (2 : ℝ)⁻¹ ^ (n + 1)) ^ (2 ^ n) ≤ 2 := by
    have h1 : (1 + (2 : ℝ)⁻¹ ^ (n + 1)) ^ (2 ^ n) ≤
        (Real.exp ((2 : ℝ)⁻¹ ^ (n + 1))) ^ (2 ^ n) :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp ((2 : ℝ)⁻¹ ^ (n + 1))]) (2 ^ n)
    rw [← Real.exp_nat_mul] at h1
    have hmul : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) = 1 / 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, pow_succ (2 : ℝ) n]; field_simp
    rw [hmul] at h1; exact h1.trans exp_half_le_two
  have hrpow_pow : ((2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n)) ^ (2 ^ n) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      inv_pow, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hbase : 1 + (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (pow_ne_zero n two_ne_zero),
      hrpow_pow]; exact hexp
  dsimp [dyadicStepRatio]; push_cast
  have hsub : (2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n) := by
    rw [sub_eq_neg_add, Real.rpow_add zero_lt_two, Real.rpow_neg_one]; norm_num
  rw [hsub]; linarith

private def dyadicAvoidSeq (step : List Bool × ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => dyadicAvoidSeq step n ++ [step (dyadicAvoidSeq step n, n)]

private lemma computable_dyadicAvoidSeq {step : List Bool × ℕ → Bool} (hstep : Computable step) :
    Computable (dyadicAvoidSeq step) := by
  have hg : Computable₂ (fun (_ : ℕ) (p : ℕ × List Bool) ↦ p.2 ++ [step (p.2, p.1)]) :=
    (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.list_cons.to_comp.comp
        (hstep.comp ((Computable.snd.comp Computable.snd).pair
          (Computable.fst.comp Computable.snd)))
        (Computable.const []))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List Bool)) hg).of_eq fun n ↦ ?_
  induction n with | zero => rfl | succ n ih => simp [dyadicAvoidSeq, ← ih]

/-- **Theorem 6** (`main.tex:916-947`): There is no recursive universal predictor. -/
theorem not_exists_recursive_universalPredictor :
    ¬ ∃ p : List Bool → ℝ, IsRecursivePredictor p ∧ IsUniversalPredictor p := by
  rintro ⟨p, hrec, huniv⟩
  have hp_pos : ∀ x : List Bool, 0 < p x := huniv.pos
  obtain ⟨hp_pred, hp_rf⟩ := isRecursivePredictor_iff.mp hrec
  obtain ⟨μ, hμ_comp, hμ_err⟩ := isRecursiveRealFn_iff.mp hp_rf
  let lhsQ : (List Bool × ℕ) × ℕ → ℚ := fun q ↦
    μ (q.1.1 ++ [decide (q.2.unpair.2 = 0)]) q.2.unpair.1 + (2 : ℚ)⁻¹ ^ q.2.unpair.1
  let rhsQ : (List Bool × ℕ) × ℕ → ℚ := fun q ↦
    dyadicStepRatio q.1.2 * lowerRatApprox μ q.1.1 q.2.unpair.1
  have hcheck_ex : ∀ (wn : List Bool × ℕ), ∃ s : ℕ, lhsQ (wn, s) < rhsQ (wn, s) := by
    intro ⟨w, n⟩
    have hex_b : ∃ b : Bool, p (w ++ [b]) < (dyadicStepRatio n : ℝ) * p w := by
      by_contra hall; push Not at hall; have h0 := hall false; have h1 := hall true
      have hr := one_half_lt_dyadicStepRatio n; have hpw := hp_pos w
      have hsum := hp_pred.children_sum_le w; nlinarith
    obtain ⟨b, hb⟩ := hex_b
    have hup_tend : Tendsto (fun ℓ : ℕ ↦ ((μ (w ++ [b]) ℓ + (2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ))
        atTop (𝓝 (p (w ++ [b]))) := by
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
      · refine eventually_atTop.mpr ⟨0, fun ℓ _ ↦ ?_⟩
        have herr := (abs_le.mp (hμ_err (w ++ [b]) ℓ)).2
        rw [zpow_neg_nat] at herr; push_cast; linarith
      · obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (c - p (w ++ [b])) / 2)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
        refine eventually_atTop.mpr ⟨L, fun ℓ hℓ ↦ ?_⟩
        have herr := (abs_le.mp (hμ_err (w ++ [b]) ℓ)).1; rw [zpow_neg_nat] at herr
        have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hℓ
        push_cast; linarith
    have hprod_tend : Tendsto (fun ℓ : ℕ ↦ ((dyadicStepRatio n * lowerRatApprox μ w ℓ : ℚ) : ℝ))
        atTop (𝓝 ((dyadicStepRatio n : ℝ) * p w)) := by
      have hc : (fun ℓ : ℕ ↦ ((dyadicStepRatio n * lowerRatApprox μ w ℓ : ℚ) : ℝ)) =
          fun ℓ : ℕ ↦ (dyadicStepRatio n : ℝ) * (lowerRatApprox μ w ℓ : ℝ) :=
        funext fun ℓ ↦ Rat.cast_mul _ _
      rw [hc]; exact tendsto_const_nhds.mul (tendsto_lowerRatApprox hp_pred hμ_err w)
    obtain ⟨ℓ, hℓ⟩ := (Filter.Tendsto.eventually_lt hup_tend hprod_tend hb).exists
    let k := if b then 0 else 1; refine ⟨Nat.pair ℓ k, ?_⟩
    have hs1 : (Nat.pair ℓ k).unpair.1 = ℓ := Nat.unpair_pair ℓ k ▸ rfl
    have hs2 : decide ((Nat.pair ℓ k).unpair.2 = 0) = b := by
      have hk : (Nat.pair ℓ k).unpair.2 = k := Nat.unpair_pair ℓ k ▸ rfl
      rw [hk]; cases b <;> simp [k]
    dsimp [lhsQ, rhsQ]; rw [hs1, hs2]; exact Rat.cast_lt.mp hℓ
  have hcheck_comp : ComputablePred (fun q : (List Bool × ℕ) × ℕ ↦ lhsQ q < rhsQ q) := by
    have hbit : Computable (fun q : (List Bool × ℕ) × ℕ ↦ decide (q.2.unpair.2 = 0)) :=
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0)).decide.to_comp
    have hw' : Computable (fun q : (List Bool × ℕ) × ℕ ↦
        q.1.1 ++ [decide (q.2.unpair.2 = 0)]) :=
      Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.fst)
        (Primrec.list_cons.to_comp.comp hbit (Computable.const []))
    have hℓ : Computable (fun q : (List Bool × ℕ) × ℕ ↦ q.2.unpair.1) :=
      Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)
    have hlhs : Computable lhsQ := Computability.computable_rat_add.comp (hμ_comp.comp hw' hℓ)
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hℓ)
    have hr : Computable (fun q : (List Bool × ℕ) × ℕ ↦ dyadicStepRatio q.1.2) :=
      Computability.computable_rat_mul.comp (Computable.const (1 / 2 : ℚ))
        (Computability.computable_rat_add.comp (Computable.const 1)
          (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
            (Computable.succ.comp (Computable.snd.comp Computable.fst))))
    have hrhs : Computable rhsQ := Computability.computable_rat_mul.comp hr
      ((computable_lowerRatApprox hμ_comp).comp (Computable.fst.comp Computable.fst) hℓ)
    obtain ⟨d, hlt_comp⟩ := Computability.computablePred_rat_lt
    exact ⟨fun q ↦ d (lhsQ q, rhsQ q), hlt_comp.comp (hlhs.pair hrhs)⟩
  let step : List Bool × ℕ → Bool := fun wn ↦ decide ((Nat.find (hcheck_ex wn)).unpair.2 = 0)
  have hstep_comp : Computable step :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).decide.to_comp.comp
      (Computable.find hcheck_comp hcheck_ex)
  let y : ℕ → Bool := fun n ↦ step (dyadicAvoidSeq step n, n)
  have hy_comp : Computable y :=
    hstep_comp.comp ((computable_dyadicAvoidSeq hstep_comp).pair Computable.id)
  have hy_pref : ∀ n : ℕ, Computability.prefixWord y n = dyadicAvoidSeq step n := fun n ↦ by
    induction n with
    | zero =>
      exact Computability.prefixWord_eq_iff.mpr ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih => simp [Computability.prefixWord_succ, ih, dyadicAvoidSeq, y]
  have hlen_avoid : ∀ n : ℕ, (dyadicAvoidSeq step n).length = n := fun n ↦ by
    induction n with | zero => rfl | succ n ih => simp [dyadicAvoidSeq, ih]
  have hp_bound : ∀ n : ℕ,
      p (dyadicAvoidSeq step n) ≤ p [] * (2 : ℝ) ^ ((2 : ℝ) - 2 * (2 : ℝ)⁻¹ ^ n - (n : ℝ)) := by
    intro n; induction n with
    | zero => simp [dyadicAvoidSeq]
    | succ n ih =>
      have hspecR :=
        (Rat.cast_strictMono (K := ℝ)) (Nat.find_spec (hcheck_ex (dyadicAvoidSeq step n, n)))
      dsimp [lhsQ, rhsQ] at hspecR
      have hstep_eq : dyadicAvoidSeq step n ++
          [decide ((Nat.find (hcheck_ex (dyadicAvoidSeq step n, n))).unpair.2 = 0)] =
          dyadicAvoidSeq step (n + 1) := rfl
      rw [hstep_eq, Rat.cast_mul] at hspecR
      have herr := (abs_le.mp (hμ_err (dyadicAvoidSeq step (n + 1))
        (Nat.find (hcheck_ex (dyadicAvoidSeq step n, n))).unpair.1)).2
      rw [zpow_neg_nat] at herr
      have hup_ge : p (dyadicAvoidSeq step (n + 1)) ≤
          ((μ (dyadicAvoidSeq step (n + 1))
              (Nat.find (hcheck_ex (dyadicAvoidSeq step n, n))).unpair.1 +
            (2 : ℚ)⁻¹ ^ (Nat.find (hcheck_ex (dyadicAvoidSeq step n, n))).unpair.1 : ℚ) : ℝ) := by
        push_cast; linarith
      have hlo_le : (lowerRatApprox μ (dyadicAvoidSeq step n)
          (Nat.find (hcheck_ex (dyadicAvoidSeq step n, n))).unpair.1 : ℝ) ≤
          p (dyadicAvoidSeq step n) := lowerRatApprox_le hp_pred hμ_err _ _
      have hr_nonneg : 0 ≤ (dyadicStepRatio n : ℝ) :=
        (one_half_lt_dyadicStepRatio n).le.trans' (by norm_num)
      have hstep_ineq : p (dyadicAvoidSeq step (n + 1)) ≤
          (2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n - 1) * p (dyadicAvoidSeq step n) :=
        hup_ge.trans (hspecR.le.trans ((mul_le_mul_of_nonneg_left hlo_le hr_nonneg).trans
          (mul_le_mul_of_nonneg_right (dyadicStepRatio_le_rpow n) (hp_pred.nonneg _))))
      refine hstep_ineq.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ ((2 : ℝ)⁻¹ ^ n - 1)) (p []), mul_assoc,
        ← Real.rpow_add zero_lt_two]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) ?_) (hp_pred.nonneg [])
      rw [Nat.cast_add, Nat.cast_one, pow_succ']; linarith
  have htop := (isUniversalPredictor_iff.mp huniv).2 y _
    (incPred_singleton_branch hy_comp) (seqRedundancy_singleton_branch y)
  have hle_top : seqRedundancy p y ≤ ((Real.logb 2 (p []) + 2 : ℝ) : EReal) := by
    rw [seqRedundancy_def]
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    rw [hy_pref n, wordRedundancyEReal_eq_coe_of_pos (hp_pos (dyadicAvoidSeq step n)), hlen_avoid n]
    have hlog := logb2_le (hp_pos (dyadicAvoidSeq step n)) (hp_bound n)
    rw [Real.logb_mul (hp_pos []).ne' (by positivity),
      Real.logb_rpow zero_lt_two (by norm_num)] at hlog
    have hpow_nonneg : (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ n := by positivity
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  rw [htop] at hle_top; exact absurd hle_top (by simp)

/-- **Corollary of Theorem 6** (`main.tex:950-957`): There is no incrementable universal
sequential probability distribution. -/
theorem not_exists_incrementable_universal_seqDist :
    ¬ ∃ p : List Bool → ℝ, IsSeqDistribution p ∧ IsIncrementable p ∧ IsUniversalPredictor p := by
  rintro ⟨p, hdist, hinc, huniv⟩
  have hrec := incrementable_seqDist_isRecursive hdist hinc
  exact not_exists_recursive_universalPredictor
    ⟨p, isRecursivePredictor_iff.mpr ⟨hdist.isPredictor, (isRecursiveSeqDist_iff.mp hrec).2⟩, huniv⟩

/-! ### Theorem 7: Additive Near-Optimal Predictor (`main.tex:977-1017`) -/

private noncomputable def nearOptWeight (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m / (((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2)

private lemma two_lt_logb_add_five (m : ℕ) : 2 < Real.logb 2 ((m : ℝ) + 5) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [logb2_pow]; norm_num
  calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := by convert h4 using 2; norm_num
    _ < Real.logb 2 ((m : ℝ) + 5) := Real.logb_lt_logb one_lt_two (by norm_num) (by linarith)

private lemma nearOptWeight_pos (m : ℕ) : 0 < nearOptWeight m := by
  dsimp [nearOptWeight]; have := two_lt_logb_add_five m; positivity

private lemma logb_nearOptWeight (m : ℕ) :
    Real.logb 2 (nearOptWeight m) =
      (m : ℝ) - Real.logb 2 ((m : ℝ) + 2) - 2 * Real.logb 2 (Real.logb 2 ((m : ℝ) + 5)) := by
  dsimp [nearOptWeight]
  have h2 : 0 < Real.logb 2 ((m : ℝ) + 5) := by linarith [two_lt_logb_add_five m]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Real.logb_div (by positivity) (by positivity), logb2_pow,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  ring

private lemma monotone_nearOptWeight : Monotone nearOptWeight := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  dsimp [nearOptWeight]; rw [Nat.cast_add, Nat.cast_one]
  have hlog1 := two_lt_logb_add_five m
  have hlog2 := two_lt_logb_add_five (m + 1); rw [Nat.cast_add, Nat.cast_one] at hlog2
  have hden1 : 0 < ((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2 := by positivity
  have hden2 : 0 < ((m : ℝ) + 1 + 2) * (Real.logb 2 ((m : ℝ) + 1 + 5)) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2, pow_succ' (2 : ℝ) m]
  suffices h : ((m : ℝ) + 1 + 2) * (Real.logb 2 ((m : ℝ) + 1 + 5)) ^ 2 ≤
      2 * ((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2 by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have h5 : 2 < Real.logb 2 5 := by convert hlog1 using 2; norm_num
    have h6 : 2 < Real.logb 2 6 := by convert hlog2 using 2; norm_num
    have hpow65 : Real.logb 2 6 * 7 ≤ Real.logb 2 5 * 8 := by
      have h1 : Real.logb 2 ((6 : ℝ) ^ (7 : ℕ)) ≤ Real.logb 2 ((5 : ℝ) ^ (8 : ℕ)) :=
        logb2_le (by norm_num) (by norm_num)
      rw [Real.logb_pow, Real.logb_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1; linarith
    have h3 : (1 : ℝ) + 2 = 3 := by norm_num
    have h6eq : (1 : ℝ) + 5 = 6 := by norm_num
    rw [h3, h6eq]; nlinarith
  | succ m =>
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hlin : (m + 1 : ℕ) + (1 : ℝ) + 2 ≤ (4 / 3 : ℝ) * ((m + 1 : ℕ) + 2) := by linarith
    have hstep : ((m + 1 : ℕ) : ℝ) + 1 + 5 ≤ ((m + 1 : ℕ) + 5) * (6 / 5 : ℝ) := by linarith
    have hlog65 : Real.logb 2 (6 / 5) ≤ 1 / 3 := by
      have h1 : Real.logb 2 ((6 / 5 : ℝ) ^ (3 : ℕ)) ≤ Real.logb 2 2 :=
        logb2_le (by norm_num) (by norm_num)
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat] at h1; linarith
    have hlog_ub : Real.logb 2 (((m + 1 : ℕ) : ℝ) + 1 + 5) ≤
        (7 / 6 : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) + 5) := by
      calc Real.logb 2 (((m + 1 : ℕ) : ℝ) + 1 + 5)
          ≤ Real.logb 2 ((((m + 1 : ℕ) : ℝ) + 5) * (6 / 5 : ℝ)) := logb2_le (by linarith) hstep
        _ = Real.logb 2 (((m + 1 : ℕ) : ℝ) + 5) + Real.logb 2 (6 / 5) :=
            Real.logb_mul (by linarith) (by norm_num)
        _ ≤ Real.logb 2 (((m + 1 : ℕ) : ℝ) + 5) + 1 / 3 := by linarith
        _ ≤ (7 / 6 : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) + 5) := by linarith
    have hsq_ub : (Real.logb 2 (((m + 1 : ℕ) : ℝ) + 1 + 5)) ^ 2 ≤
        (49 / 36 : ℝ) * (Real.logb 2 (((m + 1 : ℕ) : ℝ) + 5)) ^ 2 := by
      nlinarith [show 0 < Real.logb 2 (((m + 1 : ℕ) : ℝ) + 1 + 5) by linarith]
    nlinarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 by linarith,
      show (0 : ℝ) < (Real.logb 2 (((m + 1 : ℕ) : ℝ) + 5)) ^ 2 by positivity]

private lemma summable_nearOptWeight :
    Summable (fun m : ℕ ↦ nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1)) ∧
      ∑' m : ℕ, nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := by
  have hterm_bound : ∀ m : ℕ, nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1) ≤
      (5 / 4 : ℝ) * (1 / Real.logb 2 ((m : ℝ) + 4) - 1 / Real.logb 2 ((m : ℝ) + 5)) := by
    intro m; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlog4 : 2 ≤ Real.logb 2 ((m : ℝ) + 4) := by
      have h4 : (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [logb2_pow]; norm_num
      calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := by convert h4 using 2; norm_num
        _ ≤ Real.logb 2 ((m : ℝ) + 4) := logb2_le (by norm_num) (by linarith)
    have hlog5 := two_lt_logb_add_five m
    have hlog45 : Real.logb 2 ((m : ℝ) + 4) ≤ Real.logb 2 ((m : ℝ) + 5) :=
      logb2_le (by linarith) (by linarith)
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_diff : 1 ≤
        (Real.logb 2 ((m : ℝ) + 5) - Real.logb 2 ((m : ℝ) + 4)) * ((m : ℝ) + 5) := by
      rw [← Real.logb_div (by linarith) (by linarith), Real.logb]
      have h1sub : 1 / ((m : ℝ) + 5) ≤ Real.log (((m : ℝ) + 5) / ((m : ℝ) + 4)) := by
        have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((m : ℝ) + 5) / ((m : ℝ) + 4))
        have heq : 1 - (((m : ℝ) + 5) / ((m : ℝ) + 4))⁻¹ = 1 / ((m : ℝ) + 5) := by field_simp; ring
        linarith
      have hdiv : 1 / ((m : ℝ) + 5) ≤ Real.log (((m : ℝ) + 5) / ((m : ℝ) + 4)) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos one_lt_two)]
        nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 5) by positivity]
      rw [div_le_iff₀ (by positivity)] at hdiv; linarith
    have hterm_eq : nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1) =
        (1 / 2 : ℝ) / (((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2) := by
      dsimp [nearOptWeight]
      rw [inv_pow, pow_succ (2 : ℝ) m, mul_inv, div_mul_eq_mul_div, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, one_div]
    rw [hterm_eq]
    have hstep1 : (1 / 2 : ℝ) / (((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2) ≤
        (5 / 4 : ℝ) / (((m : ℝ) + 5) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (Real.logb 2 ((m : ℝ) + 5)) ^ 2 by positivity]
    have hdiff_eq : 1 / Real.logb 2 ((m : ℝ) + 4) - 1 / Real.logb 2 ((m : ℝ) + 5) =
        (Real.logb 2 ((m : ℝ) + 5) - Real.logb 2 ((m : ℝ) + 4)) /
          (Real.logb 2 ((m : ℝ) + 4) * Real.logb 2 ((m : ℝ) + 5)) := by field_simp
    have hstep2 : (5 / 4 : ℝ) / (((m : ℝ) + 5) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2) ≤
        (5 / 4 : ℝ) * (1 / Real.logb 2 ((m : ℝ) + 4) - 1 / Real.logb 2 ((m : ℝ) + 5)) := by
      rw [← mul_one_div (5 / 4 : ℝ)]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [hdiff_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < Real.logb 2 ((m : ℝ) + 4) by linarith,
        show (0 : ℝ) < Real.logb 2 ((m : ℝ) + 5) by linarith]
    exact hstep1.trans hstep2
  have hpart : ∀ K : ℕ, ∑ m ∈ Finset.range K, nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := by
    intro K
    calc ∑ m ∈ Finset.range K, nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1)
        ≤ ∑ m ∈ Finset.range K,
            (5 / 4 : ℝ) * (1 / Real.logb 2 ((m : ℝ) + 4) - 1 / Real.logb 2 ((m : ℝ) + 5)) :=
          Finset.sum_le_sum fun m _ ↦ hterm_bound m
      _ = (5 / 4 : ℝ) * (1 / Real.logb 2 4 - 1 / Real.logb 2 ((K : ℝ) + 4)) := by
          rw [← Finset.mul_sum]; congr 1; induction K with
          | zero => simp
          | succ K ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring_nf
      _ ≤ (5 / 4 : ℝ) * (1 / 2) := by
          have h4 : Real.logb 2 4 = 2 := by
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [this, logb2_pow]; norm_num
          have hK4 : 0 ≤ 1 / Real.logb 2 ((K : ℝ) + 4) := by
            have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
            have : 0 < Real.logb 2 ((K : ℝ) + 4) := Real.logb_pos one_lt_two (by linarith)
            positivity
          rw [h4]; linarith
      _ ≤ 1 := by norm_num
  have hsumm : Summable (fun m : ℕ ↦ nearOptWeight m * (2 : ℝ)⁻¹ ^ (m + 1)) :=
    summable_of_sum_range_le (c := 1)
      (fun m ↦ mul_nonneg (nearOptWeight_pos m).le (by positivity)) hpart
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩

private lemma exists_two_pow_ge (N : ℕ) : ∃ p : ℕ, N ≤ 2 ^ p :=
  ⟨N, Nat.le_of_lt Nat.lt_two_pow_self⟩

private noncomputable def nearOptWeightLow (m k : ℕ) : ℚ :=
  let p := Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1)))
  (2 : ℚ) ^ m / (((m : ℚ) + 2) * ((p : ℚ) / ((k : ℚ) + 1)) ^ 2)

private lemma computable_nearOptWeightLow : Computable₂ nearOptWeightLow := by
  have hp_pred : ComputablePred (fun mkp : (ℕ × ℕ) × ℕ ↦
      (mkp.1.1 + 5) ^ (mkp.1.2 + 1) ≤ 2 ^ mkp.2) :=
    (Primrec.nat_le.comp
      (primrec_nat_pow.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 5))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)).computablePred
  have hp_comp : Computable (fun mk : ℕ × ℕ ↦
      Nat.find (exists_two_pow_ge ((mk.1 + 5) ^ (mk.2 + 1)))) :=
    Computable.find hp_pred (fun mk ↦ exists_two_pow_ge _)
  have hden : Computable (fun mk : ℕ × ℕ ↦
      ((mk.1 : ℚ) + 2) *
        ((Nat.find (exists_two_pow_ge ((mk.1 + 5) ^ (mk.2 + 1))) : ℚ) / ((mk.2 : ℚ) + 1)) ^ 2) :=
    Computability.computable_rat_mul.comp
      (Computability.computable_rat_add.comp
        (Computability.computable_rat_ofNat.comp Computable.fst) (Computable.const 2))
      (Computability.computable_rat_pow.comp
        (Computability.computable_rat_div.comp (Computability.computable_rat_ofNat.comp hp_comp)
          (Computability.computable_rat_add.comp
            (Computability.computable_rat_ofNat.comp Computable.snd) (Computable.const 1)))
        (Computable.const 2))
  exact (Computability.computable_rat_div.comp
    (Computability.computable_rat_pow.comp (Computable.const 2) Computable.fst) hden).to₂

private lemma nearOptWeightLow_props (m : ℕ) :
    (∀ k : ℕ, 0 ≤ nearOptWeightLow m k) ∧
      (∀ k : ℕ, (nearOptWeightLow m k : ℝ) ≤ nearOptWeight m) ∧
      Tendsto (fun k : ℕ ↦ (nearOptWeightLow m k : ℝ)) atTop (𝓝 (nearOptWeight m)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfind_pos : ∀ k : ℕ, 1 ≤ Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) := by
    intro k; by_contra h0; push Not at h0
    have heq : Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) = 0 := by omega
    have hspec := Nat.find_spec (exists_two_pow_ge ((m + 5) ^ (k + 1)))
    rw [heq, pow_zero] at hspec
    have : 5 ≤ (m + 5) ^ (k + 1) :=
      le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero k) (m + 5)); omega
  have hlog_le : ∀ k : ℕ, Real.logb 2 ((m : ℝ) + 5) ≤
      (Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hspec : (((m + 5) ^ (k + 1) : ℕ) : ℝ) ≤
        (((2 ^ Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1)))) : ℕ) : ℝ) := by
      exact_mod_cast Nat.find_spec (exists_two_pow_ge ((m + 5) ^ (k + 1)))
    push_cast at hspec; have hlog := logb2_le (by positivity) hspec
    rw [Real.logb_pow, logb2_pow, Nat.cast_add, Nat.cast_one] at hlog
    rw [le_div_iff₀ (by positivity)]; linarith
  have hlog_ge : ∀ k : ℕ, (Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) : ℝ) / ((k : ℝ) + 1) -
      1 / ((k : ℝ) + 1) ≤ Real.logb 2 ((m : ℝ) + 5) := by
    intro k; have hp1 := hfind_pos k
    have hmin : 2 ^ (Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) - 1) < (m + 5) ^ (k + 1) :=
      Nat.lt_of_not_le (Nat.find_min (exists_two_pow_ge ((m + 5) ^ (k + 1)))
        (Nat.sub_lt hp1 zero_lt_one))
    have hminR : (((2 ^ (Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) - 1)) : ℕ) : ℝ) <
        (((m + 5) ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hmin
    push_cast at hminR; have hlog := Real.logb_lt_logb one_lt_two (by positivity) hminR
    rw [logb2_pow, Real.logb_pow, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_add,
      Nat.cast_one] at hlog
    rw [div_sub_div_same, div_le_iff₀ (by positivity)]; linarith
  refine ⟨fun k ↦ by dsimp [nearOptWeightLow]; positivity, fun k ↦ ?_, ?_⟩
  · dsimp [nearOptWeightLow, nearOptWeight]; push_cast
    have h1 := two_lt_logb_add_five m; have h2 := hlog_le k
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 2) (by positivity)
  · have hq_tend : Tendsto (fun k : ℕ ↦
        (Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 (Real.logb 2 ((m : ℝ) + 5))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ ↦ Real.logb 2 ((m : ℝ) + 5))
        (h := fun k : ℕ ↦ Real.logb 2 ((m : ℝ) + 5) + 1 / ((k : ℝ) + 1))
        tendsto_const_nhds ?_ (fun k ↦ hlog_le k) (fun k ↦ by linarith [hlog_ge k])
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcongr : (fun k : ℕ ↦ (nearOptWeightLow m k : ℝ)) = fun k : ℕ ↦
        (2 : ℝ) ^ m / (((m : ℝ) + 2) *
          ((Nat.find (exists_two_pow_ge ((m + 5) ^ (k + 1))) : ℝ) / ((k : ℝ) + 1)) ^ 2) := by
      funext k; dsimp [nearOptWeightLow]; push_cast; rfl
    rw [hcongr]; dsimp [nearOptWeight]
    have hden_ne : ((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2 ≠ 0 := by
      have := two_lt_logb_add_five m; positivity
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul (hq_tend.pow 2)) hden_ne

private lemma additive_near_optimal_predictor_of_isUniversalMLSeqTest
    {U : Set (List Bool × ℕ)} (hU : IsUniversalMLSeqTest U) :
    let p := weightedTestPredictor uniformDistribution U nearOptWeight
    IsAdditivePredictor p ∧ IsIncrementable p ∧
      (∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
        ∀ c : ℝ, 1 < c →
          ∃ M : ℝ, ∀ x : List Bool,
            (M : EReal) < wordRedundancyEReal p' x →
              wordRedundancyEReal p' x - wordRedundancyEReal p x <
                ((c * Real.logb 2 ((x.length : ℝ) + Real.logb 2 (p' x))) : EReal)) ∧
      ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n *
        ∑ y ∈ (Computability.stringsOfLength n).filter (fun y ↦ x <+: y),
          nearOptWeight (criticalLevel U y)) atTop (𝓝 (p x)) := by
  obtain ⟨hU_ml, hU_dom⟩ := isUniversalMLSeqTest_iff.mp hU
  have hU_for : IsMLSeqTestFor uniformDistribution U := isMLSeqTest_iff.mp hU_ml
  let p := weightedTestPredictor uniformDistribution U nearOptWeight
  have hp_add := weightedTestPredictor_isAdditivePredictor isSeqDistribution_uniformDistribution
    hU_for monotone_nearOptWeight (nearOptWeight_pos 0).le
    summable_nearOptWeight.1 summable_nearOptWeight.2
  have hp_inc := weightedTestPredictor_isIncrementable recSeqDist_uniform hU_for
    monotone_nearOptWeight (nearOptWeight_pos 0).le
    summable_nearOptWeight.1 summable_nearOptWeight.2
    computable_nearOptWeightLow (fun m ↦ (nearOptWeightLow_props m).1)
    (fun m ↦ (nearOptWeightLow_props m).2.1) (fun m ↦ (nearOptWeightLow_props m).2.2)
  refine ⟨hp_add, hp_inc, fun p' hp' c hc ↦ ?_, fun x ↦ ?_⟩
  · let V : Set (List Bool × ℕ) :=
      {xm : List Bool × ℕ | ∃ y : List Bool, y <+: xm.1 ∧
        (2 : ℝ) ^ xm.2 * uniformDistribution y < p' y}
    have hV_for : IsMLSeqTestFor uniformDistribution V :=
      mlSeqTestFor_of_predictor_ratio recSeqDist_uniform hp'
    have hV : IsMLSeqTest V := isMLSeqTest_iff.mpr hV_for
    obtain ⟨a, ha⟩ := hU_dom V hV
    let δ := (c - 1) / 5
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlog_linear : ∀ u : ℝ, 1 ≤ u → Real.logb 2 u ≤ 2 * u := by
      intro u hu
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        rw [div_le_iff₀ zero_lt_two]; have h1 := Real.log_le_log (Real.exp_pos _) exp_half_le_two
        rw [Real.log_exp] at h1; linarith
      have hexp_u : u ≤ (2 : ℝ) ^ (2 * u) := by
        have hmul_log : u ≤ (2 * u) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 2 * u); linarith
        have h2 := Real.add_one_le_exp ((2 * u) * Real.log 2)
        rw [mul_comm (2 * u) (Real.log 2), Real.exp_mul, Real.exp_log zero_lt_two] at h2; linarith
      have hl := logb2_le (by linarith) hexp_u
      rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hl
    let M : ℝ := max ((a : ℝ) + 5)
      (max ((2 : ℝ) ^ ((1 + (a : ℝ)) / δ))
        (max ((2 : ℝ) ^ (1 / δ))
          (max ((2 : ℝ) ^ (4 / δ))
            ((2 : ℝ) ^ ((2 * Real.logb 2 (4 / δ)) / δ)))))
    refine ⟨M, fun x hxM ↦ ?_⟩
    have hp'x : 0 < p' x := by
      by_contra hle; push Not at hle
      rw [wordRedundancyEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hxM
      exact absurd hxM (not_lt.mpr bot_le)
    rw [wordRedundancyEReal_eq_coe_of_pos hp'x, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hxM
    let R : ℝ := (x.length : ℝ) + Real.logb 2 (p' x)
    have hR_ge_a5 : (a : ℝ) + 5 ≤ R := (le_max_left _ _).trans hxM.le
    let m : ℕ := Nat.ceil R - 1
    have hceil_ge : a + 5 ≤ Nat.ceil R := by
      by_contra hlt; push Not at hlt
      have hRle : R ≤ ((a + 4 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega); push_cast at hRle; linarith
    have hm_ge_a : a ≤ m := by omega
    have hm_lt_R : (m : ℝ) < R := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil R), Nat.cast_one]; linarith
    have hR_le_m1 : R ≤ (m : ℝ) + 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil R), Nat.cast_one]
      linarith [Nat.le_ceil R]
    have hxmV : (x, m) ∈ V := by
      refine ⟨x, List.prefix_refl x, ?_⟩
      rw [uniformDistribution_apply, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      have hlog : (m : ℝ) < Real.logb 2 (p' x) + (x.length : ℝ) := by linarith
      rw [← sub_lt_iff_lt_add, Real.lt_logb_iff_rpow_lt one_lt_two hp'x,
        Real.rpow_sub zero_lt_two, Real.rpow_natCast, Real.rpow_natCast,
        div_lt_iff₀ (by positivity)] at hlog
      linarith
    have hcritV_ge : m ≤ criticalLevel V x := by
      rw [criticalLevel_def]
      exact le_csSup
        (mlSeqTestFor_bddAbove isSeqDistribution_uniformDistribution.isPredictor hV_for (by simp))
        hxmV
    have hcrit_ge : m - a ≤ criticalLevel U x := by
      have hdom := ha x
      omega
    have hp_ge : nearOptWeight (m - a) * uniformDistribution x ≤ p x :=
      (mul_le_mul_of_nonneg_right (monotone_nearOptWeight hcrit_ge) (by simp)).trans
        (weightedTestPredictor_ge_self isSeqDistribution_uniformDistribution hU_for
          monotone_nearOptWeight (nearOptWeight_pos 0).le
          summable_nearOptWeight.1 summable_nearOptWeight.2 x)
    have hpx_pos : 0 < p x := lt_of_lt_of_le (mul_pos (nearOptWeight_pos (m - a)) (by simp)) hp_ge
    rw [wordRedundancyEReal_eq_coe_of_pos hp'x, wordRedundancyEReal_eq_coe_of_pos hpx_pos,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    have hlog_px :
        Real.logb 2 (nearOptWeight (m - a)) - (x.length : ℝ) ≤ Real.logb 2 (p x) := by
      have h1 := logb2_le (mul_pos (nearOptWeight_pos (m - a)) (by simp)) hp_ge
      rw [Real.logb_mul (nearOptWeight_pos (m - a)).ne' (by simp),
        uniformDistribution_apply, inv_pow, Real.logb_inv, logb2_pow] at h1; linarith
    have hlog_f := logb_nearOptWeight (m - a)
    have hma_le_R : ((m - a : ℕ) : ℝ) ≤ R := by rw [Nat.cast_sub hm_ge_a]; linarith
    have hdiff_bound : R - ((x.length : ℝ) + Real.logb 2 (p x)) ≤
        1 + (a : ℝ) + Real.logb 2 (R + 2) + 2 * Real.logb 2 (Real.logb 2 (R + 5)) := by
      have h1 : Real.logb 2 (((m - a : ℕ) : ℝ) + 2) ≤ Real.logb 2 (R + 2) :=
        logb2_le (by positivity) (by linarith)
      have h2 : Real.logb 2 (Real.logb 2 (((m - a : ℕ) : ℝ) + 5)) ≤
          Real.logb 2 (Real.logb 2 (R + 5)) :=
        logb2_le (by linarith [two_lt_logb_add_five (m -
          a)]) (logb2_le (by positivity) (by linarith))
      have hma_sub : (m : ℝ) - ((m - a : ℕ) : ℝ) = (a : ℝ) := by rw [Nat.cast_sub hm_ge_a]; ring
      linarith
    have hlogR_pos : 0 < Real.logb 2 R := Real.logb_pos one_lt_two (by linarith)
    have hR_gt1 : (2 : ℝ) ^ ((1 + (a : ℝ)) / δ) < R :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hxM
    have hR_ge2 : (2 : ℝ) ^ (1 / δ) ≤ R :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxM.le
    have hR_ge3 : (2 : ℝ) ^ (4 / δ) ≤ R :=
      ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxM.le
    have hR_ge4 : (2 : ℝ) ^ ((2 * Real.logb 2 (4 / δ)) / δ) ≤ R :=
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxM.le
    have hb1 : 1 + (a : ℝ) < δ * Real.logb 2 R := by
      have h := Real.logb_lt_logb one_lt_two (by positivity) hR_gt1
      rw [Real.logb_rpow zero_lt_two (by norm_num), div_lt_iff₀ hδ] at h; linarith
    have hb2 : Real.logb 2 (R + 2) ≤ (1 + δ) * Real.logb 2 R := by
      have h1 : Real.logb 2 (R + 2) ≤ Real.logb 2 (2 * R) := logb2_le (by linarith) (by linarith)
      rw [Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one one_lt_two] at h1
      have h2 := logb2_le (by positivity) hR_ge2
      rw [Real.logb_rpow zero_lt_two (by norm_num), div_le_iff₀ hδ] at h2; linarith
    have hb3 : 2 * Real.logb 2 (Real.logb 2 (R + 5)) ≤ 3 * δ * Real.logb 2 R := by
      have hR5 : Real.logb 2 (R + 5) ≤ 2 * Real.logb 2 R := by
        have h1 := logb2_le (by linarith : (0 : ℝ) < R + 5) (by nlinarith : R + 5 ≤ R ^ (2 : ℕ))
        rwa [Real.logb_pow] at h1
      have hu_ge1 : 1 ≤ (δ / 4) * Real.logb 2 (R + 5) := by
        have h2 := logb2_le (by positivity) hR_ge3
        rw [Real.logb_rpow zero_lt_two (by norm_num), div_le_iff₀ hδ] at h2
        have h2' : 1 ≤ (δ / 4) * Real.logb 2 R := by
          linarith [show (δ / 4) * Real.logb 2 R = (Real.logb 2 R * δ) / 4 by ring]
        have hmono := logb2_le (by linarith : (0 : ℝ) < R) (by linarith : R ≤ R + 5)
        nlinarith
      have hR5_pos : 0 < Real.logb 2 (R + 5) := by
        have h05 : 2 < Real.logb 2 (5 : ℝ) := by simpa using two_lt_logb_add_five 0
        linarith [h05, logb2_le (by norm_num : (0 : ℝ) < 5) (by linarith : (5 : ℝ) ≤ R + 5)]
      have hsplit : Real.logb 2 (Real.logb 2 (R + 5)) =
          Real.logb 2 ((δ / 4) * Real.logb 2 (R + 5)) + Real.logb 2 (4 / δ) := by
        have hmul_eq : (δ / 4) * Real.logb 2 (R + 5) * (4 / δ) = Real.logb 2 (R + 5) := by
          field_simp
        conv_lhs => rw [← hmul_eq]
        exact Real.logb_mul (by positivity) (by positivity)
      have hlin := hlog_linear ((δ / 4) * Real.logb 2 (R + 5)) hu_ge1
      have hconst : 2 * Real.logb 2 (4 / δ) ≤ δ * Real.logb 2 R := by
        have h4 := logb2_le (by positivity) hR_ge4
        rw [Real.logb_rpow zero_lt_two (by norm_num), div_le_iff₀ hδ] at h4; linarith
      have hmid : 2 * Real.logb 2 ((δ / 4) * Real.logb 2 (R + 5)) ≤ 2 * δ * Real.logb 2 R := by
        have hmul_δ : δ * Real.logb 2 (R + 5) ≤ δ * (2 * Real.logb 2 R) :=
          mul_le_mul_of_nonneg_left hR5 hδ.le
        linarith
      linarith
    have hfinal : 1 + (a : ℝ) + Real.logb 2 (R + 2) + 2 * Real.logb 2 (Real.logb 2 (R + 5)) <
        c * Real.logb 2 R := by
      have hcoeff : 1 + 5 * δ = c := by dsimp [δ]; ring
      have hsum_coeff : δ * Real.logb 2 R + (1 + δ) * Real.logb 2 R + 3 * δ * Real.logb 2 R =
          c * Real.logb 2 R := by rw [← hcoeff]; ring
      linarith
    exact hdiff_bound.trans_lt hfinal
  · have htend := tendsto_weightedTestPredictor isSeqDistribution_uniformDistribution hU_for
      monotone_nearOptWeight (nearOptWeight_pos 0).le
      summable_nearOptWeight.1 summable_nearOptWeight.2 x
    refine htend.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_filter, Computability.mem_stringsOfLength] at hy
    rw [uniformDistribution_apply, hy.1, mul_comm]

/-- **Theorem 7** (`main.tex:977-1017`): With `f(m) = 2ᵐ / ((m + 2) log₂²(m + 5))` (satisfying
`f(m) > 0` and `log₂ f(m) = m - log₂(m + 2) - 2 log₂ log₂(m + 5)`), for any universal
Martin-Löf sequential test `U`, `p(x) = lim_{n → ∞} 2⁻ⁿ ∑_{y ⊒ x, |y| = n} f(m_U(y))` is an
additive incrementable predictor such that for every incrementable predictor `p'` and every
`c > 1`, `rp'(x) - rp(x) < c * log₂ rp'(x)` for all `x : List Bool` with sufficiently large
`rp'(x)`. -/
theorem exists_additive_near_optimal_predictor :
    let f : ℕ → ℝ := fun m ↦
      (2 : ℝ) ^ m / (((m : ℝ) + 2) * (Real.logb 2 ((m : ℝ) + 5)) ^ 2)
    (∀ m : ℕ, 0 < f m ∧
      Real.logb 2 (f m) = (m : ℝ) - Real.logb 2 ((m : ℝ) + 2) -
        2 * Real.logb 2 (Real.logb 2 ((m : ℝ) + 5))) ∧
      (∃ U : Set (List Bool × ℕ), IsUniversalMLSeqTest U) ∧
      ∀ U : Set (List Bool × ℕ), IsUniversalMLSeqTest U →
        ∃ p : List Bool → ℝ, IsAdditivePredictor p ∧ IsIncrementable p ∧
          (∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
            ∀ c : ℝ, 1 < c →
              ∃ M : ℝ, ∀ x : List Bool,
                (M : EReal) < wordRedundancyEReal p' x →
                  wordRedundancyEReal p' x - wordRedundancyEReal p x <
                    ((c * Real.logb 2 ((x.length : ℝ) + Real.logb 2 (p' x))) : EReal)) ∧
          ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n *
            ∑ y ∈ (Computability.stringsOfLength n).filter (fun y ↦ x <+: y),
              f (criticalLevel U y)) atTop (𝓝 (p x)) :=
  ⟨fun m ↦ ⟨nearOptWeight_pos m, logb_nearOptWeight m⟩, exists_universalMLSeqTest,
    fun _ hU ↦ ⟨_, additive_near_optimal_predictor_of_isUniversalMLSeqTest hU⟩⟩

/-- Subtraction form of optimality (`main.tex:713-715`): `p` is optimal for `z` iff `p` is
incrementable and `rp'(z(n)) - rp(z(n))` is bounded above for every incrementable predictor `p'`.
-/
theorem isOptimalFor_iff_sub_le (p : List Bool → ℝ) (z : ℕ → Bool) :
    IsOptimalFor p z ↔
      IsIncrementablePredictor p ∧
        ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
          ∃ c : ℝ, ∀ n : ℕ,
            wordRedundancyEReal p' (Computability.prefixWord z n) -
              wordRedundancyEReal p (Computability.prefixWord z n) ≤ (c : EReal) := by
  rw [isOptimalFor_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p' _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨max c 0, fun n ↦ ?_⟩
    have hcn := hc n
    by_cases hp0 : p (Computability.prefixWord z n) ≤ 0
    · by_cases hp'0 : p' (Computability.prefixWord z n) ≤ 0
      · simp [wordRedundancyEReal_def, hp0, hp'0]
      · simp [wordRedundancyEReal_def, hp0, hp'0] at hcn
    · by_cases hp'0 : p' (Computability.prefixWord z n) ≤ 0
      · simp [wordRedundancyEReal_def, hp0, hp'0]
      · simp only [wordRedundancyEReal_def, hp0, ↓reduceIte, hp'0, ← EReal.coe_add,
          EReal.coe_le_coe_iff, ← EReal.coe_sub] at hcn ⊢
        linarith [le_max_left c 0]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n ↦ ?_⟩
    have hcn := hc n
    by_cases hp0 : p (Computability.prefixWord z n) ≤ 0
    · by_cases hp'0 : p' (Computability.prefixWord z n) ≤ 0
      · simp [wordRedundancyEReal_def, hp0, hp'0]
      · simp [wordRedundancyEReal_def, hp0, hp'0] at hcn
    · by_cases hp'0 : p' (Computability.prefixWord z n) ≤ 0
      · simp [wordRedundancyEReal_def, hp0, hp'0]
      · simp only [wordRedundancyEReal_def, hp0, ↓reduceIte, hp'0, ← EReal.coe_sub,
          EReal.coe_le_coe_iff, ← EReal.coe_add] at hcn ⊢
        linarith

end Papers.arxiv_2401_13066
