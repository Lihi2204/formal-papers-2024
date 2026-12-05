module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs
public import Papers.arxiv_2409_06014.Deterministic
public import Papers.arxiv_2409_06014.PruneAndRankStage1
public import Papers.arxiv_2409_06014.PairwiseComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Repaired Stage 2 and Main Randomized Upper Bound (Theorem 10)

This module completes Section 4.2 of Trung Dang and Zhiyi Huang, *"Robust Max Selection"*
(`arXiv:2409.06014`): the repaired two-substage Stage 2 (`lem:prune-and-rank-stage-2`), the
complete `PruneAndRank` randomized algorithm (`alg:prune-and-rank`), and **Theorem 10**
(`thm:main-thm-randomized`, `main.tex:385-387`) proved unconditionally under standard Lean axioms.

## Main definitions

* `uniformSubsetOrPadAlg`: zero-query uniform `(2k+1)`-subset selection / padding.
* `repairedStage2ToT`, `repairedStage2Alg`: two-substage Stage 2 (`≤ k^{1+c} → ≤ 4k → T → S`).
* `pruneAndRankAlg`: full randomized algorithm composing `stage1Alg` and `repairedStage2Alg`.

## Main results

* `repairedStage2ToT_prob`, `repairedStage2Alg_prob` (repaired **Lemma 12**,
  `lem:prune-and-rank-stage-2`): keeps `I.max ∈ T` with probability `≥ 1 - 1 / k` and
  `I.max ∈ S` with probability `≥ 1 - (3 / 2) * k^{-c}` in at most `270 * k^{1+3c} * log k`
  queries.
* `main_thm_randomized` (**Theorem 10**, `thm:main-thm-randomized`): for all `0 < c ≤ 1`,
  `k ≥ 2`, `n > 2k + 1`, outputs `2k + 1` elements in at most `270 * (n + k^{1+3c} log k)`
  queries and succeeds with probability at least `1 - 8 * k^{-c} * log k`.
* `main_thm_randomized_small_k`, `main_thm_randomized_polylog`: small-`k` (`k ≤ 1`) and
  `O(n + k * polylog k)` specializations.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib Cslib.Probability

/-! ### Padding and Uniform `(2 * k + 1)`-Subset Selection (Line 14 of Algorithm 2) -/

/-- Deterministically pad a set `T` of size `≤ s` up to exact size `s` (when `s ≤ n`), using
zero queries. -/
noncomputable def padToSize {n : ℕ} (T : Finset (Fin n)) (s : ℕ) : Finset (Fin n) :=
  T ∪ ((Finset.univ \ T).toList.take (s - T.card)).toFinset

theorem subset_padToSize {n : ℕ} (T : Finset (Fin n)) (s : ℕ) : T ⊆ padToSize T s :=
  Finset.subset_union_left

theorem card_padToSize {n : ℕ} {T : Finset (Fin n)} {s : ℕ} (hTs : T.card ≤ s) (hsn : s ≤ n) :
    (padToSize T s).card = s := by
  set rem := ((Finset.univ \ T).toList.take (s - T.card)).toFinset
  have hdisj : Disjoint T rem := by
    rw [Finset.disjoint_left]
    intro x hxT hxrem
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hxrem)
    have hsdiff := Finset.mem_toList.mp hmem
    exact (Finset.mem_sdiff.mp hsdiff).2 hxT
  have hlen : (Finset.univ \ T).toList.length = n - T.card := by
    rw [Finset.length_toList, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hrem_card : rem.card = s - T.card := by
    rw [List.toFinset_card_of_nodup (Finset.nodup_toList _).take, List.length_take, hlen]
    omega
  rw [padToSize, Finset.card_union_of_disjoint hdisj, hrem_card]
  omega

/-- Zero-query randomized final selection (line 14 of Algorithm 2): if `|T| ≤ s`, pad `T` to
size `s`; if `s < |T|`, choose a uniformly random `s`-element subset of `T`. -/
noncomputable def uniformSubsetOrPadAlg {n : ℕ} (s : ℕ) (T : Finset (Fin n)) : RandAlg n :=
  if h : s ≤ T.card then
    have hne : (T.powersetCard s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      exact Nat.choose_pos h
    (PMF.uniformOfFinset (T.powersetCard s) hne).map DecisionTree.leaf
  else
    PMF.pure (DecisionTree.leaf (padToSize T s))

theorem uniformSubsetOrPadAlg_depth_zero {n : ℕ} (s : ℕ) (T : Finset (Fin n)) :
    (uniformSubsetOrPadAlg s T).DepthLe 0 := by
  intro t ht
  unfold uniformSubsetOrPadAlg at ht
  split_ifs at ht with h
  · rw [PMF.mem_support_map_iff] at ht
    rcases ht with ⟨S, _, rfl⟩
    simp [DecisionTree.depth_leaf]
  · rw [PMF.mem_support_pure_iff] at ht
    subst ht
    simp [DecisionTree.depth_leaf]

theorem uniformSubsetOrPadAlg_outputsSize {n : ℕ} {s : ℕ} (hsn : s ≤ n) (T : Finset (Fin n)) :
    (uniformSubsetOrPadAlg s T).OutputsSize s := by
  intro t ht G
  unfold uniformSubsetOrPadAlg at ht
  split_ifs at ht with h
  · rw [PMF.mem_support_map_iff] at ht
    rcases ht with ⟨S, hS, rfl⟩
    rw [PMF.mem_support_uniformOfFinset_iff] at hS
    simpa [DecisionTree.eval_leaf] using (Finset.mem_powersetCard.mp hS).2
  · rw [PMF.mem_support_pure_iff] at ht
    subst ht
    simpa [DecisionTree.eval_leaf] using card_padToSize (by omega) hsn

/-- Given `m ∈ T` and `1 ≤ s ≤ n`, `uniformSubsetOrPadAlg s T` includes `m` with probability at
least `min 1 (s / |T|)` (in particular `≥ s / max s |T|`). -/
theorem uniformSubsetOrPadAlg_mem_prob {n : ℕ} {s : ℕ} (hs : 1 ≤ s) (T : Finset (Fin n))
    {m : Fin n} (hm : m ∈ T) (G : CompGraph n) :
    (s : ℝ) / (max s T.card : ℝ) ≤
      ((uniformSubsetOrPadAlg s T).toOuterMeasure {t : DetAlg n | m ∈ t.eval G}).toReal := by
  classical
  unfold uniformSubsetOrPadAlg
  split_ifs with h
  · rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    have hmax : (max s T.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast max_eq_right h
    rw [hmax]
    -- Count s-subsets of T containing m: equals C(|T| - 1, s - 1).
    have hcnt : ((T.powersetCard s).filter fun S ↦
        S ∈ DecisionTree.leaf ⁻¹' {t : DetAlg n | m ∈ t.eval G}).card =
        (T.card - 1).choose (s - 1) := by
      have hbij : ((T.powersetCard s).filter fun S ↦ m ∈ S).card =
          ((T.erase m).powersetCard (s - 1)).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase m) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSpow, hmS⟩ := Finset.mem_filter.mp hS
          obtain ⟨hST, hScard⟩ := Finset.mem_powersetCard.mp hSpow
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase m hST, ?_⟩
          rw [Finset.card_erase_of_mem hmS, hScard]
        · intro A hA B hB heq
          have hmA : m ∈ A := (Finset.mem_filter.mp hA).2
          have hmB : m ∈ B := (Finset.mem_filter.mp hB).2
          rw [← Finset.insert_erase hmA, ← Finset.insert_erase hmB, heq]
        · intro R hR
          obtain ⟨hRT, hRcard⟩ := Finset.mem_powersetCard.mp hR
          have hmR : m ∉ R := fun hm' ↦ (Finset.mem_erase.mp (hRT hm')).1 rfl
          refine ⟨insert m R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self m R⟩, Finset.erase_insert hmR⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxR
            · exact hm
            · exact (Finset.mem_erase.mp (hRT hxR)).2
          · rw [Finset.card_insert_of_notMem hmR, hRcard]; omega
      have hfilt : ((T.powersetCard s).filter fun S ↦
          S ∈ DecisionTree.leaf ⁻¹' {t : DetAlg n | m ∈ t.eval G}) =
          (T.powersetCard s).filter fun S ↦ m ∈ S := by
        ext S
        simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_ofPred_eq, DecisionTree.eval_leaf]
      rw [hfilt, hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hm]
    rw [hcnt, Finset.card_powersetCard]
    -- Use the absorption identity: |T| * C(|T| - 1, s - 1) = s * C(|T|, s).
    have habs : T.card * (T.card - 1).choose (s - 1) = s * T.card.choose s := by
      have h1 := Nat.choose_mul_factorial_mul_factorial h
      have h2 := Nat.choose_mul_factorial_mul_factorial (show s - 1 ≤ T.card - 1 by omega)
      have hsub : T.card - 1 - (s - 1) = T.card - s := by omega
      rw [hsub] at h2
      have hfT : T.card.factorial = T.card * (T.card - 1).factorial := by
        cases hT : T.card with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      have hfs : s.factorial = s * (s - 1).factorial := by
        cases hs' : s with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      have hfac_pos : 0 < (s - 1).factorial * (T.card - s).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul : (T.card * (T.card - 1).choose (s - 1)) *
          ((s - 1).factorial * (T.card - s).factorial) =
          (s * T.card.choose s) * ((s - 1).factorial * (T.card - s).factorial) := by
        calc (T.card * (T.card - 1).choose (s - 1)) * ((s - 1).factorial * (T.card - s).factorial)
            = T.card * ((T.card - 1).choose (s - 1) * (s - 1).factorial * (T.card - s).factorial) :=
              by ring
          _ = T.card * (T.card - 1).factorial := by rw [h2]
          _ = T.card.factorial := hfT.symm
          _ = T.card.choose s * s.factorial * (T.card - s).factorial := h1.symm
          _ = T.card.choose s * (s * (s - 1).factorial) * (T.card - s).factorial := by rw [hfs]
          _ = (s * T.card.choose s) * ((s - 1).factorial * (T.card - s).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
    have hch_pos : (0 : ℝ) < (T.card.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hT_pos hch_pos]
    have hcast : (T.card : ℝ) * ((T.card - 1).choose (s - 1) : ℝ) =
        (s : ℝ) * (T.card.choose s : ℝ) := by exact_mod_cast habs
    linarith
  · have hmem_pad : m ∈ padToSize T s := subset_padToSize T s hm
    have h1 : ((PMF.pure (DecisionTree.leaf (padToSize T s))).toOuterMeasure
        {t : DetAlg n | m ∈ t.eval G}).toReal = 1 := by
      have hmem : DecisionTree.leaf (padToSize T s) ∈ {t : DetAlg n | m ∈ t.eval G} := by
        simpa [DecisionTree.eval_leaf] using hmem_pad
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hmem]
    rw [h1]
    have hmax : (max s T.card : ℝ) = (s : ℝ) := by
      exact_mod_cast max_eq_left (le_of_lt (not_le.mp h))
    rw [hmax, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-! ### Repaired Two-Substage Stage 2 (`lem:prune-and-rank-stage-2`) and Full `PruneAndRank` -/

/-- Coarse substage (2a) sample count `q_a = ⌈4 * k^{2c} * log k⌉`. -/
noncomputable def stage2CoarseQ (k : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil (4 * (k : ℝ) ^ (2 * c) * Real.log k)

/-- Fine substage (2b) sample count `q_b = ⌈64 * k^{2c} * log k⌉`. -/
noncomputable def stage2FineQ (k : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil (64 * (k : ℝ) ^ (2 * c) * Real.log k)

/-- Target size of `T` after fine substage (2b): `2 * k + ⌊k^{1 - c}⌋ + 1`. -/
noncomputable def stage2TargetSize (k : ℕ) (c : ℝ) : ℕ :=
  2 * k + Nat.floor ((k : ℝ) ^ (1 - c)) + 1

/-- Two-substage Stage 2 producing the candidate set `T` of size `≤ 2 * k + ⌊k^{1-c}⌋ + 1`:
* If `|X| ≤ 2 * k + 1` or `|X| > ⌊k^{1 + c}⌋`, return `X` immediately (0 queries).
* Otherwise run coarse rank-sampling (`|X| → 3 * k + 1`) followed by fine rank-sampling
  (`|X''| → 2 * k + ⌊k^{1 - c}⌋ + 1`). -/
noncomputable def repairedStage2ToT {n : ℕ} (k : ℕ) (c : ℝ) (X : Finset (Fin n)) : RandAlg n :=
  if hlo : 2 * k + 1 < X.card then
    if hhi : X.card ≤ Nat.floor ((k : ℝ) ^ (1 + c)) then
      have hX2 : 2 ≤ X.card := by omega
      (rankSubstageAlg X hX2 (stage2CoarseQ k c) (3 * k + 1)).bind fun t_a ↦
        treeBindPMF t_a fun X'' ↦
          if h2 : 2 ≤ X''.card ∧ X''.card ≤ 4 * k then
            rankSubstageAlg X'' h2.1 (stage2FineQ k c) (stage2TargetSize k c)
          else PMF.pure (DecisionTree.leaf X'')
    else PMF.pure (DecisionTree.leaf X)
  else PMF.pure (DecisionTree.leaf X)

/-- Complete repaired Stage 2 algorithm: compute `T` via `repairedStage2ToT` and then pick a
uniformly random `(2 * k + 1)`-element subset (or pad if `|T| ≤ 2 * k + 1`). -/
noncomputable def repairedStage2Alg {n : ℕ} (k : ℕ) (c : ℝ) (X : Finset (Fin n)) : RandAlg n :=
  (repairedStage2ToT k c X).bind fun t_T ↦
    treeBindPMF t_T (uniformSubsetOrPadAlg (2 * k + 1))

/-- Query bound for `repairedStage2ToT`: deterministically at most `270 * k^{1 + 3c} * log k`
queries (for all `k ≥ 2`, `0 < c`, and any input set `X`). -/
theorem repairedStage2ToT_depth_le {n k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c)
    (X : Finset (Fin n)) :
    ∀ t ∈ (repairedStage2ToT k c X).support,
      (t.depth : ℝ) ≤ 270 * (k : ℝ) ^ (1 + 3 * c) * Real.log k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hlog2 := Real.log_two_gt_d9
  have hlogk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hpow2c : (1 : ℝ) ≤ (k : ℝ) ^ (2 * c) := Real.one_le_rpow hk_ge1 (by linarith)
  have hpowc : (1 : ℝ) ≤ (k : ℝ) ^ c := Real.one_le_rpow hk_ge1 (le_of_lt hc0)
  have hqa_le : (stage2CoarseQ k c : ℝ) ≤ 6 * (k : ℝ) ^ (2 * c) * Real.log k := by
    have hlt : (stage2CoarseQ k c : ℝ) < 4 * (k : ℝ) ^ (2 * c) * Real.log k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hqb_le : (stage2FineQ k c : ℝ) ≤ 66 * (k : ℝ) ^ (2 * c) * Real.log k := by
    have hlt : (stage2FineQ k c : ℝ) < 64 * (k : ℝ) ^ (2 * c) * Real.log k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  intro t ht
  unfold repairedStage2ToT at ht
  split_ifs at ht with hlo hhi
  · rw [PMF.mem_support_bind_iff] at ht
    rcases ht with ⟨t_a, ht_a, ht_b⟩
    have hd_a : t_a.depth ≤ X.card * stage2CoarseQ k c :=
      rankSubstageAlg_depth_le X (by omega) (stage2CoarseQ k c) (3 * k + 1) t_a ht_a
    have hd_b : ∀ X'' : Finset (Fin n), ∀ u ∈
        (if h2 : 2 ≤ X''.card ∧ X''.card ≤ 4 * k then
          rankSubstageAlg X'' h2.1 (stage2FineQ k c) (stage2TargetSize k c)
        else PMF.pure (DecisionTree.leaf X'')).support, u.depth ≤ 4 * k * stage2FineQ k c := by
      intro X'' u hu
      split_ifs at hu with h2
      · exact le_trans (rankSubstageAlg_depth_le X'' h2.1 (stage2FineQ k c)
            (stage2TargetSize k c) u hu) (Nat.mul_le_mul_right _ h2.2)
      · rw [PMF.mem_support_pure_iff] at hu
        subst hu; simp [DecisionTree.depth_leaf]
    have hd_tot := treeBindPMF_depth_le _ _ hd_b t ht_b
    have hX_le : (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c) :=
      le_trans (by exact_mod_cast hhi) (Nat.floor_le (by positivity))
    have hpow_prod : (k : ℝ) ^ (1 + c) * (k : ℝ) ^ (2 * c) = (k : ℝ) ^ (1 + 3 * c) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hk_le_1c : (k : ℝ) ≤ (k : ℝ) ^ (1 + c) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]; nlinarith
    have hcast_tot : (t.depth : ℝ) ≤
        (X.card : ℝ) * (stage2CoarseQ k c : ℝ) + 4 * (k : ℝ) * (stage2FineQ k c : ℝ) := by
      have : t.depth ≤ X.card * stage2CoarseQ k c + 4 * k * stage2FineQ k c := by omega
      exact_mod_cast this
    have h1 : (X.card : ℝ) * (stage2CoarseQ k c : ℝ) ≤
        6 * (k : ℝ) ^ (1 + 3 * c) * Real.log k := by
      calc (X.card : ℝ) * (stage2CoarseQ k c : ℝ)
          ≤ (k : ℝ) ^ (1 + c) * (6 * (k : ℝ) ^ (2 * c) * Real.log k) :=
            mul_le_mul hX_le hqa_le (by positivity) (by positivity)
        _ = 6 * ((k : ℝ) ^ (1 + c) * (k : ℝ) ^ (2 * c)) * Real.log k := by ring
        _ = 6 * (k : ℝ) ^ (1 + 3 * c) * Real.log k := by rw [hpow_prod]
    have h2 : 4 * (k : ℝ) * (stage2FineQ k c : ℝ) ≤
        264 * (k : ℝ) ^ (1 + 3 * c) * Real.log k := by
      calc 4 * (k : ℝ) * (stage2FineQ k c : ℝ)
          ≤ 4 * (k : ℝ) ^ (1 + c) * (66 * (k : ℝ) ^ (2 * c) * Real.log k) := by
            gcongr
        _ = 264 * ((k : ℝ) ^ (1 + c) * (k : ℝ) ^ (2 * c)) * Real.log k := by ring
        _ = 264 * (k : ℝ) ^ (1 + 3 * c) * Real.log k := by rw [hpow_prod]
    linarith
  · rw [PMF.mem_support_pure_iff] at ht; subst ht
    simp only [DecisionTree.depth_leaf, Nat.cast_zero]; positivity
  · rw [PMF.mem_support_pure_iff] at ht; subst ht
    simp only [DecisionTree.depth_leaf, Nat.cast_zero]; positivity

theorem repairedStage2Alg_depth_le {n k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c)
    (X : Finset (Fin n)) :
    ∀ t ∈ (repairedStage2Alg k c X).support,
      (t.depth : ℝ) ≤ 270 * (k : ℝ) ^ (1 + 3 * c) * Real.log k := by
  intro t ht
  rw [repairedStage2Alg, PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨t_T, ht_T, ht_S⟩
  have h1 := treeBindPMF_depth_le t_T (uniformSubsetOrPadAlg (2 * k + 1))
    (fun T u hu ↦ uniformSubsetOrPadAlg_depth_zero (2 * k + 1) T u hu) t ht_S
  have h2 := repairedStage2ToT_depth_le hk hc0 X t_T ht_T
  have hcast : (t.depth : ℝ) ≤ (t_T.depth : ℝ) := by
    exact_mod_cast (show t.depth ≤ t_T.depth by omega)
  linarith

theorem repairedStage2Alg_outputsSize {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (c : ℝ)
    (X : Finset (Fin n)) : (repairedStage2Alg k c X).OutputsSize (2 * k + 1) := by
  intro t ht G
  rw [repairedStage2Alg, PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨t_T, _, ht_S⟩
  exact treeBindPMF_eval_prop t_T (uniformSubsetOrPadAlg (2 * k + 1))
    (fun S ↦ S.card = 2 * k + 1)
    (fun T u hu ↦ uniformSubsetOrPadAlg_outputsSize hkn T u hu) t ht_S G

/-- Probability composition law for `μ₁.bind (fun t₁ ↦ treeBindPMF t₁ f)`: if `μ₁` satisfies
`P₁` with probability `≥ p₁` and `f X` satisfies `P₂` with probability `≥ p₂` whenever `P₁ X`,
then the composed algorithm satisfies `P₂` with probability `≥ p₁ * p₂`. -/
private theorem bind_treeBindPMF_event_ge {n : ℕ} (μ₁ : RandAlg n)
    (f : Finset (Fin n) → RandAlg n) (G : CompGraph n)
    (P₁ P₂ : Finset (Fin n) → Prop) {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂)
    (h1 : p₁ ≤ (μ₁.toOuterMeasure {t : DetAlg n | P₁ (t.eval G)}).toReal)
    (h2 : ∀ X : Finset (Fin n), P₁ X →
      p₂ ≤ ((f X).toOuterMeasure {t : DetAlg n | P₂ (t.eval G)}).toReal) :
    p₁ * p₂ ≤ ((μ₁.bind fun t₁ ↦ treeBindPMF t₁ f).toOuterMeasure
      {t : DetAlg n | P₂ (t.eval G)}).toReal := by
  classical
  set E₁ : Set (DetAlg n) := {t | P₁ (t.eval G)}
  set E₂ : Set (DetAlg n) := {t | P₂ (t.eval G)}
  have henn : ENNReal.ofReal (p₁ * p₂) ≤
      (μ₁.bind fun t₁ ↦ treeBindPMF t₁ f).toOuterMeasure E₂ := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ t₁ : DetAlg n,
        μ₁ t₁ * Set.indicator E₁ (fun _ ↦ ENNReal.ofReal p₂) t₁ ≤
        μ₁ t₁ * (treeBindPMF t₁ f).toOuterMeasure E₂ := by
      intro t₁
      gcongr
      by_cases ht1 : t₁ ∈ E₁
      · rw [Set.indicator_of_mem ht1]
        have hmap : (treeBindPMF t₁ f).toOuterMeasure E₂ = (f (t₁.eval G)).toOuterMeasure E₂ := by
          have hpre : E₂ = (fun u : DetAlg n ↦ u.eval G) ⁻¹' {S | P₂ S} := rfl
          rw [hpre, ← PMF.toOuterMeasure_map_apply, treeBindPMF_map_eval,
            PMF.toOuterMeasure_map_apply]
        rw [hmap]
        have hle := h2 (t₁.eval G) ht1
        have hfin : (f (t₁.eval G)).toOuterMeasure E₂ ≠ ⊤ :=
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hle
      · simp [ht1]
    calc ENNReal.ofReal (p₁ * p₂)
        = ENNReal.ofReal p₁ * ENNReal.ofReal p₂ := ENNReal.ofReal_mul hp1
      _ ≤ μ₁.toOuterMeasure E₁ * ENNReal.ofReal p₂ := by
          gcongr
          have hfin : μ₁.toOuterMeasure E₁ ≠ ⊤ :=
            Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal h1
      _ = (∑' t₁ : DetAlg n, E₁.indicator (fun t ↦ μ₁ t) t₁) * ENNReal.ofReal p₂ := by
          rw [PMF.toOuterMeasure_apply]
      _ = ∑' t₁ : DetAlg n, μ₁ t₁ * Set.indicator E₁ (fun _ ↦ ENNReal.ofReal p₂) t₁ := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun t₁ ↦ ?_
          by_cases ht1 : t₁ ∈ E₁ <;> simp [ht1]
      _ ≤ ∑' t₁ : DetAlg n, μ₁ t₁ * (treeBindPMF t₁ f).toOuterMeasure E₂ :=
          tsum_le_tsum hstep
  have hfin_tot : (μ₁.bind fun t₁ ↦ treeBindPMF t₁ f).toOuterMeasure E₂ ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have := ENNReal.toReal_mono hfin_tot henn
  rwa [ENNReal.toReal_ofReal (mul_nonneg hp1 hp2)] at this

/-- **Repaired Lemma 12 (Part 1)** (`lem:prune-and-rank-stage-2`, `main.tex:443-445`):
starting from any set `X` with `|X| ≤ k^{1 + c}` containing the uncorrupted maximum `I.max`,
the two-substage procedure `repairedStage2ToT` produces a set `T` of size at most
`2 * k + ⌊k^{1 - c}⌋ + 1` containing `I.max` with probability at least `1 - 1 / k`. -/
theorem repairedStage2ToT_prob {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 < n)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (I : Instance n k) (X : Finset (Fin n))
    (hmX : I.max (by omega) ∈ X) (hX_ub : (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c)) :
    1 - 1 / (k : ℝ) ≤
      ((repairedStage2ToT k c X).toOuterMeasure
        {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
          (t.eval I.graph).card ≤ stage2TargetSize k c}).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  unfold repairedStage2ToT
  by_cases hlo : 2 * k + 1 < X.card
  · have hhi : X.card ≤ Nat.floor ((k : ℝ) ^ (1 + c)) := Nat.le_floor hX_ub
    simp only [hlo, hhi, ↓reduceDIte]
    have hX2 : 2 ≤ X.card := by omega
    -- Since 2k + 1 < |X| ≤ k^(1+c) ≤ k^2, we necessarily have 3 ≤ k!
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k = 2 := by omega
      subst hk2
      have hpow : (2 : ℝ) ^ (1 + c) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + c) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hcard_gt : (5 : ℝ) < (X.card : ℝ) := by exact_mod_cast hlo
      norm_num at hX_ub
      linarith
    -- Stage 2a: coarse pruning X → X'' (|X''| = min |X| (3k+1) ∈ [2, 4k]), failure ≤ 1/(2k).
    have h2a : 1 - 1 / (2 * (k : ℝ)) ≤
        ((rankSubstageAlg X hX2 (stage2CoarseQ k c) (3 * k + 1)).toOuterMeasure
          {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
            2 ≤ (t.eval I.graph).card ∧ (t.eval I.graph).card ≤ 4 * k}).toReal := by
      have hsub : {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧ t.eval I.graph ⊆ X ∧
            (t.eval I.graph).card = min X.card (3 * k + 1)} ⊆
          {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
            2 ≤ (t.eval I.graph).card ∧ (t.eval I.graph).card ≤ 4 * k} := by
        rintro t ⟨h1, _, h3⟩
        exact ⟨h1, by omega, by omega⟩
      have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
        (rankSubstageAlg X hX2 (stage2CoarseQ k c) (3 * k + 1)) hsub
      have hbase := rankSubstageAlg_mem_max (by omega) I X hX2 hmX (stage2CoarseQ k c) (3 * k + 1)
        (Δ := (k : ℝ)) (δ := 1 / (k : ℝ) ^ (4 : ℕ)) (by positivity)
        (by rw [Nat.floor_natCast]; omega)
        (fun o ho hgap ↦ by
          have hne : o ≠ I.max (by omega) := by
            intro heq; subst heq; linarith
          exact pairwiseComparison_coarse hk hc0 I.graph X hX2 hX_ub ho hmX hne hgap
            (Nat.le_ceil _))
      have hfail_le : (X.card : ℝ) * (1 / (k : ℝ) ^ (4 : ℕ)) ≤ 1 / (2 * (k : ℝ)) := by
        have hpow : (k : ℝ) ^ (1 + c) ≤ (k : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega))
            (by norm_num; linarith)
        have hX_le_k2 : (X.card : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := le_trans hX_ub hpow
        have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have h1 : (X.card : ℝ) * (1 / (k : ℝ) ^ (4 : ℕ)) ≤
            (k : ℝ) ^ (2 : ℕ) * (1 / (k : ℝ) ^ (4 : ℕ)) := by gcongr
        have h2 : (k : ℝ) ^ (2 : ℕ) * (1 / (k : ℝ) ^ (4 : ℕ)) = 1 / (k : ℝ) ^ (2 : ℕ) := by
          field_simp
        have h3 : 1 / (k : ℝ) ^ (2 : ℕ) ≤ 1 / (2 * (k : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
      linarith
    -- Stage 2b: fine pruning X'' → T (|T| ≤ stage2TargetSize k c), failure ≤ 1/(2k).
    have h2b : ∀ X'' : Finset (Fin n),
        (I.max (by omega) ∈ X'' ∧ 2 ≤ X''.card ∧ X''.card ≤ 4 * k) →
        1 - 1 / (2 * (k : ℝ)) ≤
        ((if h2 : 2 ≤ X''.card ∧ X''.card ≤ 4 * k then
            rankSubstageAlg X'' h2.1 (stage2FineQ k c) (stage2TargetSize k c)
          else PMF.pure (DecisionTree.leaf X'')).toOuterMeasure
          {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
            (t.eval I.graph).card ≤ stage2TargetSize k c}).toReal := by
      rintro X'' ⟨hm'', h2lo, h2hi⟩
      simp only [h2lo, h2hi, and_self, ↓reduceDIte]
      have hsub : {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧ t.eval I.graph ⊆ X'' ∧
            (t.eval I.graph).card = min X''.card (stage2TargetSize k c)} ⊆
          {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
            (t.eval I.graph).card ≤ stage2TargetSize k c} := by
        rintro t ⟨h1, _, h3⟩
        exact ⟨h1, by omega⟩
      have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
        (rankSubstageAlg X'' h2lo (stage2FineQ k c) (stage2TargetSize k c)) hsub
      have hbase := rankSubstageAlg_mem_max (by omega) I X'' h2lo hm'' (stage2FineQ k c)
        (stage2TargetSize k c) (Δ := (k : ℝ) ^ (1 - c)) (δ := 1 / (k : ℝ) ^ (4 : ℕ))
        (by positivity) le_rfl
        (fun o ho hgap ↦ by
          have hne : o ≠ I.max (by omega) := by
            intro heq; subst heq
            have hpos : (0 : ℝ) < (k : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hk_pos _
            linarith
          exact pairwiseComparison_fine hk hc0 I.graph X'' h2lo h2hi ho hm'' hne hgap
            (Nat.le_ceil _))
      have hfail_le : (X''.card : ℝ) * (1 / (k : ℝ) ^ (4 : ℕ)) ≤ 1 / (2 * (k : ℝ)) := by
        have hX''_cast : (X''.card : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h2hi
        have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have h1 : (X''.card : ℝ) * (1 / (k : ℝ) ^ (4 : ℕ)) ≤
            4 * (k : ℝ) * (1 / (k : ℝ) ^ (4 : ℕ)) := by gcongr
        have h2 : 4 * (k : ℝ) * (1 / (k : ℝ) ^ (4 : ℕ)) = 4 / (k : ℝ) ^ (3 : ℕ) := by
          field_simp
        have h3 : 4 / (k : ℝ) ^ (3 : ℕ) ≤ 1 / (2 * (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (9 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
          nlinarith [show (k : ℝ) ^ (3 : ℕ) = (k : ℝ) * (k : ℝ) ^ (2 : ℕ) by ring]
        linarith
      linarith
    have hp_nn : 0 ≤ 1 - 1 / (2 * (k : ℝ)) := by
      have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hcomp := bind_treeBindPMF_event_ge
      (rankSubstageAlg X hX2 (stage2CoarseQ k c) (3 * k + 1))
      (fun X'' ↦ if h2 : 2 ≤ X''.card ∧ X''.card ≤ 4 * k then
        rankSubstageAlg X'' h2.1 (stage2FineQ k c) (stage2TargetSize k c)
      else PMF.pure (DecisionTree.leaf X''))
      I.graph
      (fun X'' ↦ I.max (by omega) ∈ X'' ∧ 2 ≤ X''.card ∧ X''.card ≤ 4 * k)
      (fun T ↦ I.max (by omega) ∈ T ∧ T.card ≤ stage2TargetSize k c)
      hp_nn hp_nn h2a h2b
    have hsq : 1 - 1 / (k : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) * (1 - 1 / (2 * (k : ℝ))) := by
      have : (1 - 1 / (2 * (k : ℝ))) * (1 - 1 / (2 * (k : ℝ))) =
          1 - 1 / (k : ℝ) + (1 / (2 * (k : ℝ))) ^ 2 := by ring
      nlinarith
    linarith
  · simp only [hlo, ↓reduceDIte]
    have hmem : DecisionTree.leaf X ∈
        {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
          (t.eval I.graph).card ≤ stage2TargetSize k c} := by
      refine ⟨hmX, ?_⟩
      simp only [DecisionTree.eval_leaf, stage2TargetSize]
      omega
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith

/-- **Repaired Lemma 12 (Part 2)** (`lem:prune-and-rank-stage-2`, `main.tex:443-445`):
under the same Stage-2 assumptions, the final `(2 * k + 1)`-element set returned by
`repairedStage2Alg` contains the uncorrupted maximum with probability at least
`1 - (3 / 2) * k^{-c}`. -/
theorem repairedStage2Alg_prob {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 < n)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (I : Instance n k) (X : Finset (Fin n))
    (hmX : I.max (by omega) ∈ X) (hX_ub : (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c)) :
    1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤
      (repairedStage2Alg k c X).successProb I (by omega) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hT := repairedStage2ToT_prob hk hkn hc0 hc1 I X hmX hX_ub
  have hS : ∀ T : Finset (Fin n),
      (I.max (by omega) ∈ T ∧ T.card ≤ stage2TargetSize k c) →
      1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤
        ((uniformSubsetOrPadAlg (2 * k + 1) T).toOuterMeasure
          {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph}).toReal := by
    rintro T ⟨hmT, hT_le⟩
    have hbase := uniformSubsetOrPadAlg_mem_prob (s := 2 * k + 1) (by omega) T hmT I.graph
    refine le_trans ?_ hbase
    have hmax_le : max ((2 * k + 1 : ℕ) : ℝ) (T.card : ℝ) ≤ (stage2TargetSize k c : ℝ) := by
      have hnat : max (2 * k + 1) T.card ≤ stage2TargetSize k c := by
        unfold stage2TargetSize at hT_le ⊢
        exact max_le (by omega) hT_le
      exact_mod_cast hnat
    have hmax_pos : (0 : ℝ) < max ((2 * k + 1 : ℕ) : ℝ) (T.card : ℝ) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hfl_le : (Nat.floor ((k : ℝ) ^ (1 - c)) : ℝ) ≤ (k : ℝ) ^ (1 - c) :=
      Nat.floor_le (by positivity)
    have hst_cast : (stage2TargetSize k c : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) + (Nat.floor ((k : ℝ) ^ (1 - c)) : ℝ) := by
      unfold stage2TargetSize; push_cast; ring
    have hratio : 1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤
        ((2 * k + 1 : ℕ) : ℝ) / (stage2TargetSize k c : ℝ) := by
      rw [le_div_iff₀ (by rw [hst_cast]; positivity)]
      rw [hst_cast]
      have hpow_mul : (k : ℝ) ^ (-c) * (k : ℝ) = (k : ℝ) ^ (1 - c) := by
        calc (k : ℝ) ^ (-c) * (k : ℝ) = (k : ℝ) ^ (-c) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (k : ℝ) ^ (-c + 1) := (Real.rpow_add hk_pos (-c) 1).symm
          _ = (k : ℝ) ^ (1 - c) := by congr 1; ring
      have h2k : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      have h1 : (1 / 2 : ℝ) * (k : ℝ) ^ (-c) * (2 * (k : ℝ) + 1) ≥ (k : ℝ) ^ (1 - c) := by
        have hpos_kc : 0 ≤ (k : ℝ) ^ (-c) := by positivity
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.floor ((k : ℝ) ^ (1 - c)))]
    exact le_trans hratio (div_le_div_of_nonneg_left (by positivity) hmax_pos hmax_le)
  have hp1_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
    linarith
  have hp2_nn : 0 ≤ 1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-c) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hkc : (k : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by linarith)
    linarith
  have hcomp := bind_treeBindPMF_event_ge (repairedStage2ToT k c X)
    (uniformSubsetOrPadAlg (2 * k + 1)) I.graph
    (fun T ↦ I.max (by omega) ∈ T ∧ T.card ≤ stage2TargetSize k c)
    (fun S ↦ I.max (by omega) ∈ S) hp1_nn hp2_nn hT hS
  have hinv_le : 1 / (k : ℝ) ≤ (k : ℝ) ^ (-c) := by
    rw [one_div, ← Real.rpow_neg_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (by linarith)
  have hprod : 1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤
      (1 - 1 / (k : ℝ)) * (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-c)) := by
    have : (1 - 1 / (k : ℝ)) * (1 - (1 / 2 : ℝ) * (k : ℝ) ^ (-c)) =
        1 - 1 / (k : ℝ) - (1 / 2 : ℝ) * (k : ℝ) ^ (-c) +
        (1 / (k : ℝ)) * ((1 / 2 : ℝ) * (k : ℝ) ^ (-c)) := by ring
    have hpos : 0 ≤ (1 / (k : ℝ)) * ((1 / 2 : ℝ) * (k : ℝ) ^ (-c)) := by positivity
    linarith
  rw [RandAlg.successProb_eq]
  exact le_trans hprod hcomp

/-- Full randomized algorithm `PruneAndRank` (`alg:prune-and-rank` with the two-substage
Stage-2 repair): compose `stage1Alg` and `repairedStage2Alg` via `treeBindPMF`. -/
noncomputable def pruneAndRankAlg (n k : ℕ) (hn : 0 < n) (c : ℝ) : RandAlg n :=
  (stage1Alg n k hn c).bind fun t₁ ↦ treeBindPMF t₁ (repairedStage2Alg k c)

theorem pruneAndRankAlg_outputsSize {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (c : ℝ) :
    (pruneAndRankAlg n k (by omega) c).OutputsSize (2 * k + 1) := by
  intro t ht G
  rw [pruneAndRankAlg, PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨t₁, _, ht₂⟩
  exact treeBindPMF_eval_prop t₁ (repairedStage2Alg k c) (fun S ↦ S.card = 2 * k + 1)
    (fun X u hu ↦ repairedStage2Alg_outputsSize hkn c X u hu) t ht₂ G

theorem pruneAndRankAlg_depth_le {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) :
    ∀ t ∈ (pruneAndRankAlg n k hn c).support,
      (t.depth : ℝ) ≤ 270 * ((n : ℝ) + (k : ℝ) ^ (1 + 3 * c) * Real.log k) := by
  intro t ht
  rw [pruneAndRankAlg, PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨t₁, ht₁, ht₂⟩
  have hd1 : t₁.depth ≤ 3 * n := stage1Alg_depth_le hn hk hc0 t₁ ht₁
  have hd2 : ∀ X : Finset (Fin n), ∀ u ∈ (repairedStage2Alg k c X).support,
      u.depth ≤ Nat.floor (270 * (k : ℝ) ^ (1 + 3 * c) * Real.log k) := by
    intro X u hu
    exact Nat.le_floor (repairedStage2Alg_depth_le hk hc0 X u hu)
  have htot := treeBindPMF_depth_le t₁ (repairedStage2Alg k c) hd2 t ht₂
  have hfl : (Nat.floor (270 * (k : ℝ) ^ (1 + 3 * c) * Real.log k) : ℝ) ≤
      270 * (k : ℝ) ^ (1 + 3 * c) * Real.log k :=
    Nat.floor_le (by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      positivity)
  have hcast : (t.depth : ℝ) ≤ (t₁.depth : ℝ) +
      (Nat.floor (270 * (k : ℝ) ^ (1 + 3 * c) * Real.log k) : ℝ) := by exact_mod_cast htot
  have hd1_cast : (t₁.depth : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hd1
  linarith

/-- **Theorem 10** (`thm:main-thm-randomized`, `main.tex:385-387`): there exist universal
constants `C_p = 8` and `C_q = 270` such that for every `0 < c ≤ 1`, `k ≥ 2`, and `n > 2k + 1`,
`pruneAndRankAlg` is a randomized comparison-query algorithm outputting a set of size `2k + 1`
using at most `C_q * (n + k^{1 + 3c} * log k)` queries and including the uncorrupted maximum
with probability at least `1 - C_p * k^{-c} * log k` on every valid `Instance n k`. -/
theorem main_thm_randomized :
    ∃ (C_p C_q : ℝ), 0 < C_p ∧ 0 < C_q ∧
      ∀ {c : ℝ}, 0 < c → c ≤ 1 →
      ∀ {n k : ℕ}, 2 ≤ k → (hkn : 2 * k + 1 < n) →
      ∃ μ : RandAlg n,
        μ.OutputsSize (2 * k + 1) ∧
        (∀ t ∈ μ.support, (t.depth : ℝ) ≤ C_q * ((n : ℝ) + (k : ℝ) ^ (1 + 3 * c) * Real.log k)) ∧
        ∀ I : Instance n k, 1 - C_p * (k : ℝ) ^ (-c) * Real.log k ≤ μ.successProb I (by omega) := by
  refine ⟨8, 270, by norm_num, by norm_num, fun {c} hc0 hc1 {n k} hk hkn ↦ ?_⟩
  refine ⟨pruneAndRankAlg n k (by omega) c,
    pruneAndRankAlg_outputsSize (by omega) c,
    pruneAndRankAlg_depth_le (by omega) hk hc0,
    fun I ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog2 := Real.log_two_gt_d9
  have hlogk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  -- If 1 - 5 * k^(-c) * log k < 0, then 1 - 8 * k^(-c) * log k < 0 ≤ successProb.
  by_cases hneg : 1 - 5 * (k : ℝ) ^ (-c) * Real.log k < 0
  · have hpos : 0 ≤ (k : ℝ) ^ (-c) * Real.log k := by positivity
    have hlt0 : 1 - 8 * (k : ℝ) ^ (-c) * Real.log k ≤ 0 := by linarith
    exact le_trans hlt0 ((pruneAndRankAlg n k (by omega) c).successProb_nonneg I (by omega))
  push Not at hneg
  have h1 := pruneAndRank_stage1_prob hk hkn hc1 I
  have h2 : ∀ X : Finset (Fin n),
      (I.max (by omega) ∈ X ∧ (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c)) →
      1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤
        ((repairedStage2Alg k c X).toOuterMeasure
          {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph}).toReal := by
    rintro X ⟨hmX, hX_ub⟩
    rw [← RandAlg.successProb_eq]
    exact repairedStage2Alg_prob hk hkn hc0 hc1 I X hmX hX_ub
  have hp2_nn : 0 ≤ 1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c) := by
    have h1 : (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤ 3 * (k : ℝ) ^ (-c) * Real.log k := by
      have hpow_nn : 0 ≤ (k : ℝ) ^ (-c) := by positivity
      nlinarith
    linarith
  have hcomp := bind_treeBindPMF_event_ge (stage1Alg n k (by omega) c)
    (repairedStage2Alg k c) I.graph
    (fun X ↦ I.max (by omega) ∈ X ∧ (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c))
    (fun S ↦ I.max (by omega) ∈ S) hneg hp2_nn h1 h2
  have h32 : (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤ 3 * (k : ℝ) ^ (-c) * Real.log k := by
    have hpow_nn : 0 ≤ (k : ℝ) ^ (-c) := by positivity
    nlinarith
  have hprod : 1 - 8 * (k : ℝ) ^ (-c) * Real.log k ≤
      (1 - 5 * (k : ℝ) ^ (-c) * Real.log k) * (1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c)) := by
    have hpos : 0 ≤ (5 * (k : ℝ) ^ (-c) * Real.log k) * ((3 / 2 : ℝ) * (k : ℝ) ^ (-c)) := by
      positivity
    nlinarith
  rw [RandAlg.successProb_eq]
  exact le_trans hprod hcomp

/-- Companion to Theorem 10 for small `k ≤ 1`: running `DetMaxFind` deterministically outputs
a `(2 * k + 1)`-element set containing the maximum with probability `1` using at most `3 * n`
queries. -/
theorem main_thm_randomized_small_k {n k : ℕ} (hk : k ≤ 1) (hkn : 2 * k + 1 < n) :
    ∃ μ : RandAlg n,
      μ.OutputsSize (2 * k + 1) ∧
      μ.DepthLe (3 * n) ∧
      ∀ I : Instance n k, μ.successProb I (by omega) = 1 := by
  refine ⟨PMF.pure (detMaxFindTree n k), ?_, ?_, ?_⟩
  · intro t ht
    rw [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    exact detMaxFindTree_outputsSize (by omega)
  · intro t ht
    rw [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    rw [detMaxFindTree_depth_eq (by omega)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> omega
  · intro I
    exact RandAlg.successProb_pure _ I (by omega) (detMaxFindTree_correct (by omega) I)

/-- Polylogarithmic specialization of Theorem 10 (`main.tex:389`): for any exponent `d : ℕ`,
setting `c = (d + 1) * log (log k) / log k` (whenever `1 < log k` and
`(d + 1) * log (log k) ≤ log k`) yields a randomized algorithm outputting `2k + 1` elements
containing the maximum with probability at least `1 - 8 / (log k)^d` using at most
`270 * (n + k * (log k)^(3 * d + 4))` queries. -/
theorem main_thm_randomized_polylog {d : ℕ} {n k : ℕ} (hk : 2 ≤ k)
    (hkn : 2 * k + 1 < n) (hlog1 : 1 < Real.log k)
    (hlog_cond : ((d + 1 : ℕ) : ℝ) * Real.log (Real.log k) ≤ Real.log k) :
    ∃ μ : RandAlg n,
      μ.OutputsSize (2 * k + 1) ∧
      (∀ t ∈ μ.support,
        (t.depth : ℝ) ≤ 270 * ((n : ℝ) + (k : ℝ) * (Real.log k) ^ (3 * d + 4))) ∧
      ∀ I : Instance n k,
        1 - 8 / (Real.log k) ^ d ≤ μ.successProb I (by omega) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log k := lt_trans zero_lt_one hlog1
  have hloglog_pos : 0 < Real.log (Real.log k) := Real.log_pos hlog1
  set c : ℝ := ((d + 1 : ℕ) : ℝ) * Real.log (Real.log k) / Real.log k
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hlogk_pos).mpr hlog_cond
  -- Exact identities: k^(-c) = (log k)^(-(d+1)) and k^(3c) = (log k)^(3(d+1)).
  have hk_pow_c : (k : ℝ) ^ c = (Real.log k) ^ (d + 1) := by
    rw [Real.rpow_def_of_pos hk_pos]
    have hmul : Real.log k * c = ((d + 1 : ℕ) : ℝ) * Real.log (Real.log k) := by
      dsimp [c]; field_simp
    rw [hmul, Real.exp_nat_mul, Real.exp_log hlogk_pos]
  have hk_pow_negc : (k : ℝ) ^ (-c) * Real.log k = 1 / (Real.log k) ^ d := by
    rw [Real.rpow_neg (le_of_lt hk_pos), hk_pow_c, pow_succ]
    field_simp
  have hk_pow_13c : (k : ℝ) ^ (1 + 3 * c) * Real.log k = (k : ℝ) * (Real.log k) ^ (3 * d + 4) := by
    rw [Real.rpow_add hk_pos, Real.rpow_one,
      show (3 : ℝ) * c = c * 3 by ring, Real.rpow_mul (le_of_lt hk_pos), hk_pow_c,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  refine ⟨pruneAndRankAlg n k (by omega) c,
    pruneAndRankAlg_outputsSize (by omega) c, ?_, ?_⟩
  · intro t ht
    have h := pruneAndRankAlg_depth_le (by omega) hk hc0 t ht
    rwa [hk_pow_13c] at h
  · intro I
    -- Reuse the exact proof from main_thm_randomized for pruneAndRankAlg n k c.
    have hlog2 := Real.log_two_gt_d9
    have hlogk_ge : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hprob : 1 - 8 * (k : ℝ) ^ (-c) * Real.log k ≤
        (pruneAndRankAlg n k (by omega) c).successProb I (by omega) := by
      by_cases hneg : 1 - 5 * (k : ℝ) ^ (-c) * Real.log k < 0
      · have hpos : 0 ≤ (k : ℝ) ^ (-c) * Real.log k := by positivity
        exact le_trans (by linarith)
          ((pruneAndRankAlg n k (by omega) c).successProb_nonneg I (by omega))
      push Not at hneg
      have h1 := pruneAndRank_stage1_prob hk hkn hc1 I
      have h2 : ∀ X : Finset (Fin n),
          (I.max (by omega) ∈ X ∧ (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c)) →
          1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤
            ((repairedStage2Alg k c X).toOuterMeasure
              {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph}).toReal := by
        rintro X ⟨hmX, hX_ub⟩
        rw [← RandAlg.successProb_eq]
        exact repairedStage2Alg_prob hk hkn hc0 hc1 I X hmX hX_ub
      have hp2_nn : 0 ≤ 1 - (3 / 2 : ℝ) * (k : ℝ) ^ (-c) := by
        have hpow_nn : 0 ≤ (k : ℝ) ^ (-c) := by positivity
        nlinarith
      have hcomp := bind_treeBindPMF_event_ge (stage1Alg n k (by omega) c)
        (repairedStage2Alg k c) I.graph
        (fun X ↦ I.max (by omega) ∈ X ∧ (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c))
        (fun S ↦ I.max (by omega) ∈ S) hneg hp2_nn h1 h2
      have hpos : 0 ≤ (5 * (k : ℝ) ^ (-c) * Real.log k) * ((3 / 2 : ℝ) * (k : ℝ) ^ (-c)) := by
        positivity
      have h32 : (3 / 2 : ℝ) * (k : ℝ) ^ (-c) ≤ 3 * (k : ℝ) ^ (-c) * Real.log k := by
        have hpow_nn : 0 ≤ (k : ℝ) ^ (-c) := by positivity
        nlinarith
      rw [RandAlg.successProb_eq]
      exact le_trans (by nlinarith) hcomp
    have hrw : 8 * (k : ℝ) ^ (-c) * Real.log k = 8 / (Real.log k) ^ d := by
      rw [mul_assoc, hk_pow_negc]; ring
    linarith

/-- Concrete non-vacuity witness for Theorem 10 on `(n = 20, k = 3, c = 1 / 2)`. -/
theorem randomized_ub_nonvacuity_witness :
    ∃ (I : Instance 20 3) (μ : RandAlg 20),
      μ.OutputsSize 7 ∧
      (∀ t ∈ μ.support, (t.depth : ℝ) ≤ 270 * (20 + (3 : ℝ) ^ (1 + 3 * (1 / 2 : ℝ)) * Real.log 3)) ∧
      1 - 8 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 3 ≤ μ.successProb I (by omega) := by
  refine ⟨Instance.transitive 20 3 (by omega), pruneAndRankAlg 20 3 (by omega) (1 / 2),
    pruneAndRankAlg_outputsSize (by omega) (1 / 2),
    pruneAndRankAlg_depth_le (by omega) (by omega) (by norm_num), ?_⟩
  have hlog2 := Real.log_two_gt_d9
  have hlog3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hpow_gt : (1 / 2 : ℝ) < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    refine one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _) ?_
    have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hnn : 0 ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hneg : 1 - 8 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log 3 ≤ 0 := by nlinarith
  exact le_trans hneg
    ((pruneAndRankAlg 20 3 (by omega) (1 / 2)).successProb_nonneg
      (Instance.transitive 20 3 (by omega)) (by omega))

end Papers.arxiv_2409_06014

end
