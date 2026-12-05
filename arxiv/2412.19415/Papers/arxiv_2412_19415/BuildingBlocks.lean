module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Building Blocks for DIPS: Bounded Weight Ratio and Subcritical Weight Data Structures

This module formalizes Section 3.1 and Appendix A of Jinchao Huang and Sibo Wang,
*DIPS: Optimal Dynamic Index for Poisson $\pi$ps Sampling* (`arXiv:2412.19415`):

- **Geometric-jump rejection sampler** (`geomJumpList`) and its conditioned nonempty variant
  (`condGeomJumpList`), with exact output distribution and exact closed-form expected time
  `1 + 3 * L.length * pBar`.
- **Dynamic array + position map** (`DynamicWeightArray`), matching Algorithm 3 (`main.tex:805-841`)
  with $O(t)$ space/init and $O(1)$ `changeWeight`, `insert`, and swap-with-last `delete`.
- **Lemma 1** (`wss_grs`, `main.tex:315-320`, `main.tex:796-868`): `lemma_bounded_weight_ratio`
  achieving $O(t)$ space/init, $O(1)$ expected query time ($\le 1 + 3 b$), and $O(1)$ updates.
- **Lemma 2** (`wss_naive`, `main.tex:324-332`): `lemma_subcritical_weight` (plus a filtered
  variant for dynamic non-significant chunks) achieving $O(t)$ space/init, $O(1)$ expected query
  time, and $O(1)$ updates.
- **Formalization Note witness** (`alg3_q_counterexample`): compiling disproof showing that the
  literal gate `q = W_T / W_S` in Algorithm 3 (`main.tex:800, 845-858`) does not reproduce the
  target PPS probability when $w(v) < \bar{w}$.

## Main definitions

* `Papers.arxiv_2412_19415.geomJumpList`: geometric-jump rejection sampler on a list.
* `Papers.arxiv_2412_19415.condGeomJumpList`: conditioned nonempty geometric-jump sampler.
* `Papers.arxiv_2412_19415.DynamicWeightArray`: dynamic array paired with position and weight
  maps supporting $O(1)$ `changeWeight`, `insert`, and swap-with-last `delete`.

## Main results

* `Papers.arxiv_2412_19415.output_geomJumpList`,
  `Papers.arxiv_2412_19415.expectedTime_geomJumpList`: exactness and exact expected cost.
* `Papers.arxiv_2412_19415.condGeomJumpList_rescaled_output`,
  `Papers.arxiv_2412_19415.condGeomJumpList_expectedTime_mul`: exact conditioned law and cost.
* `Papers.arxiv_2412_19415.lemma_bounded_weight_ratio`: Lemma 1 (`wss_grs`).
* `Papers.arxiv_2412_19415.lemma_subcritical_weight`: Lemma 2 (`wss_naive`).
* `Papers.arxiv_2412_19415.alg3_q_counterexample`: counterexample to Algorithm 3's literal
  $q = W_T / W_{\mathcal{S}}$ gate.
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal NNReal unitInterval

/-! ### Helper Lemmas on `ℕ`-Indexed `tsum` -/

private theorem ennreal_tsum_nat_split (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [tsum_eq_add_tsum_ite 0]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun k => (k : ℕ) + 1) ?_ ?_ ?_
  · intro a b hab
    exact Subtype.ext (Nat.succ.inj hab)
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro h0
      simp [h0] at hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    refine ⟨⟨k, ?_⟩, hk.symm⟩
    simpa [hk] using hx
  · intro k
    simp

private theorem ennreal_tsum_nat_split_at (n : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = (∑ i : Fin n, f i.val) + ∑' k : ℕ, f (n + k) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [ennreal_tsum_nat_split f, ih (fun k => f (k + 1)), Fin.sum_univ_succ, add_assoc]
    congr 1
    congr 1
    exact tsum_congr fun k => congrArg f (by omega)

private theorem geomPMF_shift {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    geomPMF p hp0 hp1 (k + 1) = ENNReal.ofReal (1 - p) * geomPMF p hp0 hp1 k := by
  rw [geomPMF_apply, geomPMF_apply, pow_succ', ← mul_assoc, mul_comm p (1 - p), mul_assoc,
    ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]

private theorem geomPMF_shift_add {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n k : ℕ) :
    geomPMF p hp0 hp1 (n + k) = ENNReal.ofReal ((1 - p) ^ n) * geomPMF p hp0 hp1 k := by
  rw [geomPMF_apply, geomPMF_apply, pow_add, ← mul_assoc, mul_comm p ((1 - p) ^ n), mul_assoc,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp1) n)]

private theorem geomPMF_tail_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑' k : ℕ, geomPMF p hp0 hp1 (n + k)) = ENNReal.ofReal ((1 - p) ^ n) := by
  simp_rw [geomPMF_shift_add hp0 hp1 n]
  rw [ENNReal.tsum_mul_left, (geomPMF p hp0 hp1).tsum_coe, mul_one]

/-! ### Section 1: Geometric-Jump Rejection Sampler -/

/-- Geometric-jump rejection sampler over a list `L`: repeatedly draws a geometric skip
$g \sim \mathrm{Geom}_0(\bar{p})$ (cost $1$), accesses element `L[g]` (cost $1$), independently
retains it with probability $r(v)$ (cost $1$), and recurses on `L.drop (g + 1)`. -/
noncomputable def geomJumpList {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) :
    List α → CostedPMF (Finset α)
  | [] => CostedPMF.pureCost ∅ 1
  | a :: as =>
    CostedPMF.seq (geomCosted pBar hp0 hp1) fun g =>
      match hget : (a :: as)[g]? with
      | none => CostedPMF.pureCost ∅ 0
      | some v =>
        have hlt : g < (a :: as).length := by
          by_contra hge
          have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
          rw [this] at hget
          cases hget
        CostedPMF.addCost 1 <|
          CostedPMF.seq (bernoulliCosted (r v) (hr0 v) (hr1 v)) fun keep =>
            CostedPMF.mapOut (fun X => if keep then insert v X else X)
              (geomJumpList pBar hp0 hp1 r hr0 hr1 ((a :: as).drop (g + 1)))
termination_by L => L.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Auxiliary continuation body of `geomJumpList` after the initial geometric draw `g`. -/
noncomputable def geomJumpCont {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (L : List α) (g : ℕ) : CostedPMF (Finset α) :=
  match L[g]? with
  | none => CostedPMF.pureCost ∅ 0
  | some v =>
    CostedPMF.addCost 1 <|
      CostedPMF.seq (bernoulliCosted (r v) (hr0 v) (hr1 v)) fun keep =>
        CostedPMF.mapOut (fun X => if keep then insert v X else X)
          (geomJumpList pBar hp0 hp1 r hr0 hr1 (L.drop (g + 1)))

private theorem geomJumpList_cons {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (a : α) (as : List α) :
    geomJumpList pBar hp0 hp1 r hr0 hr1 (a :: as) =
      CostedPMF.seq (geomCosted pBar hp0 hp1)
        (geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as)) := by
  rw [geomJumpList]
  congr 1
  funext g
  unfold geomJumpCont
  split <;> simp_all

private theorem geomJumpList_eq_seq_cont {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (L : List α) :
    geomJumpList pBar hp0 hp1 r hr0 hr1 L =
      CostedPMF.seq (geomCosted pBar hp0 hp1) (geomJumpCont pBar hp0 hp1 r hr0 hr1 L) := by
  cases L with
  | nil =>
    rw [geomJumpList]
    have hcont : geomJumpCont pBar hp0 hp1 r hr0 hr1 [] =
        fun _ => CostedPMF.pureCost ∅ 0 := by
      funext g; simp [geomJumpCont]
    rw [hcont, seq_geomCosted_pureCost_zero]
  | cons a as =>
    exact geomJumpList_cons pBar hp0 hp1 r hr0 hr1 a as

private theorem geomJumpCont_cons_succ {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (a : α) (as : List α) (k : ℕ) :
    geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as) (k + 1) =
      geomJumpCont pBar hp0 hp1 r hr0 hr1 as k := by
  simp [geomJumpCont]

private theorem geomJumpCont_cons_zero {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (a : α) (as : List α) :
    geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as) 0 =
      CostedPMF.addCost 1
        (CostedPMF.seq (bernoulliCosted (r a) (hr0 a) (hr1 a)) fun keep =>
          CostedPMF.mapOut (fun X => if keep then insert a X else X)
            (geomJumpList pBar hp0 hp1 r hr0 hr1 as)) := by
  simp [geomJumpCont]

/-- Exact output distribution of `geomJumpList` on a duplicate-free list `L` is
$\mathrm{SS}(L, v \mapsto \bar{p} \cdot r(v))$. -/
theorem output_geomJumpList {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) :
    ∀ {L : List α}, L.Nodup →
      (geomJumpList pBar hp0 hp1 r hr0 hr1 L).output =
        ssPMF L.toFinset (fun v => pBar * r v)
          (fun v _ => mul_nonneg hp0.le (hr0 v))
          (fun v _ => mul_le_one_of_unit hp1 (hr0 v) (hr1 v))
  | [], _ => by
    simp [geomJumpList, ssPMF_empty]
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    have hanot : a ∉ as.toFinset := by simpa [List.mem_toFinset] using hnd.1
    have ih := output_geomJumpList pBar hp0 hp1 r hr0 hr1 hnd.2
    rw [geomJumpList_cons, CostedPMF.output_seq, output_geomCosted, List.toFinset_cons,
      ssPMF_insert hanot]
    ext T
    rw [PMF.bind_apply, ennreal_tsum_nat_split]
    have h0 : geomPMF pBar hp0 hp1 0 *
        (geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as) 0).output T =
        ENNReal.ofReal pBar *
          ((Cslib.Probability.PMF.coin (mkUnitProb (r a) (hr0 a) (hr1 a))).bind fun keep =>
            (ssPMF as.toFinset (fun v => pBar * r v)
              (fun v _ => mul_nonneg hp0.le (hr0 v))
              (fun v _ => mul_le_one_of_unit hp1 (hr0 v) (hr1 v))).map
              fun X => if keep then insert a X else X) T := by
      rw [geomPMF_apply, pow_zero, mul_one, geomJumpCont_cons_zero, CostedPMF.output_addCost,
        CostedPMF.output_seq, output_bernoulliCosted]
      simp_rw [CostedPMF.output_mapOut, ih]
    have htail : (∑' k : ℕ, geomPMF pBar hp0 hp1 (k + 1) *
        (geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as) (k + 1)).output T) =
        ENNReal.ofReal (1 - pBar) *
          (ssPMF as.toFinset (fun v => pBar * r v)
            (fun v _ => mul_nonneg hp0.le (hr0 v))
            (fun v _ => mul_le_one_of_unit hp1 (hr0 v) (hr1 v))) T := by
      simp_rw [geomPMF_shift hp0 hp1, geomJumpCont_cons_succ, mul_assoc]
      rw [ENNReal.tsum_mul_left]
      congr 1
      have hseq := congrArg CostedPMF.output (geomJumpList_eq_seq_cont pBar hp0 hp1 r hr0 hr1 as)
      rw [CostedPMF.output_seq, output_geomCosted, ih] at hseq
      rw [hseq, PMF.bind_apply]
    rw [h0, htail, PMF.bind_apply, PMF.bind_apply, tsum_bool, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Probability.PMF.coin_apply, mkUnitProb_coe]
    have hmapid : (ssPMF as.toFinset (fun v => pBar * r v)
        (fun v _ => mul_nonneg hp0.le (hr0 v))
        (fun v _ => mul_le_one_of_unit hp1 (hr0 v) (hr1 v))).map (fun X => X) =
        ssPMF as.toFinset (fun v => pBar * r v)
          (fun v _ => mul_nonneg hp0.le (hr0 v))
          (fun v _ => mul_le_one_of_unit hp1 (hr0 v) (hr1 v)) := PMF.map_id _
    rw [hmapid]
    have hprob_true : ENNReal.ofReal pBar * ENNReal.ofReal (r a) =
        ENNReal.ofReal (pBar * r a) := (ENNReal.ofReal_mul hp0.le).symm
    have hprob_false : ENNReal.ofReal pBar * ENNReal.ofReal (1 - r a) +
        ENNReal.ofReal (1 - pBar) = ENNReal.ofReal (1 - pBar * r a) := by
      rw [← ENNReal.ofReal_mul hp0.le,
        ← ENNReal.ofReal_add (mul_nonneg hp0.le (sub_nonneg.mpr (hr1 a))) (sub_nonneg.mpr hp1)]
      congr 1
      ring
    set μ := ssPMF as.toFinset (fun v => pBar * r v)
      (fun v _ => mul_nonneg hp0.le (hr0 v))
      (fun v _ => mul_le_one_of_unit hp1 (hr0 v) (hr1 v))
    calc ENNReal.ofReal pBar *
            (ENNReal.ofReal (1 - r a) * μ T + ENNReal.ofReal (r a) * (μ.map (insert a)) T) +
          ENNReal.ofReal (1 - pBar) * μ T
        = (ENNReal.ofReal pBar * ENNReal.ofReal (1 - r a) + ENNReal.ofReal (1 - pBar)) * μ T +
          (ENNReal.ofReal pBar * ENNReal.ofReal (r a)) * (μ.map (insert a)) T := by ring
      _ = ENNReal.ofReal (1 - pBar * r a) * μ T +
          ENNReal.ofReal (pBar * r a) * (μ.map (insert a)) T := by
          rw [hprob_false, hprob_true]

/-- Exact expected step count of `geomJumpList` is `1 + 3 * L.length * pBar`. -/
theorem expectedTime_geomJumpList {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar ≤ 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) :
    ∀ L : List α,
      (geomJumpList pBar hp0 hp1 r hr0 hr1 L).expectedTime =
        1 + 3 * (L.length : ℝ≥0∞) * ENNReal.ofReal pBar
  | [] => by simp [geomJumpList]
  | a :: as => by
    have ih := expectedTime_geomJumpList pBar hp0 hp1 r hr0 hr1 as
    have htail_eq : (∑' k : ℕ, geomPMF pBar hp0 hp1 k *
        (geomJumpCont pBar hp0 hp1 r hr0 hr1 as k).expectedTime) =
        3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar := by
      have hseq := congrArg CostedPMF.expectedTime
        (geomJumpList_eq_seq_cont pBar hp0 hp1 r hr0 hr1 as)
      rw [CostedPMF.expectedTime_seq, expectedTime_geomCosted, output_geomCosted, ih] at hseq
      have h1ne : (1 : ℝ≥0∞) ≠ ⊤ := by simp
      exact (ENNReal.add_right_inj h1ne).mp hseq.symm
    rw [geomJumpList_cons, CostedPMF.expectedTime_seq, expectedTime_geomCosted, output_geomCosted,
      ennreal_tsum_nat_split]
    have h0 : geomPMF pBar hp0 hp1 0 *
        (geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as) 0).expectedTime =
        ENNReal.ofReal pBar * (3 + 3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar) := by
      rw [geomPMF_apply, pow_zero, mul_one, geomJumpCont_cons_zero,
        CostedPMF.expectedTime_addCost, CostedPMF.expectedTime_seq,
        expectedTime_bernoulliCosted, output_bernoulliCosted]
      simp_rw [CostedPMF.expectedTime_mapOut, ih, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      congr 1
      ring
    have htail : (∑' k : ℕ, geomPMF pBar hp0 hp1 (k + 1) *
        (geomJumpCont pBar hp0 hp1 r hr0 hr1 (a :: as) (k + 1)).expectedTime) =
        ENNReal.ofReal (1 - pBar) * (3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar) := by
      simp_rw [geomPMF_shift hp0 hp1, geomJumpCont_cons_succ, mul_assoc]
      rw [ENNReal.tsum_mul_left, htail_eq]
      ring
    rw [h0, htail, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsum1 : ENNReal.ofReal pBar + ENNReal.ofReal (1 - pBar) = 1 := by
      rw [← ENNReal.ofReal_add hp0.le (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞) + (ENNReal.ofReal pBar * (3 + 3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar) +
            ENNReal.ofReal (1 - pBar) * (3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar))
        = 1 + 3 * ENNReal.ofReal pBar +
          (ENNReal.ofReal pBar + ENNReal.ofReal (1 - pBar)) *
            (3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar) := by ring
      _ = 1 + 3 * ENNReal.ofReal pBar + 3 * (as.length : ℝ≥0∞) * ENNReal.ofReal pBar := by
          rw [hsum1, one_mul]
      _ = 1 + 3 * ((as.length : ℝ≥0∞) + 1) * ENNReal.ofReal pBar := by ring

/-! ### Section 2: Conditioned Nonempty Geometric-Jump Sampler (for Size Reduction) -/

/-- Conditioned geometric-jump rejection sampler over a nonempty list `L`: draws the first
candidate index `idx : Fin L.length` from `truncGeomPMF pBar L.length` (conditioned on at least
one candidate existing), thins `L[idx]`, and continues with `geomJumpList` on the suffix. -/
noncomputable def condGeomJumpList {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar < 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (L : List α) (hL : 0 < L.length) : CostedPMF (Finset α) :=
  CostedPMF.seq (truncGeomCosted pBar hp0 hp1 L.length hL) fun idx =>
    geomJumpCont pBar hp0 hp1.le r hr0 hr1 L idx.val

/-- Rescaling lemma: gating `condGeomJumpList` by a coin with probability
$q = 1 - (1 - \bar{p})^{|L|}$ reproduces the exact output distribution of `geomJumpList`
(namely `ssPMF L.toFinset (fun v => pBar * r v)`). -/
theorem condGeomJumpList_gated_output {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar < 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    {L : List α} (hnd : L.Nodup) (hL : 0 < L.length) :
    let q : ℝ := 1 - (1 - pBar) ^ L.length
    have hq0 : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith))
    have hq1 : q ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp1.le) L.length)
    ((Cslib.Probability.PMF.coin (mkUnitProb q hq0 hq1)).bind fun hit =>
        if hit then (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output else PMF.pure ∅) =
      ssPMF L.toFinset (fun v => pBar * r v)
        (fun v _ => mul_nonneg hp0.le (hr0 v))
        (fun v _ => mul_le_one_of_unit hp1.le (hr0 v) (hr1 v)) := by
  intro q hq0 hq1
  have h1mp0 : 0 < 1 - pBar := sub_pos.mpr hp1
  have h1mp1 : 1 - pBar < 1 := by linarith
  have hqpos : 0 < q := sub_pos.mpr (pow_lt_one₀ h1mp0.le h1mp1 hL.ne')
  rw [← output_geomJumpList pBar hp0 hp1.le r hr0 hr1 hnd,
    geomJumpList_eq_seq_cont pBar hp0 hp1.le r hr0 hr1 L,
    CostedPMF.output_seq, output_geomCosted]
  ext T
  rw [PMF.bind_apply, PMF.bind_apply, tsum_bool, ennreal_tsum_nat_split_at L.length]
  simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Probability.PMF.coin_apply, mkUnitProb_coe]
  have h1mq : 1 - q = (1 - pBar) ^ L.length := by simp [q]
  have htail : (∑' k : ℕ, geomPMF pBar hp0 hp1.le (L.length + k) *
      (geomJumpCont pBar hp0 hp1.le r hr0 hr1 L (L.length + k)).output T) =
      ENNReal.ofReal (1 - q) * PMF.pure ∅ T := by
    have hnone : ∀ k : ℕ, (geomJumpCont pBar hp0 hp1.le r hr0 hr1 L (L.length + k)).output =
        PMF.pure ∅ := by
      intro k
      simp [geomJumpCont]
    simp_rw [hnone, ENNReal.tsum_mul_right, geomPMF_tail_sum hp0 hp1.le L.length, h1mq]
  have hhead : ENNReal.ofReal q * (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output T =
      ∑ i : Fin L.length, geomPMF pBar hp0 hp1.le i.val *
        (geomJumpCont pBar hp0 hp1.le r hr0 hr1 L i.val).output T := by
    rw [condGeomJumpList, CostedPMF.output_seq, output_truncGeomCosted, PMF.bind_apply,
      tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [truncGeomPMF_apply, geomPMF_apply, ← mul_assoc, ← ENNReal.ofReal_mul hqpos.le,
      mul_div_cancel₀ _ hqpos.ne']
  rw [htail, hhead, add_comm]

/-- Rescaled two-stage rejection lemma (used in Lemma 3): if a bucket is visited with probability
$q^* \in [1 - (1 - \bar{p})^{|L|}, 1]$, accepting with probability
$(1 - (1 - \bar{p})^{|L|}) / q^*$ and running `condGeomJumpList` produces the exact subset
sampling distribution `ssPMF L.toFinset (fun v => pBar * r v)`. -/
theorem condGeomJumpList_rescaled_output {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar < 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    {L : List α} (hnd : L.Nodup) (hL : 0 < L.length)
    {qStar : ℝ} (hqStar_ge : 1 - (1 - pBar) ^ L.length ≤ qStar) (hqStar_le : qStar ≤ 1) :
    have hq_pos : 0 < 1 - (1 - pBar) ^ L.length :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hp1.le) (by linarith) hL.ne')
    have hqStar_pos : 0 < qStar := lt_of_lt_of_le hq_pos hqStar_ge
    have hratio0 : 0 ≤ (1 - (1 - pBar) ^ L.length) / qStar := div_nonneg hq_pos.le hqStar_pos.le
    have hratio1 : (1 - (1 - pBar) ^ L.length) / qStar ≤ 1 := (div_le_one hqStar_pos).mpr hqStar_ge
    ((Cslib.Probability.PMF.coin (mkUnitProb qStar hqStar_pos.le hqStar_le)).bind fun active =>
      if active then
        (Cslib.Probability.PMF.coin (mkUnitProb ((1 - (1 - pBar) ^ L.length) / qStar)
          hratio0 hratio1)).bind fun hit =>
          if hit then (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output else PMF.pure ∅
      else PMF.pure ∅) =
      ssPMF L.toFinset (fun v => pBar * r v)
        (fun v _ => mul_nonneg hp0.le (hr0 v))
        (fun v _ => mul_le_one_of_unit hp1.le (hr0 v) (hr1 v)) := by
  intro hq_pos hqStar_pos hratio0 hratio1
  rw [← condGeomJumpList_gated_output pBar hp0 hp1 r hr0 hr1 hnd hL]
  ext T
  rw [PMF.bind_apply, PMF.bind_apply, tsum_bool, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Probability.PMF.coin_apply, mkUnitProb_coe]
  rw [PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Probability.PMF.coin_apply, mkUnitProb_coe]
  set q : ℝ := 1 - (1 - pBar) ^ L.length
  have h1 : ENNReal.ofReal qStar * ENNReal.ofReal (q / qStar) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul hqStar_pos.le, mul_div_cancel₀ q hqStar_pos.ne']
  have h2 : ENNReal.ofReal (1 - qStar) + ENNReal.ofReal qStar * ENNReal.ofReal (1 - q / qStar) =
      ENNReal.ofReal (1 - q) := by
    rw [← ENNReal.ofReal_mul hqStar_pos.le,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hqStar_le)
        (mul_nonneg hqStar_pos.le (sub_nonneg.mpr hratio1))]
    congr 1
    field_simp [hqStar_pos.ne']
    ring
  calc ENNReal.ofReal (1 - qStar) * PMF.pure ∅ T +
          ENNReal.ofReal qStar *
            (ENNReal.ofReal (1 - q / qStar) * PMF.pure ∅ T +
              ENNReal.ofReal (q / qStar) *
                (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output T)
      = (ENNReal.ofReal (1 - qStar) + ENNReal.ofReal qStar * ENNReal.ofReal (1 - q / qStar)) *
          PMF.pure ∅ T +
        (ENNReal.ofReal qStar * ENNReal.ofReal (q / qStar)) *
          (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output T := by ring
    _ = ENNReal.ofReal (1 - q) * PMF.pure ∅ T +
        ENNReal.ofReal q * (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output T := by
        rw [h2, h1]

/-- Exact weighted expected cost identity for `condGeomJumpList`:
$q \cdot \mathbb{E}[\mathrm{time}(\mathrm{condGeomJumpList}\; L)] = q + 3 |L| \bar{p}$, where
$q = 1 - (1 - \bar{p})^{|L|}$. -/
theorem condGeomJumpList_expectedTime_mul {α : Type*} [DecidableEq α] (pBar : ℝ) (hp0 : 0 < pBar)
    (hp1 : pBar < 1) (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (L : List α) (hL : 0 < L.length) :
    ENNReal.ofReal (1 - (1 - pBar) ^ L.length) *
        (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).expectedTime =
      ENNReal.ofReal (1 - (1 - pBar) ^ L.length) +
        3 * (L.length : ℝ≥0∞) * ENNReal.ofReal pBar := by
  set q : ℝ := 1 - (1 - pBar) ^ L.length
  have hqpos : 0 < q :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hp1.le) (by linarith) hL.ne')
  rw [condGeomJumpList, CostedPMF.expectedTime_seq, expectedTime_truncGeomCosted,
    output_truncGeomCosted, mul_add, mul_one]
  congr 1
  rw [tsum_fintype, Finset.mul_sum]
  have hfin : (∑ i : Fin L.length, ENNReal.ofReal q *
      (truncGeomPMF pBar hp0 hp1 L.length hL i *
        (geomJumpCont pBar hp0 hp1.le r hr0 hr1 L i.val).expectedTime)) =
      ∑ i : Fin L.length, geomPMF pBar hp0 hp1.le i.val *
        (geomJumpCont pBar hp0 hp1.le r hr0 hr1 L i.val).expectedTime := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [truncGeomPMF_apply, geomPMF_apply, ← mul_assoc, ← ENNReal.ofReal_mul hqpos.le,
      mul_div_cancel₀ _ hqpos.ne']
  rw [hfin]
  have hfull := congrArg CostedPMF.expectedTime
    (geomJumpList_eq_seq_cont pBar hp0 hp1.le r hr0 hr1 L)
  rw [expectedTime_geomJumpList, CostedPMF.expectedTime_seq, expectedTime_geomCosted,
    output_geomCosted, ennreal_tsum_nat_split_at L.length] at hfull
  have htail0 : (∑' k : ℕ, geomPMF pBar hp0 hp1.le (L.length + k) *
      (geomJumpCont pBar hp0 hp1.le r hr0 hr1 L (L.length + k)).expectedTime) = 0 := by
    refine tsum_eq_zero_iff.mpr fun k => ?_
    simp [geomJumpCont]
  rw [htail0, add_zero] at hfull
  have h1ne : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  exact (ENNReal.add_right_inj h1ne).mp hfull.symm

/-! ### Section 3: Dynamic Array + Position Map (`DynamicWeightArray`) -/

/-- Dynamic array paired with a position map and stored weights, implementing the base dynamic
container of Algorithm 3 (`main.tex:805-841`) shared by Lemma 1 and Lemma 2. -/
structure DynamicWeightArray (α : Type*) where
  /-- Dense array of stored elements. -/
  arr : List α
  /-- Hash-table map from each stored element to its current index in `arr`. -/
  pos : α → Option ℕ
  /-- Stored weight function. -/
  weights : α → ℝ
  /-- Cached total weight $W_T = \sum_{v \in T} w(v)$. -/
  totalWeight : ℝ

namespace DynamicWeightArray

variable {α : Type*} [DecidableEq α]

/-- Representation invariant of `DynamicWeightArray`. -/
structure Valid (d : DynamicWeightArray α) : Prop where
  /-- Elements in `arr` are pairwise distinct. -/
  nodup : d.arr.Nodup
  /-- `pos` is the exact inverse index map of `arr`. -/
  pos_iff : ∀ v i, d.pos v = some i ↔ d.arr[i]? = some v
  /-- Cached `totalWeight` matches the sum over `arr`. -/
  totalWeight_eq : d.totalWeight = ∑ v ∈ d.arr.toFinset, d.weights v
  /-- All stored weights are nonnegative. -/
  weights_nonneg : ∀ v ∈ d.arr, 0 ≤ d.weights v

/-- Abstract element set stored in `d`. -/
def elems (d : DynamicWeightArray α) : Finset α :=
  d.arr.toFinset

/-- Number of elements stored in `d`. -/
def size (d : DynamicWeightArray α) : ℕ :=
  d.arr.length

/-- Concrete space usage of `d` (array + position table + weights + scalar metadata). -/
def space (d : DynamicWeightArray α) : ℕ :=
  3 * d.arr.length + 2

/-- Helper constructing the position map of a list by scanning from index `idx`. -/
def buildPosAux : List α → ℕ → (α → Option ℕ)
  | [], _ => fun _ => none
  | v :: vs, idx => Function.update (buildPosAux vs (idx + 1)) v (some idx)

private theorem buildPosAux_spec :
    ∀ (L : List α) (idx : ℕ), L.Nodup →
      ∀ v i, buildPosAux L idx v = some i ↔ ∃ j, i = idx + j ∧ L[j]? = some v
  | [], idx, _, v, i => by simp [buildPosAux]
  | a :: as, idx, hnd, v, i => by
    rw [List.nodup_cons] at hnd
    have ih := buildPosAux_spec as (idx + 1) hnd.2
    simp only [buildPosAux]
    by_cases hva : v = a
    · subst hva
      rw [Function.update_self]
      constructor
      · intro h
        injection h with hi
        exact ⟨0, by omega, by simp⟩
      · rintro ⟨j, rfl, hj⟩
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          exact absurd (List.mem_of_getElem? hj) hnd.1
    · rw [Function.update_of_ne hva, ih]
      constructor
      · rintro ⟨j, rfl, hj⟩
        exact ⟨j + 1, by omega, by simpa using hj⟩
      · rintro ⟨j, rfl, hj⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero] at hj
          injection hj with hEq
          exact absurd hEq.symm hva
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          exact ⟨j, by omega, hj⟩

/-- Empty `DynamicWeightArray`. -/
def empty : DynamicWeightArray α where
  arr := []
  pos := fun _ => none
  weights := fun _ => 0
  totalWeight := 0

/-- The empty `DynamicWeightArray` satisfies `Valid`. -/
theorem valid_empty : (empty (α := α)).Valid where
  nodup := List.nodup_nil
  pos_iff := fun _ _ => by simp [empty]
  totalWeight_eq := by simp [empty]
  weights_nonneg := fun _ h => absurd h (List.not_mem_nil)

/-- Initialize a `DynamicWeightArray` from `(T, w)` (Algorithm 3 `init`, `main.tex:810-821`),
returning the state and exact initialization step count `4 * |T| + 2`. -/
noncomputable def init (T : Finset α) (w : α → ℝ) : DynamicWeightArray α × ℕ :=
  let L := T.toList
  ({ arr := L
     pos := buildPosAux L 0
     weights := w
     totalWeight := ∑ v ∈ T, w v }, 4 * T.card + 2)

/-- Correctness and linear space/init bounds of `DynamicWeightArray.init`. -/
theorem valid_init (T : Finset α) (w : α → ℝ) (hw : ∀ v ∈ T, 0 ≤ w v) :
    let res := init T w
    res.1.Valid ∧ res.1.elems = T ∧ res.1.weights = w ∧
      res.1.space = 3 * T.card + 2 ∧ res.2 = 4 * T.card + 2 := by
  dsimp only [init]
  have hnd : T.toList.Nodup := Finset.nodup_toList T
  have hfin : T.toList.toFinset = T := Finset.toList_toFinset T
  refine ⟨?_, hfin, rfl, by simp [space, Finset.length_toList], rfl⟩
  refine ⟨hnd, ?_, by rw [hfin], ?_⟩
  · intro v i
    rw [buildPosAux_spec T.toList 0 hnd v i]
    constructor
    · rintro ⟨j, rfl, hj⟩; simpa using hj
    · intro hi; exact ⟨i, by omega, hi⟩
  · intro v hv
    exact hw v ((Finset.mem_toList).mp hv)

/-- `change_w(v, wNew)` in `4` steps (Algorithm 3, `main.tex:823-826`). -/
def changeWeight (d : DynamicWeightArray α) (v : α) (wNew : ℝ) : DynamicWeightArray α × ℕ :=
  ({ arr := d.arr
     pos := d.pos
     weights := Function.update d.weights v wNew
     totalWeight := d.totalWeight - d.weights v + wNew }, 4)

/-- Correctness of `DynamicWeightArray.changeWeight`. -/
theorem valid_changeWeight {d : DynamicWeightArray α} (hd : d.Valid) {v : α} (hv : v ∈ d.elems)
    {wNew : ℝ} (hwNew : 0 ≤ wNew) :
    let res := d.changeWeight v wNew
    res.1.Valid ∧ res.1.elems = d.elems ∧ res.1.weights = Function.update d.weights v wNew ∧
      res.1.space = d.space ∧ res.2 = 4 := by
  dsimp only [changeWeight]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  refine ⟨hd.nodup, hd.pos_iff, ?_, ?_⟩
  · rw [hd.totalWeight_eq]
    have hv' : v ∈ d.arr.toFinset := hv
    rw [← Finset.add_sum_erase _ _ hv',
      ← Finset.add_sum_erase _ (Function.update d.weights v wNew) hv']
    rw [Function.update_self]
    have hsum : ∑ x ∈ d.arr.toFinset.erase v, Function.update d.weights v wNew x =
        ∑ x ∈ d.arr.toFinset.erase v, d.weights x :=
      Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
    rw [hsum]
    ring
  · intro x hx
    dsimp only at hx ⊢
    by_cases hxv : x = v
    · subst hxv; simpa using hwNew
    · rw [Function.update_of_ne hxv]; exact hd.weights_nonneg x hx

/-- `insert(v, wNew)` in `6` steps (Algorithm 3, `main.tex:828-833`). -/
def insert (d : DynamicWeightArray α) (v : α) (wNew : ℝ) : DynamicWeightArray α × ℕ :=
  ({ arr := d.arr ++ [v]
     pos := Function.update d.pos v (some d.arr.length)
     weights := Function.update d.weights v wNew
     totalWeight := d.totalWeight + wNew }, 6)

/-- Correctness of `DynamicWeightArray.insert`. -/
theorem valid_insert {d : DynamicWeightArray α} (hd : d.Valid) {v : α} (hv : v ∉ d.elems)
    {wNew : ℝ} (hwNew : 0 ≤ wNew) :
    let res := d.insert v wNew
    res.1.Valid ∧ res.1.elems = Insert.insert v d.elems ∧
      res.1.weights = Function.update d.weights v wNew ∧
      res.1.space = 3 * (d.elems.card + 1) + 2 ∧ res.2 = 6 := by
  have hvArr : v ∉ d.arr := by simpa [elems, List.mem_toFinset] using hv
  have hfin : (d.arr ++ [v]).toFinset = Insert.insert v d.arr.toFinset := by
    ext x; simp [List.mem_toFinset]
  have hlen : d.arr.length = d.elems.card := by
    rw [elems, List.toFinset_card_of_nodup hd.nodup]
  dsimp only [insert]
  refine ⟨?_, hfin, rfl, by simp [space, hlen], rfl⟩
  refine ⟨List.nodup_append.mpr ⟨hd.nodup, List.nodup_singleton v,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun h => hvArr (h ▸ ha)⟩, ?_, ?_, ?_⟩
  · intro x i
    dsimp only
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self]
      constructor
      · intro hi
        injection hi with hEq
        subst hEq
        simp
      · intro hget
        by_cases hilt : i < d.arr.length
        · rw [List.getElem?_append_left hilt] at hget
          exact absurd (List.mem_of_getElem? hget) hvArr
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hget
          have hsub : i - d.arr.length = 0 := by
            by_contra hne
            have hge : 1 ≤ i - d.arr.length := Nat.one_le_iff_ne_zero.mpr hne
            rw [List.getElem?_eq_none (by simpa using hge)] at hget
            cases hget
          have hi : i = d.arr.length := by omega
          simp [hi]
    · rw [Function.update_of_ne hxv, hd.pos_iff x i]
      constructor
      · intro hget
        have hilt : i < d.arr.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        rw [List.getElem?_append_left hilt, hget]
      · intro hget
        by_cases hilt : i < d.arr.length
        · rwa [List.getElem?_append_left hilt] at hget
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hget
          have hxmem : x ∈ ([v] : List α) := List.mem_of_getElem? hget
          exact absurd (List.mem_singleton.mp hxmem) hxv
  · dsimp only
    have hvFin : v ∉ d.arr.toFinset := hv
    rw [hfin, Finset.sum_insert hvFin, Function.update_self, hd.totalWeight_eq]
    have hsum : ∑ x ∈ d.arr.toFinset, Function.update d.weights v wNew x =
        ∑ x ∈ d.arr.toFinset, d.weights x :=
      Finset.sum_congr rfl fun x hx =>
        Function.update_of_ne (fun h : x = v => hvFin (h ▸ hx)) wNew d.weights
    rw [hsum]
    ring
  · intro x hx
    dsimp only at hx ⊢
    rcases List.mem_append.mp hx with hx1 | hx2
    · have hne : x ≠ v := fun h => hvArr (h ▸ hx1)
      rw [Function.update_of_ne hne]; exact hd.weights_nonneg x hx1
    · rw [List.mem_singleton.mp hx2, Function.update_self]; exact hwNew

/-- Swap-with-last `delete(v)` in `8` steps (Algorithm 3, `main.tex:835-841`). -/
def delete (d : DynamicWeightArray α) (v : α) : DynamicWeightArray α × ℕ :=
  match d.pos v with
  | none => (d, 1)
  | some i =>
    if hlen : d.arr.length = 0 then (d, 1)
    else
      let lastIdx := d.arr.length - 1
      let u := d.arr[lastIdx]'(by omega)
      if i = lastIdx then
        ({ arr := d.arr.dropLast
           pos := Function.update d.pos v none
           weights := d.weights
           totalWeight := d.totalWeight - d.weights v }, 8)
      else
        ({ arr := (d.arr.set i u).dropLast
           pos := Function.update (Function.update d.pos u (some i)) v none
           weights := d.weights
           totalWeight := d.totalWeight - d.weights v }, 8)

omit [DecidableEq α] in
private theorem getElem?_dropLast_of_lt {L : List α} {k : ℕ} (hk : k < L.length - 1) :
    L.dropLast[k]? = L[k]? := by
  have hk' : k < L.dropLast.length := by simpa [List.length_dropLast] using hk
  rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by omega), List.getElem_dropLast]

/-- Correctness of swap-with-last `DynamicWeightArray.delete`. -/
theorem valid_delete {d : DynamicWeightArray α} (hd : d.Valid) {v : α} (hv : v ∈ d.elems) :
    let res := d.delete v
    res.1.Valid ∧ res.1.elems = d.elems.erase v ∧ res.1.weights = d.weights ∧
      res.1.space = 3 * (d.elems.card - 1) + 2 ∧ res.2 = 8 := by
  have hvArr : v ∈ d.arr := by simpa [elems, List.mem_toFinset] using hv
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hvArr
  have hget_i : d.arr[i]? = some v := by rw [List.getElem?_eq_getElem hi_lt, hi_eq]
  have hpos_v : d.pos v = some i := (hd.pos_iff v i).mpr hget_i
  have hlen_ne : d.arr.length ≠ 0 := by omega
  have hcard : d.arr.length = d.elems.card := by
    rw [elems, List.toFinset_card_of_nodup hd.nodup]
  set lastIdx := d.arr.length - 1
  set u := d.arr[lastIdx]'(by omega)
  have hget_last : d.arr[lastIdx]? = some u := by
    rw [List.getElem?_eq_getElem (by omega)]
  dsimp only [delete]
  rw [hpos_v]
  dsimp only
  rw [dite_eq_right hlen_ne]
  by_cases hil : i = lastIdx
  · rw [ite_eq_left hil]
    have hv_last : v = u := by
      have h1 := hget_i
      rw [hil, hget_last] at h1
      exact Option.some.inj h1.symm
    have hnd' : d.arr.dropLast.Nodup := hd.nodup.sublist (List.dropLast_sublist d.arr)
    have hmem_drop : ∀ x, x ∈ d.arr.dropLast ↔ x ∈ d.arr ∧ x ≠ v := by
      intro x
      rw [List.mem_iff_getElem?, List.mem_iff_getElem?]
      constructor
      · rintro ⟨k, hk⟩
        have hklt : k < lastIdx := by
          by_contra hge
          rw [List.getElem?_eq_none (by simp [List.length_dropLast]; omega)] at hk
          cases hk
        rw [getElem?_dropLast_of_lt hklt] at hk
        refine ⟨⟨k, hk⟩, fun hxv => ?_⟩
        subst hxv
        have hpos1 := (hd.pos_iff x k).mpr hk
        rw [hpos_v] at hpos1
        injection hpos1 with hki
        omega
      · rintro ⟨⟨k, hk⟩, hxv⟩
        have hklt : k < d.arr.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
          cases hk
        have hkne : k ≠ lastIdx := by
          intro hkl
          subst hkl
          rw [hget_last] at hk
          injection hk with hux
          exact hxv (hux.symm.trans hv_last.symm)
        exact ⟨k, by rw [getElem?_dropLast_of_lt (by omega), hk]⟩
    have hfin : d.arr.dropLast.toFinset = d.elems.erase v := by
      ext x; simp [elems, List.mem_toFinset, hmem_drop, and_comm]
    refine ⟨?_, hfin, rfl, by simp [space, List.length_dropLast, hcard], rfl⟩
    refine ⟨hnd', ?_, ?_, fun x hx => hd.weights_nonneg x ((hmem_drop x).mp hx).1⟩
    · intro x k
      dsimp only
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_self]
        constructor
        · intro h; cases h
        · intro hk; exact absurd ((hmem_drop x).mp (List.mem_of_getElem? hk)).2 (not_not.mpr rfl)
      · rw [Function.update_of_ne hxv, hd.pos_iff x k]
        constructor
        · intro hk
          have hklt : k < d.arr.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
            cases hk
          have hkne : k ≠ lastIdx := by
            intro hkl; subst hkl; rw [hget_last] at hk
            injection hk with hux; exact hxv (hux.symm.trans hv_last.symm)
          rw [getElem?_dropLast_of_lt (by omega), hk]
        · intro hk
          have hklt : k < lastIdx := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp [List.length_dropLast]; omega)] at hk
            cases hk
          rwa [getElem?_dropLast_of_lt hklt] at hk
    · dsimp only
      rw [hfin, elems, hd.totalWeight_eq]
      have hsum := Finset.add_sum_erase d.arr.toFinset d.weights hv
      linarith
  · rw [ite_eq_right hil]
    have hi_lt_last : i < lastIdx := by omega
    have huv : u ≠ v := by
      intro heq
      have hp1 := (hd.pos_iff u lastIdx).mpr hget_last
      rw [heq, hpos_v] at hp1
      injection hp1 with hEq
      exact hil hEq
    set arr' := (d.arr.set i u).dropLast
    have hlen_arr' : arr'.length = lastIdx := by
      simp [arr', List.length_dropLast, List.length_set, lastIdx]
    have hget_arr' : ∀ k, arr'[k]? =
        if k < lastIdx then if k = i then some u else d.arr[k]? else none := by
      intro k
      by_cases hk : k < lastIdx
      · rw [ite_eq_left hk]
        have hk' : k < (d.arr.set i u).length - 1 := by simp [List.length_set]; omega
        rw [getElem?_dropLast_of_lt hk']
        by_cases hki : k = i
        · subst hki
          rw [ite_eq_left rfl, List.getElem?_set_self (by omega)]
        · rw [ite_eq_right hki, List.getElem?_set_ne (Ne.symm hki)]
      · rw [ite_eq_right hk, List.getElem?_eq_none (by rw [hlen_arr']; omega)]
    have hpos_arr' : ∀ x k,
        Function.update (Function.update d.pos u (some i)) v none x = some k ↔
          arr'[k]? = some x := by
      intro x k
      rw [hget_arr' k]
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_self]
        constructor
        · intro h; cases h
        · intro hk
          split_ifs at hk with hlt hki
          · injection hk with hEq; exact absurd hEq huv
          · have hposk := (hd.pos_iff x k).mpr hk
            rw [hpos_v] at hposk
            injection hposk with hEq
            exact absurd hEq.symm hki
      · rw [Function.update_of_ne hxv]
        by_cases hxu : x = u
        · rw [hxu, Function.update_self]
          constructor
          · intro h
            injection h with hEq
            subst hEq
            simp [hi_lt_last]
          · intro hk
            split_ifs at hk with hlt hki
            · rw [hki]
            · have hposk := (hd.pos_iff u k).mpr hk
              have hposl := (hd.pos_iff u lastIdx).mpr hget_last
              rw [hposl] at hposk
              injection hposk with hEq
              omega
        · rw [Function.update_of_ne hxu, hd.pos_iff x k]
          constructor
          · intro hk
            have hklt : k < d.arr.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
              cases hk
            have hkne_last : k ≠ lastIdx := by
              intro hkl; subst hkl; rw [hget_last] at hk
              injection hk with hEq; exact hxu hEq.symm
            have hkne_i : k ≠ i := by
              intro hki; subst hki; rw [hget_i] at hk
              injection hk with hEq; exact hxv hEq.symm
            rw [ite_eq_left (by omega), ite_eq_right hkne_i, hk]
          · intro hk
            split_ifs at hk with hlt hki
            · injection hk with hEq; exact absurd hEq.symm hxu
            · exact hk
    have hnd' : arr'.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro j₁ j₂ hj
      dsimp only at hj
      have hj1 : arr'[j₁.val]? = some arr'[j₁.val] := List.getElem?_eq_getElem j₁.isLt
      have hj2 : arr'[j₂.val]? = some arr'[j₁.val] := by
        rw [List.getElem?_eq_getElem j₂.isLt, hj]
      have hp1 := (hpos_arr' arr'[j₁.val] j₁.val).mpr hj1
      have hp2 := (hpos_arr' arr'[j₁.val] j₂.val).mpr hj2
      rw [hp1] at hp2
      exact Fin.ext (Option.some.inj hp2)
    have hmem_arr' : ∀ x, x ∈ arr' ↔ x ∈ d.arr ∧ x ≠ v := by
      intro x
      rw [List.mem_iff_getElem?, List.mem_iff_getElem?]
      constructor
      · rintro ⟨k, hk⟩
        have hpx := (hpos_arr' x k).mpr hk
        have hxv : x ≠ v := by
          intro h; subst h; rw [Function.update_self] at hpx; cases hpx
        rw [Function.update_of_ne hxv] at hpx
        by_cases hxu : x = u
        · subst hxu; exact ⟨⟨lastIdx, hget_last⟩, hxv⟩
        · rw [Function.update_of_ne hxu, hd.pos_iff x k] at hpx
          exact ⟨⟨k, hpx⟩, hxv⟩
      · rintro ⟨⟨k, hk⟩, hxv⟩
        by_cases hxu : x = u
        · rw [hxu]
          exact ⟨i, (hpos_arr' u i).mp (by rw [Function.update_of_ne huv, Function.update_self])⟩
        · have hpk := (hd.pos_iff x k).mpr hk
          exact ⟨k, (hpos_arr' x k).mp
            (by rw [Function.update_of_ne hxv, Function.update_of_ne hxu, hpk])⟩
    have hfin : arr'.toFinset = d.elems.erase v := by
      ext x; simp [elems, List.mem_toFinset, hmem_arr', and_comm]
    refine ⟨?_, hfin, rfl, by simp [space, hlen_arr', lastIdx, hcard], rfl⟩
    refine ⟨hnd', hpos_arr', ?_, fun x hx => hd.weights_nonneg x ((hmem_arr' x).mp hx).1⟩
    dsimp only
    rw [hfin, elems, hd.totalWeight_eq]
    have hsum := Finset.add_sum_erase d.arr.toFinset d.weights hv
    linarith

/-- Length of the backing array equals the cardinality of `d.elems` for a valid array. -/
theorem Valid.length_eq_card {d : DynamicWeightArray α} (hd : d.Valid) :
    d.arr.length = d.elems.card := by
  rw [elems, List.toFinset_card_of_nodup hd.nodup]

/-- Space of a valid `DynamicWeightArray` equals `3 * |d.elems| + 2`. -/
theorem Valid.space_eq_card {d : DynamicWeightArray α} (hd : d.Valid) :
    d.space = 3 * d.elems.card + 2 := by
  rw [space, hd.length_eq_card]

/-- Membership in `d.elems` agrees with membership in the backing array `d.arr`. -/
theorem mem_elems_iff_mem_arr {d : DynamicWeightArray α} {v : α} :
    v ∈ d.elems ↔ v ∈ d.arr := by
  rw [elems, List.mem_toFinset]

/-- The empty `DynamicWeightArray` stores the empty `Finset`. -/
theorem elems_empty : (empty (α := α)).elems = ∅ := by
  unfold elems empty
  rfl

/-- `changeWeight` leaves the backing array untouched. -/
theorem changeWeight_arr (d : DynamicWeightArray α) (v : α) (wNew : ℝ) :
    (d.changeWeight v wNew).1.arr = d.arr := by
  unfold changeWeight
  rfl

/-- `insert` preserves all existing array indices `i < d.arr.length`. -/
theorem insert_getElem?_of_lt {d : DynamicWeightArray α} {v : α} {wNew : ℝ} {i : ℕ}
    (hi : i < d.arr.length) :
    (d.insert v wNew).1.arr[i]? = d.arr[i]? := by
  unfold insert
  exact List.getElem?_append_left hi

/-- Swap-with-last `delete v` preserves the index `k` of every element `x` distinct from `v` and
from the last array element. -/
theorem delete_getElem?_of_ne {d : DynamicWeightArray α} (hd : d.Valid) {v : α} (hv : v ∈ d.elems)
    {x : α} {k : ℕ} (hgk : d.arr[k]? = some x) (hxv : x ≠ v) (hlast : d.arr.getLast? ≠ some x) :
    (d.delete v).1.arr[k]? = some x := by
  have hvArr : v ∈ d.arr := mem_elems_iff_mem_arr.mp hv
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hvArr
  have hpos_v : d.pos v = some i :=
    (hd.pos_iff v i).mpr (by rw [List.getElem?_eq_getElem hi_lt, hi_eq])
  have hpos_x : d.pos x = some k := (hd.pos_iff x k).mpr hgk
  have hlen_ne : d.arr.length ≠ 0 := by omega
  set lastIdx := d.arr.length - 1
  set u := d.arr[lastIdx]'(by omega)
  have hgetLast : d.arr.getLast? = some u := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hxu : x ≠ u := fun h => hlast (hgetLast.trans (congrArg some h.symm))
  have hdel := d.valid_delete hd hv
  have hpos' : (d.delete v).1.pos x = some k := by
    unfold delete
    rw [hpos_v]
    dsimp only
    rw [dite_eq_right hlen_ne]
    by_cases hil : i = lastIdx
    · rw [ite_eq_left hil]; dsimp only; rw [Function.update_of_ne hxv, hpos_x]
    · rw [ite_eq_right hil]; dsimp only
      rw [Function.update_of_ne hxv, Function.update_of_ne hxu, hpos_x]
  exact (hdel.1.pos_iff x k).mp hpos'

end DynamicWeightArray

/-! ### Section 4: Lemma 1 (Bounded Weight Ratio) and Lemma 2 (Subcritical Weight) -/

/-- Query algorithm for a subset $T$ with uniform weight upper bound $\bar{w}$ inside a global PPS
instance of total weight $W_{\mathcal{S}}$ and scaling parameter $c \in (0, 1]$:
runs `geomJumpList` when $\bar{p} = c \bar{w} / W_{\mathcal{S}} < 1$, and scans `d.arr` directly
when $\bar{p} \ge 1$. -/
noncomputable def boundedRatioQuery {α : Type*} [DecidableEq α]
    (d : DynamicWeightArray α) (wBar W_S c : ℝ) : CostedPMF (Finset α) := by
  classical
  exact if hW : 0 < W_S then
    if hw : 0 < wBar then
      if hc0 : 0 < c then
        let pBar := c * wBar / W_S
        if hp : pBar ≤ 1 then
          geomJumpList pBar (div_pos (mul_pos hc0 hw) hW) hp
            (fun v => min 1 (max 0 (d.weights v / wBar)))
            (fun v => le_min zero_le_one (le_max_left 0 _))
            (fun v => min_le_left 1 _)
            d.arr
        else
          thinListCosted
            (fun v => min 1 (max 0 (c * d.weights v / W_S)))
            (fun v => le_min zero_le_one (le_max_left 0 _))
            (fun v => min_le_left 1 _)
            d.arr
      else CostedPMF.pureCost ∅ 1
    else CostedPMF.pureCost ∅ 1
  else CostedPMF.pureCost ∅ 1

/-- **Lemma 1 (bounded weight ratio, `wss_grs`, `main.tex:315-320`, Appendix A)**:
Given a PPS instance $\Phi = \langle \mathcal{S}, w, c \rangle$ and subset $T \subseteq \mathcal{S}$
with all weights in $(\bar{w}/b, \bar{w}]$ ($b \ge 1$, $\bar{w} > 0$), `DynamicWeightArray` +
`boundedRatioQuery`:
1. Initializes a structure of size $O(t)$ (`3 * t + 2`) in $O(t)$ time (`4 * t + 2`);
2. Answers queries with the exact independent PPS distribution on $T$ in $O(1)$ expected time
   ($\le 1 + 3 b$);
3. Supports `change_w` (`4` steps), `insert` (`6` steps), and `delete` (`8` steps) in $O(1)$ time.
-/
theorem lemma_bounded_weight_ratio {α : Type*} [DecidableEq α]
    (Φ : PPSInstance α) {T : Finset α} (hTS : T ⊆ Φ.elems)
    {b wBar : ℝ} (hb : 1 ≤ b) (hwBar : 0 < wBar)
    (hlo : ∀ v ∈ T, wBar / b < Φ.weight v) (hhi : ∀ v ∈ T, Φ.weight v ≤ wBar)
    (d : DynamicWeightArray α) (hd : d.Valid)
    (helems : d.elems = T) (hweights : ∀ v ∈ T, d.weights v = Φ.weight v)
    (hW : 0 < Φ.totalWeight) :
    (boundedRatioQuery d wBar Φ.totalWeight Φ.paramC).output =
      ssPMF T Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (hTS hv))
        (fun _ hv => Φ.inclProb_le_one (hTS hv)) ∧
    (boundedRatioQuery d wBar Φ.totalWeight Φ.paramC).expectedTime ≤
      1 + 3 * ENNReal.ofReal b := by
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hlen_eq : d.arr.length = T.card := by
    rw [← helems, DynamicWeightArray.elems, List.toFinset_card_of_nodup hd.nodup]
  have hWT_le_WS : ∑ v ∈ T, Φ.weight v ≤ Φ.totalWeight := by
    rw [Φ.totalWeight_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hTS (fun v hv _ => Φ.weight_nonneg v hv)
  have hcard_bound : (T.card : ℝ) * (wBar / b) ≤ Φ.totalWeight := by
    calc (T.card : ℝ) * (wBar / b) = ∑ _v ∈ T, (wBar / b) := by simp
      _ ≤ ∑ v ∈ T, Φ.weight v := Finset.sum_le_sum fun v hv => (hlo v hv).le
      _ ≤ Φ.totalWeight := hWT_le_WS
  unfold boundedRatioQuery
  simp only [dite_eq_left hW, dite_eq_left hwBar, dite_eq_left Φ.paramC_pos]
  set pBar : ℝ := Φ.paramC * wBar / Φ.totalWeight
  by_cases hp : pBar ≤ 1
  · rw [dite_eq_left hp]
    constructor
    · rw [output_geomJumpList _ _ _ _ _ _ hd.nodup]
      have hfin : d.arr.toFinset = T := helems
      have hcongr : ∀ v ∈ d.arr.toFinset,
          pBar * min 1 (max 0 (d.weights v / wBar)) = Φ.inclProb v := by
        intro v hv
        have hvT : v ∈ T := hfin ▸ hv
        rw [hweights v hvT]
        have hr0 : 0 ≤ Φ.weight v / wBar := div_nonneg (Φ.weight_nonneg v (hTS hvT)) hwBar.le
        have hr1 : Φ.weight v / wBar ≤ 1 := (div_le_one hwBar).mpr (hhi v hvT)
        rw [max_eq_right hr0, min_eq_right hr1, Φ.inclProb_eq]
        simp only [pBar]
        field_simp [hwBar.ne', hW.ne']
      calc ssPMF d.arr.toFinset (fun v => pBar * min 1 (max 0 (d.weights v / wBar))) _ _
          = ssPMF d.arr.toFinset Φ.inclProb
              (fun v hv => Φ.inclProb_nonneg (hTS (hfin ▸ hv)))
              (fun v hv => Φ.inclProb_le_one (hTS (hfin ▸ hv))) := ssPMF_congr hcongr
        _ = ssPMF T Φ.inclProb _ _ := by
            ext X
            by_cases hX : X ⊆ T
            · have hX' : X ⊆ d.arr.toFinset := hfin.symm ▸ hX
              rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hfin]
            · have hX' : ¬ X ⊆ d.arr.toFinset := hfin.symm ▸ hX
              rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
    · rw [expectedTime_geomJumpList, hlen_eq]
      have hprod_le : (T.card : ℝ) * pBar ≤ b := by
        have h1 : (T.card : ℝ) * wBar ≤ b * Φ.totalWeight := by
          have := mul_le_mul_of_nonneg_left hcard_bound hbpos.le
          have heq : b * ((T.card : ℝ) * (wBar / b)) = (T.card : ℝ) * wBar := by
            field_simp [hbpos.ne']
          linarith
        have h2 : (T.card : ℝ) * (Φ.paramC * wBar) ≤ b * Φ.totalWeight := by
          calc (T.card : ℝ) * (Φ.paramC * wBar)
              ≤ (T.card : ℝ) * (1 * wBar) := by
                gcongr; exact Φ.paramC_le_one
            _ = (T.card : ℝ) * wBar := by ring
            _ ≤ b * Φ.totalWeight := h1
        have h3 : (T.card : ℝ) * pBar = ((T.card : ℝ) * (Φ.paramC * wBar)) / Φ.totalWeight := by
          simp only [pBar]; ring
        rw [h3, div_le_iff₀ hW]
        exact h2
      have hcast : (T.card : ℝ≥0∞) * ENNReal.ofReal pBar =
          ENNReal.ofReal ((T.card : ℝ) * pBar) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg T.card), ENNReal.ofReal_natCast]
      calc 1 + 3 * (T.card : ℝ≥0∞) * ENNReal.ofReal pBar
          = 1 + 3 * ((T.card : ℝ≥0∞) * ENNReal.ofReal pBar) := by ring
        _ = 1 + 3 * ENNReal.ofReal ((T.card : ℝ) * pBar) := by rw [hcast]
        _ ≤ 1 + 3 * ENNReal.ofReal b := by gcongr
  · rw [dite_eq_right hp]
    constructor
    · rw [output_thinListCosted _ _ _ hd.nodup]
      have hfin : d.arr.toFinset = T := helems
      have hcongr : ∀ v ∈ d.arr.toFinset,
          min 1 (max 0 (Φ.paramC * d.weights v / Φ.totalWeight)) = Φ.inclProb v := by
        intro v hv
        have hvT : v ∈ T := hfin ▸ hv
        rw [hweights v hvT, ← Φ.inclProb_eq]
        have hp0 := Φ.inclProb_nonneg (hTS hvT)
        have hp1 := Φ.inclProb_le_one (hTS hvT)
        rw [max_eq_right hp0, min_eq_right hp1]
      calc ssPMF d.arr.toFinset
              (fun v => min 1 (max 0 (Φ.paramC * d.weights v / Φ.totalWeight))) _ _
          = ssPMF d.arr.toFinset Φ.inclProb
              (fun v hv => Φ.inclProb_nonneg (hTS (hfin ▸ hv)))
              (fun v hv => Φ.inclProb_le_one (hTS (hfin ▸ hv))) := ssPMF_congr hcongr
        _ = ssPMF T Φ.inclProb _ _ := by
            ext X
            by_cases hX : X ⊆ T
            · have hX' : X ⊆ d.arr.toFinset := hfin.symm ▸ hX
              rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hfin]
            · have hX' : ¬ X ⊆ d.arr.toFinset := hfin.symm ▸ hX
              rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
    · rw [expectedTime_thinListCosted, hlen_eq]
      have hcard_le_b : (T.card : ℝ) ≤ b := by
        have hgt1 : 1 < Φ.paramC * wBar / Φ.totalWeight := not_le.mp hp
        have hWS_lt : Φ.totalWeight < wBar := by
          have h1 : Φ.totalWeight < Φ.paramC * wBar := (one_lt_div hW).mp hgt1
          calc Φ.totalWeight < Φ.paramC * wBar := h1
            _ ≤ 1 * wBar := mul_le_mul_of_nonneg_right Φ.paramC_le_one hwBar.le
            _ = wBar := one_mul wBar
        have h1 : (T.card : ℝ) * (wBar / b) ≤ wBar := hcard_bound.trans hWS_lt.le
        have h2 : (T.card : ℝ) * wBar ≤ b * wBar := by
          have := mul_le_mul_of_nonneg_left h1 hbpos.le
          have heq : b * ((T.card : ℝ) * (wBar / b)) = (T.card : ℝ) * wBar := by
            field_simp [hbpos.ne']
          linarith
        exact le_of_mul_le_mul_right h2 hwBar
      calc 1 + 2 * (T.card : ℝ≥0∞)
          ≤ 1 + 3 * (T.card : ℝ≥0∞) := by
            gcongr; norm_num
        _ = 1 + 3 * ENNReal.ofReal (T.card : ℝ) := by rw [ENNReal.ofReal_natCast]
        _ ≤ 1 + 3 * ENNReal.ofReal b := by gcongr

/-- Filtered subcritical-weight query over a `DynamicWeightArray`: sets thinning probability to $0$
for elements failing `keepPred`, allowing Lemma 3 to sample non-significant chunks directly from the
global positive-weight array in $O(1)$ expected time without moving elements when the top chunk
shifts. -/
noncomputable def subcriticalFilteredQuery {α : Type*} [DecidableEq α]
    (d : DynamicWeightArray α) (K : ℝ) (n : ℕ) (W_S c : ℝ) (keepPred : α → Bool) :
    CostedPMF (Finset α) := by
  classical
  exact if hW : 0 < W_S then
    if hK : 0 < K then
      if hn : 0 < n then
        if hc0 : 0 < c then
          let wBar := K * W_S / (n : ℝ) ^ 2
          let pBar := c * K / (n : ℝ) ^ 2
          if hp : pBar ≤ 1 then
            geomJumpList pBar
              (div_pos (mul_pos hc0 hK) (sq_pos_of_pos (Nat.cast_pos.mpr hn))) hp
              (fun v => if keepPred v then min 1 (max 0 (d.weights v / wBar)) else 0)
              (fun v => by
                split_ifs
                · exact le_min zero_le_one (le_max_left 0 _)
                · exact le_rfl)
              (fun v => by
                split_ifs
                · exact min_le_left 1 _
                · exact zero_le_one)
              d.arr
          else
            thinListCosted
              (fun v => if keepPred v then min 1 (max 0 (c * d.weights v / W_S)) else 0)
              (fun v => by
                split_ifs
                · exact le_min zero_le_one (le_max_left 0 _)
                · exact le_rfl)
              (fun v => by
                split_ifs
                · exact min_le_left 1 _
                · exact zero_le_one)
              d.arr
        else CostedPMF.pureCost ∅ 1
      else CostedPMF.pureCost ∅ 1
    else CostedPMF.pureCost ∅ 1
  else CostedPMF.pureCost ∅ 1

/-- Correctness and $O(1)$ expected time bound for `subcriticalFilteredQuery`. -/
theorem subcriticalFilteredQuery_spec {α : Type*} [DecidableEq α]
    (Φ : PPSInstance α) {d : DynamicWeightArray α} (hd : d.Valid)
    (hdSub : d.elems ⊆ Φ.elems) (hweights : ∀ v ∈ d.elems, d.weights v = Φ.weight v)
    (keepPred : α → Bool) {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (hcard_le : d.elems.card ≤ n) (hW : 0 < Φ.totalWeight)
    (hsub : ∀ v ∈ d.elems, keepPred v = true → Φ.weight v ≤ K * Φ.totalWeight / (n : ℝ) ^ 2) :
    (subcriticalFilteredQuery d K n Φ.totalWeight Φ.paramC keepPred).output =
      ssPMF (d.elems.filter fun v => keepPred v = true) Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (hdSub (Finset.mem_of_mem_filter _ hv)))
        (fun _ hv => Φ.inclProb_le_one (hdSub (Finset.mem_of_mem_filter _ hv))) ∧
    (subcriticalFilteredQuery d K n Φ.totalWeight Φ.paramC keepPred).expectedTime ≤
      1 + 3 * ENNReal.ofReal (max K (Real.sqrt K)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
  have hwBar_pos : 0 < K * Φ.totalWeight / (n : ℝ) ^ 2 := div_pos (mul_pos hK hW) hnsq
  have hlen_eq : d.arr.length = d.elems.card := by
    rw [DynamicWeightArray.elems, List.toFinset_card_of_nodup hd.nodup]
  unfold subcriticalFilteredQuery
  simp only [dite_eq_left hW, dite_eq_left hK, dite_eq_left hn, dite_eq_left Φ.paramC_pos]
  set wBar : ℝ := K * Φ.totalWeight / (n : ℝ) ^ 2
  set pBar : ℝ := Φ.paramC * K / (n : ℝ) ^ 2
  have hpBar_pos : 0 < pBar := div_pos (mul_pos Φ.paramC_pos hK) hnsq
  by_cases hp : pBar ≤ 1
  · rw [dite_eq_left hp]
    constructor
    · rw [output_geomJumpList _ _ _ _ _ _ hd.nodup]
      have hfilt := ssPMF_filter_pos d.elems
        (fun v => pBar * if keepPred v then min 1 (max 0 (d.weights v / wBar)) else 0)
        (fun v _ => mul_nonneg hpBar_pos.le (by
          split_ifs
          · exact le_min zero_le_one (le_max_left 0 _)
          · exact le_rfl))
        (fun v _ => mul_le_one_of_unit hp (by
          split_ifs
          · exact le_min zero_le_one (le_max_left 0 _)
          · exact le_rfl) (by
          split_ifs
          · exact min_le_left 1 _
          · exact zero_le_one))
        (fun v => keepPred v = true)
        (fun v _ hnot => by simp [hnot])
      change ssPMF d.elems _ _ _ = _
      rw [hfilt]
      refine ssPMF_congr fun v hv => ?_
      have hvMem := Finset.mem_filter.mp hv
      rw [ite_eq_left hvMem.2, hweights v hvMem.1]
      have hr0 : 0 ≤ Φ.weight v / wBar :=
        div_nonneg (Φ.weight_nonneg v (hdSub hvMem.1)) hwBar_pos.le
      have hr1 : Φ.weight v / wBar ≤ 1 := (div_le_one hwBar_pos).mpr (hsub v hvMem.1 hvMem.2)
      rw [max_eq_right hr0, min_eq_right hr1, Φ.inclProb_eq]
      simp only [pBar, wBar]
      field_simp [hK.ne', hW.ne', hnR.ne']
    · rw [expectedTime_geomJumpList, hlen_eq]
      have hprod_le : (d.elems.card : ℝ) * pBar ≤ max K (Real.sqrt K) := by
        calc (d.elems.card : ℝ) * pBar
            ≤ (n : ℝ) * (Φ.paramC * K / (n : ℝ) ^ 2) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hpBar_pos.le
          _ = Φ.paramC * K / (n : ℝ) := by field_simp [hnR.ne']
          _ ≤ 1 * K / 1 := by
              have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
              calc Φ.paramC * K / (n : ℝ)
                  ≤ 1 * K / (n : ℝ) := by gcongr; exact Φ.paramC_le_one
                _ ≤ 1 * K / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one h1le
          _ = K := by ring
          _ ≤ max K (Real.sqrt K) := le_max_left _ _
      have hcast : (d.elems.card : ℝ≥0∞) * ENNReal.ofReal pBar =
          ENNReal.ofReal ((d.elems.card : ℝ) * pBar) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc 1 + 3 * (d.elems.card : ℝ≥0∞) * ENNReal.ofReal pBar
          = 1 + 3 * ((d.elems.card : ℝ≥0∞) * ENNReal.ofReal pBar) := by ring
        _ = 1 + 3 * ENNReal.ofReal ((d.elems.card : ℝ) * pBar) := by rw [hcast]
        _ ≤ 1 + 3 * ENNReal.ofReal (max K (Real.sqrt K)) := by gcongr
  · rw [dite_eq_right hp]
    constructor
    · rw [output_thinListCosted _ _ _ hd.nodup]
      have hfilt := ssPMF_filter_pos d.elems
        (fun v => if keepPred v then min 1 (max 0 (Φ.paramC * d.weights v / Φ.totalWeight)) else 0)
        (fun v _ => by
          split_ifs
          · exact le_min zero_le_one (le_max_left 0 _)
          · exact le_rfl)
        (fun v _ => by
          split_ifs
          · exact min_le_left 1 _
          · exact zero_le_one)
        (fun v => keepPred v = true)
        (fun v _ hnot => by simp [hnot])
      change ssPMF d.elems _ _ _ = _
      rw [hfilt]
      refine ssPMF_congr fun v hv => ?_
      have hvMem := Finset.mem_filter.mp hv
      rw [ite_eq_left hvMem.2, hweights v hvMem.1, ← Φ.inclProb_eq]
      have hp0 := Φ.inclProb_nonneg (hdSub hvMem.1)
      have hp1 := Φ.inclProb_le_one (hdSub hvMem.1)
      rw [max_eq_right hp0, min_eq_right hp1]
    · rw [expectedTime_thinListCosted, hlen_eq]
      have hn_le_sqrt : (d.elems.card : ℝ) ≤ max K (Real.sqrt K) := by
        have hgt1 : 1 < Φ.paramC * K / (n : ℝ) ^ 2 := not_le.mp hp
        have hnsq_le : (n : ℝ) ^ 2 ≤ K := by
          have h1 : (n : ℝ) ^ 2 < Φ.paramC * K := (one_lt_div hnsq).mp hgt1
          calc (n : ℝ) ^ 2 ≤ Φ.paramC * K := h1.le
            _ ≤ 1 * K := mul_le_mul_of_nonneg_right Φ.paramC_le_one hK.le
            _ = K := one_mul K
        have hn_le : (n : ℝ) ≤ Real.sqrt K := by
          rw [← Real.sqrt_sq hnR.le]
          exact Real.sqrt_le_sqrt hnsq_le
        calc (d.elems.card : ℝ) ≤ n := by exact_mod_cast hcard_le
          _ ≤ Real.sqrt K := hn_le
          _ ≤ max K (Real.sqrt K) := le_max_right _ _
      calc 1 + 2 * (d.elems.card : ℝ≥0∞)
          ≤ 1 + 3 * (d.elems.card : ℝ≥0∞) := by gcongr; norm_num
        _ = 1 + 3 * ENNReal.ofReal (d.elems.card : ℝ) := by rw [ENNReal.ofReal_natCast]
        _ ≤ 1 + 3 * ENNReal.ofReal (max K (Real.sqrt K)) := by gcongr

/-- **Lemma 2 (subcritical-weight, `wss_naive`, `main.tex:324-332`)**:
Given a PPS instance $\Phi = \langle \mathcal{S}, w, c \rangle$ with $|\mathcal{S}| = n > 0$ and a
subset $T \subseteq \mathcal{S}$ whose weights are bounded by $K \cdot W_{\mathcal{S}} / n^2$ for a
constant $K > 0$, `DynamicWeightArray` + `subcriticalFilteredQuery (keepPred := fun _ => true)`:
1. Initializes a structure of size $O(t)$ in $O(t)$ time (`DynamicWeightArray.valid_init`);
2. Answers queries with the exact independent PPS distribution on $T$ in $O(1)$ expected time
   ($\le 1 + 3 \max(K, \sqrt{K})$);
3. Supports `change_w`, `insert`, and `delete` in $O(1)$ time. -/
theorem lemma_subcritical_weight {α : Type*} [DecidableEq α]
    (Φ : PPSInstance α) {T : Finset α} (hTS : T ⊆ Φ.elems)
    {K : ℝ} (hK : 0 < K) (hn : 0 < Φ.elems.card)
    (hsub : ∀ v ∈ T, Φ.weight v ≤ K * Φ.totalWeight / (Φ.elems.card : ℝ) ^ 2)
    (d : DynamicWeightArray α) (hd : d.Valid)
    (helems : d.elems = T) (hweights : ∀ v ∈ T, d.weights v = Φ.weight v)
    (hW : 0 < Φ.totalWeight) :
    (subcriticalFilteredQuery d K Φ.elems.card Φ.totalWeight Φ.paramC (fun _ => true)).output =
      ssPMF T Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (hTS hv))
        (fun _ hv => Φ.inclProb_le_one (hTS hv)) ∧
    (subcriticalFilteredQuery d K Φ.elems.card Φ.totalWeight Φ.paramC
        (fun _ => true)).expectedTime ≤
      1 + 3 * ENNReal.ofReal (max K (Real.sqrt K)) := by
  have hspec := subcriticalFilteredQuery_spec Φ hd (helems ▸ hTS)
    (fun v hv => hweights v (helems ▸ hv)) (fun _ => true) hK hn
    (helems ▸ Finset.card_le_card hTS) hW (fun v hv _ => hsub v (helems ▸ hv))
  have hfilt : d.elems.filter (fun _ => true = true) = T := by
    simp [helems]
  refine ⟨?_, hspec.2⟩
  rw [hspec.1]
  ext X
  by_cases hX : X ⊆ T
  · have hX' : X ⊆ d.elems.filter (fun _ => true = true) := hfilt.symm ▸ hX
    rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hfilt]
  · have hX' : ¬ X ⊆ d.elems.filter (fun _ => true = true) := hfilt.symm ▸ hX
    rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]

/-! ### Section 5: Formalization Note Witness for Algorithm 3 (`main.tex:800, 845-858`) -/

/-- The literal single-element inclusion probability produced by Algorithm 3 (`main.tex:845-858`)
when gating candidate generation by `q = W_T / W_S` (lines 845-846) and then rejecting with
`u ≤ (c * w(v) / W_S) / pBar = w(v) / wBar` (lines 851-853), on a singleton subset `T = {v}`
where `q < pBar` (so the first jump index `j = ⌊log(1 - qU) / log(1 - pBar)⌋` is identically `0`).
-/
noncomputable def alg3SingletonProb (w_v W_S wBar : ℝ) : ℝ :=
  (w_v / W_S) * (w_v / wBar)

/-- **Formalization Note Counterexample (`alg:bwr`, `main.tex:800, 845-858`)**:
On the valid PPS instance $\mathcal{S} = \{0, 1\}$, $w(0) = 1.1$, $w(1) = 10$, $c = 1$ with
subset $T = \{0\}$, $b = 2$, $\bar{w} = 2$:
all hypotheses of Lemma 1 hold ($w(0) = 1.1 \in (1, 2]$), and $q = W_T / W_{\mathcal{S}} < \bar{p}$,
yet Algorithm 3's literal `q = W_T / W_S` gate samples element `0` with probability
$(1.1 / 11.1) \cdot (1.1 / 2) \ne 1.1 / 11.1$. -/
theorem alg3_q_counterexample :
    ∃ (Φ : PPSInstance ℕ) (T : Finset ℕ) (b wBar : ℝ),
      T ⊆ Φ.elems ∧ 1 ≤ b ∧ 0 < wBar ∧
      (∀ v ∈ T, wBar / b < Φ.weight v ∧ Φ.weight v ≤ wBar) ∧
      0 < Φ.totalWeight ∧
      ∃ v ∈ T,
        Φ.weight v / Φ.totalWeight < Φ.paramC * wBar / Φ.totalWeight ∧
        alg3SingletonProb (Φ.weight v) Φ.totalWeight wBar ≠ Φ.inclProb v := by
  let w : ℕ → ℝ := fun n => if n = 0 then (11 / 10 : ℝ) else 10
  let Φ : PPSInstance ℕ :=
    { elems := {0, 1}
      weight := w
      paramC := 1
      paramC_pos := zero_lt_one
      paramC_le_one := le_rfl
      weight_nonneg := fun v _ => by
        dsimp only [w]
        split_ifs <;> norm_num }
  have hW : Φ.totalWeight = 111 / 10 := by
    rw [Φ.totalWeight_eq]
    dsimp only [Φ, w]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num
  refine ⟨Φ, {0}, 2, 2, ?_, by norm_num, by norm_num, ?_, by rw [hW]; norm_num,
    0, Finset.mem_singleton_self 0, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    simp [Φ]
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    simp only [Φ, w, ↓reduceIte]
    constructor <;> norm_num
  · simp only [Φ, w, ↓reduceIte, hW]
    norm_num
  · rw [Φ.inclProb_eq, hW]
    simp only [alg3SingletonProb, Φ, w, ↓reduceIte]
    norm_num

end Papers.arxiv_2412_19415
