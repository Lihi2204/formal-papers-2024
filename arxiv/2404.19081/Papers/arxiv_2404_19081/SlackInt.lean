module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
public import Papers.arxiv_2404_19081.SlackIntDet
import Papers.arxiv_2404_19081.Prelims
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 and Lemma 4.2 for $k$-Slack-Int (`alg:set-int`, `lem:set-int`)

This module formalizes Algorithm 2 (`alg:set-int`, `main.tex:1124-1145`) and Lemma 4.2
(`lem:set-int`, `main.tex:977-982, 1147-1186`) of Flin and Mittal (2024):

* `algSetIntCoinPMF`: independent random subsets `S_j ⊆ Fin m` for `j < ⌈log₂ m⌉` with sampling
  probabilities `p_j = min(150 m / ⌊m / 2^j⌋², 1)`.
* `algSetIntProtocol`, `algSetInt`: Algorithm 2, testing `|S_j ∩ X| + |S_j ∩ Y| < |S_j|` and
  running `subsetSearchProtocol` on the first passing subset (or on `univ` as deterministic
  fallback).
* `algSetInt_zeroError`, `algSetInt_depth_le`, `algSetIntProtocol_expected_bitsSent_le`, and
  `lem_set_int`: zero-error correctness, `O(log² m) ≤ O(log³ m)` worst-case depth, and
  `O(log²(m / k) + 1)` expected communication.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset
open scoped ENNReal unitInterval

/-! ### Algorithm 2 (`alg:set-int`, `main.tex:1124-1145`) -/

/-- Coin distribution for Algorithm 2: independent sampled subsets `S_j ⊆ Fin m` for rounds
`j ∈ Fin (Nat.clog 2 m)` with sampling probabilities `p_j = min(150 m / (m / 2^j)², 1)`. -/
noncomputable def algSetIntCoinPMF (m : ℕ) : PMF (Fin (Nat.clog 2 m) → Finset (Fin m)) :=
  Cslib.Probability.PMF.pi fun j : Fin (Nat.clog 2 m) =>
    sampleSubsetPMF m (sampleProb m (m / 2 ^ j.1))

/-- Recursive loop of Algorithm 2 starting at round `j`, given sampled subsets `Ss`. -/
private noncomputable def setIntLoopAux (m : ℕ) (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) (j : ℕ) :
    Protocol (Finset (Fin m)) (Finset (Fin m)) (Fin m) :=
  if hj : j < Nat.clog 2 m then
    let S := Ss ⟨j, hj⟩
    (sizeTestProtocol S).bind fun ok =>
      if ok then subsetSearchProtocol m hm S
      else setIntLoopAux m hm Ss (j + 1)
  else
    subsetSearchProtocol m hm univ
termination_by Nat.clog 2 m - j

/-- Deterministic protocol instantiated by Algorithm 2 for a fixed coin sample `Ss`. -/
noncomputable def algSetIntProtocol (m : ℕ) (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) :
    Protocol (Finset (Fin m)) (Finset (Fin m)) (Fin m) :=
  setIntLoopAux m hm Ss 0

/-- **Algorithm 2 (`alg:set-int`, `main.tex:1124-1145`)**: randomized public-coin protocol for
`k`-Slack-Int achieving `O(log²(m / k) + 1)` expected communication and `O(log² m) ≤ O(log³ m)`
worst-case communication. -/
noncomputable def algSetInt (m : ℕ) (hm : 1 ≤ m) :
    PublicCoin (Finset (Fin m)) (Finset (Fin m)) (Fin m) :=
  (algSetIntCoinPMF m).map (algSetIntProtocol m hm)

private theorem setIntLoopAux_solves (m : ℕ) (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) :
    ∀ j : ℕ, (setIntLoopAux m hm Ss j).Solves (KSlackIntRel m) Set.univ Set.univ := by
  intro j
  induction hrem : Nat.clog 2 m - j generalizing j with
  | zero =>
      intro X _ Y _
      have hge : ¬ j < Nat.clog 2 m := by omega
      rw [setIntLoopAux, dite_eq_right hge]
      refine KSlackIntRel.mk fun hltXY =>
        run_subsetSearchProtocol_spec m hm univ X Y (by simpa using hltXY)
  | succ d ih =>
      intro X _ Y _
      have hlt : j < Nat.clog 2 m := by omega
      rw [setIntLoopAux, dite_eq_left hlt]
      refine KSlackIntRel.mk fun hltXY => ?_
      rw [Protocol.run_bind, run_sizeTestProtocol]
      by_cases hok : (Ss ⟨j, hlt⟩ ∩ X).card + (Ss ⟨j, hlt⟩ ∩ Y).card < (Ss ⟨j, hlt⟩).card
      · simp only [decide_eq_true hok, ↓reduceIte]
        exact run_subsetSearchProtocol_spec m hm (Ss ⟨j, hlt⟩) X Y hok
      · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte]
        exact (ih (j + 1) (by omega) X trivial Y trivial).mem_compl hltXY

/-- Every instantiation `algSetIntProtocol m hm Ss` solves `KSlackIntRel m` with zero error. -/
theorem algSetIntProtocol_solves (m : ℕ) (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) :
    (algSetIntProtocol m hm Ss).Solves (KSlackIntRel m) Set.univ Set.univ :=
  setIntLoopAux_solves m hm Ss 0

/-- **Algorithm 2 is zero-error** for `KSlackIntRel m`. -/
theorem algSetInt_zeroError (m : ℕ) (hm : 1 ≤ m) :
    ZeroErrorSolves (algSetInt m hm) (KSlackIntRel m) := by
  refine ZeroErrorSolves.mk fun p hp => ?_
  simp only [algSetInt, PMF.mem_support_map_iff] at hp
  obtain ⟨Ss, _, rfl⟩ := hp
  exact algSetIntProtocol_solves m hm Ss

private theorem setIntLoopAux_depth_le (m : ℕ) (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) :
    ∀ j : ℕ, (setIntLoopAux m hm Ss j).depth ≤
      (Nat.clog 2 m - j + Nat.clog 2 m) * (Nat.clog 2 (m + 1) + 1) := by
  intro j
  induction hrem : Nat.clog 2 m - j generalizing j with
  | zero =>
      have hge : ¬ j < Nat.clog 2 m := by omega
      rw [setIntLoopAux, dite_eq_right hge, zero_add]
      simpa using depth_subsetSearchProtocol_le m hm univ
  | succ d ih =>
      have hlt : j < Nat.clog 2 m := by omega
      rw [setIntLoopAux, dite_eq_left hlt]
      have hcard_le : (Ss ⟨j, hlt⟩).card ≤ m := by
        calc (Ss ⟨j, hlt⟩).card ≤ (univ : Finset (Fin m)).card := card_le_univ _
          _ = m := by simp
      have htest : (sizeTestProtocol (Ss ⟨j, hlt⟩)).depth ≤ Nat.clog 2 (m + 1) + 1 :=
        (depth_sizeTestProtocol_le _).trans
          (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hcard_le 1)) 1)
      refine (Protocol.depth_bind_le
        (d := (d + Nat.clog 2 m) * (Nat.clog 2 (m + 1) + 1)) fun ok => ?_).trans ?_
      · cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (j + 1) (by omega)
        · simp only [↓reduceIte]
          have hs := depth_subsetSearchProtocol_le m hm (Ss ⟨j, hlt⟩)
          have h1 : Nat.clog 2 (Ss ⟨j, hlt⟩).card ≤ d + Nat.clog 2 m :=
            (Nat.clog_mono_right 2 hcard_le).trans (Nat.le_add_left _ d)
          have h2 : Nat.clog 2 ((Ss ⟨j, hlt⟩).card + 1) + 1 ≤ Nat.clog 2 (m + 1) + 1 :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hcard_le 1)) 1
          exact hs.trans (Nat.mul_le_mul h1 h2)
      · have : (d + 1 + Nat.clog 2 m) * (Nat.clog 2 (m + 1) + 1) =
            (Nat.clog 2 (m + 1) + 1) + (d + Nat.clog 2 m) * (Nat.clog 2 (m + 1) + 1) := by ring
        omega

/-- Worst-case depth of each deterministic instantiation `algSetIntProtocol m hm Ss` is at most
`2 * ⌈log₂ m⌉ * (⌈log₂(m + 1)⌉ + 1)` (`= O(log² m) ≤ O(log³ m)`). -/
theorem algSetIntProtocol_depth_le (m : ℕ) (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) :
    (algSetIntProtocol m hm Ss).depth ≤
      2 * Nat.clog 2 m * (Nat.clog 2 (m + 1) + 1) := by
  have h := setIntLoopAux_depth_le m hm Ss 0
  simpa [algSetIntProtocol, two_mul] using h

/-- Worst-case depth of `algSetInt m hm` is at most `2 * ⌈log₂ m⌉ * (⌈log₂(m + 1)⌉ + 1)`. -/
theorem algSetInt_depth_le (m : ℕ) (hm : 1 ≤ m) :
    (algSetInt m hm).depth ≤ ((2 * Nat.clog 2 m * (Nat.clog 2 (m + 1) + 1) : ℕ) : ℕ∞) := by
  rw [PublicCoin.depth_le_iff]
  intro p hp
  simp only [algSetInt, PMF.mem_support_map_iff] at hp
  obtain ⟨Ss, _, rfl⟩ := hp
  exact_mod_cast algSetIntProtocol_depth_le m hm Ss

/-! ### Expected Communication Analysis of Algorithm 2 (Lemma 4.2) -/

private theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he

private theorem two_div_log_two_le_three : 2 / Real.log 2 ≤ 3 := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem clog_two_le_three_log_add_three (s : ℕ) :
    (Nat.clog 2 s : ℝ) ≤ 3 * Real.log ((s : ℝ) + 3) := by
  have h1 := clog_two_le_log_add_three s
  have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
  exact h1.trans (mul_le_mul_of_nonneg_right two_div_log_two_le_three hlog_nn)

private theorem clog_two_succ_le_three_log_add_three (s : ℕ) :
    (Nat.clog 2 (s + 1) : ℝ) ≤ 3 * Real.log ((s : ℝ) + 3) := by
  have h1 := clog_two_succ_le_log_add_three s
  have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
  exact h1.trans (mul_le_mul_of_nonneg_right two_div_log_two_le_three hlog_nn)

private theorem log_603_lt_seven : Real.log 603 < 7 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h7 : (603 : ℝ) < Real.exp 7 := by
    have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h27 : (2.7 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h27 ⊢
    linarith
  calc Real.log 603 < Real.log (Real.exp 7) := Real.log_lt_log (by norm_num) h7
    _ = 7 := Real.log_exp 7

private theorem log_four_lt_two : Real.log 4 < 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    nlinarith
  calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private theorem sizeTest_bits_le_four_log {m : ℕ} (S X Y : Finset (Fin m)) :
    (bitsSent (sizeTestProtocol S) X Y : ℝ) ≤ 4 * Real.log ((S.card : ℝ) + 3) := by
  have h1 : bitsSent (sizeTestProtocol S) X Y ≤ Nat.clog 2 (S.card + 1) + 1 :=
    (bitsSent_le_depth _ _ _).trans (depth_sizeTestProtocol_le S)
  have h1R : (bitsSent (sizeTestProtocol S) X Y : ℝ) ≤ (Nat.clog 2 (S.card + 1) : ℝ) + 1 := by
    exact_mod_cast h1
  have hclog := clog_two_succ_le_three_log_add_three S.card
  have hlog3 : (1 : ℝ) ≤ Real.log ((S.card : ℝ) + 3) :=
    log_three_gt_one.le.trans
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S.card]))
  linarith

private theorem subsetSearch_bits_le_twelve_log_sq {m : ℕ} (hm : 1 ≤ m) (S X Y : Finset (Fin m)) :
    (bitsSent (subsetSearchProtocol m hm S) X Y : ℝ) ≤
      12 * (Real.log ((S.card : ℝ) + 3)) ^ 2 := by
  have h1 : bitsSent (subsetSearchProtocol m hm S) X Y ≤
      Nat.clog 2 S.card * (Nat.clog 2 (S.card + 1) + 1) :=
    (bitsSent_le_depth _ _ _).trans (depth_subsetSearchProtocol_le m hm S)
  have h1R : (bitsSent (subsetSearchProtocol m hm S) X Y : ℝ) ≤
      (Nat.clog 2 S.card : ℝ) * ((Nat.clog 2 (S.card + 1) : ℝ) + 1) := by
    exact_mod_cast h1
  have hc1 := clog_two_le_three_log_add_three S.card
  have hc2 := clog_two_succ_le_three_log_add_three S.card
  have hlog3 : (1 : ℝ) ≤ Real.log ((S.card : ℝ) + 3) :=
    log_three_gt_one.le.trans
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S.card]))
  have hprod : (Nat.clog 2 S.card : ℝ) * ((Nat.clog 2 (S.card + 1) : ℝ) + 1) ≤
      (3 * Real.log ((S.card : ℝ) + 3)) * (4 * Real.log ((S.card : ℝ) + 3)) :=
    mul_le_mul hc1 (by linarith) (by positivity) (by positivity)
  nlinarith

private theorem concaveOn_log_add_three :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.log (x + 3)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  set z : ℝ := a * x + b * y + 3
  have hz : 0 < z := by nlinarith
  have hcomb : a * (x + 3) + b * (y + 3) = z := by dsimp only [z]; linear_combination 3 * hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 3) hz)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y + 3) hz)
  rw [Real.log_div (by linarith) hz.ne'] at h1
  rw [Real.log_div (by linarith) hz.ne'] at h2
  have hsum : a * (Real.log (x + 3) - Real.log z) + b * (Real.log (y + 3) - Real.log z) ≤
      a * ((x + 3) / z - 1) + b * ((y + 3) / z - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * ((x + 3) / z - 1) + b * ((y + 3) / z - 1) = 0 := by
    have hdiv : a * ((x + 3) / z) + b * ((y + 3) / z) = (a * (x + 3) + b * (y + 3)) / z := by ring
    have h1z : (a * (x + 3) + b * (y + 3)) / z = 1 := by rw [hcomb, div_self hz.ne']
    linarith
  rw [hrhs] at hsum
  simp only [smul_eq_mul]
  change a * Real.log (x + 3) + b * Real.log (y + 3) ≤ Real.log z
  linear_combination hsum + Real.log z * hab

private theorem jensen_pmf_concave {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) :
    ∑ ω : Ω, (μ ω).toReal * h (g ω) ≤ h (∑ ω : Ω, (μ ω).toReal * g ω) := by
  have h1 := hh.le_map_sum (t := univ) (w := fun ω => (μ ω).toReal) (p := g)
    (fun _ _ => ENNReal.toReal_nonneg)
    (Cslib.Probability.PMF.sum_toReal μ)
    (fun ω _ => Set.mem_Ici.mpr (hg ω))
  simpa only [smul_eq_mul] using h1

private theorem sum_half_pow_le_two (N : ℕ) :
    ∑ i ∈ range N, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h : ∑ i ∈ range N, ((1 / 2 : ℝ) ^ i) = 2 - (1 / 2 : ℝ) ^ N * 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [sum_range_succ, ih, pow_succ]
        ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N * 2 := by positivity
  linarith

private theorem sum_sq_mul_half_pow_le_six (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) ≤ 6 := by
  have h : ∑ i ∈ range N, ((i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) =
      6 - (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [sum_range_succ, ih, pow_succ]
        push_cast
        ring
  rw [h]
  have : (0 : ℝ) ≤ (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private theorem expected_card_round_le {m : ℕ} (j : Fin (Nat.clog 2 m)) :
    (m : ℝ) * (sampleProb m (m / 2 ^ j.1) : ℝ) ≤ 600 * (4 : ℝ) ^ j.1 := by
  have hpow_lt : 2 ^ j.1 < m := (Nat.lt_clog_iff_pow_lt one_lt_two).mp j.2
  have hdiv_pos : 1 ≤ m / 2 ^ j.1 := Nat.div_pos hpow_lt.le (by positivity)
  have hdiv_ge : (m : ℝ) / (2 * (2 : ℝ) ^ j.1) ≤ ((m / 2 ^ j.1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : m ≤ 2 * (m / 2 ^ j.1) * 2 ^ j.1 := by
      have hmod := Nat.div_add_mod m (2 ^ j.1)
      rw [Nat.mul_comm] at hmod
      have hrem : m % 2 ^ j.1 < 2 ^ j.1 := Nat.mod_lt m (by positivity)
      have h1 : m ≤ (m / 2 ^ j.1 + 1) * 2 ^ j.1 := by
        rw [add_mul, one_mul]; omega
      have h2 : m / 2 ^ j.1 + 1 ≤ 2 * (m / 2 ^ j.1) := by omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hnatR : (m : ℝ) ≤ (2 * ((m / 2 ^ j.1 : ℕ) : ℝ)) * ((2 : ℝ) ^ j.1) := by
      exact_mod_cast hnat
    linarith
  have hp_le : (sampleProb m (m / 2 ^ j.1) : ℝ) ≤
      150 * (m : ℝ) / (((m / 2 ^ j.1 : ℕ) : ℝ) ^ 2) := by
    rw [sampleProb_val]; exact min_le_left _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hpow_lt)
  have hsq_ge : ((m : ℝ) / (2 * (2 : ℝ) ^ j.1)) ^ 2 ≤ ((m / 2 ^ j.1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv_ge 2
  have hdiv_le : 150 * (m : ℝ) / (((m / 2 ^ j.1 : ℕ) : ℝ) ^ 2) ≤
      150 * (m : ℝ) / (((m : ℝ) / (2 * (2 : ℝ) ^ j.1)) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
  have hcalc : (m : ℝ) * (150 * (m : ℝ) / (((m : ℝ) / (2 * (2 : ℝ) ^ j.1)) ^ 2)) =
      600 * (4 : ℝ) ^ j.1 := by
    have h4 : (4 : ℝ) ^ j.1 = ((2 : ℝ) ^ j.1) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    rw [h4]
    field_simp
    ring
  calc (m : ℝ) * (sampleProb m (m / 2 ^ j.1) : ℝ)
      ≤ (m : ℝ) * (150 * (m : ℝ) / (((m / 2 ^ j.1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hp_le hm_pos.le
    _ ≤ (m : ℝ) * (150 * (m : ℝ) / (((m : ℝ) / (2 * (2 : ℝ) ^ j.1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_le hm_pos.le
    _ = 600 * (4 : ℝ) ^ j.1 := hcalc

private theorem log_600_mul_four_pow_add_three_le (t : ℕ) :
    Real.log (600 * (4 : ℝ) ^ t + 3) ≤ 7 + 2 * (t : ℝ) := by
  have h1 : 600 * (4 : ℝ) ^ t + 3 ≤ 603 * (4 : ℝ) ^ t := by
    have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    linarith
  calc Real.log (600 * (4 : ℝ) ^ t + 3)
      ≤ Real.log (603 * (4 : ℝ) ^ t) := Real.log_le_log (by positivity) h1
    _ = Real.log 603 + (t : ℝ) * Real.log 4 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 7 + 2 * (t : ℝ) := by
        have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith [log_603_lt_seven, log_four_lt_two]

private theorem setIntLoopAux_prefix_bound {m : ℕ} (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) (X Y : Finset (Fin m))
    {j₀ : ℕ} (hj₀ : j₀ ≤ Nat.clog 2 m) :
    ∀ j : ℕ, j ≤ j₀ →
      (bitsSent (setIntLoopAux m hm Ss j) X Y : ℝ) ≤
        (∑ t ∈ Ico j j₀,
          if ht : t < Nat.clog 2 m then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0) +
        12 * (Real.log ((∑ t ∈ Ico j j₀,
          if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2 +
        (bitsSent (setIntLoopAux m hm Ss j₀) X Y : ℝ) := by
  intro j hjj₀
  induction hrem : j₀ - j generalizing j with
  | zero =>
      have heq : j = j₀ := by omega
      subst heq
      simp only [Ico_self, sum_empty, zero_add]
      have hsq : (0 : ℝ) ≤ 12 * (Real.log 3) ^ 2 := by positivity
      linarith
  | succ d ih =>
      have hlt_j₀ : j < j₀ := by omega
      have hlt : j < Nat.clog 2 m := hlt_j₀.trans_le hj₀
      rw [setIntLoopAux, dite_eq_left hlt, bitsSent_bind, run_sizeTestProtocol, Nat.cast_add]
      have hIco : Ico j j₀ = insert j (Ico (j + 1) j₀) := by
        ext t; simp only [mem_Ico, mem_insert]; omega
      have hj_not : j ∉ Ico (j + 1) j₀ := by simp
      have htest := sizeTest_bits_le_four_log (Ss ⟨j, hlt⟩) X Y
      by_cases hok : (Ss ⟨j, hlt⟩ ∩ X).card + (Ss ⟨j, hlt⟩ ∩ Y).card < (Ss ⟨j, hlt⟩).card
      · simp only [decide_eq_true hok, ↓reduceIte]
        have hsearch := subsetSearch_bits_le_twelve_log_sq hm (Ss ⟨j, hlt⟩) X Y
        have hsum_ge :
            4 * Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3) ≤
              ∑ t ∈ Ico j j₀,
                if ht : t < Nat.clog 2 m then
                  4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)
                else 0 := by
          rw [hIco, sum_insert hj_not, dite_eq_left hlt]
          have hrest_nn : (0 : ℝ) ≤ ∑ t ∈ Ico (j + 1) j₀,
              if ht : t < Nat.clog 2 m then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0 :=
            sum_nonneg fun t _ => by
              split_ifs with htL
              · have hge1 : (1 : ℝ) ≤ ((Ss ⟨t, htL⟩).card : ℝ) + 3 := by
                  linarith [Nat.cast_nonneg (α := ℝ) (Ss ⟨t, htL⟩).card]
                have := Real.log_nonneg hge1
                positivity
              · exact le_rfl
          linarith
        have hcard_le_sum : ((Ss ⟨j, hlt⟩).card : ℝ) ≤
            ∑ t ∈ Ico j j₀, if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0 := by
          rw [hIco, sum_insert hj_not, dite_eq_left hlt]
          have hrest_nn : (0 : ℝ) ≤ ∑ t ∈ Ico (j + 1) j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0 :=
            sum_nonneg fun t _ => by split_ifs <;> positivity
          linarith
        have hlog_mono : (Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3)) ^ 2 ≤
            (Real.log ((∑ t ∈ Ico j j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2 := by
          have h1 : 0 ≤ Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Ss ⟨j, hlt⟩).card])
          have h2 : Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3) ≤
              Real.log ((∑ t ∈ Ico j j₀,
                if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3) :=
            Real.log_le_log (by positivity) (by linarith)
          exact pow_le_pow_left₀ h1 h2 2
        have htail_nn : (0 : ℝ) ≤ (bitsSent (setIntLoopAux m hm Ss j₀) X Y : ℝ) :=
          Nat.cast_nonneg _
        linarith
      · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (j + 1) (by omega) (by omega)
        have hsum_eq :
            (∑ t ∈ Ico j j₀,
              if ht : t < Nat.clog 2 m then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0) =
            4 * Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3) +
              ∑ t ∈ Ico (j + 1) j₀,
                if ht : t < Nat.clog 2 m then
                  4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)
                else 0 := by
          rw [hIco, sum_insert hj_not, dite_eq_left hlt]
        have hcard_le :
            (∑ t ∈ Ico (j + 1) j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) ≤
            ∑ t ∈ Ico j j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0 := by
          rw [hIco, sum_insert hj_not, dite_eq_left hlt]
          linarith [Nat.cast_nonneg (α := ℝ) (Ss ⟨j, hlt⟩).card]
        have hlog_mono :
            (Real.log ((∑ t ∈ Ico (j + 1) j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2 ≤
            (Real.log ((∑ t ∈ Ico j j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2 := by
          have hnn : (0 : ℝ) ≤ ∑ t ∈ Ico (j + 1) j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0 :=
            sum_nonneg fun t _ => by split_ifs <;> positivity
          have h1 : 0 ≤ Real.log ((∑ t ∈ Ico (j + 1) j₀,
              if ht : t < Nat.clog 2 m then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3) :=
            Real.log_nonneg (by linarith)
          exact pow_le_pow_left₀ h1 (Real.log_le_log (by linarith) (by linarith)) 2
        linarith

private theorem setIntLoopAux_tail_bound {m : ℕ} (hm : 1 ≤ m)
    (Ss : Fin (Nat.clog 2 m) → Finset (Fin m)) (X Y : Finset (Fin m))
    (j₀ : ℕ) :
    let failAt (t : Fin (Nat.clog 2 m)) : Prop :=
      (Ss t).card ≤ (Ss t ∩ X).card + (Ss t ∩ Y).card
    let reach (r : ℕ) : Prop := ∀ t : Fin (Nat.clog 2 m), j₀ ≤ t.1 → t.1 < r → failAt t
    ∀ j : ℕ, j₀ ≤ j → j ≤ Nat.clog 2 m → reach j →
      (bitsSent (setIntLoopAux m hm Ss j) X Y : ℝ) ≤
        (∑ t ∈ Ico j (Nat.clog 2 m),
          if ht : t < Nat.clog 2 m then
            if reach t then 16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2 else 0
          else 0) +
        (if reach (Nat.clog 2 m) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0) := by
  classical
  intro failAt reach j hj_ge hj_le hreach
  induction hrem : Nat.clog 2 m - j generalizing j with
  | zero =>
      have heq : j = Nat.clog 2 m := by omega
      subst heq
      rw [setIntLoopAux, dite_eq_right (lt_irrefl _)]
      simp only [Ico_self, sum_empty, zero_add, hreach, ↓reduceIte]
      simpa using subsetSearch_bits_le_twelve_log_sq hm univ X Y
  | succ d ih =>
      have hlt : j < Nat.clog 2 m := by omega
      rw [setIntLoopAux, dite_eq_left hlt, bitsSent_bind, run_sizeTestProtocol, Nat.cast_add]
      have hIco : Ico j (Nat.clog 2 m) = insert j (Ico (j + 1) (Nat.clog 2 m)) := by
        ext t; simp only [mem_Ico, mem_insert]; omega
      have hj_not : j ∉ Ico (j + 1) (Nat.clog 2 m) := by simp
      have htest := sizeTest_bits_le_four_log (Ss ⟨j, hlt⟩) X Y
      have hlog1 : (1 : ℝ) ≤ Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3) :=
        log_three_gt_one.le.trans (Real.log_le_log (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) (Ss ⟨j, hlt⟩).card]))
      have htest_sq : 4 * Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3) ≤
          4 * (Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3)) ^ 2 := by nlinarith
      by_cases hok : (Ss ⟨j, hlt⟩ ∩ X).card + (Ss ⟨j, hlt⟩ ∩ Y).card < (Ss ⟨j, hlt⟩).card
      · simp only [decide_eq_true hok, ↓reduceIte]
        have hsearch := subsetSearch_bits_le_twelve_log_sq hm (Ss ⟨j, hlt⟩) X Y
        rw [hIco, sum_insert hj_not, dite_eq_left hlt]
        simp only [hreach, ↓reduceIte]
        have hrest_nn : (0 : ℝ) ≤ ∑ t ∈ Ico (j + 1) (Nat.clog 2 m),
            if ht : t < Nat.clog 2 m then
              if reach t then 16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2 else 0
            else 0 := sum_nonneg fun t _ => by split_ifs <;> positivity
        have hfb_nn : (0 : ℝ) ≤
            if reach (Nat.clog 2 m) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
      · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte]
        have hfail_j : failAt ⟨j, hlt⟩ := Nat.le_of_not_lt hok
        have hreach_succ : reach (j + 1) := by
          intro t ht_ge ht_lt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht_lt) with hlt' | heq
          · exact hreach t ht_ge hlt'
          · have : t = ⟨j, hlt⟩ := Fin.ext heq
            exact this ▸ hfail_j
        have hih := ih (j + 1) (by omega) (by omega) hreach_succ (by omega)
        rw [hIco, sum_insert hj_not, dite_eq_left hlt]
        simp only [hreach, ↓reduceIte]
        have hsq_nn : (0 : ℝ) ≤ 12 * (Real.log (((Ss ⟨j, hlt⟩).card : ℝ) + 3)) ^ 2 := by positivity
        linarith

private theorem pi_expect_prod_indep {L : ℕ} {α : Fin L → Type*} [∀ t, Fintype (α t)]
    (p : ∀ t, PMF (α t)) (A : Finset (Fin L)) (P : ∀ t : Fin L, α t → Prop)
    [∀ t a, Decidable (P t a)] :
    ∑ x : ∀ t, α t, (Cslib.Probability.PMF.pi p x).toReal *
        (if ∀ t ∈ A, P t (x t) then (1 : ℝ) else 0) =
      ∏ t ∈ A, ((p t).toOuterMeasure {a | P t a}).toReal := by
  classical
  let fcoord (t : Fin L) (a : α t) : ℝ :=
    (p t a).toReal * if t ∈ A then if P t a then 1 else 0 else 1
  have hterm (x : ∀ t, α t) :
      (Cslib.Probability.PMF.pi p x).toReal * (if ∀ t ∈ A, P t (x t) then (1 : ℝ) else 0) =
        ∏ t : Fin L, fcoord t (x t) := by
    simp only [fcoord, prod_mul_distrib, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    congr 1
    split_ifs with hall
    · symm
      refine prod_eq_one fun t _ => ?_
      by_cases ht : t ∈ A
      · simp [ht, hall t ht]
      · simp [ht]
    · push Not at hall
      obtain ⟨t0, ht0A, ht0P⟩ := hall
      symm
      exact prod_eq_zero (mem_univ t0) (by simp [ht0A, ht0P])
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hcoord (t : Fin L) :
      ∑ a : α t, fcoord t a =
        if t ∈ A then ((p t).toOuterMeasure {a | P t a}).toReal else 1 := by
    dsimp only [fcoord]
    by_cases ht : t ∈ A
    · simp only [ht, ↓reduceIte]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun a _ => by by_cases hP : P t a <;> simp [hP]
    · simp only [ht, ↓reduceIte, mul_one, Cslib.Probability.PMF.sum_toReal]
  simp_rw [hcoord, prod_ite_mem, univ_inter]

private theorem pi_expect_indep_mul {L : ℕ} {α : Fin L → Type*} [∀ t, Fintype (α t)]
    (p : ∀ t, PMF (α t)) (A : Finset (Fin L)) (P : ∀ t : Fin L, α t → Prop)
    [∀ t a, Decidable (P t a)] {t₀ : Fin L} (ht₀ : t₀ ∉ A) (g : α t₀ → ℝ) :
    ∑ x : ∀ t, α t, (Cslib.Probability.PMF.pi p x).toReal *
        (if ∀ t ∈ A, P t (x t) then g (x t₀) else 0) =
      (∏ t ∈ A, ((p t).toOuterMeasure {a | P t a}).toReal) *
        (∑ a : α t₀, (p t₀ a).toReal * g a) := by
  classical
  let fcoord (t : Fin L) (a : α t) : ℝ :=
    (p t a).toReal *
      if h : t = t₀ then g (h ▸ a)
      else if t ∈ A then (if P t a then 1 else 0) else 1
  have hterm (x : ∀ t, α t) :
      (Cslib.Probability.PMF.pi p x).toReal *
        (if ∀ t ∈ A, P t (x t) then g (x t₀) else 0) =
      ∏ t : Fin L, fcoord t (x t) := by
    simp only [fcoord, prod_mul_distrib, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ t₀), dite_eq_left rfl]
    split_ifs with hall
    · have h1 : ∏ t ∈ univ.erase t₀,
          (if h : t = t₀ then g (h ▸ x t)
            else if t ∈ A then if P t (x t) then 1 else 0 else 1) = 1 := by
        refine prod_eq_one fun t ht => ?_
        have hne : t ≠ t₀ := (mem_erase.mp ht).1
        rw [dite_eq_right hne]
        by_cases htA : t ∈ A
        · simp [htA, hall t htA]
        · simp [htA]
      rw [h1, mul_one]
    · push Not at hall
      obtain ⟨t1, ht1A, ht1P⟩ := hall
      have hne : t1 ≠ t₀ := fun h => ht₀ (h ▸ ht1A)
      have h0 : ∏ t ∈ univ.erase t₀,
          (if h : t = t₀ then g (h ▸ x t)
            else if t ∈ A then if P t (x t) then 1 else 0 else 1) = 0 := by
        refine prod_eq_zero (mem_erase.mpr ⟨hne, mem_univ t1⟩) ?_
        rw [dite_eq_right hne]
        simp [ht1A, ht1P]
      rw [h0, mul_zero]
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ t₀)]
  have ht0_sum : ∑ a : α t₀, fcoord t₀ a = ∑ a : α t₀, (p t₀ a).toReal * g a := by
    refine sum_congr rfl fun a _ => by simp [fcoord]
  have hother : ∏ t ∈ univ.erase t₀, ∑ a : α t, fcoord t a =
      ∏ t ∈ A, ((p t).toOuterMeasure {a | P t a}).toReal := by
    have hcoord (t : Fin L) (ht : t ∈ univ.erase t₀) :
        ∑ a : α t, fcoord t a =
          if t ∈ A then ((p t).toOuterMeasure {a | P t a}).toReal else 1 := by
      have hne : t ≠ t₀ := (mem_erase.mp ht).1
      have hrew (a : α t) : fcoord t a =
          (p t a).toReal * if t ∈ A then if P t a then 1 else 0 else 1 := by
        simp [fcoord, hne]
      simp_rw [hrew]
      by_cases htA : t ∈ A
      · simp only [htA, ↓reduceIte]
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine sum_congr rfl fun a _ => by by_cases hP : P t a <;> simp [hP]
      · simp only [htA, ↓reduceIte, mul_one, Cslib.Probability.PMF.sum_toReal]
    rw [prod_congr rfl hcoord, prod_ite_mem]
    have hinter : univ.erase t₀ ∩ A = A := by
      ext t; simp only [mem_inter, mem_erase, mem_univ, and_true, and_iff_right_iff_imp]
      intro htA heq; exact ht₀ (heq ▸ htA)
    rw [hinter]
  rw [ht0_sum, hother, mul_comm]

/-- Explicit constant factor in Lemma 4.2 (`lem:set-int`). -/
def setIntConst : ℝ := 90000

/-- Constant `setIntConst` is positive. -/
theorem setIntConst_pos : 0 < setIntConst := by norm_num [setIntConst]

/-- Quantitative expected-cost bound for `algSetIntProtocol` on any `k`-Slack-Int instance
(`lem:set-int`, `main.tex:977-982, 1155-1186`). -/
theorem algSetIntProtocol_expected_bitsSent_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {X Y : Finset (Fin m)} (hinst : IsKSlackIntInstance m k X Y) :
    ∑ Ss : Fin (Nat.clog 2 m) → Finset (Fin m),
      (algSetIntCoinPMF m Ss).toReal * (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ) ≤
      setIntConst * ((Real.log ((m : ℝ) / (k : ℝ))) ^ 2 + 1) := by
  classical
  set L : ℕ := Nat.clog 2 m
  let q : ℕ := (m + k - 1) / k
  have hXYk : X.card + Y.card + k ≤ m := hinst.card_add_add_le
  have hkm : k ≤ m := by omega
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hq_le_m : q ≤ m := by
    have : m + k - 1 ≤ m * k + (k - 1) := by
      have : m ≤ m * k := Nat.le_mul_of_pos_right m hk
      omega
    have : (m + k - 1) / k ≤ (m * k + (k - 1)) / k := Nat.div_le_div_right this
    have hdiv : (m * k + (k - 1)) / k = m := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt (by omega), zero_add]
    omega
  set j₀ : ℕ := Nat.clog 2 q
  have hj₀_le_L : j₀ ≤ L := Nat.clog_mono_right 2 hq_le_m
  have hm_le_kq : m ≤ k * q := by
    have hmod := Nat.div_add_mod (m + k - 1) k
    have hrem : (m + k - 1) % k < k := Nat.mod_lt _ hk
    dsimp only [q]
    omega
  have hkEst_le_k (t : Fin L) (ht : j₀ ≤ t.1) : m / 2 ^ t.1 ≤ k := by
    have hq_le_pow : q ≤ 2 ^ t.1 :=
      (Nat.le_pow_clog one_lt_two q).trans (Nat.pow_le_pow_right (by norm_num) ht)
    have hm_le : m ≤ 2 ^ t.1 * k := by
      rw [Nat.mul_comm]
      exact hm_le_kq.trans (Nat.mul_le_mul_left k hq_le_pow)
    exact Nat.div_le_of_le_mul hm_le
  have hkEst_pos (t : Fin L) : 1 ≤ m / 2 ^ t.1 :=
    Nat.div_pos ((Nat.lt_clog_iff_pow_lt one_lt_two).mp t.2).le (by positivity)
  let pRound : Fin L → PMF (Finset (Fin m)) :=
    fun t => sampleSubsetPMF m (sampleProb m (m / 2 ^ t.1))
  let μ := algSetIntCoinPMF m
  have hmarg_card (t : Fin L) :
      ∑ S : Finset (Fin m), (pRound t S).toReal * (S.card : ℝ) ≤ 600 * (4 : ℝ) ^ t.1 := by
    dsimp only [pRound]
    rw [expected_card_sampleSubset]
    exact expected_card_round_le t
  have hE_coord_card (t : Fin L) :
      ∑ Ss : Fin L → Finset (Fin m), (μ Ss).toReal * ((Ss t).card : ℝ) ≤ 600 * (4 : ℝ) ^ t.1 := by
    have heq : ∑ Ss : Fin L → Finset (Fin m), (μ Ss).toReal * ((Ss t).card : ℝ) =
        ∑ S : Finset (Fin m), (pRound t S).toReal * (S.card : ℝ) := by
      have h := pi_expect_indep_mul pRound (∅ : Finset (Fin L)) (fun _ _ => True)
        (notMem_empty t) (fun S => (S.card : ℝ))
      simpa [μ, algSetIntCoinPMF, pRound] using h
    rw [heq]
    exact hmarg_card t
  have hE_coord_log (t : Fin L) :
      ∑ Ss : Fin L → Finset (Fin m),
        (μ Ss).toReal * Real.log (((Ss t).card : ℝ) + 3) ≤ 7 + 2 * (t.1 : ℝ) := by
    have hj := jensen_pmf_concave μ concaveOn_log_add_three
      (g := fun Ss => ((Ss t).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    have hnn : (0 : ℝ) ≤ ∑ Ss, (μ Ss).toReal * ((Ss t).card : ℝ) :=
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hlog_le : Real.log ((∑ Ss, (μ Ss).toReal * ((Ss t).card : ℝ)) + 3) ≤
        Real.log (600 * (4 : ℝ) ^ t.1 + 3) :=
      Real.log_le_log (by linarith) (by linarith [hE_coord_card t])
    exact hj.trans (hlog_le.trans (log_600_mul_four_pow_add_three_le t.1))
  have hE_coord_log_sq (t : Fin L) :
      ∑ S : Finset (Fin m),
        (pRound t S).toReal * (Real.log ((S.card : ℝ) + 3)) ^ 2 ≤ (7 + 2 * (t.1 : ℝ)) ^ 2 := by
    have hj := jensen_pmf_concave (pRound t) concaveOn_log_add_three_sq
      (g := fun S => (S.card : ℝ)) (fun _ => Nat.cast_nonneg _)
    refine hj.trans ?_
    have hnn : (0 : ℝ) ≤ ∑ S, (pRound t S).toReal * (S.card : ℝ) :=
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hlog_nn : 0 ≤ Real.log ((∑ S, (pRound t S).toReal * (S.card : ℝ)) + 3) :=
      Real.log_nonneg (by linarith)
    have hlog_le : Real.log ((∑ S, (pRound t S).toReal * (S.card : ℝ)) + 3) ≤ 7 + 2 * (t.1 : ℝ) :=
      (Real.log_le_log (by linarith) (by linarith [hmarg_card t])).trans
        (log_600_mul_four_pow_add_three_le t.1)
    exact pow_le_pow_left₀ hlog_nn hlog_le 2
  let failAt (t : Fin L) (S : Finset (Fin m)) : Prop :=
    S.card ≤ (S ∩ X).card + (S ∩ Y).card
  let Aset (r : ℕ) : Finset (Fin L) := univ.filter fun t : Fin L => j₀ ≤ t.1 ∧ t.1 < r
  have hreach_iff (r : ℕ) (Ss : Fin L → Finset (Fin m)) :
      (∀ t : Fin L, j₀ ≤ t.1 → t.1 < r → failAt t (Ss t)) ↔
        (∀ t ∈ Aset r, failAt t (Ss t)) := by
    simp [Aset]
  have hpoint (Ss : Fin L → Finset (Fin m)) :
      (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ) ≤
        (∑ t ∈ Ico 0 j₀,
          if ht : t < L then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0) +
        12 * (Real.log ((∑ t ∈ Ico 0 j₀,
          if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2 +
        ((∑ t ∈ Ico j₀ L,
          if ht : t < L then
            if ∀ s ∈ Aset t, failAt s (Ss s) then
              16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2
            else 0
          else 0) +
        (if ∀ s ∈ Aset L, failAt s (Ss s) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0)) := by
    have hpre := setIntLoopAux_prefix_bound hm Ss X Y hj₀_le_L 0 (Nat.zero_le j₀)
    have htail := setIntLoopAux_tail_bound hm Ss X Y j₀ j₀ le_rfl hj₀_le_L
      (fun t ht1 ht2 => absurd (lt_of_le_of_lt ht1 ht2) (lt_irrefl _))
    have hrew :
        (∑ t ∈ Ico j₀ L,
          if ht : t < L then
            if ∀ s : Fin L, j₀ ≤ s.1 → s.1 < t → failAt s (Ss s) then
              16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2
            else 0
          else 0) +
        (if ∀ s : Fin L, j₀ ≤ s.1 → s.1 < L → failAt s (Ss s) then
          12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0) =
        (∑ t ∈ Ico j₀ L,
          if ht : t < L then
            if ∀ s ∈ Aset t, failAt s (Ss s) then
              16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2
            else 0
          else 0) +
        (if ∀ s ∈ Aset L, failAt s (Ss s) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0) := by
      simp_rw [hreach_iff]
    rw [hrew] at htail
    exact hpre.trans (by linarith)
  -- Piece 1: size tests on `t < j₀`.
  have hPiece1 :
      ∑ Ss, (μ Ss).toReal *
          (∑ t ∈ Ico 0 j₀,
            if ht : t < L then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0) ≤
        28 * (j₀ : ℝ) + 4 * (j₀ : ℝ) ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc ∑ t ∈ Ico 0 j₀, ∑ Ss, (μ Ss).toReal *
            (if ht : t < L then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0)
        ≤ ∑ t ∈ Ico 0 j₀, (28 + 8 * (t : ℝ)) := by
          refine sum_le_sum fun t ht => ?_
          have htL : t < L := (mem_Ico.mp ht).2.trans_le hj₀_le_L
          simp_rw [dite_eq_left htL, ← mul_assoc, mul_comm ((μ _).toReal) 4, mul_assoc, ← mul_sum]
          linarith [hE_coord_log ⟨t, htL⟩]
      _ ≤ 28 * (j₀ : ℝ) + 4 * (j₀ : ℝ) ^ 2 := by
          have hsum_t : ∑ t ∈ Ico 0 j₀, (t : ℝ) ≤ (j₀ : ℝ) ^ 2 / 2 := by
            have hnat : 2 * ∑ t ∈ range j₀, t ≤ j₀ ^ 2 := by
              induction j₀ with
              | zero => simp
              | succ n ih =>
                  rw [sum_range_succ, mul_add]
                  nlinarith
            have hR : ((2 * ∑ t ∈ range j₀, t : ℕ) : ℝ) ≤ ((j₀ ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at hR
            rw [Nat.Ico_zero_eq_range]
            linarith
          rw [sum_add_distrib, sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, ← mul_sum]
          linarith
  -- Piece 2: single binary search on `t < j₀` via concavity of `x ↦ (log (x + 3))²`.
  have hPiece2 :
      ∑ Ss, (μ Ss).toReal *
          (12 * (Real.log ((∑ t ∈ Ico 0 j₀,
            if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2) ≤
        12 * (7 + 2 * (j₀ : ℝ)) ^ 2 := by
    have hpull :
        ∑ Ss, (μ Ss).toReal *
            (12 * (Real.log ((∑ t ∈ Ico 0 j₀,
              if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2) =
          12 * ∑ Ss, (μ Ss).toReal *
            (Real.log ((∑ t ∈ Ico 0 j₀,
              if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let gSum : (Fin L → Finset (Fin m)) → ℝ :=
      fun Ss => ∑ t ∈ Ico 0 j₀, if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0
    have hgSum_nn (Ss : Fin L → Finset (Fin m)) : 0 ≤ gSum Ss :=
      sum_nonneg fun t _ => by split_ifs <;> positivity
    have hj := jensen_pmf_concave μ concaveOn_log_add_three_sq hgSum_nn
    refine hj.trans ?_
    have hEgSum_le : ∑ Ss, (μ Ss).toReal * gSum Ss ≤ 600 * (4 : ℝ) ^ j₀ := by
      dsimp only [gSum]
      simp_rw [mul_sum]
      rw [sum_comm]
      have hgeom4 : ∑ t ∈ Ico 0 j₀, (4 : ℝ) ^ t ≤ (4 : ℝ) ^ j₀ := by
        have h3 : 3 * ∑ t ∈ range j₀, (4 : ℝ) ^ t + 1 = (4 : ℝ) ^ j₀ := by
          induction j₀ with
          | zero => simp
          | succ n ih => rw [sum_range_succ, mul_add, pow_succ]; linarith
        have hSnn : 0 ≤ ∑ t ∈ range j₀, (4 : ℝ) ^ t := sum_nonneg fun _ _ => by positivity
        rw [Nat.Ico_zero_eq_range]
        linarith
      calc ∑ t ∈ Ico 0 j₀, ∑ Ss, (μ Ss).toReal *
              (if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0)
          ≤ ∑ t ∈ Ico 0 j₀, 600 * (4 : ℝ) ^ t := by
            refine sum_le_sum fun t ht => ?_
            have htL : t < L := (mem_Ico.mp ht).2.trans_le hj₀_le_L
            simp_rw [dite_eq_left htL]
            exact hE_coord_card ⟨t, htL⟩
        _ = 600 * ∑ t ∈ Ico 0 j₀, (4 : ℝ) ^ t := by rw [← mul_sum]
        _ ≤ 600 * (4 : ℝ) ^ j₀ := mul_le_mul_of_nonneg_left hgeom4 (by norm_num)
    have hnn : 0 ≤ ∑ Ss, (μ Ss).toReal * gSum Ss :=
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hgSum_nn _)
    have hlog_nn : 0 ≤ Real.log ((∑ Ss, (μ Ss).toReal * gSum Ss) + 3) :=
      Real.log_nonneg (by linarith)
    have hlog_le : Real.log ((∑ Ss, (μ Ss).toReal * gSum Ss) + 3) ≤ 7 + 2 * (j₀ : ℝ) :=
      (Real.log_le_log (by linarith) (by linarith [hEgSum_le])).trans
        (log_600_mul_four_pow_add_three_le j₀)
    exact pow_le_pow_left₀ hlog_nn hlog_le 2
  -- Probability of failing every round in `Aset r` (`j₀ ≤ r ≤ L`) is at most `(1/2)^(r - j₀)`.
  have hprod_fail (r : ℕ) (hr1 : j₀ ≤ r) (hr2 : r ≤ L) :
      ∏ s ∈ Aset r, ((pRound s).toOuterMeasure {S | failAt s S}).toReal ≤
        (1 / 2 : ℝ) ^ (r - j₀) := by
    have hcard_A : (Aset r).card = r - j₀ := by
      have hbij : (Aset r).card = (Ico j₀ r).card := by
        refine Finset.card_bij (fun s _ => s.1) (fun s hs => ?_) (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ?_)
        · have := (mem_filter.mp hs).2; exact mem_Ico.mpr this
        · have := mem_Ico.mp ht
          exact ⟨⟨t, this.2.trans_le hr2⟩, mem_filter.mpr ⟨mem_univ _, this⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    calc ∏ s ∈ Aset r, ((pRound s).toOuterMeasure {S | failAt s S}).toReal
        ≤ ∏ _s ∈ Aset r, (1 / 2 : ℝ) := by
          gcongr with s hs
          have hs_ge : j₀ ≤ s.1 := (mem_filter.mp hs).2.1
          exact lem_sampleS hinst (hkEst_pos s) (hkEst_le_k s hs_ge)
      _ = (1 / 2 : ℝ) ^ (r - j₀) := by rw [prod_const, hcard_A]
  -- Piece 3 & Piece 4: tail rounds `j₀ ≤ t < L` plus fallback at `L`.
  have hPiece34 :
      ∑ Ss, (μ Ss).toReal *
          ((∑ t ∈ Ico j₀ L,
            if ht : t < L then
              if ∀ s ∈ Aset t, failAt s (Ss s) then
                16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2
              else 0
            else 0) +
          (if ∀ s ∈ Aset L, failAt s (Ss s) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0)) ≤
        64 * (7 + 2 * (j₀ : ℝ)) ^ 2 + 768 := by
    simp_rw [mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm (s := univ) (t := Ico j₀ L)]
    have htail_term (t : ℕ) (ht : t ∈ Ico j₀ L) :
        ∑ Ss, (μ Ss).toReal *
            (if htL : t < L then
              if ∀ s ∈ Aset t, failAt s (Ss s) then
                16 * (Real.log (((Ss ⟨t, htL⟩).card : ℝ) + 3)) ^ 2
              else 0
            else 0) ≤
          (1 / 2 : ℝ) ^ (t - j₀) * (16 * (7 + 2 * (t : ℝ)) ^ 2) := by
      have ht_ge : j₀ ≤ t := (mem_Ico.mp ht).1
      have htL : t < L := (mem_Ico.mp ht).2
      simp_rw [dite_eq_left htL]
      have hnotmem : (⟨t, htL⟩ : Fin L) ∉ Aset t := by simp [Aset]
      have hind := pi_expect_indep_mul pRound (Aset t) failAt hnotmem
        (fun S => 16 * (Real.log ((S.card : ℝ) + 3)) ^ 2)
      change ∑ Ss, (Cslib.Probability.PMF.pi pRound Ss).toReal *
          (if ∀ s ∈ Aset t, failAt s (Ss s) then
            16 * (Real.log (((Ss ⟨t, htL⟩).card : ℝ) + 3)) ^ 2
          else 0) ≤ _
      rw [hind]
      have hfactor2 :
          ∑ S, (pRound ⟨t, htL⟩ S).toReal * (16 * (Real.log ((S.card : ℝ) + 3)) ^ 2) ≤
            16 * (7 + 2 * (t : ℝ)) ^ 2 := by
        have hpull :
            ∑ S, (pRound ⟨t, htL⟩ S).toReal * (16 * (Real.log ((S.card : ℝ) + 3)) ^ 2) =
              16 * ∑ S, (pRound ⟨t, htL⟩ S).toReal * (Real.log ((S.card : ℝ) + 3)) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hE_coord_log_sq ⟨t, htL⟩) (by norm_num)
      exact mul_le_mul (hprod_fail t ht_ge htL.le) hfactor2
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    have hfb_term :
        ∑ Ss, (μ Ss).toReal *
            (if ∀ s ∈ Aset L, failAt s (Ss s) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0) ≤
          (1 / 2 : ℝ) ^ (L - j₀) * (16 * (7 + 2 * (L : ℝ)) ^ 2) := by
      have hpull :
          ∑ Ss, (μ Ss).toReal *
              (if ∀ s ∈ Aset L, failAt s (Ss s) then 12 * (Real.log ((m : ℝ) + 3)) ^ 2 else 0) =
            (∑ Ss, (μ Ss).toReal * (if ∀ s ∈ Aset L, failAt s (Ss s) then (1 : ℝ) else 0)) *
              (12 * (Real.log ((m : ℝ) + 3)) ^ 2) := by
        rw [sum_mul]
        refine sum_congr rfl fun Ss _ => by split_ifs <;> ring
      rw [hpull]
      have hprob := pi_expect_prod_indep pRound (Aset L) failAt
      have hprob_le : ∑ Ss, (μ Ss).toReal *
          (if ∀ s ∈ Aset L, failAt s (Ss s) then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ (L - j₀) := by
        change ∑ Ss, (Cslib.Probability.PMF.pi pRound Ss).toReal * _ ≤ _
        rw [hprob]
        exact hprod_fail L hj₀_le_L le_rfl
      have hlogm : 12 * (Real.log ((m : ℝ) + 3)) ^ 2 ≤ 16 * (7 + 2 * (L : ℝ)) ^ 2 := by
        have hm_le_pow : (m : ℝ) ≤ 600 * (4 : ℝ) ^ L := by
          have h1 : m ≤ 2 ^ L := Nat.le_pow_clog one_lt_two m
          have h2 : (2 : ℝ) ^ L ≤ (4 : ℝ) ^ L := pow_le_pow_left₀ zero_le_two (by norm_num) L
          have h1R : (m : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast h1
          linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ L by positivity]
        have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 3) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hlog_le : Real.log ((m : ℝ) + 3) ≤ 7 + 2 * (L : ℝ) :=
          (Real.log_le_log (by positivity) (by linarith [hm_le_pow])).trans
            (log_600_mul_four_pow_add_three_le L)
        have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
        nlinarith
      exact mul_le_mul hprob_le hlogm (by positivity) (by positivity)
    have hsum_combine :
        (∑ t ∈ Ico j₀ L, (1 / 2 : ℝ) ^ (t - j₀) * (16 * (7 + 2 * (t : ℝ)) ^ 2)) +
          (1 / 2 : ℝ) ^ (L - j₀) * (16 * (7 + 2 * (L : ℝ)) ^ 2) =
        ∑ i ∈ range (L - j₀ + 1),
          (1 / 2 : ℝ) ^ i * (16 * (7 + 2 * ((j₀ + i : ℕ) : ℝ)) ^ 2) := by
      rw [sum_range_succ]
      congr 1
      · refine sum_bij (fun t _ => t - j₀) (fun t ht => ?_) (fun a ha b hb hab => ?_)
          (fun i hi => ?_) (fun t ht => ?_)
        · have := mem_Ico.mp ht; exact mem_range.mpr (by omega)
        · have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega
        · have := mem_range.mp hi; exact ⟨j₀ + i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · have := mem_Ico.mp ht
          have heq : j₀ + (t - j₀) = t := by omega
          rw [heq]
      · have heq : j₀ + (L - j₀) = L := by omega
        rw [heq]
    have hrange_bound :
        ∑ i ∈ range (L - j₀ + 1),
            (1 / 2 : ℝ) ^ i * (16 * (7 + 2 * ((j₀ + i : ℕ) : ℝ)) ^ 2) ≤
          64 * (7 + 2 * (j₀ : ℝ)) ^ 2 + 768 := by
      have hstep (i : ℕ) :
          (1 / 2 : ℝ) ^ i * (16 * (7 + 2 * ((j₀ + i : ℕ) : ℝ)) ^ 2) ≤
            32 * (7 + 2 * (j₀ : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ i +
              128 * ((i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) := by
        have hsq : (7 + 2 * ((j₀ + i : ℕ) : ℝ)) ^ 2 ≤
            2 * (7 + 2 * (j₀ : ℝ)) ^ 2 + 8 * (i : ℝ) ^ 2 := by
          push_cast; nlinarith [sq_nonneg ((7 + 2 * (j₀ : ℝ)) - 2 * (i : ℝ))]
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
        nlinarith
      calc ∑ i ∈ range (L - j₀ + 1),
              (1 / 2 : ℝ) ^ i * (16 * (7 + 2 * ((j₀ + i : ℕ) : ℝ)) ^ 2)
          ≤ ∑ i ∈ range (L - j₀ + 1),
              (32 * (7 + 2 * (j₀ : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ i +
                128 * ((i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i)) := sum_le_sum fun i _ => hstep i
        _ = 32 * (7 + 2 * (j₀ : ℝ)) ^ 2 * ∑ i ∈ range (L - j₀ + 1), (1 / 2 : ℝ) ^ i +
              128 * ∑ i ∈ range (L - j₀ + 1), (i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 32 * (7 + 2 * (j₀ : ℝ)) ^ 2 * 2 + 128 * 6 := by
            gcongr
            · exact sum_half_pow_le_two _
            · exact sum_sq_mul_half_pow_le_six _
        _ = 64 * (7 + 2 * (j₀ : ℝ)) ^ 2 + 768 := by ring
    have hsum1 := sum_le_sum htail_term
    linarith
  -- Combine all pieces and convert `j₀` into `Real.log (m / k)`.
  have htotal_j0 :
      ∑ Ss, (μ Ss).toReal * (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ) ≤
        5000 * ((j₀ : ℝ) + 1) ^ 2 := by
    have hmain :
        ∑ Ss, (μ Ss).toReal * (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ) ≤
          (28 * (j₀ : ℝ) + 4 * (j₀ : ℝ) ^ 2) +
            12 * (7 + 2 * (j₀ : ℝ)) ^ 2 +
            (64 * (7 + 2 * (j₀ : ℝ)) ^ 2 + 768) := by
      have h1 :
          ∑ Ss, (μ Ss).toReal * (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ) ≤
            (∑ Ss, (μ Ss).toReal *
              (∑ t ∈ Ico 0 j₀,
                if ht : t < L then 4 * Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3) else 0)) +
            (∑ Ss, (μ Ss).toReal *
              (12 * (Real.log ((∑ t ∈ Ico 0 j₀,
                if ht : t < L then ((Ss ⟨t, ht⟩).card : ℝ) else 0) + 3)) ^ 2)) +
            (∑ Ss, (μ Ss).toReal *
              ((∑ t ∈ Ico j₀ L,
                if ht : t < L then
                  if ∀ s ∈ Aset t, failAt s (Ss s) then
                    16 * (Real.log (((Ss ⟨t, ht⟩).card : ℝ) + 3)) ^ 2
                  else 0
                else 0) +
              (if ∀ s ∈ Aset L, failAt s (Ss s) then
                12 * (Real.log ((m : ℝ) + 3)) ^ 2
              else 0))) := by
        simp_rw [← sum_add_distrib, ← mul_add]
        exact sum_le_sum fun Ss _ => mul_le_mul_of_nonneg_left (hpoint Ss) ENNReal.toReal_nonneg
      linarith
    have hj0_nn : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg j₀
    nlinarith
  have hj0_le_log : (j₀ : ℝ) ≤ 2 * Real.log ((m : ℝ) / (k : ℝ)) + 2 := by
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / (k : ℝ)) :=
      Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hk)).mpr (Nat.cast_le.mpr hkm))
    rcases Nat.eq_zero_or_pos j₀ with hj0_0 | hj0_pos
    · rw [hj0_0, Nat.cast_zero]; linarith
    · have hpow_lt_q : 2 ^ (j₀ - 1) < q :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Nat.sub_lt hj0_pos Nat.zero_lt_one)
      have hq_le_real : (q : ℝ) ≤ 2 * ((m : ℝ) / (k : ℝ)) := by
        have hq_le_div : (q : ℝ) ≤ ((m + k - 1 : ℕ) : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
          exact_mod_cast Nat.div_mul_le_self (m + k - 1) k
        have hnum : ((m + k - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
          have : m + k - 1 ≤ 2 * m := by omega
          exact_mod_cast this
        calc (q : ℝ) ≤ ((m + k - 1 : ℕ) : ℝ) / (k : ℝ) := hq_le_div
          _ ≤ (2 * (m : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg k)
          _ = 2 * ((m : ℝ) / (k : ℝ)) := by ring
      have hpow_le : (2 : ℝ) ^ j₀ ≤ 4 * ((m : ℝ) / (k : ℝ)) := by
        have h1 : (2 : ℝ) ^ (j₀ - 1) ≤ (q : ℝ) := by exact_mod_cast hpow_lt_q.le
        have h2 : (2 : ℝ) ^ j₀ = 2 * (2 : ℝ) ^ (j₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hj0_pos]
          rw [pow_succ]; ring
        linarith
      have hlog_pow := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog_pow
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [hlog4] at hlog_pow
      nlinarith
  have hsq_bound : ((j₀ : ℝ) + 1) ^ 2 ≤ 18 * ((Real.log ((m : ℝ) / (k : ℝ))) ^ 2 + 1) := by
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / (k : ℝ)) :=
      Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hk)).mpr (Nat.cast_le.mpr hkm))
    have h1 : (j₀ : ℝ) + 1 ≤ 2 * Real.log ((m : ℝ) / (k : ℝ)) + 3 := by linarith
    have h2 : ((j₀ : ℝ) + 1) ^ 2 ≤ (2 * Real.log ((m : ℝ) / (k : ℝ)) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg (2 * Real.log ((m : ℝ) / (k : ℝ)) - 3)]
  have : 5000 * ((j₀ : ℝ) + 1) ^ 2 ≤
      setIntConst * ((Real.log ((m : ℝ) / (k : ℝ))) ^ 2 + 1) := by
    rw [setIntConst]; linarith
  exact htotal_j0.trans this

/-- Expected-cost bound in `expectedBitsSent` form for `algSetInt` (`lem:set-int`). -/
theorem algSetInt_expectedBitsSent_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {X Y : Finset (Fin m)} (hinst : IsKSlackIntInstance m k X Y) :
    expectedBitsSent (algSetInt m hm) X Y ≤
      ENNReal.ofReal (setIntConst * ((Real.log ((m : ℝ) / (k : ℝ))) ^ 2 + 1)) := by
  rw [algSetInt, expectedBitsSent_map_fintype]
  have hcast :
      ∑ Ss : Fin (Nat.clog 2 m) → Finset (Fin m),
        algSetIntCoinPMF m Ss * (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ≥0∞) =
      ENNReal.ofReal (∑ Ss : Fin (Nat.clog 2 m) → Finset (Fin m),
        (algSetIntCoinPMF m Ss).toReal * (bitsSent (algSetIntProtocol m hm Ss) X Y : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)]
    refine sum_congr rfl fun Ss _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_natCast]
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal (algSetIntProtocol_expected_bitsSent_le hm hk hinst)

/-- **Lemma 4.2 (`lem:set-int`, `main.tex:977-982, 1147-1186`)**: Algorithm 2 (`algSetInt`) solves
`k`-Slack-Int with zero error, `O(log²(m / k) + 1)` expected communication, and
`O(log² m) ≤ O(log³ m)` worst-case communication. -/
theorem lem_set_int :
    ∃ C_exp C_wc : ℝ, 0 < C_exp ∧ 0 < C_wc ∧
      ∀ (m : ℕ) (hm : 1 ≤ m),
        ZeroErrorSolves (algSetInt m hm) (KSlackIntRel m) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ X Y : Finset (Fin m), IsKSlackIntInstance m k X Y →
          expectedBitsSent (algSetInt m hm) X Y ≤
            ENNReal.ofReal (C_exp * ((Real.log ((m : ℝ) / (k : ℝ))) ^ 2 + 1))) ∧
        (2 ≤ m → ∀ p ∈ (algSetInt m hm).support,
          (p.depth : ℝ) ≤ C_wc * (Real.log (m : ℝ)) ^ 3) := by
  refine ⟨setIntConst, 600, setIntConst_pos, by norm_num, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · exact algSetInt_zeroError m hm
  · intro k hk X Y hinst
    exact algSetInt_expectedBitsSent_le hm hk hinst
  · intro hm2 p hp
    simp only [algSetInt, PMF.mem_support_map_iff] at hp
    obtain ⟨Ss, _, rfl⟩ := hp
    have hdepth := algSetIntProtocol_depth_le m hm Ss
    have hdepthR : ((algSetIntProtocol m hm Ss).depth : ℝ) ≤
        2 * (Nat.clog 2 m : ℝ) * ((Nat.clog 2 (m + 1) : ℝ) + 1) := by exact_mod_cast hdepth
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogm : (0.69 : ℝ) ≤ Real.log (m : ℝ) :=
      hlog2.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hm2))
    have hlog_add3 : Real.log ((m : ℝ) + 3) ≤ 4 * Real.log (m : ℝ) := by
      have hle : (m : ℝ) + 3 ≤ (m : ℝ) ^ 4 := by
        have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        nlinarith [sq_nonneg ((m : ℝ) - 2)]
      calc Real.log ((m : ℝ) + 3) ≤ Real.log ((m : ℝ) ^ 4) := Real.log_le_log (by positivity) hle
        _ = 4 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
    have hc1 : (Nat.clog 2 m : ℝ) ≤ 12 * Real.log (m : ℝ) := by
      linarith [clog_two_le_three_log_add_three m, hlog_add3]
    have hc2 : (Nat.clog 2 (m + 1) : ℝ) + 1 ≤ 15 * Real.log (m : ℝ) := by
      linarith [clog_two_succ_le_three_log_add_three m, hlog_add3]
    have hprod : 2 * (Nat.clog 2 m : ℝ) * ((Nat.clog 2 (m + 1) : ℝ) + 1) ≤
        360 * (Real.log (m : ℝ)) ^ 2 := by
      have := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      nlinarith
    have hcube : 360 * (Real.log (m : ℝ)) ^ 2 ≤ 600 * (Real.log (m : ℝ)) ^ 3 := by
      have hsq_nn : 0 ≤ (Real.log (m : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    linarith

end Papers.arxiv_2404_19081
