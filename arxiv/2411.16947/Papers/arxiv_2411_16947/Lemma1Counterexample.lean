module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, Sebastian Schubert, "Online
   $b$-Matching with Stochastic Rewards", arXiv:2411.16947, https://arxiv.org/abs/2411.16947.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16947.Lemma1Unit

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Lemma 1 (`lem:MP`) for `b = 2` (`arXiv:2411.16947`, §2.1)

This module proves that Lemma 1 (`lem:MP`, `main.tex:321-324`) is strictly false for capacity
`b = 2` (`n = 2`): on random-permutation `G_2^2(2q, 1/q)` for every `q ≥ 2`, `matchBalance`
strictly beats every minimum-load `StochasticBalance` algorithm (under arbitrary, even match-aware
tie-breaking) by the exact margin `(1 - 1 / q) ^ (4 * q - 2) > 0`
(`lemma_MP_counterexample_exact`, `lemma_MP_counterexample_finite`), converging to
`Real.exp (-4) > 0` as `q → ∞` (`lemma_MP_counterexample_vanishing`).
-/

open scoped ENNReal BigOperators Topology
open Filter

public section

namespace Papers.arxiv_2411_16947

open Cslib.Algorithms.Lean.OnlineMatching.AdWords

/-! ### Part 2: Exact `b = 2` counterexample to Lemma 1 (`lem:MP`) -/

private theorem perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0v : (σ 0).1 = 0 ∨ (σ 0).1 = 1 := by omega
  rcases h0v with h0v | h0v
  · have h0 : σ 0 = 0 := Fin.ext h0v
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ 0 := by rw [← h0]; exact σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
      exact Fin.ext (by
        have : (σ 1).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega)
    left
    exact Equiv.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1]
  · have h0 : σ 0 = 1 := Fin.ext h0v
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
      exact Fin.ext (by
        have : (σ 1).1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        omega)
    right
    exact Equiv.ext fun i ↦ by fin_cases i <;> [simpa using h0; simpa using h1]

private theorem sum_perm_fin2 (f : Equiv.Perm (Fin 2) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_fin2_cases σ
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := congrFun (congrArg DFunLike.coe h) (0 : Fin 2)
    simp at this
  rw [huniv, Finset.sum_pair hne]

private def round1Exp (K : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (c + 1), (k : ℝ) * truncBinomProb K c p k

private theorem round1Exp_zero (K : ℕ) (p : ℝ) : round1Exp K p 0 = 0 := by
  simp [round1Exp]

private theorem round1Exp_one (K : ℕ) (p : ℝ) :
    round1Exp K p 1 = 1 - (1 - p) ^ K := by
  simp [round1Exp, Finset.sum_range_succ, truncBinomProb_self, binomProb_eq]

private theorem round1Exp_two {K : ℕ} (_hK : 1 ≤ K) (p : ℝ) :
    round1Exp K p 2 = 2 - 2 * (1 - p) ^ K - (K : ℝ) * p * (1 - p) ^ (K - 1) := by
  simp only [round1Exp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [truncBinomProb_of_lt p (by omega : 1 < 2), truncBinomProb_self]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, binomProb_eq,
    Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.sub_zero,
    Nat.cast_one, one_mul]
  ring

private noncomputable def baseRound1 (K : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => round1Exp K p 2
  | 1 => (round1Exp K p 1 + round1Exp K p 2) / 2
  | 2 => round1Exp K p 1
  | 3 => (round1Exp K p 0 + round1Exp K p 1) / 2
  | _ => round1Exp K p 0

private theorem avg_round1Exp_decomp {q : ℕ} (hq : 2 ≤ q) (m₀ m₁ : ℕ)
    (hm0 : m₀ ≤ 2) (hm1 : m₁ ≤ 2) :
    let p : ℝ := (q : ℝ)⁻¹
    (round1Exp (2 * q) p (2 - m₀) + round1Exp (2 * q) p (2 - m₁)) / 2 =
      baseRound1 (2 * q) p (m₀ + m₁) -
        (if m₀ + m₁ = 2 ∧ (m₀ = 2 ∨ m₁ = 2) then (1 - p) ^ (2 * q - 1) else 0) := by
  intro p
  have hK : 1 ≤ 2 * q := by omega
  have hqp : ((2 * q : ℕ) : ℝ) * p = 2 := by
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    simp only [p, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hq_ne]
  have hgap : (round1Exp (2 * q) p 0 + round1Exp (2 * q) p 2) / 2 =
      round1Exp (2 * q) p 1 - (1 - p) ^ (2 * q - 1) := by
    rw [round1Exp_zero, round1Exp_one, round1Exp_two hK, hqp]
    ring
  interval_cases m₀ <;> interval_cases m₁ <;>
    simp [baseRound1, hgap, add_comm]

private theorem avgReward_opportunistic_fin2 {q : ℕ} (hq : 2 ≤ q)
    {A : DetOnlineAlg (Fin 2)}
    (hOpp : ∀ σ : Equiv.Perm (Fin 2),
      IsOpportunistic (A.toOffline (permInstance σ (upperGraph 2 2 (2 * q) (q : ℝ)⁻¹
        ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩)))
        (permInstance σ (upperGraph 2 2 (2 * q) (q : ℝ)⁻¹
        ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩))) :
    let p : ℝ := (q : ℝ)⁻¹
    let hp : p ∈ Set.Icc 0 1 :=
      ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
    let G0 := upperGraph 2 2 (2 * q) p hp
    let μ₀ := (A.toOffline G0).runHistoryDist G0 (2 * q) (by omega)
    (∑ σ : Equiv.Perm (Fin 2), A.expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) =
      (∑ k ∈ Finset.range 5, truncBinomProb (2 * q) 4 p k * ((k : ℝ) + baseRound1 (2 * q) p k)) -
        (∑' h₀, (μ₀ h₀).toReal *
          (if matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
              (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
            then (1 : ℝ) else 0)) * (1 - p) ^ (2 * q - 1) := by
  intro p hp G0 μ₀
  have hcard2 : (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = 2 := by
    have : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    exact_mod_cast this
  rw [sum_perm_fin2, hcard2]
  have hG1 : permInstance (1 : Equiv.Perm (Fin 2)) G0 = G0 := by
    have h1 : ∀ x : Fin 2, (1 : Equiv.Perm (Fin 2)).symm x = x := fun _ ↦ rfl
    ext s r <;> simp [G0, h1]
  -- Both permutations share identical round-0 neighbors (`Finset.univ`), so identical `μ₀`!
  have hN0 (σ : Equiv.Perm (Fin 2)) (r : Fin (2 * (2 * q))) (hr : r.1 < 2 * q) :
      (permInstance σ G0).neighbors r = Finset.univ := by
    ext s
    simp only [permInstance_neighbors, G0, upperGraph_neighbors,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      iff_true]
    exact ⟨σ.symm s, by rw [Nat.div_eq_of_lt hr]; exact Nat.zero_le _, σ.apply_symm_apply s⟩
  have hμ0_eq (σ : Equiv.Perm (Fin 2)) :
      (A.toOffline (permInstance σ G0)).runHistoryDist (permInstance σ G0) (2 * q) (by omega) =
        μ₀ := by
    dsimp only [μ₀]
    rw [← (A.toOffline (permInstance σ G0)).edgePMF_map_runHistoryUpTo (permInstance σ G0)
        (2 * q) (by omega),
      ← (A.toOffline G0).edgePMF_map_runHistoryUpTo G0 (2 * q) (by omega)]
    have hpmf : (permInstance σ G0).edgePMF = G0.edgePMF :=
      BMatchingInstance.edgePMF_congr fun _ _ ↦ rfl
    rw [hpmf]
    congr 1
    funext Z
    exact A.runHistoryUpTo_congr_prefix (G₁ := permInstance σ G0) (G₂ := G0)
      rfl rfl (t := 2 * q) (by omega)
      (fun r hr ↦ by rw [hN0 σ r hr, ← hG1, hN0 1 r hr])
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  -- For any `σ` and round-0 history `h₀` in support, round 1 yields `round1Exp (2*q) p (2 - m)`.
  have hround1 (σ : Equiv.Perm (Fin 2)) (h₀ : List (Option (Fin 2) × Bool))
      (hh₀ : h₀ ∈ μ₀.support) :
      ∑' h, (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
        (2 * q) h₀ (2 * q) (by omega) h).toReal *
        (∑ s : Fin 2, (matchesOfHist h s : ℝ)) =
      ((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
        round1Exp (2 * q) p (2 - matchesOfHist h₀ (σ 1)) := by
    have hcap0 : ∀ s : Fin 2, matchesOfHist h₀ s ≤ 2 := by
      have hseg0 : μ₀ = runSegmentDist (A.toOffline G0) G0 0 [] (2 * q) (by omega) := by
        have h1 := runHistoryDist_add (A.toOffline G0) G0 0 (2 * q) (by omega)
        simp only [DetOfflineAlg.runHistoryDist_zero, PMF.pure_bind, zero_add] at h1
        exact h1
      rw [hseg0] at hh₀
      exact runSegmentDist_matches_le_cap (A.toOffline G0) G0 0 [] (fun _ ↦ by simp)
        (2 * q) (by omega) h₀ hh₀
    let Gσ := permInstance σ G0
    let Aσ := A.toOffline Gσ
    have hN1 (j : ℕ) (hj : j < 2 * q) : Gσ.neighbors ⟨2 * q + j, by omega⟩ = {σ 1} := by
      ext s
      simp only [Gσ, permInstance_neighbors, G0, upperGraph_neighbors,
        Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
        Finset.mem_singleton]
      have hdiv : (2 * q + j) / (2 * q) = 1 := by
        rw [Nat.add_div_left j (by omega : 0 < 2 * q), Nat.div_eq_of_lt hj, zero_add]
      rw [hdiv]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk1 : k = 1 := Fin.ext (by omega)
        rw [hk1]
      · rintro rfl
        exact ⟨1, le_rfl, rfl⟩
    let gained : List (Option (Fin 2) × Bool) → ℕ :=
      fun h ↦ ∑ s ∈ ({σ 1} : Finset (Fin 2)), matchesOfHist h s -
        ∑ s ∈ ({σ 1} : Finset (Fin 2)), matchesOfHist h₀ s
    have hL2 := round_matchCount_dist_exact Aσ Gσ (hOpp σ) (2 * q) (2 * q) (by omega) {σ 1} p hp
      hN1 (fun _ _ _ ↦ rfl) h₀ (fun s _ ↦ hcap0 s) (2 - matchesOfHist h₀ (σ 1))
      (by simp [Gσ, G0])
    -- Also show `matchesOfHist h (σ 0) = matchesOfHist h₀ (σ 0)` on the support of round 1.
    have hother_const : ∀ d (hd : d ≤ 2 * q),
        ∀ h ∈ (runSegmentDist Aσ Gσ (2 * q) h₀ d (by omega)).support,
          matchesOfHist h (σ 0) = matchesOfHist h₀ (σ 0) ∧
          matchesOfHist h₀ (σ 1) ≤ matchesOfHist h (σ 1) := by
      intro d hd
      induction d with
      | zero =>
        intro h hh
        simp only [runSegmentDist_zero, PMF.support_pure, Set.mem_singleton_iff] at hh
        subst hh; exact ⟨rfl, le_rfl⟩
      | succ d ih =>
        intro h' hh'
        simp only [runSegmentDist_succ, PMF.mem_support_bind_iff] at hh'
        rcases hh' with ⟨h, hh, hstep⟩
        obtain ⟨h0eq, h1le⟩ := ih (Nat.le_of_succ_le hd) h hh
        rw [Aσ.stepPMF_eq_match] at hstep
        cases hc : admissibleStep Gσ.cap (Gσ.neighbors ⟨2 * q + d, by omega⟩) (matchesOfHist h)
            (Aσ.choose ⟨2 * q + d, by omega⟩ h) with
        | none =>
          simp only [hc, PMF.mem_support_pure_iff] at hstep
          subst hstep
          simpa [matchesOfHist_append, matchesOfHist_singleton] using ⟨h0eq, h1le⟩
        | some u =>
          simp only [hc, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨ok, _, rfl⟩
          have hu_mem : u ∈ ({σ 1} : Finset (Fin 2)) :=
            hN1 d (by omega) ▸ (admissibleStep_eq_some_iff.mp hc).2.1
          have hu_eq : u = σ 1 := Finset.mem_singleton.mp hu_mem
          subst hu_eq
          have hne01 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
          refine ⟨?_, ?_⟩
          · rw [matchesOfHist_append, matchesOfHist_singleton, h0eq]
            simp [hne01]
          · rw [matchesOfHist_append, matchesOfHist_singleton]
            omega
    set ν := runSegmentDist Aσ Gσ (2 * q) h₀ (2 * q) (by omega)
    have hfin_ν : ν.support.Finite := runSegmentDist_support_finite _ _ _ _ _ _
    have hrew (h : List (Option (Fin 2) × Bool)) (hh : h ∈ ν.support) :
        ∑ s : Fin 2, (matchesOfHist h s : ℝ) =
          ((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) + (gained h : ℝ) := by
      obtain ⟨h0eq, h1le⟩ := hother_const (2 * q) le_rfl h hh
      have hpair (f : Fin 2 → ℕ) : ∑ s : Fin 2, (f s : ℝ) = (f (σ 0) : ℝ) + (f (σ 1) : ℝ) := by
        have := Fintype.sum_equiv σ (fun i : Fin 2 ↦ (f (σ i) : ℝ)) (fun s : Fin 2 ↦ (f s : ℝ))
          (fun _ ↦ rfl)
        rw [← this, Fin.sum_univ_two]
      have hpair0 : ((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) =
          (matchesOfHist h₀ (σ 0) : ℝ) + (matchesOfHist h₀ (σ 1) : ℝ) := by
        have := hpair (matchesOfHist h₀)
        rw [Fin.sum_univ_two] at this
        push_cast; linarith
      rw [hpair (matchesOfHist h), hpair0, h0eq]
      have hg : (gained h : ℝ) = (matchesOfHist h (σ 1) : ℝ) - (matchesOfHist h₀ (σ 1) : ℝ) := by
        simp only [gained, Finset.sum_singleton]
        rw [Nat.cast_sub h1le]
      linarith
    have hcongr : ∑' h, (ν h).toReal * (∑ s : Fin 2, (matchesOfHist h s : ℝ)) =
        ∑' h, (ν h).toReal *
          (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) + (gained h : ℝ)) := by
      refine tsum_congr fun h ↦ ?_
      by_cases hh : ν h = 0
      · simp [hh]
      · rw [hrew h ((PMF.mem_support_iff ν h).mpr hh)]
    rw [hcongr]
    simp_rw [mul_add]
    have hsumm1 : Summable fun h ↦ (ν h).toReal *
        ((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) :=
      (ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)).mul_right _
    have hsumm2 : Summable fun h ↦ (ν h).toReal * (gained h : ℝ) := by
      refine summable_of_ne_finset_zero (s := hfin_ν.toFinset) fun h hh ↦ ?_
      have h0 : ν h = 0 := by
        by_contra hne
        exact hh (hfin_ν.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
      simp [h0]
    have htsum1 : ∑' h, (ν h).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
    rw [Summable.tsum_add hsumm1 hsumm2, tsum_mul_right, htsum1, one_mul]
    congr 1
    rw [← tsum_map_toReal_mul hfin_ν gained (fun k : ℕ ↦ (k : ℝ))]
    rw [tsum_eq_sum (s := Finset.range (2 - matchesOfHist h₀ (σ 1) + 1)) fun k hk ↦ ?_]
    · unfold round1Exp
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hL2 k, mul_comm]
    · have hgt : 2 - matchesOfHist h₀ (σ 1) < k := by
        simp only [Finset.mem_range] at hk; omega
      have h0 : ((ν.map gained) k).toReal = 0 := by
        rw [hL2 k, truncBinomProb_of_gt p hgt]
      rw [h0, zero_mul]
  -- Combine round 0 and round 1 for `σ = 1` and `σ = Equiv.swap 0 1`!
  have hexp_σ (σ : Equiv.Perm (Fin 2)) :
      A.expectedReward (permInstance σ G0) =
        ∑' h₀, (μ₀ h₀).toReal *
          (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
            round1Exp (2 * q) p (2 - matchesOfHist h₀ (σ 1))) := by
    let Gσ := permInstance σ G0
    let Aσ := A.toOffline Gσ
    rw [DetOnlineAlg.expectedReward_eq_toOffline, Aσ.expectedReward_eq_tsum_runHistoryDist Gσ]
    have hrew : Aσ.runHistoryDist Gσ (2 * (2 * q)) le_rfl =
        μ₀.bind fun h₀ ↦ runSegmentDist Aσ Gσ (2 * q) h₀ (2 * q) (by omega) := by
      have h1 := runHistoryDist_add Aσ Gσ (2 * q) (2 * q) (by omega)
      rw [hμ0_eq σ] at h1
      have hrun_eq : ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ 2 * (2 * q)) (ht₂ : t₂ ≤ 2 * (2 * q)),
          t₁ = t₂ → Aσ.runHistoryDist Gσ t₁ ht₁ = Aσ.runHistoryDist Gσ t₂ ht₂ := by
        rintro t₁ t₂ ht₁ ht₂ rfl; rfl
      exact (hrun_eq le_rfl (by omega) (by omega)).trans h1
    have hfin_μ0 : μ₀.support.Finite := by
      dsimp only [μ₀]
      rw [← (A.toOffline G0).edgePMF_map_runHistoryUpTo G0 (2 * q) (by omega), PMF.support_map]
      exact Set.toFinite _
    have hwt1 (h : List (Option (Fin 2) × Bool)) :
        ∑ s : Fin 2, Gσ.weight s * (matchesOfHist h s : ℝ) =
          ∑ s : Fin 2, (matchesOfHist h s : ℝ) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [Gσ, G0]
    simp_rw [hwt1]
    rw [hrew, tsum_bind_toReal_mul _ _ hfin_μ0
      (fun h₀ _ ↦ runSegmentDist_support_finite _ _ _ _ _ _)]
    refine tsum_congr fun h₀ ↦ ?_
    by_cases hh₀ : μ₀ h₀ = 0
    · simp [hh₀]
    · rw [hround1 σ h₀ ((PMF.mem_support_iff μ₀ h₀).mpr hh₀)]
  rw [hexp_σ 1, hexp_σ (Equiv.swap 0 1)]
  have hfin_μ0 : μ₀.support.Finite := by
    dsimp only [μ₀]
    rw [← (A.toOffline G0).edgePMF_map_runHistoryUpTo G0 (2 * q) (by omega), PMF.support_map]
    exact Set.toFinite _
  have hsumm_μ (f : List (Option (Fin 2) × Bool) → ℝ) :
      Summable fun h₀ ↦ (μ₀ h₀).toReal * f h₀ := by
    refine summable_of_ne_finset_zero (s := hfin_μ0.toFinset) fun h₀ hh₀ ↦ ?_
    have h0 : μ₀ h₀ = 0 := by
      by_contra hne
      exact hh₀ (hfin_μ0.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0]
  rw [← Summable.tsum_add (hsumm_μ _) (hsumm_μ _), ← tsum_div_const]
  have hcap_μ (h₀ : List (Option (Fin 2) × Bool)) (hh₀ : h₀ ∈ μ₀.support) :
      matchesOfHist h₀ 0 ≤ 2 ∧ matchesOfHist h₀ 1 ≤ 2 := by
    have hseg0 : μ₀ = runSegmentDist (A.toOffline G0) G0 0 [] (2 * q) (by omega) := by
      have h1 := runHistoryDist_add (A.toOffline G0) G0 0 (2 * q) (by omega)
      simp only [DetOfflineAlg.runHistoryDist_zero, PMF.pure_bind, zero_add] at h1
      exact h1
    rw [hseg0] at hh₀
    have hc := runSegmentDist_matches_le_cap (A.toOffline G0) G0 0 [] (fun _ ↦ by simp)
      (2 * q) (by omega) h₀ hh₀
    exact ⟨hc 0, hc 1⟩
  have hcombine :
      (∑' h₀, ((μ₀ h₀).toReal *
          (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
            round1Exp (2 * q) p (2 - matchesOfHist h₀ ((1 : Equiv.Perm (Fin 2)) 1))) +
        (μ₀ h₀).toReal *
          (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
            round1Exp (2 * q) p (2 - matchesOfHist h₀ (Equiv.swap 0 1 1)))) / 2) =
      (∑' h₀, (μ₀ h₀).toReal *
          (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
            baseRound1 (2 * q) p (matchesOfHist h₀ 0 + matchesOfHist h₀ 1))) -
      (∑' h₀, (μ₀ h₀).toReal *
          (if matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
              (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
            then (1 : ℝ) else 0)) * (1 - p) ^ (2 * q - 1) := by
    rw [← tsum_mul_right, ← Summable.tsum_sub (hsumm_μ _) ((hsumm_μ _).mul_right _)]
    refine tsum_congr fun h₀ ↦ ?_
    by_cases hh₀ : μ₀ h₀ = 0
    · simp [hh₀]
    · obtain ⟨hm0, hm1⟩ := hcap_μ h₀ ((PMF.mem_support_iff μ₀ h₀).mpr hh₀)
      have hdecomp := avg_round1Exp_decomp hq (matchesOfHist h₀ 0) (matchesOfHist h₀ 1) hm0 hm1
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_right]
      have hmul : (μ₀ h₀).toReal *
            (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 1)) +
          (μ₀ h₀).toReal *
            (((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 0)) =
          (μ₀ h₀).toReal * (2 * ((matchesOfHist h₀ 0 + matchesOfHist h₀ 1 : ℕ) : ℝ) +
            (round1Exp (2 * q) p (2 - matchesOfHist h₀ 0) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 1))) := by ring
      rw [hmul]
      by_cases hunbal : matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
          (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
      · have hdec : (round1Exp (2 * q) p (2 - matchesOfHist h₀ 0) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 1)) / 2 =
            baseRound1 (2 * q) p (matchesOfHist h₀ 0 + matchesOfHist h₀ 1) -
              (1 - p) ^ (2 * q - 1) := by
          simpa [p, hunbal] using hdecomp
        have hsum2 : round1Exp (2 * q) p (2 - matchesOfHist h₀ 0) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 1) =
            2 * baseRound1 (2 * q) p (matchesOfHist h₀ 0 + matchesOfHist h₀ 1) -
              2 * (1 - p) ^ (2 * q - 1) := by linarith
        have hite : (if matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
              (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
            then (1 : ℝ) else 0) = 1 := by simp [hunbal]
        rw [hite, hsum2]
        ring
      · have hdec : (round1Exp (2 * q) p (2 - matchesOfHist h₀ 0) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 1)) / 2 =
            baseRound1 (2 * q) p (matchesOfHist h₀ 0 + matchesOfHist h₀ 1) := by
          simpa [p, hunbal] using hdecomp
        have hsum2 : round1Exp (2 * q) p (2 - matchesOfHist h₀ 0) +
              round1Exp (2 * q) p (2 - matchesOfHist h₀ 1) =
            2 * baseRound1 (2 * q) p (matchesOfHist h₀ 0 + matchesOfHist h₀ 1) := by linarith
        have hite : (if matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
              (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
            then (1 : ℝ) else 0) = 0 := by simp [hunbal]
        rw [hite, hsum2]
        ring
  rw [hcombine]
  congr 1
  -- Evaluate the first term using Lemma 2 (`round_matchCount_dist_exact`) on round 0!
  let tot0 : List (Option (Fin 2) × Bool) → ℕ :=
    fun h ↦ matchesOfHist h 0 + matchesOfHist h 1
  have hL2_0 : ∀ k : ℕ, ((μ₀.map tot0) k).toReal = truncBinomProb (2 * q) 4 p k := by
    have hseg0 : μ₀ = runSegmentDist (A.toOffline G0) G0 0 [] (2 * q) (by omega) := by
      have h1 := runHistoryDist_add (A.toOffline G0) G0 0 (2 * q) (by omega)
      simp only [DetOfflineAlg.runHistoryDist_zero, PMF.pure_bind, zero_add] at h1
      exact h1
    have htot_eq : tot0 = fun h ↦ ∑ s ∈ (Finset.univ : Finset (Fin 2)), matchesOfHist h s -
        ∑ s ∈ (Finset.univ : Finset (Fin 2)),
          matchesOfHist ([] : List (Option (Fin 2) × Bool)) s := by
      ext h; simp [tot0, Fin.sum_univ_two]
    have hOpp0 : IsOpportunistic (A.toOffline G0) G0 := by
      have h1 : IsOpportunistic (A.toOffline (permInstance 1 G0)) (permInstance 1 G0) := hOpp 1
      rwa [hG1] at h1
    rw [hseg0, htot_eq]
    exact round_matchCount_dist_exact (A.toOffline G0) G0 hOpp0 0 (2 * q) (by omega)
      Finset.univ p hp
      (fun j hj ↦ by simpa [hG1] using hN0 1 ⟨j, by omega⟩ (by simpa using hj)) (fun _ _ _ ↦ rfl)
      [] (fun _ _ ↦ by simp) 4 (by simp [G0])
  rw [← tsum_map_toReal_mul hfin_μ0 tot0 (fun k ↦ (k : ℝ) + baseRound1 (2 * q) p k)]
  rw [tsum_eq_sum (s := Finset.range 5) fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ by rw [hL2_0 k]
  · have h0 : ((μ₀.map tot0) k).toReal = 0 := by
      have hgt : 4 < k := by simp only [Finset.mem_range] at hk; omega
      rw [hL2_0 k, truncBinomProb_of_gt p hgt]
    rw [h0, zero_mul]

private theorem matchBalance_round0_unbal_zero {q : ℕ} (hq : 2 ≤ q) :
    let p : ℝ := (q : ℝ)⁻¹
    let hp : p ∈ Set.Icc 0 1 :=
      ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
    let G0 := upperGraph 2 2 (2 * q) p hp
    let μ₀ := ((matchBalance (S := Fin 2)).toOffline G0).runHistoryDist G0 (2 * q) (by omega)
    ∑' h₀, (μ₀ h₀).toReal *
      (if matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
          (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
        then (1 : ℝ) else 0) = 0 := by
  intro p hp G0 μ₀
  have hbal : ∀ t (ht : t ≤ 2 * q),
      ∀ h ∈ (((matchBalance (S := Fin 2)).toOffline G0).runHistoryDist G0 t (by omega)).support,
        matchesOfHist h 0 ≤ matchesOfHist h 1 + 1 ∧
        matchesOfHist h 1 ≤ matchesOfHist h 0 + 1 := by
    intro t ht
    induction t with
    | zero =>
      intro h hh
      simp only [DetOfflineAlg.runHistoryDist_zero, PMF.support_pure, Set.mem_singleton_iff] at hh
      subst hh; simp
    | succ t ih =>
      intro h' hh'
      simp only [DetOfflineAlg.runHistoryDist_succ, PMF.mem_support_bind_iff] at hh'
      rcases hh' with ⟨h, hh, hstep⟩
      obtain ⟨h01, h10⟩ := ih (Nat.le_of_succ_le ht) h hh
      have hcap : ∀ s : Fin 2, matchesOfHist h s ≤ 2 := by
        have hseg : ((matchBalance (S := Fin 2)).toOffline G0).runHistoryDist G0 t (by omega) =
            runSegmentDist ((matchBalance (S := Fin 2)).toOffline G0) G0 0 [] t (by omega) := by
          have h1 := runHistoryDist_add ((matchBalance (S := Fin 2)).toOffline G0) G0 0 t (by omega)
          simp only [DetOfflineAlg.runHistoryDist_zero, PMF.pure_bind, zero_add] at h1
          exact h1
        rw [hseg] at hh
        exact runSegmentDist_matches_le_cap _ G0 0 [] (fun _ ↦ by simp) t (by omega) h hh
      let r : Fin (2 * (2 * q)) := ⟨t, by omega⟩
      have hrN : G0.neighbors r = Finset.univ := by
        ext s
        simp [r, G0, Nat.div_eq_of_lt (show t < 2 * q by omega)]
      change h' ∈ (((matchBalance (S := Fin 2)).toOffline G0).stepPMF G0 r h).support at hstep
      rw [DetOfflineAlg.stepPMF_eq_match] at hstep
      cases hc : admissibleStep G0.cap (G0.neighbors r) (matchesOfHist h)
          (((matchBalance (S := Fin 2)).toOffline G0).choose r h) with
      | none =>
        simp only [hc, PMF.mem_support_pure_iff] at hstep
        subst hstep
        simpa [matchesOfHist_append, matchesOfHist_singleton] using ⟨h01, h10⟩
      | some s₀ =>
        simp only [hc, PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨ok, _, rfl⟩
        cases ok with
        | false =>
          simpa [matchesOfHist_append, matchesOfHist_singleton] using ⟨h01, h10⟩
        | true =>
          have hch : ((matchBalance (S := Fin 2)).toOffline G0).choose r h = some s₀ :=
            (admissibleStep_eq_some_iff.mp hc).1
          set avail := (G0.neighbors r).filter fun u ↦
            matchesOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) u < G0.cap u
          have hspec := (argmaxOver_eq_some_iff (S := avail)
            (score := fun u ↦ -(matchesOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) u : ℝ))
            (j := s₀)).mp hch
          have hmin (u : Fin 2) (hu : matchesOfHist h u < 2) :
              matchesOfHist h s₀ ≤ matchesOfHist h u := by
            have hum : u ∈ avail := Finset.mem_filter.mpr
              ⟨by rw [hrN]; exact Finset.mem_univ u, by rwa [matchesOfEnrichedHist_enrichHist]⟩
            have hle := hspec.2.1 u hum
            rw [matchesOfEnrichedHist_enrichHist, matchesOfEnrichedHist_enrichHist] at hle
            have : (matchesOfHist h s₀ : ℝ) ≤ (matchesOfHist h u : ℝ) := by linarith
            exact_mod_cast this
          have hlt_s0 : matchesOfHist h s₀ < 2 := (admissibleStep_eq_some_iff.mp hc).2.2
          have h0c := hcap 0
          have h1c := hcap 1
          have hs₀_cases : s₀ = 0 ∨ s₀ = 1 := by
            have : s₀.1 = 0 ∨ s₀.1 = 1 := by omega
            rcases this with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hs₀_cases with rfl | rfl
          · have h0u : matchesOfHist (h ++ [(some 0, true)]) 0 = matchesOfHist h 0 + 1 := by
              simp [matchesOfHist_append, matchesOfHist_singleton]
            have h1u : matchesOfHist (h ++ [(some 0, true)]) 1 = matchesOfHist h 1 := by
              simp [matchesOfHist_append, matchesOfHist_singleton]
            rw [h0u, h1u]
            by_cases h1lt : matchesOfHist h 1 < 2
            · have := hmin 1 h1lt; omega
            · omega
          · have h0u : matchesOfHist (h ++ [(some 1, true)]) 0 = matchesOfHist h 0 := by
              simp [matchesOfHist_append, matchesOfHist_singleton]
            have h1u : matchesOfHist (h ++ [(some 1, true)]) 1 = matchesOfHist h 1 + 1 := by
              simp [matchesOfHist_append, matchesOfHist_singleton]
            rw [h0u, h1u]
            by_cases h0lt : matchesOfHist h 0 < 2
            · have := hmin 0 h0lt; omega
            · omega
  trans (∑' _ : List (Option (Fin 2) × Bool), (0 : ℝ))
  · refine tsum_congr fun h₀ ↦ ?_
    by_cases hh₀ : μ₀ h₀ = 0
    · simp [hh₀]
    · obtain ⟨h01, h10⟩ := hbal (2 * q) le_rfl h₀ ((PMF.mem_support_iff μ₀ h₀).mpr hh₀)
      have hneg : ¬ (matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
          (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)) := by omega
      simp [hneg]
  · exact tsum_zero

private theorem minLoad_round0_unbal_exact {q : ℕ} (hq : 2 ≤ q)
    {A : DetOnlineAlg (Fin 2)} (hA : IsMinLoadStochasticBalance A) :
    let p : ℝ := (q : ℝ)⁻¹
    let hp : p ∈ Set.Icc 0 1 :=
      ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
    let G0 := upperGraph 2 2 (2 * q) p hp
    let μ₀ := (A.toOffline G0).runHistoryDist G0 (2 * q) (by omega)
    ∑' h₀, (μ₀ h₀).toReal *
      (if matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
          (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)
        then (1 : ℝ) else 0) = (1 - p) ^ (2 * q - 1) := by
  intro p hp G0 μ₀
  classical
  have hp_pos : 0 < p := inv_pos.mpr (by positivity)
  -- Track the 3-state Markov chain over `m ≤ q` pairs of steps `(2*m, 2*m + 1)`.
  let isS0 : List (Option (Fin 2) × Bool) → Prop :=
    fun h ↦ matchesOfHist h 0 = 0 ∧ matchesOfHist h 1 = 0
  let isS1 : List (Option (Fin 2) × Bool) → Prop :=
    fun h ↦ (matchesOfHist h 0 = 1 ∧ matchesOfHist h 1 = 0) ∨
      (matchesOfHist h 0 = 0 ∧ matchesOfHist h 1 = 1)
  let isS2 : List (Option (Fin 2) × Bool) → Prop :=
    fun h ↦ (matchesOfHist h 0 = 2 ∧ matchesOfHist h 1 = 0) ∨
      (matchesOfHist h 0 = 0 ∧ matchesOfHist h 1 = 2)
  have hload_step (h : List (Option (Fin 2) × Bool)) (hlen : h.length < 2 * q)
      (s₀ : Fin 2) (ok : Bool) (u : Fin 2) :
      loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 (h ++ [(some s₀, ok)])) u =
        loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) u + (if s₀ = u then p else 0) := by
    rw [DetOnlineAlg.enrichHist_append_singleton G0 h (by omega) (some s₀, ok),
      loadOfEnrichedHist_append, loadOfEnrichedHist_singleton]
    simp [G0]
  have hpair_chain : ∀ m (hm : m ≤ q),
      let ν := (A.toOffline G0).runHistoryDist G0 (2 * m) (by omega)
      (∀ h ∈ ν.support,
        h.length = 2 * m ∧
        (matchesOfHist h 0 < 2 → matchesOfHist h 1 < 2 →
          loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) 0 =
            loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) 1)) ∧
      (∑' h, (ν h).toReal * (if isS0 h then (1 : ℝ) else 0)) = (1 - p) ^ (2 * m) ∧
      (∑' h, (ν h).toReal * (if isS1 h then (1 : ℝ) else 0)) =
        (if m = 0 then 0 else 2 * (m : ℝ) * p * (1 - p) ^ (2 * m - 1)) ∧
      (∑' h, (ν h).toReal * (if isS2 h then (1 : ℝ) else 0)) =
        (if m ≤ 1 then 0 else (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 * (1 - p) ^ (2 * m - 2)) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only
      refine ⟨fun h hh ↦ ?_, ?_, ?_, ?_⟩
      · simp only [mul_zero, DetOfflineAlg.runHistoryDist_zero, PMF.support_pure,
          Set.mem_singleton_iff] at hh
        subst hh
        exact ⟨rfl, fun _ _ ↦ rfl⟩
      · rw [tsum_eq_single [] (fun h hne ↦ by simp [PMF.pure_apply, hne])]
        simp [isS0]
      · rw [tsum_eq_single [] (fun h hne ↦ by simp [PMF.pure_apply, hne])]
        simp [isS1]
      · rw [tsum_eq_single [] (fun h hne ↦ by simp [PMF.pure_apply, hne])]
        simp [isS2]
    | succ m ih =>
      obtain ⟨hinv_m, hP0_m, hP1_m, hP2_m⟩ := ih (Nat.le_of_succ_le hm)
      set ν := (A.toOffline G0).runHistoryDist G0 (2 * m) (by omega)
      set ν' := (A.toOffline G0).runHistoryDist G0 (2 * (m + 1)) (by omega)
      have hfin_ν : ν.support.Finite := by
        dsimp only [ν]
        rw [← (A.toOffline G0).edgePMF_map_runHistoryUpTo G0 (2 * m) (by omega), PMF.support_map]
        exact Set.toFinite _
      let r1 : Fin (2 * (2 * q)) := ⟨2 * m, by omega⟩
      let r2 : Fin (2 * (2 * q)) := ⟨2 * m + 1, by omega⟩
      have hN_r1 : G0.neighbors r1 = Finset.univ := by
        ext s; simp [r1, G0, Nat.div_eq_of_lt (show 2 * m < 2 * q by omega)]
      have hN_r2 : G0.neighbors r2 = Finset.univ := by
        ext s; simp [r2, G0, Nat.div_eq_of_lt (show 2 * m + 1 < 2 * q by omega)]
      have hstep2_eq : ν' = ν.bind fun h ↦
          ((A.toOffline G0).stepPMF G0 r1 h).bind fun h₁ ↦
            (A.toOffline G0).stepPMF G0 r2 h₁ := by
        have h1 : ν' = ((A.toOffline G0).runHistoryDist G0 (2 * m + 1) (by omega)).bind
            (fun h₁ ↦ (A.toOffline G0).stepPMF G0 r2 h₁) := by
          have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          change (A.toOffline G0).runHistoryDist G0 (2 * (m + 1)) _ = _
          generalize_proofs hp1
          revert hp1; rw [this]; intro _; rfl
        rw [h1]
        change (ν.bind fun h ↦ (A.toOffline G0).stepPMF G0 r1 h).bind _ = _
        rw [PMF.bind_bind]
      let pairDist (h : List (Option (Fin 2) × Bool)) : PMF (List (Option (Fin 2) × Bool)) :=
        ((A.toOffline G0).stepPMF G0 r1 h).bind fun h₁ ↦ (A.toOffline G0).stepPMF G0 r2 h₁
      have hfin_pair (h : List (Option (Fin 2) × Bool)) : (pairDist h).support.Finite := by
        simp only [pairDist, PMF.support_bind]
        have hf1 : ((A.toOffline G0).stepPMF G0 r1 h).support.Finite := by
          rw [DetOfflineAlg.stepPMF_eq_match]
          cases admissibleStep G0.cap (G0.neighbors r1) (matchesOfHist h)
              ((A.toOffline G0).choose r1 h) with
          | none => simp
          | some _ => rw [PMF.support_map]; exact Set.toFinite _
        refine hf1.biUnion fun h₁ _ ↦ ?_
        rw [DetOfflineAlg.stepPMF_eq_match]
        cases admissibleStep G0.cap (G0.neighbors r2) (matchesOfHist h₁)
            ((A.toOffline G0).choose r2 h₁) with
        | none => simp
        | some _ => rw [PMF.support_map]; exact Set.toFinite _
      -- Analyze one pair `(r1, r2)` starting from ANY `h ∈ ν.support`!
      have hpair_props (h : List (Option (Fin 2) × Bool)) (hh : h ∈ ν.support) :
          (∀ h' ∈ (pairDist h).support,
            h'.length = 2 * (m + 1) ∧
            (matchesOfHist h' 0 < 2 → matchesOfHist h' 1 < 2 →
              loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h') 0 =
                loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h') 1)) ∧
          (∑' h', (pairDist h h').toReal * (if isS0 h' then (1 : ℝ) else 0)) =
            (if isS0 h then (1 - p) ^ 2 else 0) ∧
          (∑' h', (pairDist h h').toReal * (if isS1 h' then (1 : ℝ) else 0)) =
            (if isS0 h then 2 * p * (1 - p) else 0) + (if isS1 h then (1 - p) ^ 2 else 0) ∧
          (∑' h', (pairDist h h').toReal * (if isS2 h' then (1 : ℝ) else 0)) =
            (if isS1 h then p * (1 - p) else 0) + (if isS2 h then (1 - p) ^ 2 else 0) := by
        obtain ⟨hlen_h, hload_h⟩ := hinv_m h hh
        have hcap_h : ∀ s : Fin 2, matchesOfHist h s ≤ 2 := by
          have hseg : ν = runSegmentDist (A.toOffline G0) G0 0 [] (2 * m) (by omega) := by
            have h1 := runHistoryDist_add (A.toOffline G0) G0 0 (2 * m) (by omega)
            simp only [DetOfflineAlg.runHistoryDist_zero, PMF.pure_bind, zero_add] at h1
            exact h1
          rw [hseg] at hh
          exact runSegmentDist_matches_le_cap _ G0 0 [] (fun _ ↦ by simp) (2 * m) (by omega) h hh
        -- Helper: exact 2-step expectation for a pair of steps `(r1, r2)`.
        have hstep_len (r : Fin (2 * (2 * q))) (x : List (Option (Fin 2) × Bool))
            (x' : List (Option (Fin 2) × Bool))
            (hx' : x' ∈ ((A.toOffline G0).stepPMF G0 r x).support) :
            x'.length = x.length + 1 ∧ ∀ s, matchesOfHist x s ≤ matchesOfHist x' s := by
          rw [DetOfflineAlg.stepPMF_eq_match] at hx'
          cases hc : admissibleStep G0.cap (G0.neighbors r) (matchesOfHist x)
              ((A.toOffline G0).choose r x) with
          | none =>
            simp only [hc, PMF.mem_support_pure_iff] at hx'; subst hx'
            exact ⟨by simp, fun s ↦ by simp [matchesOfHist_append, matchesOfHist_singleton]⟩
          | some u =>
            simp only [hc, PMF.mem_support_map_iff] at hx'
            rcases hx' with ⟨ok, _, rfl⟩
            exact ⟨by simp, fun s ↦ by rw [matchesOfHist_append, matchesOfHist_singleton]; omega⟩
        -- Helper: when one server is saturated (2 matches) and the other has < 2, `A` picks it.
        have hforced_single (x : List (Option (Fin 2) × Bool)) (r : Fin (2 * (2 * q)))
            (hrN : G0.neighbors r = Finset.univ) (u : Fin 2)
            (hu_lt : matchesOfHist x u < 2) (hother : ¬ matchesOfHist x (1 - u) < 2) :
            admissibleStep G0.cap (G0.neighbors r) (matchesOfHist x)
              ((A.toOffline G0).choose r x) = some u := by
          have hne : ((G0.neighbors r).filter fun s ↦
              matchesOfEnrichedHist (DetOnlineAlg.enrichHist G0 x) s < G0.cap s).Nonempty :=
            ⟨u, Finset.mem_filter.mpr ⟨by rw [hrN]; exact Finset.mem_univ u,
              by rwa [matchesOfEnrichedHist_enrichHist]⟩⟩
          obtain ⟨s, hs, hch, _⟩ := hA G0.cap G0.weight (DetOnlineAlg.enrichHist G0 x)
            (G0.neighbors r) (fun s ↦ G0.prob s r) hne
          have hs' := Finset.mem_filter.mp hs
          rw [matchesOfEnrichedHist_enrichHist] at hs'
          have hsu : s = u := by
            have hs_lt : matchesOfHist x s < 2 := hs'.2
            fin_cases u <;> fin_cases s <;> first | rfl | exact absurd hs_lt hother
          subst hsu
          rw [DetOnlineAlg.toOffline_choose, hch]
          exact admissibleStep_some_of_mem hs'.1 hs'.2
        -- Helper: when both servers have < 2 and `load(u) < load(1-u)`, `A` MUST pick `u`.
        have hforced_load (x : List (Option (Fin 2) × Bool)) (r : Fin (2 * (2 * q)))
            (hrN : G0.neighbors r = Finset.univ) (u : Fin 2)
            (h0 : matchesOfHist x 0 < 2) (h1 : matchesOfHist x 1 < 2)
            (hlt : loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 x) u <
              loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 x) (1 - u)) :
            admissibleStep G0.cap (G0.neighbors r) (matchesOfHist x)
              ((A.toOffline G0).choose r x) = some u := by
          have hne : ((G0.neighbors r).filter fun s ↦
              matchesOfEnrichedHist (DetOnlineAlg.enrichHist G0 x) s < G0.cap s).Nonempty :=
            ⟨u, Finset.mem_filter.mpr ⟨by rw [hrN]; exact Finset.mem_univ u,
              by rw [matchesOfEnrichedHist_enrichHist]; fin_cases u <;> assumption⟩⟩
          obtain ⟨s, hs, hch, hmin⟩ := hA G0.cap G0.weight (DetOnlineAlg.enrichHist G0 x)
            (G0.neighbors r) (fun s ↦ G0.prob s r) hne
          have hs' := Finset.mem_filter.mp hs
          rw [matchesOfEnrichedHist_enrichHist] at hs'
          have hu_av : u ∈ (G0.neighbors r).filter fun s ↦
              matchesOfEnrichedHist (DetOnlineAlg.enrichHist G0 x) s < G0.cap s :=
            Finset.mem_filter.mpr ⟨by rw [hrN]; exact Finset.mem_univ u,
              by rw [matchesOfEnrichedHist_enrichHist]; fin_cases u <;> assumption⟩
          have hle := hmin u hu_av
          have hsu : s = u := by
            by_contra hne_su
            have hs_eq : s = 1 - u := by fin_cases u <;> fin_cases s <;> simp_all
            rw [hs_eq] at hle
            linarith
          subst hsu
          rw [DetOnlineAlg.toOffline_choose, hch]
          exact admissibleStep_some_of_mem hs'.1 hs'.2
        -- Case split on whether both servers have `< 2` matches at `h`.
        by_cases hboth : matchesOfHist h 0 < 2 ∧ matchesOfHist h 1 < 2
        · -- Step 1 picks SOME `s₁ : Fin 2`; after step 1, `1 - s₁` ALWAYS gets picked at step 2!
          have hne1 : ((G0.neighbors r1).filter fun s ↦
              matchesOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) s < G0.cap s).Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨by rw [hN_r1]; exact Finset.mem_univ 0,
              by rw [matchesOfEnrichedHist_enrichHist]; exact hboth.1⟩⟩
          obtain ⟨s₁, hs₁, hch1, _⟩ := hA G0.cap G0.weight (DetOnlineAlg.enrichHist G0 h)
            (G0.neighbors r1) (fun s ↦ G0.prob s r1) hne1
          have hs₁' := Finset.mem_filter.mp hs₁
          rw [matchesOfEnrichedHist_enrichHist] at hs₁'
          have hadm1 : admissibleStep G0.cap (G0.neighbors r1) (matchesOfHist h)
              ((A.toOffline G0).choose r1 h) = some s₁ := by
            rw [DetOnlineAlg.toOffline_choose, hch1]
            exact admissibleStep_some_of_mem hs₁'.1 hs₁'.2
          let s₂ : Fin 2 := 1 - s₁
          have hs_ne : s₁ ≠ s₂ := by fin_cases s₁ <;> decide
          have hs_other : 1 - s₂ = s₁ := by fin_cases s₁ <;> decide
          have hstep1_eq : (A.toOffline G0).stepPMF G0 r1 h =
              (bernoulliReal p hp).map (fun ok1 ↦ h ++ [(some s₁, ok1)]) :=
            (A.toOffline G0).stepPMF_eq_map_of_some G0 r1 h hadm1
          have hadm2 (ok1 : Bool) :
              admissibleStep G0.cap (G0.neighbors r2) (matchesOfHist (h ++ [(some s₁, ok1)]))
                ((A.toOffline G0).choose r2 (h ++ [(some s₁, ok1)])) = some s₂ := by
            have hm_s2 : matchesOfHist (h ++ [(some s₁, ok1)]) s₂ < 2 := by
              rw [matchesOfHist_append, matchesOfHist_singleton]
              simp only [Option.some.injEq, hs_ne, false_and, ↓reduceIte, add_zero]
              fin_cases s₁ <;> [exact hboth.2; exact hboth.1]
            by_cases hm_s1 : matchesOfHist (h ++ [(some s₁, ok1)]) s₁ < 2
            · refine hforced_load _ r2 hN_r2 s₂ (by fin_cases s₁ <;> assumption)
                (by fin_cases s₁ <;> assumption) ?_
              rw [hs_other, hload_step h (by omega) s₁ ok1 s₂, hload_step h (by omega) s₁ ok1 s₁]
              have hleq := hload_h hboth.1 hboth.2
              have hleq' : loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) s₂ =
                  loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h) s₁ := by
                fin_cases s₁ <;> simp [s₂, hleq]
              simp [hs_ne, hleq', hp_pos]
            · exact hforced_single _ r2 hN_r2 s₂ hm_s2 (by rw [hs_other]; exact hm_s1)
          have hstep2_eq' (ok1 : Bool) :
              (A.toOffline G0).stepPMF G0 r2 (h ++ [(some s₁, ok1)]) =
                (bernoulliReal p hp).map (fun ok2 ↦
                  h ++ [(some s₁, ok1)] ++ [(some s₂, ok2)]) :=
            (A.toOffline G0).stepPMF_eq_map_of_some G0 r2 (h ++ [(some s₁, ok1)]) (hadm2 ok1)
          have hpair_eval (f : List (Option (Fin 2) × Bool) → ℝ) :
              ∑' h', (pairDist h h').toReal * f h' =
                p * p * f (h ++ [(some s₁, true)] ++ [(some s₂, true)]) +
                p * (1 - p) * f (h ++ [(some s₁, true)] ++ [(some s₂, false)]) +
                (1 - p) * p * f (h ++ [(some s₁, false)] ++ [(some s₂, true)]) +
                (1 - p) * (1 - p) * f (h ++ [(some s₁, false)] ++ [(some s₂, false)]) := by
            simp only [pairDist, hstep1_eq]
            rw [tsum_bind_toReal_mul _ _ (by rw [PMF.support_map]; exact Set.toFinite _)
              (fun h₁ _ ↦ by
                rw [DetOfflineAlg.stepPMF_eq_match]
                cases admissibleStep G0.cap (G0.neighbors r2) (matchesOfHist h₁)
                    ((A.toOffline G0).choose r2 h₁) with
                | none => simp
                | some _ => rw [PMF.support_map]; exact Set.toFinite _)]
            rw [tsum_map_toReal_mul (Set.toFinite _) (fun ok1 ↦ h ++ [(some s₁, ok1)]),
              tsum_fintype, Fintype.sum_bool]
            simp only [toReal_bernoulliReal_true, toReal_bernoulliReal_false, hstep2_eq']
            rw [tsum_map_toReal_mul (Set.toFinite _) _, tsum_map_toReal_mul (Set.toFinite _) _,
              tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
            simp only [toReal_bernoulliReal_true, toReal_bernoulliReal_false]
            ring
          refine ⟨fun h' hh' ↦ ?_, ?_, ?_, ?_⟩
          · simp only [pairDist, hstep1_eq, PMF.mem_support_bind_iff,
              PMF.mem_support_map_iff] at hh'
            rcases hh' with ⟨h₁, ⟨ok1, _, rfl⟩, hh'⟩
            rw [hstep2_eq' ok1, PMF.mem_support_map_iff] at hh'
            rcases hh' with ⟨ok2, _, rfl⟩
            refine ⟨by simp [hlen_h]; omega, fun _ _ ↦ ?_⟩
            rw [hload_step (h ++ [(some s₁, ok1)]) (by simp [hlen_h]; omega) s₂ ok2 0,
              hload_step (h ++ [(some s₁, ok1)]) (by simp [hlen_h]; omega) s₂ ok2 1,
              hload_step h (by omega) s₁ ok1 0, hload_step h (by omega) s₁ ok1 1,
              hload_h hboth.1 hboth.2]
            fin_cases s₁ <;> simp [s₂]
          · rw [hpair_eval]
            have hm0 := hboth.1; have hm1 := hboth.2
            fin_cases s₁ <;>
              (have h0 : matchesOfHist h 0 = 0 ∨ matchesOfHist h 0 = 1 := by omega) <;>
              (have h1 : matchesOfHist h 1 = 0 ∨ matchesOfHist h 1 = 1 := by omega) <;>
              rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
              simp [-List.append_assoc, isS0, s₂, matchesOfHist_append, matchesOfHist_singleton,
                h0, h1] <;> ring
          · rw [hpair_eval]
            have hm0 := hboth.1; have hm1 := hboth.2
            fin_cases s₁ <;>
              (have h0 : matchesOfHist h 0 = 0 ∨ matchesOfHist h 0 = 1 := by omega) <;>
              (have h1 : matchesOfHist h 1 = 0 ∨ matchesOfHist h 1 = 1 := by omega) <;>
              rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
              simp [-List.append_assoc, isS0, isS1, s₂, matchesOfHist_append,
                matchesOfHist_singleton, h0, h1] <;> ring
          · rw [hpair_eval]
            have hm0 := hboth.1; have hm1 := hboth.2
            fin_cases s₁ <;>
              (have h0 : matchesOfHist h 0 = 0 ∨ matchesOfHist h 0 = 1 := by omega) <;>
              (have h1 : matchesOfHist h 1 = 0 ∨ matchesOfHist h 1 = 1 := by omega) <;>
              rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
              simp [-List.append_assoc, isS1, isS2, s₂, matchesOfHist_append,
                matchesOfHist_singleton, h0, h1] <;> ring
        · -- At least one server already has 2 matches (`¬ (m₀ < 2 ∧ m₁ < 2)`).
          have hnot0 : ¬ isS0 h := by simp [isS0]; omega
          have hnot1 : ¬ isS1 h := by simp [isS1]; omega
          have hlen_inv : ∀ h' ∈ (pairDist h).support,
              h'.length = 2 * (m + 1) ∧
              (matchesOfHist h' 0 < 2 → matchesOfHist h' 1 < 2 →
                loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h') 0 =
                  loadOfEnrichedHist (DetOnlineAlg.enrichHist G0 h') 1) := by
            intro h' hh'
            simp only [pairDist, PMF.mem_support_bind_iff] at hh'
            rcases hh' with ⟨h₁, hh₁, hh'⟩
            obtain ⟨hl1, hm1⟩ := hstep_len r1 h h₁ hh₁
            obtain ⟨hl2, hm2⟩ := hstep_len r2 h₁ h' hh'
            refine ⟨by omega, fun h0' h1' ↦ ?_⟩
            exfalso
            have := hm1 0; have := hm2 0; have := hm1 1; have := hm2 1
            omega
          have hzero0 : ∑' h', (pairDist h h').toReal * (if isS0 h' then (1 : ℝ) else 0) = 0 := by
            trans (∑' _ : List (Option (Fin 2) × Bool), (0 : ℝ))
            · refine tsum_congr fun h' ↦ ?_
              by_cases hh' : pairDist h h' = 0
              · simp [hh']
              · have hm := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hh')
                rcases hm with ⟨h₁, hh₁, hh'⟩
                have hm1 := (hstep_len r1 h h₁ hh₁).2
                have hm2 := (hstep_len r2 h₁ h' hh').2
                have hneg : ¬ isS0 h' := by
                  simp only [isS0]
                  have := hm1 0; have := hm2 0; have := hm1 1; have := hm2 1; omega
                simp [hneg]
            · exact tsum_zero
          have hzero1 : ∑' h', (pairDist h h').toReal * (if isS1 h' then (1 : ℝ) else 0) = 0 := by
            trans (∑' _ : List (Option (Fin 2) × Bool), (0 : ℝ))
            · refine tsum_congr fun h' ↦ ?_
              by_cases hh' : pairDist h h' = 0
              · simp [hh']
              · have hm := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hh')
                rcases hm with ⟨h₁, hh₁, hh'⟩
                have hm1 := (hstep_len r1 h h₁ hh₁).2
                have hm2 := (hstep_len r2 h₁ h' hh').2
                have hneg : ¬ isS1 h' := by
                  simp only [isS1]
                  have := hm1 0; have := hm2 0; have := hm1 1; have := hm2 1; omega
                simp [hneg]
            · exact tsum_zero
          refine ⟨hlen_inv, by rw [hzero0]; simp [hnot0],
            by rw [hzero1]; simp [hnot0, hnot1], ?_⟩
          simp only [hnot1, ↓reduceIte, zero_add]
          by_cases hS2 : isS2 h
          · simp only [hS2, ↓reduceIte]
            -- Exactly one server `u` has 0 matches, and `1 - u` has 2 matches; both steps pick `u`!
            have hcase (u : Fin 2) (hu0 : matchesOfHist h u = 0)
                (hv2 : matchesOfHist h (1 - u) = 2) :
                ∑' h', (pairDist h h').toReal * (if isS2 h' then (1 : ℝ) else 0) = (1 - p) ^ 2 := by
              have hu_ne : u ≠ 1 - u := by fin_cases u <;> decide
              have hadm1 : admissibleStep G0.cap (G0.neighbors r1) (matchesOfHist h)
                  ((A.toOffline G0).choose r1 h) = some u :=
                hforced_single h r1 hN_r1 u (by omega) (by omega)
              have hstep1_eq : (A.toOffline G0).stepPMF G0 r1 h =
                  (bernoulliReal p hp).map (fun ok1 ↦ h ++ [(some u, ok1)]) :=
                (A.toOffline G0).stepPMF_eq_map_of_some G0 r1 h hadm1
              have hadm2 (ok1 : Bool) :
                  admissibleStep G0.cap (G0.neighbors r2) (matchesOfHist (h ++ [(some u, ok1)]))
                    ((A.toOffline G0).choose r2 (h ++ [(some u, ok1)])) = some u := by
                refine hforced_single _ r2 hN_r2 u ?_ ?_
                · rw [matchesOfHist_append, matchesOfHist_singleton, hu0]; cases ok1 <;> simp
                · rw [matchesOfHist_append, matchesOfHist_singleton, hv2]; simp [hu_ne]
              have hstep2_eq' (ok1 : Bool) :
                  (A.toOffline G0).stepPMF G0 r2 (h ++ [(some u, ok1)]) =
                    (bernoulliReal p hp).map
                      (fun ok2 ↦ h ++ [(some u, ok1)] ++ [(some u, ok2)]) :=
                (A.toOffline G0).stepPMF_eq_map_of_some G0 r2 (h ++ [(some u, ok1)]) (hadm2 ok1)
              simp only [pairDist, hstep1_eq]
              rw [tsum_bind_toReal_mul _ _ (by rw [PMF.support_map]; exact Set.toFinite _)
                (fun h₁ _ ↦ by
                  rw [DetOfflineAlg.stepPMF_eq_match]
                  cases admissibleStep G0.cap (G0.neighbors r2) (matchesOfHist h₁)
                      ((A.toOffline G0).choose r2 h₁) with
                  | none => simp
                  | some _ => rw [PMF.support_map]; exact Set.toFinite _)]
              rw [tsum_map_toReal_mul (Set.toFinite _) (fun ok1 ↦ h ++ [(some u, ok1)]),
                tsum_fintype, Fintype.sum_bool]
              simp only [toReal_bernoulliReal_true, toReal_bernoulliReal_false, hstep2_eq']
              rw [tsum_map_toReal_mul (Set.toFinite _) _, tsum_map_toReal_mul (Set.toFinite _) _,
                tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
              simp only [toReal_bernoulliReal_true, toReal_bernoulliReal_false]
              have hu_cases : u = 0 ∨ u = 1 := by
                have : u.1 = 0 ∨ u.1 = 1 := by omega
                rcases this with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
              rcases hu_cases with rfl | rfl
              · simp only [sub_zero] at hv2
                simp [-List.append_assoc, isS2, matchesOfHist_append, matchesOfHist_singleton,
                  hu0, hv2]
                ring
              · simp only [sub_self] at hv2
                simp [-List.append_assoc, isS2, matchesOfHist_append, matchesOfHist_singleton,
                  hu0, hv2]
                ring
            rcases hS2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact hcase 1 h1 h0
            · exact hcase 0 h0 h1
          · simp only [hS2, ↓reduceIte]
            trans (∑' _ : List (Option (Fin 2) × Bool), (0 : ℝ))
            · refine tsum_congr fun h' ↦ ?_
              by_cases hh' : pairDist h h' = 0
              · simp [hh']
              · have hm := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hh')
                rcases hm with ⟨h₁, hh₁, hh'⟩
                have hm1 := (hstep_len r1 h h₁ hh₁).2
                have hm2 := (hstep_len r2 h₁ h' hh').2
                have hneg : ¬ isS2 h' := by
                  simp only [isS2] at hS2 ⊢
                  have := hm1 0; have := hm2 0; have := hm1 1; have := hm2 1
                  have := hcap_h 0; have := hcap_h 1
                  omega
                simp [hneg]
            · exact tsum_zero
      -- Assemble all 4 claims for `m + 1` from `hpair_props` and `ih`!
      have hsumm_ν (f : List (Option (Fin 2) × Bool) → ℝ) :
          Summable fun h ↦ (ν h).toReal * f h := by
        refine summable_of_ne_finset_zero (s := hfin_ν.toFinset) fun h hh ↦ ?_
        have h0 : ν h = 0 := by
          by_contra hne
          exact hh (hfin_ν.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
        simp [h0]
      refine ⟨fun h' hh' ↦ ?_, ?_, ?_, ?_⟩
      · rw [hstep2_eq] at hh'
        rcases (PMF.mem_support_bind_iff _ _ _).mp hh' with ⟨h, hh, hh'⟩
        exact (hpair_props h hh).1 h' hh'
      · rw [hstep2_eq, tsum_bind_toReal_mul _ _ hfin_ν (fun h _ ↦ hfin_pair h)]
        have hcongr : ∑' h, (ν h).toReal *
              (∑' h', (pairDist h h').toReal * (if isS0 h' then (1 : ℝ) else 0)) =
            (∑' h, (ν h).toReal * (if isS0 h then (1 : ℝ) else 0)) * (1 - p) ^ 2 := by
          rw [← tsum_mul_right]
          refine tsum_congr fun h ↦ ?_
          by_cases hh : ν h = 0
          · simp [hh]
          · rw [(hpair_props h ((PMF.mem_support_iff ν h).mpr hh)).2.1]
            split_ifs <;> ring
        rw [hcongr, hP0_m]
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, pow_add]
      · rw [hstep2_eq, tsum_bind_toReal_mul _ _ hfin_ν (fun h _ ↦ hfin_pair h)]
        have hcongr : ∑' h, (ν h).toReal *
              (∑' h', (pairDist h h').toReal * (if isS1 h' then (1 : ℝ) else 0)) =
            (∑' h, (ν h).toReal * (if isS0 h then (1 : ℝ) else 0)) * (2 * p * (1 - p)) +
            (∑' h, (ν h).toReal * (if isS1 h then (1 : ℝ) else 0)) * (1 - p) ^ 2 := by
          rw [← tsum_mul_right, ← tsum_mul_right,
            ← Summable.tsum_add ((hsumm_ν _).mul_right _) ((hsumm_ν _).mul_right _)]
          refine tsum_congr fun h ↦ ?_
          by_cases hh : ν h = 0
          · simp [hh]
          · rw [(hpair_props h ((PMF.mem_support_iff ν h).mpr hh)).2.2.1]
            split_ifs <;> ring
        rw [hcongr, hP0_m, hP1_m]
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hpow1 : (1 - p) ^ (2 * (m' + 1 + 1) - 1) = (1 - p) ^ (2 * (m' + 1)) * (1 - p) := by
            have : 2 * (m' + 1 + 1) - 1 = 2 * (m' + 1) + 1 := by omega
            rw [this, pow_succ]
          have hpow2 : (1 - p) ^ (2 * (m' + 1 + 1) - 1) =
              (1 - p) ^ (2 * (m' + 1) - 1) * (1 - p) ^ 2 := by
            have : 2 * (m' + 1 + 1) - 1 = (2 * (m' + 1) - 1) + 2 := by omega
            rw [this, pow_add]
          push_cast
          calc (1 - p) ^ (2 * (m' + 1)) * (2 * p * (1 - p)) +
                2 * ((m' : ℝ) + 1) * p * (1 - p) ^ (2 * (m' + 1) - 1) * (1 - p) ^ 2
              = 2 * p * ((1 - p) ^ (2 * (m' + 1)) * (1 - p)) +
                2 * ((m' : ℝ) + 1) * p * ((1 - p) ^ (2 * (m' + 1) - 1) * (1 - p) ^ 2) := by ring
            _ = 2 * ((m' : ℝ) + 1 + 1) * p * (1 - p) ^ (2 * (m' + 1 + 1) - 1) := by
                rw [← hpow1, ← hpow2]; ring
      · rw [hstep2_eq, tsum_bind_toReal_mul _ _ hfin_ν (fun h _ ↦ hfin_pair h)]
        have hcongr : ∑' h, (ν h).toReal *
              (∑' h', (pairDist h h').toReal * (if isS2 h' then (1 : ℝ) else 0)) =
            (∑' h, (ν h).toReal * (if isS1 h then (1 : ℝ) else 0)) * (p * (1 - p)) +
            (∑' h, (ν h).toReal * (if isS2 h then (1 : ℝ) else 0)) * (1 - p) ^ 2 := by
          rw [← tsum_mul_right, ← tsum_mul_right,
            ← Summable.tsum_add ((hsumm_ν _).mul_right _) ((hsumm_ν _).mul_right _)]
          refine tsum_congr fun h ↦ ?_
          by_cases hh : ν h = 0
          · simp [hh]
          · rw [(hpair_props h ((PMF.mem_support_iff ν h).mpr hh)).2.2.2]
            split_ifs <;> ring
        rw [hcongr, hP1_m, hP2_m]
        cases m with
        | zero => simp
        | succ m' =>
          cases m' with
          | zero =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_refl,
              show ¬ (1 + 1 ≤ 1) by omega]
            norm_num; ring
          | succ m'' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte,
              show ¬ (m'' + 1 + 1 ≤ 1) by omega, show ¬ (m'' + 1 + 1 + 1 ≤ 1) by omega]
            have hpow1 : (1 - p) ^ (2 * (m'' + 1 + 1 + 1) - 2) =
                (1 - p) ^ (2 * (m'' + 1 + 1) - 1) * (1 - p) := by
              have : 2 * (m'' + 1 + 1 + 1) - 2 = (2 * (m'' + 1 + 1) - 1) + 1 := by omega
              rw [this, pow_succ]
            have hpow2 : (1 - p) ^ (2 * (m'' + 1 + 1 + 1) - 2) =
                (1 - p) ^ (2 * (m'' + 1 + 1) - 2) * (1 - p) ^ 2 := by
              have : 2 * (m'' + 1 + 1 + 1) - 2 = (2 * (m'' + 1 + 1) - 2) + 2 := by omega
              rw [this, pow_add]
            push_cast
            calc 2 * ((m'' : ℝ) + 1 + 1) * p * (1 - p) ^ (2 * (m'' + 1 + 1) - 1) *
                  (p * (1 - p)) +
                ((m'' : ℝ) + 1 + 1) * ((m'' : ℝ) + 1 + 1 - 1) * p ^ 2 *
                  (1 - p) ^ (2 * (m'' + 1 + 1) - 2) * (1 - p) ^ 2
                = 2 * ((m'' : ℝ) + 1 + 1) * p ^ 2 *
                    ((1 - p) ^ (2 * (m'' + 1 + 1) - 1) * (1 - p)) +
                  ((m'' : ℝ) + 1 + 1) * ((m'' : ℝ) + 1) * p ^ 2 *
                    ((1 - p) ^ (2 * (m'' + 1 + 1) - 2) * (1 - p) ^ 2) := by ring
              _ = ((m'' : ℝ) + 1 + 1 + 1) * ((m'' : ℝ) + 1 + 1 + 1 - 1) * p ^ 2 *
                    (1 - p) ^ (2 * (m'' + 1 + 1 + 1) - 2) := by rw [← hpow1, ← hpow2]; ring
  -- Specialize to `m = q ≥ 2`: `q (q - 1) (1/q)^2 (1 - 1/q)^(2q - 2) = (1 - 1/q)^(2q - 1)`.
  have hq_res := (hpair_chain q le_rfl).2.2.2
  simp only [show ¬ q ≤ 1 by omega, ↓reduceIte] at hq_res
  have hiff (h₀ : List (Option (Fin 2) × Bool)) :
      (matchesOfHist h₀ 0 + matchesOfHist h₀ 1 = 2 ∧
          (matchesOfHist h₀ 0 = 2 ∨ matchesOfHist h₀ 1 = 2)) ↔ isS2 h₀ := by
    simp only [isS2]; omega
  simp_rw [hiff]
  rw [hq_res]
  have hpow : (1 - p) ^ (2 * q - 1) = (1 - p) * (1 - p) ^ (2 * q - 2) := by
    have : 2 * q - 1 = (2 * q - 2) + 1 := by omega
    rw [this, pow_succ']
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  rw [hpow]
  simp only [p]
  field_simp [hq_ne]

/-- **Lemma 1 (`lem:MP`) — exact `b = 2` counterexample for all `q ≥ 2`**:
On random-permutation `G_2^2(2q, 1/q)`, `matchBalance` strictly beats **every** minimum-load
`StochasticBalance` algorithm `A` (under arbitrary, even match-aware tie-breaking), by the exact
positive margin `(1 - 1 / q) ^ (4 * q - 2)`. -/
theorem lemma_MP_counterexample_exact {q : ℕ} (hq : 2 ≤ q)
    {A : DetOnlineAlg (Fin 2)} (hA : IsMinLoadStochasticBalance A) :
    let p : ℝ := (q : ℝ)⁻¹
    let hp : p ∈ Set.Icc 0 1 :=
      ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
    let G0 := upperGraph 2 2 (2 * q) p hp
    (∑ σ : Equiv.Perm (Fin 2), (matchBalance (S := Fin 2)).expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) -
      (∑ σ : Equiv.Perm (Fin 2), A.expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) =
      (1 - p) ^ (4 * q - 2) := by
  intro p hp G0
  have hMB := avgReward_opportunistic_fin2 hq (fun σ ↦ isOpportunistic_matchBalance _)
  have hSBal := avgReward_opportunistic_fin2 hq (fun σ ↦ isOpportunistic_of_minLoad hA _)
  rw [hMB, hSBal, matchBalance_round0_unbal_zero hq, minLoad_round0_unbal_exact hq hA]
  have hpow : (1 - p) ^ (2 * q - 1) * (1 - p) ^ (2 * q - 1) = (1 - p) ^ (4 * q - 2) := by
    rw [← pow_add]
    congr 1; omega
  linarith

/-- **Lemma 1 (`lem:MP`) — concrete finite counterexample (`b = 2, n = 2, K = 4, p = 1/2`)**:
On random-permutation `G_2^2(4, 1/2)`, `matchBalance` beats every minimum-load `StochasticBalance`
algorithm by `1 / 64 > 0`. -/
theorem lemma_MP_counterexample_finite {A : DetOnlineAlg (Fin 2)}
    (hA : IsMinLoadStochasticBalance A) :
    let hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    let G0 := upperGraph 2 2 4 (1 / 2) hp
    (∑ σ : Equiv.Perm (Fin 2), A.expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) + (1 / 64 : ℝ) =
      (∑ σ : Equiv.Perm (Fin 2),
        (matchBalance (S := Fin 2)).expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) := by
  intro hp G0
  have h := lemma_MP_counterexample_exact (q := 2) le_rfl hA
  have hG : upperGraph 2 2 (2 * 2) ((2 : ℕ) : ℝ)⁻¹
      ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast)⟩ = G0 := by
    ext s r <;> simp [G0]
  dsimp only at h
  rw [hG] at h
  have hval : (1 - ((2 : ℕ) : ℝ)⁻¹) ^ (4 * 2 - 2) = (1 / 64 : ℝ) := by norm_num
  linarith

/-- **Lemma 1 (`lem:MP`) — vanishing-probability counterexample (`p = 1/q → 0`)**:
Even in the vanishing-probability limit `p → 0` (`K * p = b = 2`), the suboptimality gap of every
minimum-load `StochasticBalance` algorithm against `matchBalance` on `G_2^2(2q, 1/q)` converges to
`Real.exp (-4) > 0`. -/
theorem lemma_MP_counterexample_vanishing {A : DetOnlineAlg (Fin 2)}
    (hA : IsMinLoadStochasticBalance A) :
    Tendsto (fun q : ℕ ↦
      let p : ℝ := ((q + 2 : ℕ) : ℝ)⁻¹
      let hp : p ∈ Set.Icc 0 1 :=
        ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
      let G0 := upperGraph 2 2 (2 * (q + 2)) p hp
      (∑ σ : Equiv.Perm (Fin 2), (matchBalance (S := Fin 2)).expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) -
        (∑ σ : Equiv.Perm (Fin 2), A.expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin 2)) : ℝ))
      atTop (𝓝 (Real.exp (-4))) := by
  have heq : (fun q : ℕ ↦
      let p : ℝ := ((q + 2 : ℕ) : ℝ)⁻¹
      let hp : p ∈ Set.Icc 0 1 :=
        ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
      let G0 := upperGraph 2 2 (2 * (q + 2)) p hp
      (∑ σ : Equiv.Perm (Fin 2), (matchBalance (S := Fin 2)).expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) -
        (∑ σ : Equiv.Perm (Fin 2), A.expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)) =
      fun q : ℕ ↦ (1 - ((q + 2 : ℕ) : ℝ)⁻¹) ^ (4 * (q + 2) - 2) := by
    ext q
    exact lemma_MP_counterexample_exact (q := q + 2) (by omega) hA
  rw [heq]
  have h1 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      exact (mul_inv_cancel₀ hn0).symm
    have hlim := tendsto_truncBinomProb_pois hmul 1 0
    have hpois : truncPoisProb 1 1 0 = Real.exp (-1) := by
      rw [truncPoisProb_of_lt _ (by omega : 0 < 1), poisProb_eq]
      simp [Real.exp_neg]
    rw [hpois] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [truncBinomProb_of_lt _ (by omega : 0 < 1), binomProb_eq]
    simp
  have hshift : Tendsto (fun q : ℕ ↦ (1 - ((q + 2 : ℕ) : ℝ)⁻¹) ^ (q + 2))
      atTop (𝓝 (Real.exp (-1))) := h1.comp (tendsto_add_atTop_nat 2)
  have hpow4 : Tendsto (fun q : ℕ ↦ ((1 - ((q + 2 : ℕ) : ℝ)⁻¹) ^ (q + 2)) ^ 4)
      atTop (𝓝 ((Real.exp (-1)) ^ 4)) := hshift.pow 4
  have hden : Tendsto (fun q : ℕ ↦ (1 - ((q + 2 : ℕ) : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun q : ℕ ↦ ((q + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        fun q ↦ by simp [one_div]
    have hsub : Tendsto (fun q : ℕ ↦ 1 - ((q + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    simpa only [one_pow] using hsub.pow 2
  have hdiv : Tendsto (fun q : ℕ ↦
      ((1 - ((q + 2 : ℕ) : ℝ)⁻¹) ^ (q + 2)) ^ 4 / (1 - ((q + 2 : ℕ) : ℝ)⁻¹) ^ 2)
      atTop (𝓝 ((Real.exp (-1)) ^ 4 / 1)) := hpow4.div hden one_ne_zero
  have hexp4 : (Real.exp (-1)) ^ 4 / 1 = Real.exp (-4) := by
    rw [div_one, ← Real.exp_nat_mul]; norm_num
  rw [hexp4] at hdiv
  refine hdiv.congr fun q ↦ ?_
  have hne : 1 - ((q + 2 : ℕ) : ℝ)⁻¹ ≠ 0 := by
    have hlt : ((q + 2 : ℕ) : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < q + 2 by omega)
    linarith
  rw [← pow_mul, mul_comm (q + 2) 4]
  have hsplit : 4 * (q + 2) = (4 * (q + 2) - 2) + 2 := by omega
  conv_lhs => rw [hsplit, pow_add]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]

end Papers.arxiv_2411_16947

