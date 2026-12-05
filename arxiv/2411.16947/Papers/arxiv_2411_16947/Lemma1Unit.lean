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

public import Papers.arxiv_2411_16947.UpperBoundSBal

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 1 (`lem:MP`), Unit-Capacity Case (`b = 1`) (`arXiv:2411.16947`, §2.1)

Lemma 1 (`lem:MP`, `main.tex:321-324`) asserts that `StochasticBalance` is an optimal online
algorithm on the upper-bound graph family $G_n^b$ for all capacities $b \ge 1$, citing Lemma 12 of
Mehta and Panigrahi (2012) (which applies to unit capacity $b = 1$). This module formalizes both
sides of the sharp boundary:

* **True for $b = 1$ (`lemma_MP_unit_capacity`)**: on random-permutation $\sigma(G_n^1(K, p))$,
  `stochasticBalanceMinLoad` (and every opportunistic online algorithm) is optimal among all
  randomized online algorithms, achieving the exact dynamic-programming value `unitOptDP K p n K n`.
* **Strictly false for $b = 2$ (`lemma_MP_counterexample_exact`, `lemma_MP_counterexample_finite`,
  `lemma_MP_counterexample_vanishing`)**: on random-permutation $\sigma(G_2^2(2q, 1/q))$ for every
  $q \ge 2$, the deterministic online algorithm `matchBalance` (assigning to an available neighbor
  with minimum current match count) strictly outperforms **every** minimum-load `StochasticBalance`
  algorithm (under arbitrary, even match-aware tie-breaking), by the exact positive margin
  `(1 - 1 / q) ^ (4 * q - 2)`. For $q = 2$ ($K = 4, p = 1/2$), the gap is `1 / 64 > 0`; in the
  vanishing-probability limit $q \to \infty$, the gap converges to `Real.exp (-4) > 0`.

All downstream results (Lemmas 3–4, Theorem 1, Corollary 1) are unaffected because
`lemma_online_server_bound` and `lemma_online_total_bound` in `UpperBoundSBal.lean` hold directly
for every randomized online algorithm without invoking Lemma 1.
-/

open scoped ENNReal BigOperators Topology
open Filter

public section

namespace Papers.arxiv_2411_16947

open Cslib.Algorithms.Lean.OnlineMatching.AdWords

/-! ### Front-peeling identity for `runSegmentDist` -/

/-- Front-peeling identity for `runSegmentDist`: one step followed by the remaining segment. -/
theorem runSegmentDist_step {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (start : ℕ)
    (h₀ : List (Option S × Bool)) (d : ℕ) (hle : start + (d + 1) ≤ T) :
    runSegmentDist A G start h₀ (d + 1) hle =
      (A.stepPMF G ⟨start, by omega⟩ h₀).bind fun h₁ ↦
        runSegmentDist A G (start + 1) h₁ d (by omega) := by
  induction d with
  | zero =>
    rw [runSegmentDist_succ]
    simp
  | succ d ih =>
    have hprev := ih (by omega)
    calc runSegmentDist A G start h₀ (d + 1 + 1) hle
        = (runSegmentDist A G start h₀ (d + 1) (by omega)).bind fun h ↦
            A.stepPMF G ⟨start + (d + 1), by omega⟩ h := rfl
      _ = ((A.stepPMF G ⟨start, by omega⟩ h₀).bind fun h₁ ↦
            runSegmentDist A G (start + 1) h₁ d (by omega)).bind fun h ↦
            A.stepPMF G ⟨start + (d + 1), by omega⟩ h := by rw [hprev]
      _ = (A.stepPMF G ⟨start, by omega⟩ h₀).bind fun h₁ ↦
            (runSegmentDist A G (start + 1) h₁ d (by omega)).bind fun h ↦
              A.stepPMF G ⟨start + 1 + d, by omega⟩ h := by
          rw [PMF.bind_bind]
          congr 1; ext h₁; congr 1; ext h
          have heq : (⟨start + (d + 1), by omega⟩ : Fin T) = ⟨start + 1 + d, by omega⟩ := by
            ext; dsimp only; omega
          rw [heq]
      _ = (A.stepPMF G ⟨start, by omega⟩ h₀).bind fun h₁ ↦
            runSegmentDist A G (start + 1) h₁ (d + 1) (by omega) := rfl

/-- Every segment distribution `runSegmentDist` has finite support. -/
theorem runSegmentDist_support_finite {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (start : ℕ)
    (h₀ : List (Option S × Bool)) (d : ℕ) (hle : start + d ≤ T) :
    (runSegmentDist A G start h₀ d hle).support.Finite := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [runSegmentDist_succ, PMF.support_bind]
    refine Set.Finite.biUnion (ih (by omega)) fun h _ ↦ ?_
    rw [A.stepPMF_eq_match]
    cases admissibleStep G.cap (G.neighbors ⟨start + d, hle⟩) (matchesOfHist h)
        (A.choose ⟨start + d, hle⟩ h) with
    | none => simp
    | some _ => rw [PMF.support_map]; exact Set.toFinite _

/-- Linearity of expectation over a finite-support `PMF.bind`. -/
theorem tsum_bind_toReal_mul {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (hfin : μ.support.Finite) (hfin_f : ∀ a ∈ μ.support, (f a).support.Finite) (g : β → ℝ) :
    ∑' b, ((μ.bind f) b).toReal * g b =
      ∑' a, (μ a).toReal * ∑' b, (f a b).toReal * g b := by
  have hfin_bind : (μ.bind f).support.Finite := by
    rw [PMF.support_bind]
    exact hfin.biUnion hfin_f
  rw [tsum_eq_sum (s := hfin_bind.toFinset) fun b hb ↦ by
    have h0 : (μ.bind f) b = 0 := by
      by_contra hne
      exact hb (hfin_bind.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0]]
  have hterm (b : β) : ((μ.bind f) b).toReal * g b =
      ∑ a ∈ hfin.toFinset, (μ a).toReal * ((f a b).toReal * g b) := by
    rw [PMF.bind_apply, tsum_eq_sum (s := hfin.toFinset) fun a ha ↦ by
      have h0 : μ a = 0 := by
        by_contra hne
        exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
      simp [h0],
      ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  rw [tsum_eq_sum (s := hfin.toFinset) fun a ha ↦ by
    have h0 : μ a = 0 := by
      by_contra hne
      exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0]]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have ha_supp : a ∈ μ.support := hfin.mem_toFinset.mp ha
  rw [tsum_eq_sum (s := hfin_bind.toFinset) fun b hb ↦ by
    have h0 : f a b = 0 := by
      by_contra hne
      have hmem : b ∈ (μ.bind f).support :=
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨a, ha_supp, (PMF.mem_support_iff _ _).mpr hne⟩
      exact hb (hfin_bind.mem_toFinset.mpr hmem)
    simp [h0]]

/-- Invariant: `runSegmentDist` preserves `matchesOfHist h s ≤ G.cap s`. -/
theorem runSegmentDist_matches_le_cap {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (start : ℕ)
    (h₀ : List (Option S × Bool)) (hcap0 : ∀ s, matchesOfHist h₀ s ≤ G.cap s)
    (d : ℕ) (hle : start + d ≤ T) :
    ∀ h ∈ (runSegmentDist A G start h₀ d hle).support, ∀ s, matchesOfHist h s ≤ G.cap s := by
  induction d with
  | zero =>
    intro h hh s
    simp only [runSegmentDist_zero, PMF.support_pure, Set.mem_singleton_iff] at hh
    subst hh
    exact hcap0 s
  | succ d ih =>
    intro h' hh' s
    simp only [runSegmentDist_succ, PMF.mem_support_bind_iff] at hh'
    rcases hh' with ⟨h, hh, hstep⟩
    have hcap_h := ih (by omega) h hh
    rw [A.stepPMF_eq_match] at hstep
    cases hc : admissibleStep G.cap (G.neighbors ⟨start + d, hle⟩) (matchesOfHist h)
        (A.choose ⟨start + d, hle⟩ h) with
    | none =>
      simp only [hc, PMF.mem_support_pure_iff] at hstep
      subst hstep
      simpa [matchesOfHist_append, matchesOfHist_singleton] using hcap_h s
    | some u =>
      simp only [hc, PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨ok, _, rfl⟩
      have hlt : matchesOfHist h u < G.cap u := (admissibleStep_eq_some_iff.mp hc).2.2
      rw [matchesOfHist_append, matchesOfHist_singleton]
      by_cases hus : u = s
      · subst hus
        cases ok
        · simpa using hcap_h u
        · simp only [and_self, ↓reduceIte]; omega
      · cases ok
        · simpa [hus] using hcap_h s
        · simpa [hus] using hcap_h s

/-! ### Part 1: True `b = 1` case of Lemma 1 (`lem:MP`) -/

/-- Exact Bellman value function for an optimal online algorithm on random-permutation
`G_n^1(K, p)` (`arXiv:2411.16947`, Lemma 1 at `b = 1`): `unitOptDP K p a d u` is the optimal
expected number of remaining matches when `a` active rounds/servers remain, `d` requests remain in
the current round, and `u` of the `a` active servers are currently unmatched. -/
@[expose] noncomputable def unitOptDP (K : ℕ) (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | a + 1, 0, u =>
      if u = 0 then 0
      else (((min u (a + 1) : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          unitOptDP K p a K (min u (a + 1) - 1) +
        (((a + 1 - min u (a + 1) : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          unitOptDP K p a K (min u (a + 1))
  | a + 1, d + 1, u =>
      if u = 0 then 0
      else p * (1 + unitOptDP K p (a + 1) d (u - 1)) +
        (1 - p) * unitOptDP K p (a + 1) d u

theorem unitOptDP_zero_right (K : ℕ) (p : ℝ) (a d : ℕ) : unitOptDP K p a d 0 = 0 := by
  cases a with
  | zero => simp [unitOptDP]
  | succ a => cases d <;> simp [unitOptDP]

theorem unitOptDP_diff_mem_Icc (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∀ a d u, u < a → unitOptDP K p a d (u + 1) - unitOptDP K p a d u ∈ Set.Icc 0 1 := by
  intro a
  induction a with
  | zero => intro d u hu; omega
  | succ a ih =>
    intro d
    induction d with
    | zero =>
      intro u hu
      have hmin1 : min (u + 1) (a + 1) = u + 1 := Nat.min_eq_left hu
      have hmin0 : min u (a + 1) = u := Nat.min_eq_left (Nat.le_of_lt hu)
      have ha_pos : (0 : ℝ) < (a + 1 : ℝ) := by positivity
      cases u with
      | zero =>
        simp only [unitOptDP, Nat.succ_ne_zero, ↓reduceIte, hmin1, Nat.sub_self,
          unitOptDP_zero_right, mul_zero, zero_add, sub_zero, Nat.add_sub_cancel]
        cases a with
        | zero => simp [unitOptDP]
        | succ a' =>
          have hih := ih K 0 (Nat.succ_pos a')
          rw [unitOptDP_zero_right, sub_zero] at hih
          have hfrac_nn : 0 ≤ ((a' + 1 : ℕ) : ℝ) / ((a' + 1 + 1 : ℕ) : ℝ) := by positivity
          have hfrac_le : ((a' + 1 : ℕ) : ℝ) / ((a' + 1 + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; norm_cast; omega
          constructor
          · exact mul_nonneg hfrac_nn hih.1
          · calc ((a' + 1 : ℕ) : ℝ) / ((a' + 1 + 1 : ℕ) : ℝ) * unitOptDP K p (a' + 1) K 1
                ≤ 1 * 1 := mul_le_mul hfrac_le hih.2 hih.1 zero_le_one
              _ = 1 := one_mul 1
      | succ u' =>
        have hu'_lt : u' < a := by omega
        have hih1 := ih K u' hu'_lt
        have hstep : unitOptDP K p (a + 1) 0 (u' + 1 + 1) - unitOptDP K p (a + 1) 0 (u' + 1) =
            ((u' + 1 : ℝ) / (a + 1 : ℝ)) *
              (unitOptDP K p a K (u' + 1) - unitOptDP K p a K u') +
            (((a : ℝ) - (u' + 1 : ℝ)) / (a + 1 : ℝ)) *
              (unitOptDP K p a K (u' + 1 + 1) - unitOptDP K p a K (u' + 1)) := by
          simp only [unitOptDP, Nat.succ_ne_zero, ↓reduceIte, hmin1, hmin0, Nat.add_sub_cancel]
          rw [Nat.cast_sub (by omega : u' + 1 + 1 ≤ a + 1),
            Nat.cast_sub (by omega : u' + 1 ≤ a + 1)]
          push_cast
          ring
        rw [hstep]
        by_cases htop : u' + 1 = a
        · have hzero : (a : ℝ) - ((u' : ℝ) + 1) = 0 := by
            exact_mod_cast (by omega : (a : ℤ) - (u' + 1) = 0)
          rw [hzero, zero_div, zero_mul, add_zero]
          have hf_nn : 0 ≤ ((u' : ℝ) + 1) / ((a : ℝ) + 1) := by positivity
          have hf_le : ((u' : ℝ) + 1) / ((a : ℝ) + 1) ≤ 1 := by
            rw [div_le_one ha_pos]; exact_mod_cast (by omega : u' + 1 ≤ a + 1)
          refine ⟨mul_nonneg hf_nn hih1.1, ?_⟩
          calc ((u' : ℝ) + 1) / ((a : ℝ) + 1) * (unitOptDP K p a K (u' + 1) - unitOptDP K p a K u')
              ≤ 1 * 1 := mul_le_mul hf_le hih1.2 hih1.1 zero_le_one
            _ = 1 := one_mul 1
        · have hu'_lt2 : u' + 1 < a := by omega
          have hih2 := ih K (u' + 1) hu'_lt2
          have h1_nn : 0 ≤ ((u' : ℝ) + 1) / ((a : ℝ) + 1) := by positivity
          have h2_nn : 0 ≤ ((a : ℝ) - ((u' : ℝ) + 1)) / ((a : ℝ) + 1) :=
            div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : u' + 1 ≤ a))) ha_pos.le
          have hsum_le : ((u' : ℝ) + 1) / ((a : ℝ) + 1) +
              ((a : ℝ) - ((u' : ℝ) + 1)) / ((a : ℝ) + 1) ≤ 1 := by
            rw [← add_div, div_le_one ha_pos]; linarith
          constructor
          · exact add_nonneg (mul_nonneg h1_nn hih1.1) (mul_nonneg h2_nn hih2.1)
          · calc ((u' : ℝ) + 1) / ((a : ℝ) + 1) *
                  (unitOptDP K p a K (u' + 1) - unitOptDP K p a K u') +
                ((a : ℝ) - ((u' : ℝ) + 1)) / ((a : ℝ) + 1) *
                  (unitOptDP K p a K (u' + 1 + 1) - unitOptDP K p a K (u' + 1))
              ≤ ((u' : ℝ) + 1) / ((a : ℝ) + 1) * 1 +
                  ((a : ℝ) - ((u' : ℝ) + 1)) / ((a : ℝ) + 1) * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hih1.2 h1_nn)
                  (mul_le_mul_of_nonneg_left hih2.2 h2_nn)
            _ ≤ 1 := by linarith
    | succ d ihd =>
      intro u hu
      have hp0 : 0 ≤ p := hp.1
      have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      cases u with
      | zero =>
        simp only [unitOptDP, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          unitOptDP_zero_right, add_zero, sub_zero, mul_one]
        have hih := ihd 0 hu
        rw [unitOptDP_zero_right, sub_zero] at hih
        constructor
        · exact add_nonneg hp0 (mul_nonneg h1p0 hih.1)
        · nlinarith [hih.1, hih.2]
      | succ u' =>
        have h1 := ihd u' (by omega)
        have h2 := ihd (u' + 1) hu
        have heq : unitOptDP K p (a + 1) (d + 1) (u' + 1 + 1) -
            unitOptDP K p (a + 1) (d + 1) (u' + 1) =
            p * (unitOptDP K p (a + 1) d (u' + 1) - unitOptDP K p (a + 1) d u') +
              (1 - p) * (unitOptDP K p (a + 1) d (u' + 1 + 1) -
                unitOptDP K p (a + 1) d (u' + 1)) := by
          simp only [unitOptDP, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          ring
        rw [heq]
        constructor
        · exact add_nonneg (mul_nonneg hp0 h1.1) (mul_nonneg h1p0 h2.1)
        · nlinarith [h1.1, h1.2, h2.1, h2.2]

private theorem unitOptDP_skip_le (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a d u : ℕ)
    (hu : u ≤ a + 1) :
    unitOptDP K p (a + 1) d u ≤ unitOptDP K p (a + 1) (d + 1) u := by
  cases u with
  | zero => simp [unitOptDP_zero_right]
  | succ u' =>
    have hdiff := (unitOptDP_diff_mem_Icc K hp (a + 1) d u' (by omega)).2
    simp only [unitOptDP, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hp0 : 0 ≤ p := hp.1
    nlinarith

private def permCoset {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ ∀ k : Fin n, k.1 < i → σ k = σ₀ k

private def activeServers {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s ↦ i ≤ (σ₀.symm s).1

private theorem mem_activeServers_iff {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (i : ℕ) (s : Fin n) :
    s ∈ activeServers σ₀ i ↔ i ≤ (σ₀.symm s).1 := by
  simp [activeServers]

private theorem permInstance_upperGraph_neighbors_of_coset {n b K : ℕ} (_hK : 0 < K)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (σ₀ σ : Equiv.Perm (Fin n)) (i : ℕ)
    (hσ : σ ∈ permCoset σ₀ i) (r : Fin (n * K)) (hr : r.1 / K ≤ i) :
    (permInstance σ (upperGraph n b K p hp)).neighbors r = activeServers σ₀ (r.1 / K) := by
  have hagree : ∀ k : Fin n, k.1 < i → σ k = σ₀ k := (Finset.mem_filter.mp hσ).2
  ext s
  simp only [permInstance_neighbors, upperGraph_neighbors, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, activeServers]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_contra hlt
    push Not at hlt
    have hk_lt : (σ₀.symm (σ k)).1 < i := lt_of_lt_of_le hlt hr
    have h1 := hagree (σ₀.symm (σ k)) hk_lt
    rw [σ₀.apply_symm_apply] at h1
    have h2 : σ₀.symm (σ k) = k := σ.injective h1
    rw [h2] at hlt
    omega
  · intro hs
    refine ⟨σ.symm s, ?_, σ.apply_symm_apply s⟩
    by_contra hlt
    push Not at hlt
    have hk_lt : (σ.symm s).1 < i := lt_of_lt_of_le hlt hr
    have h1 := hagree (σ.symm s) hk_lt
    rw [σ.apply_symm_apply] at h1
    have h2 : σ.symm s = σ₀.symm s := σ₀.injective (by rw [h1.symm, σ₀.apply_symm_apply])
    rw [h2] at hlt
    omega

private theorem permCoset_partition {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    permCoset σ₀ i =
      (activeServers σ₀ i).biUnion fun v ↦
        permCoset (Equiv.swap (σ₀ ⟨i, hi⟩) v * σ₀) (i + 1) := by
  ext σ
  simp only [permCoset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    activeServers]
  constructor
  · intro hσ
    let v := σ ⟨i, hi⟩
    have hv_ge : i ≤ (σ₀.symm v).1 := by
      by_contra hlt
      push Not at hlt
      have h1 := hσ (σ₀.symm v) hlt
      rw [σ₀.apply_symm_apply] at h1
      have h2 : σ₀.symm v = ⟨i, hi⟩ := σ.injective h1
      rw [h2] at hlt
      exact lt_irrefl i hlt
    refine ⟨v, hv_ge, fun k hk ↦ ?_⟩
    by_cases hki : k.1 < i
    · have h1 := hσ k hki
      have hne1 : σ₀ k ≠ σ₀ ⟨i, hi⟩ := fun h ↦ by
        have := σ₀.injective h
        have := congrArg Fin.val this
        dsimp at this; omega
      have hne2 : σ₀ k ≠ v := fun h ↦ by
        have : k = σ₀.symm v := σ₀.injective (by rw [h, σ₀.apply_symm_apply])
        rw [← this] at hv_ge; omega
      simp [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · have hkeq : k = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
      subst hkeq
      simp [Equiv.Perm.mul_apply, v]
  · rintro ⟨v, hv_ge, hσ⟩ k hk
    have h1 := hσ k (Nat.lt_succ_of_lt hk)
    have hne1 : σ₀ k ≠ σ₀ ⟨i, hi⟩ := fun h ↦ by
      have := σ₀.injective h
      have := congrArg Fin.val this
      dsimp at this; omega
    have hne2 : σ₀ k ≠ v := fun h ↦ by
      have : k = σ₀.symm v := σ₀.injective (by rw [h, σ₀.apply_symm_apply])
      rw [← this] at hv_ge; omega
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using h1

private theorem permCoset_card_swap {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n)
    {v : Fin n} (_hv : v ∈ activeServers σ₀ i) :
    (permCoset (Equiv.swap (σ₀ ⟨i, hi⟩) v * σ₀) (i + 1)).card =
      (permCoset σ₀ (i + 1)).card := by
  let τ := Equiv.swap (σ₀ ⟨i, hi⟩) v
  refine Finset.card_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_)
    (fun σ hσ ↦ ?_)
  · simp only [permCoset, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro k hk
    have := hσ k hk
    simp only [Equiv.Perm.mul_apply] at this ⊢
    rw [this]
    exact Equiv.swap_apply_self _ _ _
  · exact mul_left_cancel h
  · refine ⟨τ * σ, ?_, by simp [τ, ← mul_assoc]⟩
    simp only [permCoset, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro k hk
    have := hσ k hk
    simp only [Equiv.Perm.mul_apply] at this ⊢
    rw [this]

private theorem activeServers_swap_succ {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n)
    {v : Fin n} (hv : v ∈ activeServers σ₀ i) :
    activeServers (Equiv.swap (σ₀ ⟨i, hi⟩) v * σ₀) (i + 1) = (activeServers σ₀ i).erase v := by
  have hv_ge : i ≤ (σ₀.symm v).1 := (mem_activeServers_iff σ₀ i v).mp hv
  let τ := Equiv.swap (σ₀ ⟨i, hi⟩) v
  ext s
  simp only [activeServers, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsymm : (τ * σ₀).symm s = σ₀.symm (τ s) := by
    change (σ₀.symm * τ.symm) s = _
    simp [Equiv.Perm.mul_apply, τ]
  rw [hsymm]
  by_cases hsv : s = v
  · subst hsv
    have : τ s = σ₀ ⟨i, hi⟩ := Equiv.swap_apply_right _ _
    simp [this]
  · by_cases hsi : s = σ₀ ⟨i, hi⟩
    · subst hsi
      have : τ (σ₀ ⟨i, hi⟩) = v := Equiv.swap_apply_left _ _
      rw [this]
      have hv_gt : i < (σ₀.symm v).1 := by
        by_contra hle
        have heq : σ₀.symm v = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
        have hveq : σ₀ ⟨i, hi⟩ = v := by simpa [heq] using σ₀.apply_symm_apply v
        exact hsv hveq
      simp [hsv, hv_gt]
    · have : τ s = s := Equiv.swap_apply_of_ne_of_ne hsi hsv
      rw [this]
      have hne_i : (σ₀.symm s).1 ≠ i := fun h ↦ by
        have heq : σ₀.symm s = ⟨i, hi⟩ := Fin.ext h
        exact hsi (by simpa [heq] using (σ₀.apply_symm_apply s).symm)
      constructor
      · intro h; exact ⟨hsv, by omega⟩
      · rintro ⟨_, h⟩; omega

private theorem activeServers_card {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) {i : ℕ} (_hi : i ≤ n) :
    (activeServers σ₀ i).card = n - i := by
  have hbij : (activeServers σ₀ i).card =
      (Finset.univ.filter fun k : Fin n ↦ i ≤ k.1).card := by
    refine Finset.card_bij (fun s _ ↦ σ₀.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ σ₀.symm.injective h) (fun k hk ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_activeServers_iff σ₀ i s).mp hs⟩
    · refine ⟨σ₀ k, ?_, σ₀.symm_apply_apply k⟩
      rw [mem_activeServers_iff, σ₀.symm_apply_apply]
      exact (Finset.mem_filter.mp hk).2
  rw [hbij]
  have h2 : (Finset.univ.filter fun k : Fin n ↦ i ≤ k.1).card = (Finset.Ico i n).card := by
    refine Finset.card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩
    · have ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
      exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [h2, Nat.card_Ico]

private theorem step_le_total {n a K d : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    (n - a) * K + (K - d) ≤ n * K := by
  have h1 : (n - a) * K + (K - d) ≤ (n - a) * K + K := Nat.add_le_add_left (Nat.sub_le K d) _
  have h2 : (n - a) * K + K = (n - a + 1) * K := by ring
  have h3 : (n - a + 1) * K ≤ n * K := Nat.mul_le_mul_right K (by omega)
  omega

private theorem unit_future_dp_bound {n K : ℕ} (_hn : 0 < n) (hK : 0 < K)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (A : DetOnlineAlg (Fin n)) :
    let G0 := upperGraph n 1 K p hp
    ∀ (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) (d : ℕ) (_hd : d ≤ K)
      (σ₀ : Equiv.Perm (Fin n)) (h : List (Option (Fin n) × Bool)),
      h.length = (n - a) * K + (K - d) →
      (∀ s, matchesOfHist h s ≤ 1) →
      let i := n - a
      let t := i * K + (K - d)
      let u := ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).card
      let avgFut : ℝ :=
        (∑ σ ∈ permCoset σ₀ i,
          ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
            t h (n * K - t)
              (by
                have := step_le_total (K := K) (d := d) ha han
                dsimp only [i, t]; omega) h').toReal *
            ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
              (∑ s : Fin n, (matchesOfHist h s : ℝ)))) /
        ((permCoset σ₀ i).card : ℝ)
      avgFut ≤ unitOptDP K p a d u ∧
        ((∀ σ, IsOpportunistic (A.toOffline (permInstance σ G0)) (permInstance σ G0)) →
          avgFut = unitOptDP K p a d u) := by
  intro G0 a
  induction a with
  | zero => intro ha; omega
  | succ a' ih_a =>
    intro _ han d
    induction d with
    | zero =>
      intro _ σ₀ h hlen hcap
      dsimp only
      set i := n - (a' + 1)
      have hi_lt : i < n := by omega
      have ht_eq : i * K + (K - 0) = (i + 1) * K := by rw [Nat.sub_zero]; ring
      have hpos_card : (0 : ℝ) < ((permCoset σ₀ i).card : ℝ) := by
        have hmem : σ₀ ∈ permCoset σ₀ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ₀, hmem⟩)
      cases a' with
      | zero =>
        have ht_full : i * K + (K - 0) = n * K := by
          have : i + 1 = n := by omega
          rw [ht_eq, this]
        have hzero_rem : n * K - (i * K + (K - 0)) = 0 := by omega
        have havg0 : (∑ σ ∈ permCoset σ₀ i,
            ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
              (i * K + (K - 0)) h (n * K - (i * K + (K - 0))) (by omega) h').toReal *
              ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                (∑ s : Fin n, (matchesOfHist h s : ℝ)))) /
          ((permCoset σ₀ i).card : ℝ) = 0 := by
          have hsum0 : ∑ σ ∈ permCoset σ₀ i,
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (i * K + (K - 0)) h (n * K - (i * K + (K - 0))) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist h s : ℝ))) = 0 := by
            refine Finset.sum_eq_zero fun σ _ ↦ ?_
            have hdist : runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (i * K + (K - 0)) h (n * K - (i * K + (K - 0))) (by omega) = PMF.pure h := by
              generalize_proofs hp1
              revert hp1
              rw [hzero_rem]
              intro _
              rfl
            rw [hdist]
            rw [tsum_eq_single h (fun h' hne ↦ by simp [PMF.pure_apply, hne])]
            simp
          rw [hsum0, zero_div]
        have hdp0 : unitOptDP K p 1 0
            ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).card = 0 := by
          simp [unitOptDP]
        rw [havg0, hdp0]
        exact ⟨le_rfl, fun _ ↦ rfl⟩
      | succ a'' =>
        -- Partition `permCoset σ₀ i` into `a'' + 2` equal-sized sub-cosets by `v = σ ⟨i, hi_lt⟩`.
        have hni : n - (a'' + 1) = i + 1 := by omega
        have hlen' : h.length = (n - (a'' + 1)) * K + (K - K) := by
          rw [hni, Nat.sub_self, add_zero, ← ht_eq]; exact hlen
        have hdisj : Set.PairwiseDisjoint (↑(activeServers σ₀ i) : Set (Fin n))
            (fun v ↦ permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1)) := by
          intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro σ h1 h2
          have e1 := (Finset.mem_filter.mp h1).2 ⟨i, hi_lt⟩ (Nat.lt_succ_self i)
          have e2 := (Finset.mem_filter.mp h2).2 ⟨i, hi_lt⟩ (Nat.lt_succ_self i)
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at e1 e2
          exact hne (e1.symm.trans e2)
        have hcard_eq : (permCoset σ₀ i).card =
            (a'' + 2) * (permCoset σ₀ (i + 1)).card := by
          rw [permCoset_partition σ₀ hi_lt, Finset.card_biUnion hdisj]
          have hcongr : ∑ v ∈ activeServers σ₀ i,
              (permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1)).card =
              ∑ _v ∈ activeServers σ₀ i, (permCoset σ₀ (i + 1)).card :=
            Finset.sum_congr rfl fun v hv ↦ permCoset_card_swap σ₀ hi_lt hv
          rw [hcongr, Finset.sum_const, activeServers_card σ₀ (Nat.le_of_lt hi_lt), smul_eq_mul]
          congr 1; omega
        have hsub_pos : (0 : ℝ) < ((permCoset σ₀ (i + 1)).card : ℝ) := by
          have hmem : σ₀ ∈ permCoset σ₀ (i + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ₀, hmem⟩)
        set u := ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).card
        have hu_le : u ≤ a'' + 2 := by
          calc u ≤ (activeServers σ₀ i).card := Finset.card_filter_le _ _
            _ = n - i := activeServers_card σ₀ (Nat.le_of_lt hi_lt)
            _ = a'' + 2 := by omega
        -- Rewrite the coset sum via the partition and apply `ih_a` to each sub-coset `v`.
        have ht_le_nK : i * K + (K - 0) ≤ n * K :=
          step_le_total (by omega : 1 ≤ a'' + 2) han
        let futOf : Equiv.Perm (Fin n) → ℝ := fun σ ↦
          ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
            (i * K + (K - 0)) h (n * K - (i * K + (K - 0))) (by omega) h').toReal *
            ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
              (∑ s : Fin n, (matchesOfHist h s : ℝ)))
        have havg_split : (∑ σ ∈ permCoset σ₀ i, futOf σ) / ((permCoset σ₀ i).card : ℝ) =
            (∑ v ∈ activeServers σ₀ i,
              (∑ σ ∈ permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1), futOf σ) /
                ((permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1)).card : ℝ)) /
              ((a'' + 2 : ℕ) : ℝ) := by
          rw [permCoset_partition σ₀ hi_lt, Finset.sum_biUnion hdisj,
            ← permCoset_partition σ₀ hi_lt, hcard_eq, Nat.cast_mul]
          have hdiv_eq : ∑ v ∈ activeServers σ₀ i,
                (∑ σ ∈ permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1), futOf σ) /
                  ((permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1)).card : ℝ) =
              (∑ v ∈ activeServers σ₀ i,
                ∑ σ ∈ permCoset (Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀) (i + 1), futOf σ) /
                ((permCoset σ₀ (i + 1)).card : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [permCoset_card_swap σ₀ hi_lt hv]
          rw [hdiv_eq, div_div, mul_comm]
        have hih_v (v : Fin n) (hv : v ∈ activeServers σ₀ i) :
            let σ_v := Equiv.swap (σ₀ ⟨i, hi_lt⟩) v * σ₀
            let u_v := if matchesOfHist h v = 0 then u - 1 else u
            (∑ σ ∈ permCoset σ_v (i + 1), futOf σ) / ((permCoset σ_v (i + 1)).card : ℝ) ≤
              unitOptDP K p (a'' + 1) K u_v ∧
            ((∀ σ, IsOpportunistic (A.toOffline (permInstance σ G0)) (permInstance σ G0)) →
              (∑ σ ∈ permCoset σ_v (i + 1), futOf σ) / ((permCoset σ_v (i + 1)).card : ℝ) =
                unitOptDP K p (a'' + 1) K u_v) := by
          intro σ_v u_v
          have hu_v_eq : ((activeServers σ_v (i + 1)).filter fun s ↦ matchesOfHist h s = 0).card =
              u_v := by
            rw [activeServers_swap_succ σ₀ hi_lt hv]
            have hfilt : ((activeServers σ₀ i).erase v).filter (fun s ↦ matchesOfHist h s = 0) =
                ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).erase v := by
              ext s; simp [and_comm, and_left_comm]
            rw [hfilt]
            by_cases hmv : matchesOfHist h v = 0
            · simp only [u_v, hmv, ↓reduceIte]
              exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, hmv⟩)
            · simp only [u_v, hmv, ↓reduceIte]
              rw [Finset.erase_eq_of_notMem (by simp [hmv])]
          have hspec := ih_a (by omega) (by omega) K le_rfl σ_v h hlen' hcap
          have ht_same : (n - (a'' + 1)) * K + (K - K) = i * K + (K - 0) := by
            rw [hni, Nat.sub_self, add_zero, ht_eq]
          have ht_le' : (n - (a'' + 1)) * K + (K - K) ≤ n * K :=
            step_le_total (by omega : 1 ≤ a'' + 1) (by omega)
          have hcast_eq : (∑ σ ∈ permCoset σ_v (n - (a'' + 1)),
                ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                  ((n - (a'' + 1)) * K + (K - K)) h
                  (n * K - ((n - (a'' + 1)) * K + (K - K))) (by omega) h').toReal *
                  ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                    (∑ s : Fin n, (matchesOfHist h s : ℝ)))) /
              ((permCoset σ_v (n - (a'' + 1))).card : ℝ) =
            (∑ σ ∈ permCoset σ_v (i + 1), futOf σ) / ((permCoset σ_v (i + 1)).card : ℝ) := by
            congr 1
            · refine Finset.sum_congr (by rw [hni]) fun σ _ ↦ ?_
              dsimp only [futOf]
              refine tsum_congr fun h' ↦ ?_
              congr 2
              generalize_proofs hp1 hp2
              revert hp1 hp2
              rw [ht_same]
              intro _ _; rfl
            · rw [hni]
          dsimp only at hspec
          rw [hcast_eq, hni, hu_v_eq] at hspec
          exact hspec
        have hsum_dp : (∑ v ∈ activeServers σ₀ i,
              unitOptDP K p (a'' + 1) K (if matchesOfHist h v = 0 then u - 1 else u)) /
            ((a'' + 2 : ℕ) : ℝ) = unitOptDP K p (a'' + 2) 0 u := by
          have hpart : ∑ v ∈ activeServers σ₀ i,
                unitOptDP K p (a'' + 1) K (if matchesOfHist h v = 0 then u - 1 else u) =
              (u : ℝ) * unitOptDP K p (a'' + 1) K (u - 1) +
                (((a'' + 2 - u : ℕ) : ℝ)) * unitOptDP K p (a'' + 1) K u := by
            rw [← Finset.sum_filter_add_sum_filter_not (activeServers σ₀ i)
              (fun v ↦ matchesOfHist h v = 0)]
            have h1 : ∑ v ∈ (activeServers σ₀ i).filter (fun v ↦ matchesOfHist h v = 0),
                  unitOptDP K p (a'' + 1) K (if matchesOfHist h v = 0 then u - 1 else u) =
                (u : ℝ) * unitOptDP K p (a'' + 1) K (u - 1) := by
              have hc : ∑ v ∈ (activeServers σ₀ i).filter (fun v ↦ matchesOfHist h v = 0),
                    unitOptDP K p (a'' + 1) K (if matchesOfHist h v = 0 then u - 1 else u) =
                  ∑ _v ∈ (activeServers σ₀ i).filter (fun v ↦ matchesOfHist h v = 0),
                    unitOptDP K p (a'' + 1) K (u - 1) :=
                Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
              rw [hc, Finset.sum_const, nsmul_eq_mul]
            have h2 : ∑ v ∈ (activeServers σ₀ i).filter (fun v ↦ ¬ matchesOfHist h v = 0),
                  unitOptDP K p (a'' + 1) K (if matchesOfHist h v = 0 then u - 1 else u) =
                ((a'' + 2 - u : ℕ) : ℝ) * unitOptDP K p (a'' + 1) K u := by
              have hc : ∑ v ∈ (activeServers σ₀ i).filter (fun v ↦ ¬ matchesOfHist h v = 0),
                    unitOptDP K p (a'' + 1) K (if matchesOfHist h v = 0 then u - 1 else u) =
                  ∑ _v ∈ (activeServers σ₀ i).filter (fun v ↦ ¬ matchesOfHist h v = 0),
                    unitOptDP K p (a'' + 1) K u :=
                Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
              rw [hc, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have htot := Finset.card_filter_add_card_filter_not (s := activeServers σ₀ i)
                (p := fun v ↦ matchesOfHist h v = 0)
              have hcard_act : (activeServers σ₀ i).card = a'' + 2 := by
                rw [activeServers_card σ₀ (Nat.le_of_lt hi_lt)]; omega
              have hcard_not : ((activeServers σ₀ i).filter fun v ↦ ¬ matchesOfHist h v = 0).card =
                  a'' + 2 - u := by omega
              rw [hcard_not]
            rw [h1, h2]
          rw [hpart]
          by_cases hu0 : u = 0
          · rw [hu0]
            simp [unitOptDP_zero_right]
          · simp only [unitOptDP, hu0, ↓reduceIte, Nat.min_eq_left hu_le]
            have hden : ((a'' + 2 : ℕ) : ℝ) = ((a'' + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hden, add_div, mul_div_assoc, mul_div_assoc]
            ring
        have hden_pos : (0 : ℝ) < ((a'' + 2 : ℕ) : ℝ) := by positivity
        change (∑ σ ∈ permCoset σ₀ i, futOf σ) / ((permCoset σ₀ i).card : ℝ) ≤
            unitOptDP K p (a'' + 2) 0 u ∧ _
        rw [havg_split, ← hsum_dp]
        refine ⟨div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun v hv ↦ (hih_v v hv).1) hden_pos.le, fun hOpp ↦ ?_⟩
        congr 1
        exact Finset.sum_congr rfl fun v hv ↦ (hih_v v hv).2 hOpp
    | succ d ih_d =>
      intro hd σ₀ h hlen hcap
      dsimp only
      set i := n - (a' + 1)
      have hi_lt : i < n := by omega
      set t := i * K + (K - (d + 1))
      have ht_succ : t + 1 = i * K + (K - d) := by omega
      have ht_lt : t < n * K := by
        have h1 : t < (i + 1) * K := by
          have : (i + 1) * K = i * K + K := by ring
          omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right K (by omega))
      let r : Fin (n * K) := ⟨t, ht_lt⟩
      have hr_div : r.1 / K = i := by
        have hdiv : (i * K + (K - (d + 1))) / K = i + (K - (d + 1)) / K := by
          rw [mul_comm, Nat.mul_add_div hK]
        rw [show r.1 = i * K + (K - (d + 1)) from rfl, hdiv, Nat.div_eq_of_lt (by omega), add_zero]
      -- All `σ ∈ permCoset σ₀ i` share the exact same `enrichHist`, `neighbors r`, and `stepPMF`!
      have hN_agree (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ permCoset σ₀ i) (r' : Fin (n * K))
          (hr' : r'.1 ≤ t) :
          (permInstance σ G0).neighbors r' = (permInstance σ₀ G0).neighbors r' := by
        have hle_i : r'.1 / K ≤ i := by
          have : r'.1 / K ≤ t / K := Nat.div_le_div_right hr'
          exact le_trans this (le_of_eq hr_div)
        rw [permInstance_upperGraph_neighbors_of_coset hK hp σ₀ σ i hσ r' hle_i,
          permInstance_upperGraph_neighbors_of_coset hK hp σ₀ σ₀ i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩) r' hle_i]
      have hstep_agree (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ permCoset σ₀ i) :
          (A.toOffline (permInstance σ G0)).stepPMF (permInstance σ G0) r h =
            (A.toOffline (permInstance σ₀ G0)).stepPMF (permInstance σ₀ G0) r h := by
        have henrich : DetOnlineAlg.enrichHist (permInstance σ G0) h =
            DetOnlineAlg.enrichHist (permInstance σ₀ G0) h :=
          DetOnlineAlg.enrichHist_congr_prefix (permInstance σ G0) (permInstance σ₀ G0) h
            (by omega) (by omega)
            (fun m h₁ _ hm ↦ hN_agree σ hσ ⟨m, h₁⟩ (Nat.le_of_lt (by simpa [hlen] using hm)))
            (fun _ _ _ _ _ ↦ rfl)
        have hNr : (permInstance σ G0).neighbors r = (permInstance σ₀ G0).neighbors r :=
          hN_agree σ hσ r le_rfl
        rw [DetOfflineAlg.stepPMF_eq_match, DetOfflineAlg.stepPMF_eq_match]
        simp only [DetOnlineAlg.toOffline_choose, henrich, hNr]
        rfl
      have hNr0 : (permInstance σ₀ G0).neighbors r = activeServers σ₀ i := by
        rw [permInstance_upperGraph_neighbors_of_coset hK hp σ₀ σ₀ i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩) r (le_of_eq hr_div), hr_div]
      set u := ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).card
      have hu_le : u ≤ a' + 1 := by
        calc u ≤ (activeServers σ₀ i).card := Finset.card_filter_le _ _
          _ = n - i := activeServers_card σ₀ (Nat.le_of_lt hi_lt)
          _ = a' + 1 := by omega
      -- Peel off step `r` from `runSegmentDist` for every `σ ∈ permCoset σ₀ i`.
      have hpeel (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ permCoset σ₀ i) :
          ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
            t h (n * K - t) (by omega) h').toReal *
            ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
              (∑ s : Fin n, (matchesOfHist h s : ℝ))) =
          ∑' h₁, ((A.toOffline (permInstance σ₀ G0)).stepPMF (permInstance σ₀ G0) r h h₁).toReal *
            (((∑ s : Fin n, (matchesOfHist h₁ s : ℝ)) -
                (∑ s : Fin n, (matchesOfHist h s : ℝ))) +
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (t + 1) h₁ (n * K - (t + 1)) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist h₁ s : ℝ)))) := by
        have hrem : n * K - t = (n * K - (t + 1)) + 1 := by omega
        have hdist : runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
            t h (n * K - t) (by omega) =
          ((A.toOffline (permInstance σ₀ G0)).stepPMF (permInstance σ₀ G0) r h).bind fun h₁ ↦
            runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
              (t + 1) h₁ (n * K - (t + 1)) (by omega) := by
          have h1 := runSegmentDist_step (A.toOffline (permInstance σ G0)) (permInstance σ G0)
            t h (n * K - (t + 1)) (by omega)
          rw [hstep_agree σ hσ] at h1
          generalize_proofs hp1
          revert hp1
          rw [hrem]
          intro _
          exact h1
        rw [hdist]
        have hfin_step : ((A.toOffline (permInstance σ₀ G0)).stepPMF
            (permInstance σ₀ G0) r h).support.Finite := by
          rw [DetOfflineAlg.stepPMF_eq_match]
          cases admissibleStep (permInstance σ₀ G0).cap ((permInstance σ₀ G0).neighbors r)
              (matchesOfHist h) ((A.toOffline (permInstance σ₀ G0)).choose r h) with
          | none => simp
          | some _ => rw [PMF.support_map]; exact Set.toFinite _
        rw [tsum_bind_toReal_mul _ _ hfin_step
          (fun h₁ _ ↦ runSegmentDist_support_finite _ _ _ _ _ _)]
        refine tsum_congr fun h₁ ↦ ?_
        congr 1
        set ν := runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
          (t + 1) h₁ (n * K - (t + 1)) (by omega)
        have hfin_ν : ν.support.Finite := runSegmentDist_support_finite _ _ _ _ _ _
        have htsum1 : ∑' h', (ν h').toReal = 1 := by
          rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe,
            ENNReal.toReal_one]
        have hrew (h' : List (Option (Fin n) × Bool)) :
            (ν h').toReal * ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
              (∑ s : Fin n, (matchesOfHist h s : ℝ))) =
            (ν h').toReal * ((∑ s : Fin n, (matchesOfHist h₁ s : ℝ)) -
              (∑ s : Fin n, (matchesOfHist h s : ℝ))) +
            (ν h').toReal * ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
              (∑ s : Fin n, (matchesOfHist h₁ s : ℝ))) := by ring
        simp_rw [hrew]
        have hsumm (g : List (Option (Fin n) × Bool) → ℝ) :
            Summable fun h' ↦ (ν h').toReal * g h' := by
          refine summable_of_ne_finset_zero (s := hfin_ν.toFinset) fun h' hh' ↦ ?_
          have h0 : ν h' = 0 := by
            by_contra hne
            exact hh' (hfin_ν.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
          simp [h0]
        rw [Summable.tsum_add (hsumm _) (hsumm _), tsum_mul_right, htsum1, one_mul]
      have hpos_card : (0 : ℝ) < ((permCoset σ₀ i).card : ℝ) := by
        have hmem : σ₀ ∈ permCoset σ₀ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ₀, hmem⟩)
      -- Split on the deterministic choice `admissibleStep` at step `r`.
      cases hadm : admissibleStep (permInstance σ₀ G0).cap ((permInstance σ₀ G0).neighbors r)
          (matchesOfHist h) ((A.toOffline (permInstance σ₀ G0)).choose r h) with
      | none =>
        let h₁ := h ++ [(none, false)]
        have hstep_pure : (A.toOffline (permInstance σ₀ G0)).stepPMF (permInstance σ₀ G0) r h =
            PMF.pure h₁ :=
          (A.toOffline (permInstance σ₀ G0)).stepPMF_eq_pure_of_none (permInstance σ₀ G0) r h hadm
        have hm1 (s : Fin n) : matchesOfHist h₁ s = matchesOfHist h s := by
          simp [h₁, matchesOfHist_append, matchesOfHist_singleton]
        have havg_eq : (∑ σ ∈ permCoset σ₀ i,
            ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
              t h (n * K - t) (by omega) h').toReal *
              ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                (∑ s : Fin n, (matchesOfHist h s : ℝ)))) / ((permCoset σ₀ i).card : ℝ) =
            (∑ σ ∈ permCoset σ₀ i,
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (i * K + (K - d)) h₁ (n * K - (i * K + (K - d))) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist h₁ s : ℝ)))) / ((permCoset σ₀ i).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [hpeel σ hσ, hstep_pure,
            tsum_eq_single h₁ (fun x hx ↦ by simp [PMF.pure_apply, hx])]
          simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hm1, sub_self, zero_add]
          refine tsum_congr fun h' ↦ ?_
          congr 2
          generalize_proofs hp1 hp2
          revert hp1 hp2
          rw [ht_succ]
          intro _ _; rfl
        have hlen1 : h₁.length = (n - (a' + 1)) * K + (K - d) := by
          simp [h₁, hlen]; omega
        have hih := ih_d (Nat.le_of_succ_le hd) σ₀ h₁ hlen1 (fun s ↦ by rw [hm1]; exact hcap s)
        have hu1 : ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h₁ s = 0).card = u := by
          simp_rw [hm1]; rfl
        dsimp only at hih
        rw [hu1] at hih
        change (∑ σ ∈ permCoset σ₀ i, _) / _ ≤ unitOptDP K p (a' + 1) (d + 1) u ∧ _
        rw [havg_eq]
        refine ⟨le_trans hih.1 (unitOptDP_skip_le K hp a' d u hu_le), fun hOpp ↦ ?_⟩
        by_cases hu0 : u = 0
        · rw [hih.2 hOpp, hu0, unitOptDP_zero_right, unitOptDP_zero_right]
        · exfalso
          have hne : ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero hu0)
          rcases hne with ⟨s₀, hs₀⟩
          have hs₀' := Finset.mem_filter.mp hs₀
          have hex : ∃ s ∈ (permInstance σ₀ G0).neighbors r,
              matchesOfHist h s < (permInstance σ₀ G0).cap s :=
            ⟨s₀, hNr0.symm ▸ hs₀'.1, by rw [hs₀'.2]; exact Nat.zero_lt_one⟩
          obtain ⟨s₁, hs₁⟩ := hOpp σ₀ r h hex
          rw [hadm] at hs₁
          cases hs₁
      | some s₀ =>
        have hs₀_spec := admissibleStep_eq_some_iff.mp hadm
        have hs₀_act : s₀ ∈ activeServers σ₀ i := hNr0 ▸ hs₀_spec.2.1
        have hs₀_zero : matchesOfHist h s₀ = 0 := by
          have : (permInstance σ₀ G0).cap s₀ = 1 := rfl
          omega
        have hu_pos : 1 ≤ u :=
          Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨hs₀_act, hs₀_zero⟩⟩
        let hT := h ++ [(some s₀, true)]
        let hF := h ++ [(some s₀, false)]
        have hstep_map : (A.toOffline (permInstance σ₀ G0)).stepPMF (permInstance σ₀ G0) r h =
            (bernoulliReal p hp).map (fun ok ↦ h ++ [(some s₀, ok)]) :=
          (A.toOffline (permInstance σ₀ G0)).stepPMF_eq_map_of_some (permInstance σ₀ G0) r h hadm
        have hmF (s : Fin n) : matchesOfHist hF s = matchesOfHist h s := by
          simp [hF, matchesOfHist_append, matchesOfHist_singleton]
        have hmT (s : Fin n) :
            matchesOfHist hT s = matchesOfHist h s + (if s = s₀ then 1 else 0) := by
          simp only [hT, matchesOfHist_append, matchesOfHist_singleton]
          by_cases hs : s = s₀
          · subst hs; simp
          · simp [hs, Ne.symm hs]
        have hsumT : (∑ s : Fin n, (matchesOfHist hT s : ℝ)) -
            (∑ s : Fin n, (matchesOfHist h s : ℝ)) = 1 := by
          simp_rw [hmT, Nat.cast_add, Finset.sum_add_distrib]
          simp
        have hsumF : (∑ s : Fin n, (matchesOfHist hF s : ℝ)) -
            (∑ s : Fin n, (matchesOfHist h s : ℝ)) = 0 := by
          simp [hmF]
        have hlenT : hT.length = (n - (a' + 1)) * K + (K - d) := by simp [hT, hlen]; omega
        have hlenF : hF.length = (n - (a' + 1)) * K + (K - d) := by simp [hF, hlen]; omega
        have hcapT (s : Fin n) : matchesOfHist hT s ≤ 1 := by
          rw [hmT]
          by_cases hs : s = s₀
          · subst hs; simp [hs₀_zero]
          · simp [hs, hcap s]
        have hcapF (s : Fin n) : matchesOfHist hF s ≤ 1 := by rw [hmF]; exact hcap s
        have huT : ((activeServers σ₀ i).filter fun s ↦ matchesOfHist hT s = 0).card = u - 1 := by
          have hfilt : (activeServers σ₀ i).filter (fun s ↦ matchesOfHist hT s = 0) =
              ((activeServers σ₀ i).filter fun s ↦ matchesOfHist h s = 0).erase s₀ := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_erase, hmT]
            by_cases hs : s = s₀
            · subst hs; simp
            · simp [hs, and_comm]
          rw [hfilt]
          exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs₀_act, hs₀_zero⟩)
        have huF : ((activeServers σ₀ i).filter fun s ↦ matchesOfHist hF s = 0).card = u := by
          simp_rw [hmF]; rfl
        have hihT := ih_d (Nat.le_of_succ_le hd) σ₀ hT hlenT hcapT
        have hihF := ih_d (Nat.le_of_succ_le hd) σ₀ hF hlenF hcapF
        dsimp only at hihT hihF
        rw [huT] at hihT
        rw [huF] at hihF
        -- Express the coset average as `p * (1 + avgFut(hT)) + (1 - p) * avgFut(hF)`.
        have havg_split :
            (∑ σ ∈ permCoset σ₀ i,
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                t h (n * K - t) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist h s : ℝ)))) / ((permCoset σ₀ i).card : ℝ) =
            p * (1 + (∑ σ ∈ permCoset σ₀ i,
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (i * K + (K - d)) hT (n * K - (i * K + (K - d))) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist hT s : ℝ)))) / ((permCoset σ₀ i).card : ℝ)) +
            (1 - p) * ((∑ σ ∈ permCoset σ₀ i,
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (i * K + (K - d)) hF (n * K - (i * K + (K - d))) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist hF s : ℝ)))) / ((permCoset σ₀ i).card : ℝ)) := by
          have hterm (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ permCoset σ₀ i) :
              ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                t h (n * K - t) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist h s : ℝ))) =
              p * (1 + ∑' h', (runSegmentDist (A.toOffline (permInstance σ G0)) (permInstance σ G0)
                (i * K + (K - d)) hT (n * K - (i * K + (K - d))) (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist hT s : ℝ)))) +
              (1 - p) * (∑' h', (runSegmentDist (A.toOffline (permInstance σ G0))
                (permInstance σ G0) (i * K + (K - d)) hF (n * K - (i * K + (K - d)))
                (by omega) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist hF s : ℝ)))) := by
            rw [hpeel σ hσ, hstep_map,
              tsum_map_toReal_mul (Set.toFinite _) (fun ok ↦ h ++ [(some s₀, ok)]),
              tsum_fintype, Fintype.sum_bool]
            simp only [toReal_bernoulliReal_true, toReal_bernoulliReal_false]
            change p * (((∑ s : Fin n, (matchesOfHist hT s : ℝ)) -
                (∑ s : Fin n, (matchesOfHist h s : ℝ))) + _) +
              (1 - p) * (((∑ s : Fin n, (matchesOfHist hF s : ℝ)) -
                (∑ s : Fin n, (matchesOfHist h s : ℝ))) + _) = _
            rw [hsumT, hsumF, zero_add]
            congr 2
            · congr 1
              refine tsum_congr fun h' ↦ ?_
              congr 2
              generalize_proofs hp1 hp2
              revert hp1 hp2
              rw [ht_succ]
              intro _ _; rfl
            · refine tsum_congr fun h' ↦ ?_
              congr 2
              generalize_proofs hp1 hp2
              revert hp1 hp2
              rw [ht_succ]
              intro _ _; rfl
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            add_div, mul_div_assoc, mul_div_assoc, add_div, div_self hpos_card.ne']
        have hu_ne : u ≠ 0 := by omega
        have hdp_eq : unitOptDP K p (a' + 1) (d + 1) u =
            p * (1 + unitOptDP K p (a' + 1) d (u - 1)) +
              (1 - p) * unitOptDP K p (a' + 1) d u := by
          simp [unitOptDP, hu_ne]
        change (∑ σ ∈ permCoset σ₀ i, _) / _ ≤ unitOptDP K p (a' + 1) (d + 1) u ∧ _
        rw [havg_split, hdp_eq]
        have hp0 : 0 ≤ p := hp.1
        have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
        refine ⟨add_le_add (mul_le_mul_of_nonneg_left (by linarith [hihT.1]) hp0)
          (mul_le_mul_of_nonneg_left hihF.1 h1p0), fun hOpp ↦ ?_⟩
        rw [hihT.2 hOpp, hihF.2 hOpp]

/-- Every minimum-load `StochasticBalance` algorithm is opportunistic on every instance. -/
theorem isOpportunistic_of_minLoad {S : Type*} [DecidableEq S] {T : ℕ}
    {A : DetOnlineAlg S} (hA : IsMinLoadStochasticBalance A) (G : BMatchingInstance S T) :
    IsOpportunistic (A.toOffline G) G := by
  intro r hist ⟨s, hsN, hslt⟩
  have hne : ((G.neighbors r).filter fun u ↦
      matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u < G.cap u).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨hsN, by rwa [matchesOfEnrichedHist_enrichHist]⟩⟩
  obtain ⟨s₀, hs₀, hchoose, _⟩ := hA G.cap G.weight (DetOnlineAlg.enrichHist G hist)
    (G.neighbors r) (fun u ↦ G.prob u r) hne
  have hs₀' := Finset.mem_filter.mp hs₀
  rw [matchesOfEnrichedHist_enrichHist] at hs₀'
  refine ⟨s₀, ?_⟩
  rw [DetOnlineAlg.toOffline_choose, hchoose]
  exact admissibleStep_some_of_mem hs₀'.1 hs₀'.2

/-- `matchBalance` is opportunistic on every instance. -/
theorem isOpportunistic_matchBalance {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) :
    IsOpportunistic ((matchBalance (S := S)).toOffline G) G := by
  intro r hist ⟨s, hsN, hslt⟩
  set avail := (G.neighbors r).filter fun u ↦
    matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u < G.cap u
  have hs_mem : s ∈ avail := Finset.mem_filter.mpr ⟨hsN, by rwa [matchesOfEnrichedHist_enrichHist]⟩
  have hne_none : argmaxOver avail (fun u ↦ -(matchesOfEnrichedHist
      (DetOnlineAlg.enrichHist G hist) u : ℝ)) ≠ none := by
    intro h
    have hsort : (avail.sort (· ≤ ·)) = [] := by
      classical
      simpa [argmaxOver] using (List.argmax_eq_none (l := avail.sort (· ≤ ·))
        (f := fun u ↦ -(matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u : ℝ))).mp h
    have := (Finset.mem_sort (· ≤ ·)).mpr hs_mem
    rw [hsort] at this; simp at this
  cases hch : argmaxOver avail (fun u ↦ -(matchesOfEnrichedHist
      (DetOnlineAlg.enrichHist G hist) u : ℝ)) with
  | none => exact absurd hch hne_none
  | some s₀ =>
    have hspec := (argmaxOver_eq_some_iff (S := avail)
      (score := fun u ↦ -(matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u : ℝ))
      (j := s₀)).mp hch
    have hs₀' := Finset.mem_filter.mp hspec.1
    rw [matchesOfEnrichedHist_enrichHist] at hs₀'
    refine ⟨s₀, ?_⟩
    dsimp only [avail] at hch
    rw [DetOnlineAlg.toOffline_choose, matchBalance_choose, hch]
    exact admissibleStep_some_of_mem hs₀'.1 hs₀'.2

/-- **Lemma 1 (`lem:MP`) — true unit-capacity case (`b = 1`)**:
On random-permutation `G_n^1(K, p)`, `stochasticBalanceMinLoad` is optimal among all randomized
online algorithms (recovering Mehta–Panigrahi 2012, Lemma 12). -/
theorem lemma_MP_unit_capacity {n K : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (μ : RandOnlineAlg (Fin n)) :
    let G0 := upperGraph n 1 K p hp
    (∑ σ : Equiv.Perm (Fin n), μ.expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (∑ σ : Equiv.Perm (Fin n),
        (stochasticBalanceMinLoad (S := Fin n)).expectedReward (permInstance σ G0)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  intro G0
  have hdet (A : DetOnlineAlg (Fin n)) :
      (∑ σ : Equiv.Perm (Fin n), A.expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        (∑ σ : Equiv.Perm (Fin n),
          (stochasticBalanceMinLoad (S := Fin n)).expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    by_cases hn0 : n = 0
    · subst hn0
      have h0 (B : DetOnlineAlg (Fin 0)) (σ : Equiv.Perm (Fin 0)) :
          B.expectedReward (permInstance σ G0) = 0 := by
        rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
        simp_rw [DetOfflineAlg.totalReward_eq_sum]
        simp [pmfExpect_zero]
      simp [h0]
    · by_cases hK0 : K = 0
      · subst hK0
        have h0 (B : DetOnlineAlg (Fin n)) (σ : Equiv.Perm (Fin n)) :
            B.expectedReward (permInstance σ G0) = 0 := by
          rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
          rw [← pmfExpect_zero (permInstance σ G0).edgePMF]
          refine pmfExpect_congr fun Z ↦ ?_
          rw [DetOfflineAlg.totalReward_eq_sum]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hc : (B.toOffline (permInstance σ G0)).matchCount (permInstance σ G0) Z s = 0 := by
            rw [DetOfflineAlg.matchCount_eq_sum]; simp
          simp [hc]
        simp [h0]
      · have hn : 0 < n := Nat.pos_of_ne_zero hn0
        have hK : 0 < K := Nat.pos_of_ne_zero hK0
        have hcoset0 : permCoset (1 : Equiv.Perm (Fin n)) 0 = Finset.univ := by
          ext σ; simp [permCoset]
        have hu0 : ((activeServers (1 : Equiv.Perm (Fin n)) 0).filter
            fun s ↦ matchesOfHist ([] : List (Option (Fin n) × Bool)) s = 0).card = n := by
          have : (activeServers (1 : Equiv.Perm (Fin n)) 0).filter
              (fun s ↦ matchesOfHist ([] : List (Option (Fin n) × Bool)) s = 0) = Finset.univ := by
            ext s; simp [activeServers]
          rw [this, Finset.card_univ, Fintype.card_fin]
        have hrew_avg (B : DetOnlineAlg (Fin n)) :
            (∑ σ : Equiv.Perm (Fin n), B.expectedReward (permInstance σ G0)) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
            (∑ σ ∈ permCoset (1 : Equiv.Perm (Fin n)) 0,
              ∑' h', (runSegmentDist (B.toOffline (permInstance σ G0)) (permInstance σ G0)
                (0 * K + 0) [] (n * K - (0 * K + 0)) (by simp) h').toReal *
                ((∑ s : Fin n, (matchesOfHist h' s : ℝ)) -
                  (∑ s : Fin n, (matchesOfHist ([] : List (Option (Fin n) × Bool)) s : ℝ)))) /
              ((permCoset (1 : Equiv.Perm (Fin n)) 0).card : ℝ) := by
          simp only [zero_mul, add_zero, hcoset0, Finset.card_univ,
            matchesOfHist_nil, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [DetOnlineAlg.expectedReward_eq_toOffline,
            (B.toOffline (permInstance σ G0)).expectedReward_eq_tsum_runHistoryDist]
          have hseg : runSegmentDist (B.toOffline (permInstance σ G0)) (permInstance σ G0)
              0 [] (n * K) (by omega) =
              (B.toOffline (permInstance σ G0)).runHistoryDist (permInstance σ G0) (n * K)
                le_rfl := by
            have h1 := runHistoryDist_add (B.toOffline (permInstance σ G0)) (permInstance σ G0)
              0 (n * K) (by omega)
            simp only [DetOfflineAlg.runHistoryDist_zero, PMF.pure_bind, zero_add] at h1
            exact h1.symm
          have hseg' : runSegmentDist (B.toOffline (permInstance σ G0)) (permInstance σ G0)
              0 [] (n * K - 0) (by omega) =
              (B.toOffline (permInstance σ G0)).runHistoryDist (permInstance σ G0) (n * K)
                le_rfl := by
            generalize_proofs hp1
            revert hp1
            rw [Nat.sub_zero]
            intro _; exact hseg
          rw [hseg']
          refine tsum_congr fun h' ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [G0]
        have hA := (unit_future_dp_bound hn hK hp A n hn le_rfl K le_rfl 1 []
          (by simp) (fun _ ↦ by simp)).1
        have hSBal := (unit_future_dp_bound hn hK hp (stochasticBalanceMinLoad (S := Fin n))
          n hn le_rfl K le_rfl 1 [] (by simp) (fun _ ↦ by simp)).2
          (fun σ ↦ isOpportunistic_of_minLoad isMinLoadStochasticBalance_stochasticBalanceMinLoad _)
        simp only [Nat.sub_self, hu0] at hA hSBal
        rw [hrew_avg A, hrew_avg (stochasticBalanceMinLoad (S := Fin n))]
        linarith
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ν : PMF (Equiv.Perm (Fin n)) :=
    PMF.ofFintype (fun _ ↦ (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard_ne
        (ENNReal.natCast_ne_top _)])
  have hν (f : Equiv.Perm (Fin n) → ℝ) :
      pmfExpect ν f = (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    simp only [pmfExpect_eq_sum, ν, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, ← Finset.sum_div]
  rw [← hν]
  exact RandOnlineAlg.avg_expectedReward_le ν (fun σ ↦ permInstance σ G0)
    (fun A ↦ by rw [hν]; exact hdet A) μ

end Papers.arxiv_2411_16947
