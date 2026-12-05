module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.Communication

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimism and Federated Pigeonhole Principle (Lemmas D.2 and D.4)

This module proves **Lemma D.2** (`lem:optimism`) and **Lemma D.4** (`lem:pigeon_hole_principle`)
from Appendix D of `arXiv:2410.22908`, together with compiling counterexamples for the reversed
inclusion in Lemma D.2 (`main.tex` L1658) and the `M`-independent `4 H S A` small-count bound in
Lemma D.4 (`main.tex` L1885).

## Main definitions

* `eventOptimism` (`E^{optimism}`): approximate optimism of `epV` and `epQ` relative to the common
  MDP's optimal value functions `V^{c,⋆}` and `Q^{c,⋆}` up to heterogeneity margin
  `(2 ε_r + 3 ε_p H) (H - h)`.
* `partialCnt`: cumulative global visit count `Ñ^i_{t, h}(s, a)` immediately after agent `i`
  executes step `h` of episode `t`.

## Main results

* `masterEvent_subset_eventOptimism`: **Lemma D.2** (`G(δ) ⊆ E^{optimism}`).
* `optimism_literal_inclusion_counterexample`: disproof of the literal reversed inclusion
  `E^{optimism} ⊆ G(δ)`.
* `partialCnt_ratio_of_eventCount`, `pigeonhole_bounds`: **Lemma D.4** (repaired split at
  `max 2 M`, giving `∑ 1/N̄ ≤ 4 S A H log(e M T)`, `∑ 1/√N̄ ≤ 8 H √(S A M T)`, and
  `∑ 1_{N̄ < max 2 M} ≤ 3 (max 2 M) H S A`).
* `pigeonhole_literal_counterexample`: disproof of the literal `4 H S A` small-count bound on
  `masterEvent` when `M = 5 > 4 H S A`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section ElementaryHelpers

/-- Range-tight total-variation expectation bound: for `f : α → [0, B]`,
`|E_p[f] - E_q[f]| ≤ B * TV(p, q)`. -/
theorem abs_pmfExpect_sub_le_mul_tv {α : Type*} [Fintype α] (p q : PMF α) {B : ℝ}
    {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 B) :
    |pmfExpect p f - pmfExpect q f| ≤ B * pmfTVDist p q := by
  have hshift : pmfExpect p f - pmfExpect q f =
      pmfExpect p (fun x ↦ f x - B / 2) - pmfExpect q (fun x ↦ f x - B / 2) := by
    rw [pmfExpect_sub, pmfExpect_sub, pmfExpect_const, pmfExpect_const]; ring
  rw [hshift, pmfExpect_eq_sum, pmfExpect_eq_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ x, ((p x).toReal * (f x - B / 2) - (q x).toReal * (f x - B / 2))|
        ≤ ∑ x, |((p x).toReal - (q x).toReal) * (f x - B / 2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
          congr 1; ring
    _ ≤ ∑ x, |(p x).toReal - (q x).toReal| * (B / 2) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith [(hf x).1, (hf x).2]
    _ = pmfL1Dist p q * (B / 2) := by rw [← Finset.sum_mul]; rfl
    _ = B * pmfTVDist p q := by rw [pmfTVDist_eq_half_l1]; ring

theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hmul : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

theorem harmonic_sum_le_one_add_log {c : ℕ} (hc : 1 ≤ c) :
    ∑ n ∈ Finset.Icc 1 c, (1 / (n : ℝ)) ≤ 1 + Real.log (c : ℝ) := by
  induction c with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hih := ih hk1
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hexp := Real.add_one_le_exp (-1 / ((k + 1 : ℕ) : ℝ))
        have hrat : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -1 / ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast; field_simp [hk1pos.ne']; ring
        have hle : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-1 / ((k + 1 : ℕ) : ℝ)) :=
          hrat.symm ▸ hexp
        have hlog := Real.log_le_log (div_pos hkpos hk1pos) hle
        rw [Real.log_div hkpos.ne' hk1pos.ne', Real.log_exp, neg_div] at hlog
        linarith
      linarith

theorem inv_sqrt_sum_le_two_sqrt (c : ℕ) :
    ∑ n ∈ Finset.Icc 1 c, (1 / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt (c : ℝ) := by
  induction c with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hs1pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1pos
      have hs_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt hk1pos.le]; push_cast; rfl
      have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
      have hdiff_mul : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        nlinarith
      rw [div_le_iff₀ hs1pos]
      have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
      have h1 : 1 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) ≤
          (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) *
            Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
        have hrhs : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) *
              Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) =
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              ((Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by ring
        rw [hrhs, hdiff_mul]; linarith
      exact le_of_mul_le_mul_right h1 hpos_sum
    linarith

theorem sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i : ι, Real.sqrt (f i) ≤ Real.sqrt ((Fintype.card ι : ℝ) * ∑ i : ι, f i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (f i))
  have hlhs : (∑ i : ι, (1 : ℝ) * Real.sqrt (f i)) = ∑ i : ι, Real.sqrt (f i) := by simp
  have hr1 : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
  have hr2 : (∑ i : ι, Real.sqrt (f i) ^ 2) = ∑ i : ι, f i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hf i)
  rw [hlhs, hr1, hr2] at hcs
  have hsum_nn : 0 ≤ ∑ i : ι, Real.sqrt (f i) := Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
  exact (Real.sqrt_sq hsum_nn).symm.trans_le (Real.sqrt_le_sqrt hcs)

end ElementaryHelpers

section OptimismAndPigeonhole

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Lemma D.2 (`lem:optimism`): Approximate Optimism on `masterEvent` -/

/-- Approximate optimism event `E^{optimism}` (Appendix D.1): for every episode `t`, the server's
optimistic value tables `epV` and `epQ` upper-bound `V^{c,⋆}` and `Q^{c,⋆}` up to the
heterogeneity margin `(2 ε_r + 3 ε_p H) (H - h)`. -/
@[expose] def eventOptimism (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ (t : Fin T),
    (∀ (h : Fin (H + 1)) (s : S),
      (E.commonMDP hM).optValueFunc h s -
          (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.1 : ℕ) : ℝ) ≤
        epV E hH hM hT δ s₀ initPolicy ω t h s) ∧
    (∀ (h : Fin H) (s : S) (a : A),
      (E.commonMDP hM).optQFunc h s a -
          (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.1 : ℕ) : ℝ) ≤
        epQ E hH hM hT δ s₀ initPolicy ω t h s a)}

/-- **Lemma D.2 (`lem:optimism`, repaired inclusion `G(δ) ⊆ E^{optimism}`)**:
On the master high-probability event `G(δ)`, `Fed-UCBVI` satisfies approximate optimism at every
episode, horizon, state, and action. -/
theorem masterEvent_subset_eventOptimism (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    masterEvent E hH hM hT δ s₀ initPolicy ⊆ eventOptimism E hH hM hT δ s₀ initPolicy := by
  intro ω hω t
  have hcom : ω ∈ eventCommon E hH hM hT δ s₀ initPolicy := hω.1.1.1.1.2
  have hstar : ω ∈ eventStar E hH hM hT δ s₀ initPolicy := hω.1.1.1.2
  have ht_le : t.1 * (M * H) ≤ T * (M * H) := Nat.mul_le_mul_right _ (Nat.le_of_lt t.2)
  have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω (t.1 * (M * H)) ht_le
  have hQ_upd : epQ E hH hM hT δ s₀ initPolicy ω t =
      fedQUpdate E T δ (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hV_upd : epV E hH hM hT δ s₀ initPolicy ω t =
      fedVUpdate E T δ (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hhet_nn : 0 ≤ 2 * E.epsR + 3 * E.epsP * (H : ℝ) := by
    have h1 := E.epsR_nonneg; have h2 := E.epsP_nonneg; positivity
  -- Prove Q-step from V-IH at `h.succ`.
  have hQ_step : ∀ (h : Fin H),
      (∀ s' : S, (E.commonMDP hM).optValueFunc h.succ s' -
          (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.succ.1 : ℕ) : ℝ) ≤
        epV E hH hM hT δ s₀ initPolicy ω t h.succ s') →
      ∀ (s : S) (a : A),
        (E.commonMDP hM).optQFunc h s a -
            (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.1 : ℕ) : ℝ) ≤
          epQ E hH hM hT δ s₀ initPolicy ω t h s a := by
    intro h hIH s a
    set N : ℕ := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
    have hN_sum : ∑ i : Fin M, epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a = N :=
      (hinv.2.2.2.2.2.2.2.1 h s a).symm
    have hq_le_H : (E.commonMDP hM).optQFunc h s a ≤ (H : ℝ) :=
      (E.commonMDP hM).optQFunc_le_horizon h s a
    have hmargin_nn : 0 ≤ (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.1 : ℕ) : ℝ) :=
      mul_nonneg hhet_nn (Nat.cast_nonneg _)
    by_cases hN2 : 2 ≤ N
    · rw [hQ_upd]
      have hmin := fedQUpdate_eq_min_of_two_le E T δ
        (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt h s a
        (hN_sum.symm ▸ hN2)
      dsimp only at hmin
      rw [hmin, hN_sum, ← hV_upd]
      refine le_min ?_ (by linarith)
      set Phat : PMF S := epEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a
      set PhatC : PMF S := epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a
      set Pc : PMF S := E.commonKernel h s a
      set Vhat : S → ℝ := epV E hH hM hT δ s₀ initPolicy ω t h.succ
      set Vstar : S → ℝ := (E.commonMDP hM).optValueFunc h.succ
      set Δ : ℝ := (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.succ.1 : ℕ) : ℝ)
      have hΔ_nn : 0 ≤ Δ := mul_nonneg hhet_nn (Nat.cast_nonneg _)
      have hstep_sub : ((H - h.1 : ℕ) : ℝ) = ((H - h.succ.1 : ℕ) : ℝ) + 1 := by
        have hnat : H - h.1 = (H - h.succ.1) + 1 := by simp only [Fin.val_succ]; omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      have hNpos : 0 < N := by omega
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      -- Term I: weighted empirical reward vs common reward.
      have hTermI : E.commonReward h s a - 2 * E.epsR ≤
          (∑ i : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) *
            E.agentReward i h s a) / (N : ℝ) := by
        rw [le_div_iff₀ hNposR]
        have hsumR : ∑ i : Fin M,
            (epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) = (N : ℝ) := by
          exact_mod_cast hN_sum
        calc
          (E.commonReward h s a - 2 * E.epsR) * (N : ℝ)
              ≤ (E.commonReward h s a - E.epsR) * (N : ℝ) := by
                have := E.epsR_nonneg; nlinarith
          _ = ∑ i : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) *
                (E.commonReward h s a - E.epsR) := by
                rw [← Finset.sum_mul, hsumR, mul_comm]
          _ ≤ ∑ i : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) *
                E.agentReward i h s a := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have habs := E.abs_agentReward_sub_commonReward_le hM i h s a
                rw [abs_le] at habs; linarith
      -- Term III: `(P̂ - P̂^c) V^{c,⋆}` via `eventCommon`.
      have htv_com : pmfTVDist Phat PhatC ≤
          (9 / 8 : ℝ) * E.epsP +
            11 * betaCommon (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ) :=
        hcom t h s a hNpos
      have hTermIII : -((9 / 8 : ℝ) * E.epsP * (H : ℝ) +
            11 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ)) ≤
          pmfExpect Phat Vstar - pmfExpect PhatC Vstar := by
        have habs := abs_pmfExpect_sub_le_mul_tv Phat PhatC (B := (H : ℝ)) (f := Vstar) fun x ↦
          ⟨(E.commonMDP hM).optValueFunc_nonneg h.succ x,
            (E.commonMDP hM).optValueFunc_le_horizon h.succ x⟩
        have hmul := mul_le_mul_of_nonneg_left htv_com hHpos.le
        have h1 : (H : ℝ) * ((9 / 8 : ℝ) * E.epsP +
              11 * betaCommon (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ)) =
            (9 / 8 : ℝ) * E.epsP * (H : ℝ) +
              11 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ) := by
          ring
        rw [abs_le] at habs; linarith
      -- Term IV: `(P̂^c - P^c) V^{c,⋆}` via `eventStar`.
      set bStar : ℝ := betaStar (Fintype.card S) (Fintype.card A) H M T δ
      set bCom : ℝ := betaCommon (Fintype.card S) (Fintype.card A) H δ N
      have hbStar_pos : 0 < bStar :=
        lt_of_lt_of_le zero_lt_one (one_le_betaStar hS hA hH hM hT hδ0 hδ1)
      have hbCom_pos : 0 < bCom :=
        lt_of_lt_of_le zero_lt_one (one_le_betaCommon hS hA hH hδ0 hδ1 N)
      have hinvN : 1 / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) := by
        have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
        rw [div_le_div_iff₀ hNm1 hNposR]; linarith
      have hTermIV : -(Real.sqrt (4 * pmfVar PhatC Vstar * bStar / (N : ℝ)) +
            14 * (H : ℝ) * bStar / (3 * (N : ℝ))) ≤
          pmfExpect PhatC Vstar - pmfExpect Pc Vstar := by
        have hst := hstar t h s a hN2
        rw [abs_le] at hst
        have hsq : Real.sqrt (2 * pmfVar PhatC Vstar * bStar / ((N : ℝ) - 1)) ≤
            Real.sqrt (4 * pmfVar PhatC Vstar * bStar / (N : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          have hnn : 0 ≤ 2 * pmfVar PhatC Vstar * bStar :=
            mul_nonneg (mul_nonneg (by norm_num) (pmfVar_nonneg _ _)) hbStar_pos.le
          have h1 : 2 * pmfVar PhatC Vstar * bStar / ((N : ℝ) - 1) =
              (2 * pmfVar PhatC Vstar * bStar) * (1 / ((N : ℝ) - 1)) := by ring
          have h2 : 4 * pmfVar PhatC Vstar * bStar / (N : ℝ) =
              (2 * pmfVar PhatC Vstar * bStar) * (2 / (N : ℝ)) := by ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_left hinvN hnn
        have hlin : 7 * (H : ℝ) * bStar / (3 * ((N : ℝ) - 1)) ≤
            14 * (H : ℝ) * bStar / (3 * (N : ℝ)) := by
          have hnn : 0 ≤ 7 * (H : ℝ) * bStar / 3 := by positivity
          have h1 : 7 * (H : ℝ) * bStar / (3 * ((N : ℝ) - 1)) =
              (7 * (H : ℝ) * bStar / 3) * (1 / ((N : ℝ) - 1)) := by
            rw [div_mul_div_comm, mul_one]
          have h2 : 14 * (H : ℝ) * bStar / (3 * (N : ℝ)) =
              (7 * (H : ℝ) * bStar / 3) * (2 / (N : ℝ)) := by
            rw [div_mul_div_comm]; ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_left hinvN hnn
        linarith only [hst.1, hsq, hlin]
      -- Term II: monotonicity of `monotoneOp` on truncated shifted `Ṽ = min (V̂ + Δ) H`.
      let Vtilde : S → ℝ := fun x ↦ min (Vhat x + Δ) (H : ℝ)
      let αr : ℝ := 4 * bStar / (N : ℝ)
      have hα_pos : 0 < αr := div_pos (mul_pos (by norm_num) hbStar_pos) hNposR
      have hmono := monotoneOp_mono Phat (H := (H : ℝ)) hα_pos
        (f := Vstar) (g := Vtilde)
        (fun x ↦ (E.commonMDP hM).optValueFunc_nonneg h.succ x)
        (fun x ↦ min_le_right _ _)
        (fun x ↦ le_min (by linarith [hIH x]) ((E.commonMDP hM).optValueFunc_le_horizon h.succ x))
      have hE_tilde : pmfExpect Phat Vtilde ≤ pmfExpect Phat Vhat + Δ := by
        calc
          pmfExpect Phat Vtilde ≤ pmfExpect Phat (fun x ↦ Vhat x + Δ) :=
            pmfExpect_mono Phat fun x ↦ min_le_left _ _
          _ = pmfExpect Phat Vhat + Δ := by rw [pmfExpect_add, pmfExpect_const]
      have hVtilde_var : pmfVar Phat Vtilde ≤ pmfVar Phat Vhat :=
        pmfVar_min_add_le Phat Vhat Δ (H : ℝ)
      have hmax_le : max (Real.sqrt (αr * pmfVar Phat Vtilde)) (αr * (H : ℝ)) ≤
          Real.sqrt (8 * bStar * pmfVar Phat Vhat / (N : ℝ)) + 4 * bStar * (H : ℝ) / (N : ℝ) := by
        have h1 : Real.sqrt (αr * pmfVar Phat Vtilde) ≤
            Real.sqrt (8 * bStar * pmfVar Phat Vhat / (N : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          have hle1 : αr * pmfVar Phat Vtilde ≤ αr * pmfVar Phat Vhat :=
            mul_le_mul_of_nonneg_left hVtilde_var hα_pos.le
          have hle2 : αr * pmfVar Phat Vhat ≤ 8 * bStar * pmfVar Phat Vhat / (N : ℝ) := by
            have hnn : 0 ≤ bStar * pmfVar Phat Vhat / (N : ℝ) :=
              div_nonneg (mul_nonneg hbStar_pos.le (pmfVar_nonneg _ _)) hNposR.le
            have heq1 : αr * pmfVar Phat Vhat = 4 * (bStar * pmfVar Phat Vhat / (N : ℝ)) := by
              dsimp only [αr]; ring
            have heq2 : 8 * bStar * pmfVar Phat Vhat / (N : ℝ) =
                8 * (bStar * pmfVar Phat Vhat / (N : ℝ)) := by ring
            linarith
          exact hle1.trans hle2
        have h2 : αr * (H : ℝ) = 4 * bStar * (H : ℝ) / (N : ℝ) := by dsimp only [αr]; ring
        refine max_le ?_ ?_
        · linarith [show 0 ≤ 4 * bStar * (H : ℝ) / (N : ℝ) by positivity]
        · linarith [Real.sqrt_nonneg (8 * bStar * pmfVar Phat Vhat / (N : ℝ))]
      -- Transfer `Var_{P̂}(V⋆)` to `Var_{P̂^c}(V⋆)` via `pmfVar_le_add_three_mul_tv`.
      have hvar_tr : pmfVar PhatC Vstar ≤
          pmfVar Phat Vstar + 3 * (H : ℝ) ^ 2 * pmfTVDist Phat PhatC :=
        pmfVar_le_add_three_mul_tv Phat PhatC hHpos.le
          (fun x ↦ (E.commonMDP hM).optValueFunc_nonneg h.succ x)
          (fun x ↦ (E.commonMDP hM).optValueFunc_le_horizon h.succ x)
      have hsqrt_tr : Real.sqrt (4 * pmfVar PhatC Vstar * bStar / (N : ℝ)) ≤
          Real.sqrt (αr * pmfVar Phat Vstar) +
            (15 / 8 : ℝ) * E.epsP * (H : ℝ) +
            (18 / 5 + 11 : ℝ) * bStar * (H : ℝ) / (N : ℝ) +
            6 * (H : ℝ) * bCom / (N : ℝ) := by
        have h1 : 4 * pmfVar PhatC Vstar * bStar / (N : ℝ) ≤
            αr * pmfVar Phat Vstar +
              ((27 / 2 : ℝ) * (E.epsP * (H : ℝ)) * (bStar * (H : ℝ) / (N : ℝ)) +
                132 * (bStar * (H : ℝ) / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ))) := by
          have hstep1 : αr * pmfVar PhatC Vstar ≤
              αr * pmfVar Phat Vstar + αr * (3 * (H : ℝ) ^ 2 * pmfTVDist Phat PhatC) := by
            have := mul_le_mul_of_nonneg_left hvar_tr hα_pos.le; linarith
          have hstep2 : αr * (3 * (H : ℝ) ^ 2 * pmfTVDist Phat PhatC) ≤
              αr * (3 * (H : ℝ) ^ 2 * ((9 / 8 : ℝ) * E.epsP + 11 * bCom / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htv_com (by positivity)) hα_pos.le
          have hlhs_eq : 4 * pmfVar PhatC Vstar * bStar / (N : ℝ) = αr * pmfVar PhatC Vstar := by
            dsimp only [αr]; ring
          have hrhs_eq : αr * (3 * (H : ℝ) ^ 2 * ((9 / 8 : ℝ) * E.epsP + 11 * bCom / (N : ℝ))) =
              (27 / 2 : ℝ) * (E.epsP * (H : ℝ)) * (bStar * (H : ℝ) / (N : ℝ)) +
                132 * (bStar * (H : ℝ) / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ)) := by
            dsimp only [αr]; ring
          linarith
        have ha_nn : 0 ≤ αr * pmfVar Phat Vstar := mul_nonneg hα_pos.le (pmfVar_nonneg _ _)
        have hu_nn : 0 ≤ (27 / 2 : ℝ) * (E.epsP * (H : ℝ)) * (bStar * (H : ℝ) / (N : ℝ)) := by
          have := E.epsP_nonneg; positivity
        have hv_nn : 0 ≤ 132 * (bStar * (H : ℝ) / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ)) := by
          positivity
        have hamgm1 : Real.sqrt ((27 / 2 : ℝ) * (E.epsP * (H : ℝ)) * (bStar * (H : ℝ) / (N : ℝ))) ≤
            (15 / 8 : ℝ) * E.epsP * (H : ℝ) + (18 / 5 : ℝ) * (bStar * (H : ℝ) / (N : ℝ)) := by
          have hsq : (27 / 2 : ℝ) * (E.epsP * (H : ℝ)) * (bStar * (H : ℝ) / (N : ℝ)) ≤
              ((15 / 8 : ℝ) * E.epsP * (H : ℝ) +
                (18 / 5 : ℝ) * (bStar * (H : ℝ) / (N : ℝ))) ^ 2 := by
            have hnn := sq_nonneg ((15 / 8 : ℝ) * E.epsP * (H : ℝ) -
              (18 / 5 : ℝ) * (bStar * (H : ℝ) / (N : ℝ)))
            nlinarith only [hnn]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by
            have := E.epsP_nonneg; positivity))
        have hamgm2 : Real.sqrt (132 * (bStar * (H : ℝ) / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ))) ≤
            11 * (bStar * (H : ℝ) / (N : ℝ)) + 6 * ((H : ℝ) * bCom / (N : ℝ)) := by
          have hsq : 132 * (bStar * (H : ℝ) / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ)) ≤
              (11 * (bStar * (H : ℝ) / (N : ℝ)) + 6 * ((H : ℝ) * bCom / (N : ℝ))) ^ 2 := by
            have hnn := sq_nonneg (11 * (bStar * (H : ℝ) / (N : ℝ)) -
              6 * ((H : ℝ) * bCom / (N : ℝ)))
            nlinarith only [hnn]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have hs1 := (Real.sqrt_le_sqrt h1).trans
          (sqrt_add_le_sqrt_add_sqrt ha_nn (add_nonneg hu_nn hv_nn))
        have hs2 := sqrt_add_le_sqrt_add_sqrt hu_nn hv_nn
        have hsum_b : (18 / 5 : ℝ) * (bStar * (H : ℝ) / (N : ℝ)) +
            11 * (bStar * (H : ℝ) / (N : ℝ)) =
            (18 / 5 + 11 : ℝ) * bStar * (H : ℝ) / (N : ℝ) := by ring
        have hsum_c : 6 * ((H : ℝ) * bCom / (N : ℝ)) = 6 * (H : ℝ) * bCom / (N : ℝ) := by ring
        linarith only [hs1, hs2, hamgm1, hamgm2, hsum_b, hsum_c]
      -- Combine Terms I–IV with `fedBonus`.
      have hbon : fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar Phat Vhat) =
          (28 * bStar * (H : ℝ) + 17 * (H : ℝ) * bCom) / (N : ℝ) +
            Real.sqrt (8 * bStar * pmfVar Phat Vhat / (N : ℝ)) :=
        fedBonus_eq_of_two_le (Fintype.card S) (Fintype.card A) H M T δ hN2 (pmfVar Phat Vhat)
      have hopt_bell : (E.commonMDP hM).optQFunc h s a =
          E.commonReward h s a + pmfExpect Pc Vstar := by
        rw [(E.commonMDP hM).optQFunc_eq_bellman, E.commonMDP_reward, E.commonMDP_kernel]
      have hmon_expand : pmfExpect Phat Vstar + Real.sqrt (αr * pmfVar Phat Vstar) ≤
          pmfExpect Phat Vhat + Δ +
            Real.sqrt (8 * bStar * pmfVar Phat Vhat / (N : ℝ)) +
            4 * bStar * (H : ℝ) / (N : ℝ) := by
        rw [monotoneOp_eq, monotoneOp_eq] at hmono
        have hl : Real.sqrt (αr * pmfVar Phat Vstar) ≤
            max (Real.sqrt (αr * pmfVar Phat Vstar)) (αr * (H : ℝ)) := le_max_left _ _
        linarith only [hmono, hE_tilde, hmax_le, hl]
      have hcoeff_bStar : (4 + 14 / 3 + (18 / 5 + 11) : ℝ) * (bStar * (H : ℝ) / (N : ℝ)) ≤
          28 * (bStar * (H : ℝ) / (N : ℝ)) := by
        have hnn : 0 ≤ bStar * (H : ℝ) / (N : ℝ) := by positivity
        nlinarith only [hnn]
      change (E.commonMDP hM).optQFunc h s a -
          (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.1 : ℕ) : ℝ) ≤
        (∑ i : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) *
          E.agentReward i h s a) / (N : ℝ) + pmfExpect Phat Vhat +
          fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar Phat Vhat)
      rw [hopt_bell, hstep_sub, hbon]
      have hbon_split : (28 * bStar * (H : ℝ) + 17 * (H : ℝ) * bCom) / (N : ℝ) =
          28 * (bStar * (H : ℝ) / (N : ℝ)) + 17 * (H : ℝ) * bCom / (N : ℝ) := by ring
      rw [hbon_split]
      have hdiv_rw1 : 14 * (H : ℝ) * bStar / (3 * (N : ℝ)) =
          (14 / 3 : ℝ) * (bStar * (H : ℝ) / (N : ℝ)) := by ring
      have hdiv_rw2 : 4 * bStar * (H : ℝ) / (N : ℝ) = 4 * (bStar * (H : ℝ) / (N : ℝ)) := by ring
      have hdiv_rw3 : (18 / 5 + 11 : ℝ) * bStar * (H : ℝ) / (N : ℝ) =
          (18 / 5 + 11 : ℝ) * (bStar * (H : ℝ) / (N : ℝ)) := by ring
      have hdiv_rw4 : 11 * (H : ℝ) * bCom / (N : ℝ) + 6 * (H : ℝ) * bCom / (N : ℝ) =
          17 * (H : ℝ) * bCom / (N : ℝ) := by ring
      rw [hdiv_rw1] at hTermIV
      rw [hdiv_rw2] at hmon_expand
      rw [hdiv_rw3] at hsqrt_tr
      dsimp only [Δ] at hmon_expand
      linarith only [hTermI, hTermIII, hTermIV, hmon_expand, hsqrt_tr, hcoeff_bStar, hdiv_rw4]
    · -- Case `N ≤ 1`: `epQ = H ≥ optQFunc`.
      have hN1 : ∑ i : Fin M, epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a ≤ 1 := by omega
      rw [hQ_upd, fedQUpdate_eq_horizon_of_le_one E hH hM hT hδ0 hδ1 _ _ h s a hN1]
      linarith
  -- Backward induction on `h : Fin (H + 1)` for `epV`.
  have hV_all : ∀ (h : Fin (H + 1)) (s : S),
      (E.commonMDP hM).optValueFunc h s -
          (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.1 : ℕ) : ℝ) ≤
        epV E hH hM hT δ s₀ initPolicy ω t h s := by
    refine Fin.reverseInduction ?_ ?_
    · intro s
      rw [(E.commonMDP hM).optValueFunc_last, hV_upd, fedVUpdate_last]; simp
    · intro h ih s
      rw [(E.commonMDP hM).optValueFunc_castSucc, hV_upd, fedVUpdate_castSucc]
      rw [sub_le_iff_le_add, Finset.sup'_le_iff]
      intro a _
      have hqa := hQ_step h ih s a
      rw [hQ_upd] at hqa
      have hle := hqa.trans (Finset.le_sup' (fun a' ↦ fedQUpdate E T δ
        (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt h s a')
        (Finset.mem_univ a))
      exact sub_le_iff_le_add.mp hle
  exact ⟨hV_all, fun h s a ↦ hQ_step h (hV_all h.succ) s a⟩

/-- **Formalization Note Counterexample (Lemma D.2 literal inclusion, `main.tex` L1658)**:
In the literal text of Lemma D.2 (`lem:optimism`), the inclusion is printed in reverse as
`E^{optimism} ⊆ G(δ)` instead of `G(δ) ⊆ E^{optimism}`. On a 2-state, 1-action, `H = 1, M = 1,
T = 2` MDP with `P^c = δ_true` and zero rewards, `E^{optimism}` holds for every tape `ω`, whereas
any tape with `ω.commonNext 0 true () 0 = false` violates `E^{KL}` (hence `G(δ)`). -/
theorem optimism_literal_inclusion_counterexample :
    ∃ (E : FederatedMDP Bool Unit 1 1) (s₀ : Fin 2 → Bool) (initPolicy : Policy Bool Unit 1),
      ¬ (eventOptimism E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ⊆
        masterEvent E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy) := by
  let E : FederatedMDP Bool Unit 1 1 :=
    { commonKernel := fun _ _ _ ↦ PMF.pure true
      indivKernel := fun _ _ _ _ ↦ PMF.pure true
      epsP := 0
      epsP_nonneg := le_rfl
      epsP_lt_one := by norm_num
      agentReward := fun _ _ _ _ ↦ 0
      agentReward_nonneg := fun _ _ _ _ ↦ le_rfl
      agentReward_le_one := fun _ _ _ _ ↦ by norm_num
      epsR := 0
      epsR_nonneg := le_rfl
      epsR_lt_one := by norm_num
      reward_heterogeneity := fun _ _ _ _ _ ↦ by norm_num }
  let s₀ : Fin 2 → Bool := fun _ ↦ true
  let initPolicy : Policy Bool Unit 1 := fun _ _ ↦ ()
  refine ⟨E, s₀, initPolicy, ?_⟩
  intro hsub
  let ω : FedTape Bool Unit 1 1 2 :=
    ⟨fun idx ↦ match idx with
      | .common _ _ _ _ => false
      | .coin _ _ _ _ => ⟨false⟩
      | .indiv _ _ _ _ _ => false⟩
  have hopt_zero : ∀ h s, (E.commonMDP one_pos).optValueFunc h s = 0 := by
    refine Fin.reverseInduction ?_ ?_
    · intro s; exact (E.commonMDP one_pos).optValueFunc_last s
    · intro h ih s
      rw [(E.commonMDP one_pos).optValueFunc_castSucc]
      refine le_antisymm ?_ ((E.commonMDP one_pos).optValueFunc_castSucc h s ▸
        (E.commonMDP one_pos).optValueFunc_nonneg h.castSucc s)
      rw [Finset.sup'_le_iff]
      intro a _
      rw [(E.commonMDP one_pos).optQFunc_eq_bellman, E.commonMDP_reward, E.commonMDP_kernel]
      have hrew : E.commonReward h s a = 0 := by
        have habs := E.abs_agentReward_sub_commonReward_le one_pos 0 h s a
        have h0 : |E.agentReward 0 h s a - E.commonReward h s a| = 0 :=
          le_antisymm (habs.trans (by simp [E])) (abs_nonneg _)
        exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
      rw [hrew, zero_add]
      exact (pmfExpect_mono _ fun x ↦ (ih x).le).trans_eq (pmfExpect_const _ 0)
  have hω_opt : ω ∈ eventOptimism E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy := by
    intro t
    have hinv := execAt_tapeInvariant E one_pos one_pos (by norm_num) (δ := 1 / 2)
      (by norm_num) (by norm_num) s₀ initPolicy ω (t.1 * (1 * 1)) (by omega)
    refine ⟨fun h s ↦ ?_, fun h s a ↦ ?_⟩
    · rw [hopt_zero h s]; simp only [E, mul_zero, add_zero, zero_mul, sub_zero]
      exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h s).1
    · rw [(E.commonMDP one_pos).optQFunc_eq_bellman, E.commonMDP_reward, E.commonMDP_kernel]
      have hrew : E.commonReward h s a = 0 := by
        have habs := E.abs_agentReward_sub_commonReward_le one_pos 0 h s a
        have h0 : |E.agentReward 0 h s a - E.commonReward h s a| = 0 :=
          le_antisymm (habs.trans (by simp [E])) (abs_nonneg _)
        exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
      have hexp : pmfExpect (E.commonKernel h s a)
          ((E.commonMDP one_pos).optValueFunc h.succ) = 0 := by
        simp [pmfExpect_eq_sum, hopt_zero]
      rw [hrew, hexp]; simp only [E, mul_zero, add_zero, zero_mul, sub_zero]
      exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h s a).1
  have hkl : ω ∈ eventKL E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy :=
    (hsub hω_opt).1.1.1.1.1
  -- At episode `t = 0`, `(0, true, ())` is visited once, triggering Phase-1 sync (`0 < 1`).
  have hloc1 : epLocalCntEnd E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ω 0 0 0 true () =
      1 := by
    rw [epLocalCntEnd_eq]
    have h := localCnt_episode_succ E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ω 0 0 0
      true ()
    simpa [execAt_zero, trajState_eq, trajAction_eq, epPolicy_eq, initPolicy, s₀] using h
  have hsync0 : didSync E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ω 0 = true := by
    rw [didSync_eq_true_iff]
    refine ⟨0, 0, true, (), Or.inl ⟨?_, ?_, ?_⟩⟩
    · have hν := syncThreshold_pos (nS := Fintype.card Bool) (nA := Fintype.card Unit)
        (H := 1) (M := 1) (T := 2) (δ := 1 / 2) Fintype.card_pos Fintype.card_pos one_pos one_pos
        (by norm_num) E.epsP_nonneg (by norm_num) (by norm_num)
      simpa [epGlobalCnt_eq, execAt_zero] using hν
    · rw [hloc1]; simp [epLocalCnt_eq, execAt_zero]
    · rw [hloc1]; simp [epLocalCnt_eq, execAt_zero]
  have hN1 :
      epGlobalCnt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ω 1 0 true () = 1 := by
    have hge := (epCnt_le_of_didSync_lt E one_pos one_pos (by norm_num) (δ := 1 / 2)
      (by norm_num) (by norm_num) s₀ initPolicy ω (t₁ := (0 : Fin 2)) (t₂ := (1 : Fin 2))
      hsync0 (by decide)).2 0 true ()
    have hinv_e := execAt_tapeInvariant E one_pos one_pos (by norm_num) (δ := 1 / 2)
      (by norm_num) (by norm_num) s₀ initPolicy ω 1 (by norm_num)
    have hge1 : 1 ≤ epGlobalCntEnd E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ω 0 0 true
        () := by
      change 1 ≤
        (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).globalCnt 0 true ()
      rw [hinv_e.2.1 0 true ()]
      have h1 :
          (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).localCnt 0 0 true () =
          1 := hloc1
      rw [Fin.sum_univ_one, h1]
    have hle1 :
        epGlobalCnt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy ω 1 0 true () ≤ 1 := by
      have h1 := hinv_e.2.2.2.2.2.1 0 true ()
      have h2 := hinv_e.2.1 0 true ()
      have h3 := (hinv_e.1 0 0 true ()).trans_eq (slotsBefore_mul_eq one_pos one_pos 1 0 0)
      change
        (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).epochGlobalCnt 0 true ()
        ≤ 1
      have h4 : ∑ i : Fin 1,
          (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).localCnt i 0 true () =
        (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).localCnt 0 0 true () :=
        by simp
      omega
    omega
  have hsupp := (hkl 1 0 true () (by omega)).1
  have hinv1 := execAt_tapeInvariant E one_pos one_pos (by norm_num) (δ := 1 / 2)
    (by norm_num) (by norm_num) s₀ initPolicy ω 1 (by norm_num)
  have hcnt_f :
      (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).epochCommonTransCnt
        0 true () false = 1 := by
    have hc := hinv1.2.2.2.2.2.2.2.2.2.1 0 true () false
    have hN1' : (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).epochGlobalCnt
        0 true () = 1 := hN1
    rw [hc, hN1']
    simp only [ω, FedTape.commonNext_mk, Finset.range_one]
    decide
  have hcnt_t :
      (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).epochCommonTransCnt
        0 true () true = 0 := by
    have hc := hinv1.2.2.2.2.2.2.2.2.2.1 0 true () true
    have hN1' : (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy 1 ω).epochGlobalCnt
        0 true () = 1 := hN1
    rw [hc, hN1']
    simp only [ω, FedTape.commonNext_mk, Finset.range_one]
    decide
  have hf_mem : false ∈ (epCommonEmpKernel E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy
      ω 1 0 true ()).support := by
    rw [PMF.mem_support_iff]
    intro h0
    have hsum : ∑ x : Bool, (execAt E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy
        1 ω).epochCommonTransCnt 0 true () x = 1 := by
      rw [Fintype.sum_bool, hcnt_t, hcnt_f]
    have htr := empPMFOfCounts_toReal_of_pos (show 0 < ∑ x : Bool, _ by rw [hsum]; omega) false
    change (epCommonEmpKernel E one_pos one_pos (by norm_num) (1 / 2) s₀ initPolicy
      ω 1 0 true () false).toReal = _ at htr
    rw [h0, ENNReal.toReal_zero, hcnt_f, hsum] at htr
    norm_num at htr
  have hf_true := hsupp hf_mem
  rw [PMF.mem_support_iff] at hf_true
  simp [E, PMF.pure_apply] at hf_true

/-! ### Lemma D.4 (`lem:pigeon_hole_principle`): Federated Pigeonhole Bounds -/

/-- Partial cumulative global visit counter `Ñ^i_{t, h}(s, a)` immediately after agent `i` executes
step `h` in episode `t`. -/
@[expose] noncomputable def partialCnt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A) : ℕ :=
  (execAt E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h.1 + 1) ω).globalCnt h s a

/-- Key ratio bound on `eventCount`:
* If `max 2 M ≤ N̄`, then `Ñ ≤ 4 N̄`.
* If `N̄ < max 2 M`, then `Ñ ≤ 3 * max 2 M`. -/
theorem partialCnt_ratio_of_eventCount (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy)
    (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A) :
    let Nbar := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
    let Ntilde := partialCnt E hH hM hT δ s₀ initPolicy ω t i h s a
    (max 2 M ≤ Nbar → Ntilde ≤ 4 * Nbar) ∧
    (Nbar < max 2 M → Ntilde ≤ 3 * max 2 M) := by
  intro Nbar Ntilde
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  -- Step 1: `Ntilde ≤ epGlobalCntEnd ω t h s a ≤ globalCnt(t * M * H) + M`.
  have hstep_le_end : stepIdx H M t.1 i.1 h.1 + 1 ≤ (t.1 + 1) * (M * H) := by
    rw [stepIdx_eq]
    have h1 : t.1 * M + i.1 + 1 ≤ (t.1 + 1) * M := by
      have : (t.1 + 1) * M = t.1 * M + M := by ring
      linarith [i.2]
    have h2 : (t.1 * M + i.1) * H + h.1 + 1 ≤ (t.1 * M + i.1 + 1) * H := by
      have : (t.1 * M + i.1 + 1) * H = (t.1 * M + i.1) * H + H := by ring
      linarith [h.2]
    have h3 : (t.1 * M + i.1 + 1) * H ≤ ((t.1 + 1) * M) * H := Nat.mul_le_mul_right H h1
    have h4 : ((t.1 + 1) * M) * H = (t.1 + 1) * (M * H) := by ring
    omega
  have hNtilde_le_end : Ntilde ≤ epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a :=
    (execAt_cnt_mono E hH hM hT hδ0 hδ1 s₀ initPolicy ω hstep_le_end
      (Nat.mul_le_mul_right _ t.2)).1 h s a
  set Gt : ℕ := (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).globalCnt h s a
  have hend_le_Gt : epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a ≤ Gt + M := by
    have hinv_t := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
      (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
    have hinv_e := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
      ((t.1 + 1) * (M * H)) (Nat.mul_le_mul_right _ t.2)
    change (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).globalCnt h s a ≤ Gt + M
    rw [hinv_e.2.1 h s a]
    have hGt_eq : Gt = ∑ j : Fin M,
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt j h s a := hinv_t.2.1 h s a
    have hadd : ∑ j : Fin M,
        ((execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt j h s a + 1) =
        Gt + M := by
      rw [Finset.sum_add_distrib, ← hGt_eq]; simp
    rw [← hadd]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [localCnt_episode_succ E hH hM hT δ s₀ initPolicy ω t j h s a]
    split_ifs <;> omega
  have hNtilde_le_Gt : Ntilde ≤ Gt + M := hNtilde_le_end.trans hend_le_Gt
  -- Step 2: bound `Gt` in terms of `Nbar`.
  let ν : ℝ := syncThreshold (Fintype.card S) (Fintype.card A) H M T E.epsP δ
  have hν_ge : 182 * (M : ℝ) ≤ ν := by
    have hbc := one_le_betaCount hS hA hH hM hT hδ0 hδ1 T
    have h1 : 0 ≤ 14 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) := by
      have := E.epsP_nonneg; positivity
    dsimp only [ν]; rw [syncThreshold_eq]; nlinarith
  have hGt_bound :
      ((Nbar : ℝ) < ν → Gt ≤ 2 * Nbar) ∧ (ν ≤ (Nbar : ℝ) → (Gt : ℝ) ≤ (19 / 7 : ℝ) * Nbar) := by
    by_cases ht0 : t.1 = 0
    · have hGt0 : Gt = 0 := by
        dsimp only [Gt]; rw [ht0, zero_mul, execAt_zero]; simp
      constructor
      · intro _; omega
      · intro _; rw [hGt0, Nat.cast_zero]; positivity
    · let tPrev : Fin T := ⟨t.1 - 1, by omega⟩
      have htPrev_succ : tPrev.1 + 1 = t.1 := by dsimp [tPrev]; omega
      by_cases hsync : didSync E hH hM hT δ s₀ initPolicy ω tPrev = true
      · -- Sync happened at `tPrev`: `Nbar = Gt`!
        have hNbar_eq_Gt : Nbar = Gt := by
          have hMH : 0 < M * H := Nat.mul_pos hM hH
          let k : ℕ := M * H - 1
          let m : ℕ := tPrev.1 * (M * H) + k
          have hm_succ : m + 1 = t.1 * (M * H) := by
            have hk1 : k + 1 = M * H := Nat.sub_add_cancel hMH
            calc
              m + 1 = tPrev.1 * (M * H) + (k + 1) := by dsimp [m]; ring
              _ = tPrev.1 * (M * H) + M * H := by rw [hk1]
              _ = (tPrev.1 + 1) * (M * H) := by ring
              _ = t.1 * (M * H) := by rw [htPrev_succ]
          rw [didSync_eq] at hsync
          rw [htPrev_succ, ← hm_succ, execAt_succ] at hsync
          dsimp only [Nbar, Gt]
          rw [epGlobalCnt_eq, ← hm_succ, execAt_succ]
          have hsf := (execStep_sync_fields E hH hM hT δ s₀ m
            (execAt E hH hM hT δ s₀ initPolicy m ω) ω).1 hsync
          exact congrFun (congrFun (congrFun hsf.2 h) s) a
        constructor
        · intro _; omega
        · intro _; rw [← hNbar_eq_Gt]; linarith [Nat.cast_nonneg (α := ℝ) Nbar]
      · -- No sync at `tPrev`: `¬ syncTriggered` at `tPrev` and epoch counters unchanged!
        have hno : didSync E hH hM hT δ s₀ initPolicy ω tPrev = false := by
          cases hd : didSync E hH hM hT δ s₀ initPolicy ω tPrev
          · rfl
          · exact absurd hd hsync
        have hntrig : ¬ syncTriggered (Fintype.card S) (Fintype.card A) H M T E.epsP δ
            (epGlobalCnt E hH hM hT δ s₀ initPolicy ω tPrev)
            (epLocalCnt E hH hM hT δ s₀ initPolicy ω tPrev)
            (epLocalCntEnd E hH hM hT δ s₀ initPolicy ω tPrev) := by
          intro htr
          have htr' := (didSync_eq_true_iff E hH hM hT δ s₀ initPolicy ω tPrev).mpr htr
          rw [hno] at htr'; simp at htr'
        have heq_ep := epCnt_eq_of_not_didSync E hH hM hT δ s₀ initPolicy ω tPrev
          (by omega) hno
        have ht_fin : (⟨tPrev.1 + 1, by omega⟩ : Fin T) = t := Fin.ext htPrev_succ
        have hNbar_prev : epGlobalCnt E hH hM hT δ s₀ initPolicy ω tPrev h s a = Nbar := by
          have h1 := congrFun (congrFun (congrFun heq_ep.1 h) s) a
          rw [ht_fin] at h1; exact h1.symm
        have hGt_prev : epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω tPrev h s a = Gt := by
          rw [epGlobalCntEnd_eq, htPrev_succ]
        constructor
        · intro hlt_ν
          have hinv_prev := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
            (tPrev.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt tPrev.2))
          have hinv_t := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
            (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
          have hGt_sum : Gt = ∑ j : Fin M,
              epLocalCntEnd E hH hM hT δ s₀ initPolicy ω tPrev j h s a := by
            dsimp only [Gt]; rw [hinv_t.2.1 h s a]; simp [epLocalCntEnd_eq, htPrev_succ]
          have hNbar_sum : Nbar = ∑ j : Fin M,
              epLocalCnt E hH hM hT δ s₀ initPolicy ω tPrev j h s a := by
            rw [← hNbar_prev]; exact hinv_prev.2.2.2.2.2.2.2.1 h s a
          rw [hGt_sum, hNbar_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmono_loc : epLocalCnt E hH hM hT δ s₀ initPolicy ω tPrev j h s a ≤
              epLocalCntEnd E hH hM hT δ s₀ initPolicy ω tPrev j h s a := by
            have h1 := (execAt_cnt_mono E hH hM hT hδ0 hδ1 s₀ initPolicy ω
              (n₁ := tPrev.1 * (M * H)) (n₂ := (tPrev.1 + 1) * (M * H))
              (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ tPrev.2)).2.1 j h s a
            exact (hinv_prev.2.2.2.2.2.2.1 j h s a).trans h1
          have hnot_j : ¬ (epLocalCnt E hH hM hT δ s₀ initPolicy ω tPrev j h s a <
                epLocalCntEnd E hH hM hT δ s₀ initPolicy ω tPrev j h s a ∧
              2 * epLocalCnt E hH hM hT δ s₀ initPolicy ω tPrev j h s a ≤
                epLocalCntEnd E hH hM hT δ s₀ initPolicy ω tPrev j h s a) := by
            intro hbad
            apply hntrig
            exact ⟨j, h, s, a, Or.inl ⟨by rwa [hNbar_prev], hbad.1, hbad.2⟩⟩
          omega
        · intro hge_ν
          let i₀ : Fin M := ⟨0, hM⟩
          have hest_lt : epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω tPrev i₀ h s a < 2 * Nbar := by
            by_contra hge2
            push Not at hge2
            apply hntrig
            refine ⟨i₀, h, s, a, Or.inr ⟨by rwa [hNbar_prev], ?_⟩⟩
            simpa [epEstGlobalCnt_eq, hNbar_prev] using hge2
          have hce := hcnt tPrev i₀ h s a
          rw [abs_le, hGt_prev] at hce
          have hν_eq : 2 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) +
              26 * (M : ℝ) * betaCount (Fintype.card S) (Fintype.card A) H M T δ T =
              (1 / 7 : ℝ) * ν := by
            dsimp only [ν]; rw [syncThreshold_eq]; ring
          have hest_leR : (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω tPrev i₀ h s a : ℝ) ≤
              2 * (Nbar : ℝ) := by exact_mod_cast hest_lt.le
          linarith
  -- Step 3: conclude both ratio bounds!
  constructor
  · intro hge
    have hM_le : M ≤ Nbar := le_trans (le_max_right 2 M) hge
    by_cases hlt_ν : (Nbar : ℝ) < ν
    · have hGt := hGt_bound.1 hlt_ν
      omega
    · push Not at hlt_ν
      have hGt := hGt_bound.2 hlt_ν
      have hNtildeR : (Ntilde : ℝ) ≤ (Gt : ℝ) + (M : ℝ) := by exact_mod_cast hNtilde_le_Gt
      have hMR : (M : ℝ) ≤ (Nbar : ℝ) := by exact_mod_cast hM_le
      have h4R : (Ntilde : ℝ) ≤ 4 * (Nbar : ℝ) := by linarith
      exact_mod_cast h4R
  · intro hlt
    have hlt_ν : (Nbar : ℝ) < ν := by
      have hmax_le : max 2 M ≤ 2 * M := max_le (by omega) (by omega)
      have hNbarR : (Nbar : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le hlt hmax_le)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      linarith
    have hGt := hGt_bound.1 hlt_ν
    have hM_le : M ≤ max 2 M := le_max_right 2 M
    omega

/-- **Lemma D.4 (`lem:pigeon_hole_principle`, repaired split at `max 2 M`)**:
On `eventCount` (and hence on `masterEvent`), splitting at `K = max 2 M` yields:
1. `∑_{i, t, h} 1_{N̄ ≥ K} / N̄ ≤ 4 |S| |A| H log(e M T)`,
2. `∑_{i, t, h} 1_{N̄ ≥ K} / √N̄ ≤ 8 H √(|S| |A| M T)`,
3. `∑_{i, t, h} 1_{N̄ < K} ≤ 3 (max 2 M) H |S| |A|`. -/
theorem pigeonhole_bounds (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy) :
    let K := max 2 M
    let Nbar : Fin M → Fin T → Fin H → ℕ := fun i t h ↦
      epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h)
    (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        (if K ≤ Nbar i t h then (1 : ℝ) / (Nbar i t h : ℝ) else 0) ≤
      4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
        Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ))) ∧
    (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        (if K ≤ Nbar i t h then (1 : ℝ) / Real.sqrt (Nbar i t h : ℝ) else 0) ≤
      8 * (H : ℝ) * Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ))) ∧
    (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        (if Nbar i t h < K then (1 : ℝ) else 0) ≤
      3 * (K : ℝ) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
  intro K Nbar
  let visitSet : Fin H → S → A → Finset (Fin T × Fin M) := fun h s a ↦
    Finset.univ.filter fun p : Fin T × Fin M ↦
      trajState E hH hM hT δ s₀ initPolicy ω p.1 p.2 h.castSucc = s ∧
      trajAction E hH hM hT δ s₀ initPolicy ω p.1 p.2 h = a
  -- On `visitSet h s a`, `partialCnt` is strictly increasing with `stepIdx`, ≥ 1, and ≤ card.
  have hstep_inc : ∀ (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A),
      (t, i) ∈ visitSet h s a →
      partialCnt E hH hM hT δ s₀ initPolicy ω t i h s a =
        (execAt E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h.1) ω).globalCnt h s a + 1 := by
    intro t i h s a hmem
    rw [Finset.mem_filter] at hmem
    let n := stepIdx H M t.1 i.1 h.1
    unfold partialCnt
    rw [execAt_succ, execStep_globalCnt]
    have hh : (⟨n % H, Nat.mod_lt _ hH⟩ : Fin H) = h := Fin.ext (stepIdx_mod h.2)
    have hs : currentStateAt hT s₀ n (execAt E hH hM hT δ s₀ initPolicy n ω) = s :=
      (currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h).trans hmem.2.1
    have ha : (execAt E hH hM hT δ s₀ initPolicy n ω).curPolicy h s = a := by
      rw [execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h, ← hmem.2.1]
      exact hmem.2.2
    simp only [n, hh, hs, ha, ↓reduceIte, and_self]
  have hpc_inj : ∀ (h : Fin H) (s : S) (a : A) {p₁ p₂ : Fin T × Fin M},
      p₁ ∈ visitSet h s a → p₂ ∈ visitSet h s a →
      partialCnt E hH hM hT δ s₀ initPolicy ω p₁.1 p₁.2 h s a =
        partialCnt E hH hM hT δ s₀ initPolicy ω p₂.1 p₂.2 h s a → p₁ = p₂ := by
    intro h s a p₁ p₂ hm1 hm2 heq
    let n₁ := stepIdx H M p₁.1.1 p₁.2.1 h.1
    let n₂ := stepIdx H M p₂.1.1 p₂.2.1 h.1
    have hlt_imp : ∀ q₁ q₂ : Fin T × Fin M, q₁ ∈ visitSet h s a → q₂ ∈ visitSet h s a →
        stepIdx H M q₁.1.1 q₁.2.1 h.1 < stepIdx H M q₂.1.1 q₂.2.1 h.1 →
        partialCnt E hH hM hT δ s₀ initPolicy ω q₁.1 q₁.2 h s a <
          partialCnt E hH hM hT δ s₀ initPolicy ω q₂.1 q₂.2 h s a := by
      intro q₁ q₂ _ hmq2 hlt
      have hmono := (execAt_cnt_mono E hH hM hT hδ0 hδ1 s₀ initPolicy ω
        (n₁ := stepIdx H M q₁.1.1 q₁.2.1 h.1 + 1) (n₂ := stepIdx H M q₂.1.1 q₂.2.1 h.1)
        hlt (Nat.le_of_lt (stepIdx_lt q₂.1 q₂.2 h))).1 h s a
      rw [hstep_inc q₂.1 q₂.2 h s a hmq2]
      exact Nat.lt_succ_of_le hmono
    rcases lt_trichotomy n₁ n₂ with hlt | hne | hgt
    · exact absurd heq (ne_of_lt (hlt_imp p₁ p₂ hm1 hm2 hlt))
    · have ht : p₁.1.1 = p₂.1.1 := by
        have h1 := stepIdx_div_mul hH hM p₁.1.1 p₁.2.2 h.2
        have h2 := stepIdx_div_mul hH hM p₂.1.1 p₂.2.2 h.2
        change n₁ / (M * H) = p₁.1.1 at h1
        change n₂ / (M * H) = p₂.1.1 at h2
        rw [hne] at h1; exact h1.symm.trans h2
      have hi : p₁.2.1 = p₂.2.1 := by
        have h1 := stepIdx_div_mod hH (t := p₁.1.1) p₁.2.2 h.2
        have h2 := stepIdx_div_mod hH (t := p₂.1.1) p₂.2.2 h.2
        change (n₁ / H) % M = p₁.2.1 at h1
        change (n₂ / H) % M = p₂.2.1 at h2
        rw [hne] at h1; exact h1.symm.trans h2
      exact Prod.ext (Fin.ext ht) (Fin.ext hi)
    · exact absurd heq.symm (ne_of_lt (hlt_imp p₂ p₁ hm2 hm1 hgt))
  -- Exact count identity: `(execAt (T * (M * H)) ω).globalCnt h s a = (visitSet h s a).card`.
  have hfinal_cnt : ∀ (h : Fin H) (s : S) (a : A),
      (execAt E hH hM hT δ s₀ initPolicy (T * (M * H)) ω).globalCnt h s a =
        (visitSet h s a).card := by
    intro h s a
    have hinvT := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω (T * (M * H)) le_rfl
    rw [hinvT.2.1 h s a]
    have hloc_T : ∀ i : Fin M,
        (execAt E hH hM hT δ s₀ initPolicy (T * (M * H)) ω).localCnt i h s a =
          (Finset.univ.filter fun t : Fin T ↦
            trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
            trajAction E hH hM hT δ s₀ initPolicy ω t i h = a).card := by
      intro i
      have hdiff := localCnt_episode_diff E hH hM hT δ s₀ initPolicy ω i h s a (Nat.zero_le T)
        le_rfl
      simp only [zero_mul, execAt_zero, initExecState_localCnt, zero_add] at hdiff
      rw [hdiff]
      have hsum_eq : (∑ t' ∈ Finset.Ico 0 T,
            if ht' : t' < T then
              if trajState E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ i h.castSucc = s ∧
                  trajAction E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ i h = a then 1 else 0
            else 0) =
          ∑ t : Fin T,
            if trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
                trajAction E hH hM hT δ s₀ initPolicy ω t i h = a then 1 else 0 := by
        refine Finset.sum_bij (fun t' ht' ↦ ⟨t', (Finset.mem_Ico.mp ht').2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ heq; exact congrArg Fin.val heq
        · intro t _; exact ⟨t.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, t.2⟩, rfl⟩
        · intro t' ht'; have hlt := (Finset.mem_Ico.mp ht').2; simp only [hlt, ↓reduceDIte]
      rw [hsum_eq, Finset.sum_boole]; simp
    simp_rw [hloc_T]
    have hcard_prod : (visitSet h s a).card =
        ∑ i : Fin M, (Finset.univ.filter fun t : Fin T ↦
          trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
          trajAction E hH hM hT δ s₀ initPolicy ω t i h = a).card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := visitSet h s a)
        (t := (Finset.univ : Finset (Fin M))) (g := Prod.snd)
      have hlhs : (visitSet h s a).filter (fun x ↦ x.2 ∈ (Finset.univ : Finset (Fin M))) =
          visitSet h s a := by simp
      rw [hlhs] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpv, rfl⟩
        rw [Finset.mem_filter] at hpv ⊢
        exact ⟨Finset.mem_univ _, hpv.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨(t, i), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩
    exact hcard_prod.symm
  have hpc_mem_Icc : ∀ (h : Fin H) (s : S) (a : A) {p : Fin T × Fin M},
      p ∈ visitSet h s a →
      partialCnt E hH hM hT δ s₀ initPolicy ω p.1 p.2 h s a ∈
        Finset.Icc 1 (visitSet h s a).card := by
    intro h s a p hp
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [hstep_inc p.1 p.2 h s a hp]; omega
    · rw [← hfinal_cnt h s a]
      exact (execAt_cnt_mono E hH hM hT hδ0 hδ1 s₀ initPolicy ω
        (stepIdx_lt p.1 p.2 h) le_rfl).1 h s a
  -- Partition `(i, t, h)` by `(h, s, a)` via `visitSet h s a`.
  have hpartition : ∀ (F : Fin M → Fin T → Fin H → ℝ),
      ∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H, F i t h =
        ∑ h : Fin H, ∑ s : S, ∑ a : A, ∑ p ∈ visitSet h s a, F p.2 p.1 h := by
    intro F
    have h1 : ∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H, F i t h =
        ∑ h : Fin H, ∑ p : Fin T × Fin M, F p.2 p.1 h := by
      calc
        ∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H, F i t h
            = ∑ i : Fin M, ∑ h : Fin H, ∑ t : Fin T, F i t h :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ h : Fin H, ∑ i : Fin M, ∑ t : Fin T, F i t h := Finset.sum_comm
        _ = ∑ h : Fin H, ∑ t : Fin T, ∑ i : Fin M, F i t h :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ h : Fin H, ∑ p : Fin T × Fin M, F p.2 p.1 h :=
          Finset.sum_congr rfl fun h _ ↦
            (Fintype.sum_prod_type (fun p : Fin T × Fin M ↦ F p.2 p.1 h)).symm
    rw [h1]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin T × Fin M)))
      (g := fun p : Fin T × Fin M ↦
        (trajState E hH hM hT δ s₀ initPolicy ω p.1 p.2 h.castSucc,
          trajAction E hH hM hT δ s₀ initPolicy ω p.1 p.2 h))
      (f := fun p ↦ F p.2 p.1 h)
    rw [← hfib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp [visitSet, Prod.ext_iff]
  have hvisit_card_le : ∀ (h : Fin H) (s : S) (a : A), (visitSet h s a).card ≤ M * T := by
    intro h s a
    calc
      (visitSet h s a).card ≤ (Finset.univ : Finset (Fin T × Fin M)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = M * T := by simp [mul_comm]
  have hvisit_card_sum : ∑ h : Fin H, ∑ s : S, ∑ a : A, ((visitSet h s a).card : ℝ) =
      (H : ℝ) * (M : ℝ) * (T : ℝ) := by
    have h1 := hpartition (fun _ _ _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    rw [← h1]; ring
  -- Now prove the 3 inequalities!
  refine ⟨?_, ?_, ?_⟩
  · -- Inequality 1: harmonic sum.
    rw [hpartition]
    have hper : ∀ (h : Fin H) (s : S) (a : A),
        ∑ p ∈ visitSet h s a,
            (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / (Nbar p.2 p.1 h : ℝ) else 0) ≤
          4 * Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) := by
      intro h s a
      let pc : Fin T × Fin M → ℕ := fun p ↦ partialCnt E hH hM hT δ s₀ initPolicy ω p.1 p.2 h s a
      have hpt : ∀ p ∈ visitSet h s a,
          (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / (Nbar p.2 p.1 h : ℝ) else 0) ≤
            4 * ((1 : ℝ) / (pc p : ℝ)) := by
        intro p hp
        split_ifs with hK
        · have hmem := Finset.mem_filter.mp hp
          have hNb_eq : Nbar p.2 p.1 h = epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a := by
            dsimp only [Nbar]; rw [hmem.2.1, hmem.2.2]
          rw [hNb_eq] at hK ⊢
          have hrat := (partialCnt_ratio_of_eventCount E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt
            p.1 p.2 h s a).1 hK
          have hNb_pos : (0 : ℝ) < (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) := by
            have h2 : 2 ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a :=
              (le_max_left 2 M).trans hK
            exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) h2)
          have hpc_pos : (0 : ℝ) < (pc p : ℝ) := by
            have h1 := (Finset.mem_Icc.mp (hpc_mem_Icc h s a hp)).1
            exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
          have hratR : (pc p : ℝ) ≤
              4 * (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) := by
            exact_mod_cast hrat
          rw [mul_one_div, div_le_div_iff₀ hNb_pos hpc_pos]; linarith
        · positivity
      have hsum1 : ∑ p ∈ visitSet h s a,
            (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / (Nbar p.2 p.1 h : ℝ) else 0) ≤
          4 * ∑ p ∈ visitSet h s a, (1 : ℝ) / (pc p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      have hsum2 : ∑ p ∈ visitSet h s a, (1 : ℝ) / (pc p : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (visitSet h s a).card, (1 : ℝ) / (n : ℝ) := by
        have himg : ∑ p ∈ visitSet h s a, (1 : ℝ) / (pc p : ℝ) =
            ∑ n ∈ (visitSet h s a).image pc, (1 : ℝ) / (n : ℝ) :=
          (Finset.sum_image (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))
            fun p₁ hp₁ p₂ hp₂ heq ↦ hpc_inj h s a hp₁ hp₂ heq).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        exact hpc_mem_Icc h s a hp
      have hsum3 : ∑ n ∈ Finset.Icc 1 (visitSet h s a).card, (1 : ℝ) / (n : ℝ) ≤
          Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) := by
        by_cases hc0 : (visitSet h s a).card = 0
        · rw [hc0]
          simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
          refine Real.log_nonneg ?_
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          have hMT : (1 : ℝ) ≤ (M : ℝ) * (T : ℝ) := by nlinarith
          nlinarith [Real.one_le_exp zero_le_one]
        · have hc1 : 1 ≤ (visitSet h s a).card := Nat.pos_of_ne_zero hc0
          calc
            ∑ n ∈ Finset.Icc 1 (visitSet h s a).card, (1 : ℝ) / (n : ℝ)
                ≤ 1 + Real.log ((visitSet h s a).card : ℝ) := harmonic_sum_le_one_add_log hc1
            _ = Real.log (Real.exp 1 * ((visitSet h s a).card : ℝ)) := by
              rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr hc1).ne', Real.log_exp]
            _ ≤ Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) := by
              refine Real.log_le_log (by positivity) ?_
              have hle : ((visitSet h s a).card : ℝ) ≤ (M : ℝ) * (T : ℝ) := by
                exact_mod_cast hvisit_card_le h s a
              nlinarith [Real.exp_pos 1]
      linarith
    calc
      ∑ h : Fin H, ∑ s : S, ∑ a : A, ∑ p ∈ visitSet h s a,
          (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / (Nbar p.2 p.1 h : ℝ) else 0)
          ≤ ∑ _h : Fin H, ∑ _s : S, ∑ _a : A, 4 * Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) :=
        Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          hper h s a
      _ = 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
          Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
  · -- Inequality 2: inverse square-root sum.
    rw [hpartition]
    have hper : ∀ (h : Fin H) (s : S) (a : A),
        ∑ p ∈ visitSet h s a,
            (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / Real.sqrt (Nbar p.2 p.1 h : ℝ) else 0) ≤
          4 * Real.sqrt ((visitSet h s a).card : ℝ) := by
      intro h s a
      let pc : Fin T × Fin M → ℕ := fun p ↦ partialCnt E hH hM hT δ s₀ initPolicy ω p.1 p.2 h s a
      have hpt : ∀ p ∈ visitSet h s a,
          (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / Real.sqrt (Nbar p.2 p.1 h : ℝ) else 0) ≤
            2 * ((1 : ℝ) / Real.sqrt (pc p : ℝ)) := by
        intro p hp
        split_ifs with hK
        · have hmem := Finset.mem_filter.mp hp
          have hNb_eq : Nbar p.2 p.1 h = epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a := by
            dsimp only [Nbar]; rw [hmem.2.1, hmem.2.2]
          rw [hNb_eq] at hK ⊢
          have hrat := (partialCnt_ratio_of_eventCount E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt
            p.1 p.2 h s a).1 hK
          have hNb_pos : (0 : ℝ) < (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) := by
            have h2 : 2 ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a :=
              (le_max_left 2 M).trans hK
            exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) h2)
          have hpc_pos : (0 : ℝ) < (pc p : ℝ) := by
            have h1 := (Finset.mem_Icc.mp (hpc_mem_Icc h s a hp)).1
            exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
          have hsqrt_le : Real.sqrt (pc p : ℝ) ≤
              2 * Real.sqrt (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) := by
            have hratR : (pc p : ℝ) ≤
                4 * (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) := by
              exact_mod_cast hrat
            calc
              Real.sqrt (pc p : ℝ)
                  ≤ Real.sqrt (4 * (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ)) :=
                Real.sqrt_le_sqrt hratR
              _ = Real.sqrt 4 *
                  Real.sqrt (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) :=
                Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a : ℝ) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hNb_pos) (Real.sqrt_pos.mpr hpc_pos)]
          linarith
        · positivity
      have hsum1 : ∑ p ∈ visitSet h s a,
            (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / Real.sqrt (Nbar p.2 p.1 h : ℝ) else 0) ≤
          2 * ∑ p ∈ visitSet h s a, (1 : ℝ) / Real.sqrt (pc p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      have hsum2 : ∑ p ∈ visitSet h s a, (1 : ℝ) / Real.sqrt (pc p : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (visitSet h s a).card, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        have himg : ∑ p ∈ visitSet h s a, (1 : ℝ) / Real.sqrt (pc p : ℝ) =
            ∑ n ∈ (visitSet h s a).image pc, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          (Finset.sum_image (f := fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ))
            fun p₁ hp₁ p₂ hp₂ heq ↦ hpc_inj h s a hp₁ hp₂ heq).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        exact hpc_mem_Icc h s a hp
      linarith [inv_sqrt_sum_le_two_sqrt (visitSet h s a).card]
    have hcs := sum_sqrt_le_sqrt_card_mul_sum
      (f := fun idx : Fin H × S × A ↦ ((visitSet idx.1 idx.2.1 idx.2.2).card : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)
    have hsum_flat : ∑ idx : Fin H × S × A, Real.sqrt ((visitSet idx.1 idx.2.1 idx.2.2).card : ℝ) =
        ∑ h : Fin H, ∑ s : S, ∑ a : A, Real.sqrt ((visitSet h s a).card : ℝ) := by
      simp_rw [Fintype.sum_prod_type]
    have hsum_card_flat : ∑ idx : Fin H × S × A, ((visitSet idx.1 idx.2.1 idx.2.2).card : ℝ) =
        (H : ℝ) * (M : ℝ) * (T : ℝ) := by
      simp_rw [Fintype.sum_prod_type]; exact hvisit_card_sum
    rw [hsum_flat, hsum_card_flat] at hcs
    have hcard_idx : (Fintype.card (Fin H × S × A) : ℝ) =
        (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
    rw [hcard_idx] at hcs
    have hsqrt_eq : Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          ((H : ℝ) * (M : ℝ) * (T : ℝ))) =
        (H : ℝ) * Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ)) := by
      have hprod :
          (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((H : ℝ) * (M : ℝ) * (T : ℝ)) =
          (H : ℝ) ^ 2 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ)) := by
        ring
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg H)]
    rw [hsqrt_eq] at hcs
    calc
      ∑ h : Fin H, ∑ s : S, ∑ a : A, ∑ p ∈ visitSet h s a,
          (if K ≤ Nbar p.2 p.1 h then (1 : ℝ) / Real.sqrt (Nbar p.2 p.1 h : ℝ) else 0)
          ≤ ∑ h : Fin H, ∑ s : S, ∑ a : A, 4 * Real.sqrt ((visitSet h s a).card : ℝ) :=
        Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          hper h s a
      _ = 4 * ∑ h : Fin H, ∑ s : S, ∑ a : A, Real.sqrt ((visitSet h s a).card : ℝ) := by
        simp_rw [← Finset.mul_sum]
      _ ≤ 4 * ((H : ℝ) *
            Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 8 * (H : ℝ) *
            Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ)) := by
        have hnn : 0 ≤ (H : ℝ) *
            Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ)) := by
          positivity
        linarith
  · -- Inequality 3: small-count sum.
    rw [hpartition]
    have hper : ∀ (h : Fin H) (s : S) (a : A),
        ∑ p ∈ visitSet h s a, (if Nbar p.2 p.1 h < K then (1 : ℝ) else 0) ≤ 3 * (K : ℝ) := by
      intro h s a
      let pc : Fin T × Fin M → ℕ := fun p ↦ partialCnt E hH hM hT δ s₀ initPolicy ω p.1 p.2 h s a
      let smallSet : Finset (Fin T × Fin M) := (visitSet h s a).filter fun p ↦ Nbar p.2 p.1 h < K
      have hsum_eq : ∑ p ∈ visitSet h s a, (if Nbar p.2 p.1 h < K then (1 : ℝ) else 0) =
          (smallSet.card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hsum_eq]
      have hcard_le : smallSet.card ≤ 3 * K := by
        have himg_sub : smallSet.image pc ⊆ Finset.Icc 1 (3 * K) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
          rw [Finset.mem_filter] at hp
          have hmem := Finset.mem_filter.mp hp.1
          have hNb_eq : Nbar p.2 p.1 h = epGlobalCnt E hH hM hT δ s₀ initPolicy ω p.1 h s a := by
            dsimp only [Nbar]; rw [hmem.2.1, hmem.2.2]
          rw [hNb_eq] at hp
          have hrat := (partialCnt_ratio_of_eventCount E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt
            p.1 p.2 h s a).2 hp.2
          have hge1 := (Finset.mem_Icc.mp (hpc_mem_Icc h s a hp.1)).1
          exact Finset.mem_Icc.mpr ⟨hge1, hrat⟩
        have hinj : smallSet.card = (smallSet.image pc).card :=
          (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
            hpc_inj h s a (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq).symm
        calc
          smallSet.card = (smallSet.image pc).card := hinj
          _ ≤ (Finset.Icc 1 (3 * K)).card := Finset.card_le_card himg_sub
          _ = 3 * K := by rw [Nat.card_Icc]; omega
      exact_mod_cast hcard_le
    calc
      ∑ h : Fin H, ∑ s : S, ∑ a : A, ∑ p ∈ visitSet h s a,
          (if Nbar p.2 p.1 h < K then (1 : ℝ) else 0)
          ≤ ∑ _h : Fin H, ∑ _s : S, ∑ _a : A, 3 * (K : ℝ) :=
        Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          hper h s a
      _ = 3 * (K : ℝ) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Formalization Note Counterexample (Lemma D.4 literal small-count bound, `main.tex` L1885)**:
In the literal third inequality of Lemma D.4 (`lem:pigeon_hole_principle`), the sum
`∑_{i, t, h} 1_{N̄^i_{t, h} ≤ 1}` is claimed to be at most `4 H |S| |A|` independently of `M`.
On a 1-state, 1-action, `H = 1, M = 5, T = 1` federated MDP (`ε_p = ε_r = 0`), every tape `ω`
belongs to `masterEvent` (`G(δ)`), yet at episode `t = 0` all `5` agents have `N̄^i_{0, 0} = 0 ≤ 1`,
so the sum equals `5 > 4 = 4 H |S| |A|`. -/
theorem pigeonhole_literal_counterexample :
    ∃ (E : FederatedMDP Unit Unit 1 5) (s₀ : Fin 1 → Unit) (initPolicy : Policy Unit Unit 1)
      (ω : FedTape Unit Unit 1 5 1),
      ω ∈ masterEvent E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ∧
      (4 : ℝ) * (1 : ℝ) * (Fintype.card Unit : ℝ) * (Fintype.card Unit : ℝ) <
        ∑ i : Fin 5, ∑ t : Fin 1, ∑ h : Fin 1,
          if epGlobalCnt E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t h
              (trajState E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t i h.castSucc)
              (trajAction E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t i h) ≤ 1
          then (1 : ℝ) else 0 := by
  let E : FederatedMDP Unit Unit 1 5 :=
    { commonKernel := fun _ _ _ ↦ PMF.pure ()
      indivKernel := fun _ _ _ _ ↦ PMF.pure ()
      epsP := 0
      epsP_nonneg := le_rfl
      epsP_lt_one := by norm_num
      agentReward := fun _ _ _ _ ↦ 0
      agentReward_nonneg := fun _ _ _ _ ↦ le_rfl
      agentReward_le_one := fun _ _ _ _ ↦ by norm_num
      epsR := 0
      epsR_nonneg := le_rfl
      epsR_lt_one := by norm_num
      reward_heterogeneity := fun _ _ _ _ _ ↦ by norm_num }
  let s₀ : Fin 1 → Unit := fun _ ↦ ()
  let initPolicy : Policy Unit Unit 1 := fun _ _ ↦ ()
  let ω : FedTape Unit Unit 1 5 1 :=
    ⟨fun idx ↦ match idx with
      | .common _ _ _ _ => ()
      | .coin _ _ _ _ => ⟨false⟩
      | .indiv _ _ _ _ _ => ()⟩
  refine ⟨E, s₀, initPolicy, ω, ?_, ?_⟩
  · have hN0 : ∀ (t : Fin 1) (h : Fin 1) (s a : Unit),
        epGlobalCnt E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t h s a = 0 := by
      intro t h s a
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht; simp [epGlobalCnt_eq, execAt_zero]
    have hKL : ω ∈ eventKL E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy := by
      intro t h s a N hN; simp [N, hN0] at hN
    have hCom : ω ∈ eventCommon E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy := by
      intro t h s a N hN; simp [N, hN0] at hN
    have hStar : ω ∈ eventStar E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy := by
      intro t h s a N hN; simp [N, hN0] at hN
    have hVar : ω ∈ eventVar E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy := by
      intro t
      have hzero : ∀ (t' : Fin 1) (i : Fin 5) (h : Fin 1),
          pmfVar (E.agentKernel i h
            (trajState E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t' i h.castSucc)
            (trajAction E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t' i h))
            ((E.agentMDP i).valueFunc
              (epPolicy E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t')
              h.succ) = 0 := by
        intro t' i h
        have hlast : h.succ = Fin.last 1 := by ext; simp [Fin.eq_zero h]
        have hv0 : ∀ x, (E.agentMDP i).valueFunc
            (epPolicy E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t')
            h.succ x = 0 := fun x ↦ hlast ▸ (E.agentMDP i).valueFunc_last _ x
        simp only [pmfVar_eq_expect_sq_sub_mean, pmfExpect_eq_sum, hv0, mul_zero,
          Finset.sum_const_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      simp_rw [hzero, Finset.sum_const_zero]
      have hbv := one_le_betaVar (M := 5) (δ := 1 / 2) (by norm_num) (by norm_num) (t.1 + 1)
      have hsq_nn : 0 ≤ Real.sqrt (2 * (1 : ℝ) ^ 5 * (5 : ℝ) * ((t.1 + 1 : ℕ) : ℝ) *
          betaVar 5 (1 / 2) (t.1 + 1)) := Real.sqrt_nonneg _
      have ht_nn : (0 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hCnt : ω ∈ eventCount E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy := by
      intro t i h s a
      have ht : t = 0 := Subsingleton.elim t 0
      have hh : h = 0 := Subsingleton.elim h 0
      subst ht hh
      have hloc_e : ∀ j : Fin 5,
          epLocalCntEnd E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0 j 0 s a = 1 := by
        intro j
        rw [epLocalCntEnd_eq]
        have hl := localCnt_episode_succ E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω
          0 j 0 s a
        have hs : trajState E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0 j
            (0 : Fin 1).castSucc = s := Subsingleton.elim _ _
        have ha : trajAction E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0 j 0 = a :=
          Subsingleton.elim _ _
        simpa [execAt_zero, hs, ha] using hl
      have hinv5 := execAt_tapeInvariant E one_pos (by norm_num) one_pos (δ := 1 / 2)
        (by norm_num) (by norm_num) s₀ initPolicy ω 5 (by norm_num)
      have hglob_e : epGlobalCntEnd E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0 0 s a
          = 5 := by
        change
          (execAt E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy 5 ω).globalCnt 0 s a = 5
        rw [hinv5.2.1 0 s a]
        have h5 : ∀ j : Fin 5, (execAt E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy 5
            ω).localCnt j 0 s a = 1 := fun j ↦ hloc_e j
        simp_rw [h5]; simp
      have hest_e : epEstGlobalCnt E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0 i 0 s a
          = 5 := by
        rw [epEstGlobalCnt_eq, hN0 0 0 s a, hloc_e i]
        simp [epLocalCnt_eq, execAt_zero]
      rw [hglob_e, hest_e, sub_self, abs_zero]
      have hbc := one_le_betaCount (nS := Fintype.card Unit) (nA := Fintype.card Unit) (H := 1)
        (M := 5) (T := 1) (δ := 1 / 2) Fintype.card_pos Fintype.card_pos one_pos (by norm_num)
        one_pos (by norm_num) (by norm_num) 1
      dsimp only [E]; linarith
    have hAz : ω ∈ eventAzuma E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy := by
      intro h
      have hzeta0 : ∀ (t : Fin 1) (i : Fin 5) (h' : Fin 1),
          zetaTerm E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t i h' = 0 := by
        intro t i h'
        have ht : t = 0 := Subsingleton.elim t 0
        have hh' : h' = 0 := Subsingleton.elim h' 0
        subst ht hh'
        have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
        have hinv0 := execAt_tapeInvariant E one_pos (by norm_num) one_pos (δ := 1 / 2)
          (by norm_num) (by norm_num) s₀ initPolicy ω 0 (by norm_num)
        rw [zetaTerm_eq]
        have hv0 : ∀ x, epV E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0
            (0 : Fin 1).succ x = 0 := fun x ↦ hlast ▸ hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
        have hvc0 : ∀ x, (E.commonMDP (by norm_num)).valueFunc
            (epPolicy E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω 0)
            (0 : Fin 1).succ x = 0 := fun x ↦ hlast ▸ (E.commonMDP (by norm_num)).valueFunc_last _ x
        simp only [pmfExpect_eq_sum, hv0, hvc0, sub_self, mul_zero, Finset.sum_const_zero]
      simp_rw [hzeta0, mul_zero, Finset.sum_const_zero]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
    exact ⟨⟨⟨⟨⟨hKL, hCom⟩, hStar⟩, hVar⟩, hCnt⟩, hAz⟩
  · have hN0 : ∀ (i : Fin 5) (t : Fin 1) (h : Fin 1),
        epGlobalCnt E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t h
          (trajState E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t i h.castSucc)
          (trajAction E one_pos (by norm_num) one_pos (1 / 2) s₀ initPolicy ω t i h) = 0 := by
      intro i t h
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht; simp [epGlobalCnt_eq, execAt_zero]
    simp_rw [hN0]
    norm_num

end OptimismAndPigeonhole

end Papers.arxiv_2410_22908
