module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_06293.Defs
public import Papers.arxiv_2404_06293.ProphetHardness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secretary Model: Truthfulness of the 4e-Approximation Mechanism (Lemma 4)

Deterministic online stopping rules, critical payment characterization (`main.tex:636`), and
Lemma 4 (`lem:sec_truthful`, `main.tex:690-695`) for Algorithm 4
(`algo:secretary_farsighted_mechanism`) from Section 4.3 of Simon Mauras, Divyarthi Mohan, and
Rebecca Reiffenhäuser, *Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`),
including universal EPIC for the Multinomial dummy-agent lottery.

## Main definitions

- `sampleFinset`: sample-phase index set `{j : Fin n | j.val < t0}`.
- `secretaryMechStrictRule`, `secretaryMechTieBreakRule`: deterministic online allocation rules of
  Algorithm 4 for fixed arrival orderings and cutoffs `(t0, t1)`.
- `secretaryMechMultinomialMechanism`: randomized online mechanism drawing cutoffs from
  `Multinomial(n; 1/2, 1/(2e), 1/2 - 1/(2e))`.

## Main results

- `secretaryMechStrict_isMonotoneAlloc` and `secretaryMechTieBreak_isMonotoneAlloc`: signal
  monotonicity of Algorithm 4 under monotone valuations (without single crossing).
- `criticalPayment_secretaryMechStrict_eq`: exact match with the explicit payment formula
  (`main.tex:636`).
- `secretaryMech_isEPIC`, `secretaryMechTieBreak_isEPIC`,
  `secretaryMechMultinomial_isUniversallyEPIC`: Lemma 4 (`lem:sec_truthful`, `main.tex:690-695`)
  proving EPIC, IR, and (in myopic mode) prompt payments in both deterministic and randomized
  Multinomial-cutoff forms.
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-- Sample-phase index set `{j : Fin n | j.val < t0}` for a fixed arrival order. -/
public def sampleFinset (n t0 : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val < t0

private theorem restrictSignal_update_insert_sampleFinset_of_lt {n t0 : ℕ}
    (s : SignalProfile (Fin n)) {i t : Fin n} (ht0 : t0 ≤ t.val) (hit : i < t) (z : ℝ≥0) :
    restrictSignal (Function.update s t z) (insert i (sampleFinset n t0)) =
      restrictSignal s (insert i (sampleFinset n t0)) := by
  have ht_not : t ∉ insert i (sampleFinset n t0) := by
    simp only [Finset.mem_insert, sampleFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or]
    exact ⟨hit.ne', by omega⟩
  exact restrictSignal_update_of_notMem s ht_not z

private theorem restrictSignal_le_update_insert_sampleFinset {n t0 : ℕ}
    (s : SignalProfile (Fin n)) (t : Fin n) {z : ℝ≥0} (hsz : s t ≤ z) :
    restrictSignal s (insert t (sampleFinset n t0)) ≤
      restrictSignal (Function.update s t z) (insert t (sampleFinset n t0)) := by
  intro x
  by_cases hx : x ∈ insert t (sampleFinset n t0)
  · by_cases hxt : x = t
    · subst hxt; simp [hx, hsz]
    · simp [hx, hxt]
  · simp [hx]

private theorem restrictSignal_congr_insert_sampleFinset {n t0 : ℕ}
    {s s' : SignalProfile (Fin n)} {t j : Fin n} (hj : j ≤ t) (ht0 : t0 ≤ t.val)
    (h : ∀ l ≤ t, s l = s' l) :
    restrictSignal s (insert j (sampleFinset n t0)) =
      restrictSignal s' (insert j (sampleFinset n t0)) := by
  ext x
  by_cases hx : x ∈ insert j (sampleFinset n t0)
  · have hxt : x ≤ t := by
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hj
      · have := (Finset.mem_filter.mp hx).2
        exact Fin.le_def.mpr (by omega)
    simp [hx, h x hxt]
  · simp [hx]

/-- Deterministic online stopping rule of Algorithm 4 (`algo:secretary_farsighted_mechanism`,
`main.tex:631-634`) with strict `>` comparison on a fixed arrival ordering and cutoffs `(t0, t1)`:
stop at the first `t` with `t1 ≤ t.val` and `v_t(s_{[t0] ∪ {t}}) > v_i(s_{[t0] ∪ {i}})` for all
`t0 ≤ i < t`. -/
public noncomputable def secretaryMechStrictRule {n : ℕ} (t0 t1 : ℕ)
    (v : Fin n → Valuation (Fin n)) : OnlineStoppingRule n where
  stop t s :=
    @decide (t1 ≤ t.val ∧ ∀ i : Fin n, t0 ≤ i.val → i < t →
      v i (restrictSignal s (insert i (sampleFinset n t0))) <
        v t (restrictSignal s (insert t (sampleFinset n t0)))) (Classical.propDecidable _)
  dependsOnPrefix t s s' h := by
    by_cases ht1 : t1 ≤ t.val
    · simp only [ht1, true_and]
      congr 1; apply propext
      refine forall₂_congr fun i hi ↦ forall_congr' fun hit ↦ ?_
      have ht0 : t0 ≤ t.val := by have := Fin.lt_def.mp hit; omega
      rw [restrictSignal_congr_insert_sampleFinset hit.le ht0 h,
        restrictSignal_congr_insert_sampleFinset le_rfl ht0 h]
    · simp [ht1]

/-- Tie-broken deterministic online stopping rule of Algorithm 4 (using `≤`, i.e., breaking ties by
larger arrival index, matching `best_R` in `main.tex:656`). -/
public noncomputable def secretaryMechTieBreakRule {n : ℕ} (t0 t1 : ℕ)
    (v : Fin n → Valuation (Fin n)) : OnlineStoppingRule n where
  stop t s :=
    @decide (t1 ≤ t.val ∧ ∀ i : Fin n, t0 ≤ i.val → i < t →
      v i (restrictSignal s (insert i (sampleFinset n t0))) ≤
        v t (restrictSignal s (insert t (sampleFinset n t0)))) (Classical.propDecidable _)
  dependsOnPrefix t s s' h := by
    by_cases ht1 : t1 ≤ t.val
    · simp only [ht1, true_and]
      congr 1; apply propext
      refine forall₂_congr fun i hi ↦ forall_congr' fun hit ↦ ?_
      have ht0 : t0 ≤ t.val := by have := Fin.lt_def.mp hit; omega
      rw [restrictSignal_congr_insert_sampleFinset hit.le ht0 h,
        restrictSignal_congr_insert_sampleFinset le_rfl ht0 h]
    · simp [ht1]

/-- Monotonicity of Algorithm 4's strict-`>` allocation rule in each agent's own signal
(`lem:sec_truthful`, `main.tex:690-695`): requires ONLY monotone valuations (no single crossing)
whenever `t0 ≤ t1`. -/
public theorem secretaryMechStrict_isMonotoneAlloc {n : ℕ} {t0 t1 : ℕ} (ht01 : t0 ≤ t1)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ i, Monotone (v i)) :
    IsMonotoneAlloc (secretaryMechStrictRule t0 t1 v).toOnlineAllocation := by
  intro t s z hsz hwin
  have hst : (secretaryMechStrictRule t0 t1 v).stoppingTime s = some t :=
    ((secretaryMechStrictRule t0 t1 v).toOnlineAllocation_alloc_eq_true_iff s t).mp hwin
  have hspec := (secretaryMechStrictRule t0 t1 v).stoppingTime_eq_some_iff.mp hst
  have hcond : t1 ≤ t.val ∧ ∀ i : Fin n, t0 ≤ i.val → i < t →
      v i (restrictSignal s (insert i (sampleFinset n t0))) <
        v t (restrictSignal s (insert t (sampleFinset n t0))) := by
    simpa [secretaryMechStrictRule] using hspec.1
  rw [(secretaryMechStrictRule t0 t1 v).toOnlineAllocation_alloc_eq_true_iff,
    (secretaryMechStrictRule t0 t1 v).stoppingTime_eq_some_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [secretaryMechStrictRule, decide_eq_true_eq]
    refine ⟨hcond.1, fun i hi hit ↦ ?_⟩
    rw [restrictSignal_update_insert_sampleFinset_of_lt s (ht01.trans hcond.1) hit z]
    exact lt_of_lt_of_le (hcond.2 i hi hit)
      (hmono t (restrictSignal_le_update_insert_sampleFinset s t hsz))
  · have hagree : ∀ l ≤ j, Function.update s t z l = s l := fun l hl ↦ by
      simp [ne_of_lt (hl.trans_lt hj)]
    rw [(secretaryMechStrictRule t0 t1 v).dependsOnPrefix j _ s hagree]
    exact hspec.2 j hj

/-- Monotonicity of Algorithm 4's tie-broken (`best_R`) allocation rule in each agent's own signal
whenever `t0 ≤ t1`. -/
public theorem secretaryMechTieBreak_isMonotoneAlloc {n : ℕ} {t0 t1 : ℕ} (ht01 : t0 ≤ t1)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ i, Monotone (v i)) :
    IsMonotoneAlloc (secretaryMechTieBreakRule t0 t1 v).toOnlineAllocation := by
  intro t s z hsz hwin
  have hst : (secretaryMechTieBreakRule t0 t1 v).stoppingTime s = some t :=
    ((secretaryMechTieBreakRule t0 t1 v).toOnlineAllocation_alloc_eq_true_iff s t).mp hwin
  have hspec := (secretaryMechTieBreakRule t0 t1 v).stoppingTime_eq_some_iff.mp hst
  have hcond : t1 ≤ t.val ∧ ∀ i : Fin n, t0 ≤ i.val → i < t →
      v i (restrictSignal s (insert i (sampleFinset n t0))) ≤
        v t (restrictSignal s (insert t (sampleFinset n t0))) := by
    simpa [secretaryMechTieBreakRule] using hspec.1
  rw [(secretaryMechTieBreakRule t0 t1 v).toOnlineAllocation_alloc_eq_true_iff,
    (secretaryMechTieBreakRule t0 t1 v).stoppingTime_eq_some_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [secretaryMechTieBreakRule, decide_eq_true_eq]
    refine ⟨hcond.1, fun i hi hit ↦ ?_⟩
    rw [restrictSignal_update_insert_sampleFinset_of_lt s (ht01.trans hcond.1) hit z]
    exact (hcond.2 i hi hit).trans
      (hmono t (restrictSignal_le_update_insert_sampleFinset s t hsz))
  · have hagree : ∀ l ≤ j, Function.update s t z l = s l := fun l hl ↦ by
      simp [ne_of_lt (hl.trans_lt hj)]
    rw [(secretaryMechTieBreakRule t0 t1 v).dependsOnPrefix j _ s hagree]
    exact hspec.2 j hj

/-- Explicit formula for Algorithm 4's critical payment when agent `t` wins (`main.tex:636`):
the infimum of `v_t(s_{-t}, z)` over `z ≥ 0` such that
`v_t(s_{[t0]}, z) > v_i(s_{[t0] ∪ {i}})` for all `t0 ≤ i < t`. -/
public theorem criticalPayment_secretaryMechStrict_eq {n : ℕ} (mode : AgentMode) {t0 t1 : ℕ}
    (ht01 : t0 ≤ t1) (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (t : Fin n)
    (hwin : (secretaryMechStrictRule t0 t1 v).toOnlineAllocation.alloc s t = true) :
    criticalPayment mode v (secretaryMechStrictRule t0 t1 v).toOnlineAllocation s t =
      sInf {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, t0 ≤ i.val → i < t →
          v i (restrictSignal s (insert i (sampleFinset n t0))) <
            v t (restrictSignal (Function.update s t z) (insert t (sampleFinset n t0)))) ∧
        r = (effectiveVal mode v t (Function.update s t z) : ℝ)} := by
  have hst := ((secretaryMechStrictRule t0 t1 v).toOnlineAllocation_alloc_eq_true_iff s t).mp hwin
  have hspec := (secretaryMechStrictRule t0 t1 v).stoppingTime_eq_some_iff.mp hst
  have ht1 : t1 ≤ t.val := (by simpa [secretaryMechStrictRule] using hspec.1 : _ ∧ _).1
  rw [criticalPayment_eq]
  simp only [hwin, ↓reduceIte]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun z ↦ and_congr_left fun _ ↦ ?_
  rw [(secretaryMechStrictRule t0 t1 v).toOnlineAllocation_alloc_eq_true_iff,
    (secretaryMechStrictRule t0 t1 v).stoppingTime_eq_some_iff]
  have hprev : ∀ j < t, (secretaryMechStrictRule t0 t1 v).stop j (Function.update s t z) = false :=
    fun j hj ↦ by
      rw [(secretaryMechStrictRule t0 t1 v).dependsOnPrefix j _ s fun l hl ↦ by
        simp [ne_of_lt (hl.trans_lt hj)]]
      exact hspec.2 j hj
  refine (and_iff_left hprev).trans ?_
  simp only [secretaryMechStrictRule, decide_eq_true_eq, ht1, true_and]
  refine forall₂_congr fun i hi ↦ forall_congr' fun hit ↦ ?_
  rw [restrictSignal_update_insert_sampleFinset_of_lt s (ht01.trans ht1) hit z]

/-- **Lemma 4 (`lem:sec_truthful`, `main.tex:690-695`)**: for any monotone valuations `v` (without
requiring single crossing) and any cutoffs `t0 ≤ t1`, Algorithm 4 paired with its critical payment
(matching `main.tex:636`) is EPIC and IR in both farsighted and myopic modes, and has prompt
payments in myopic mode. -/
public theorem secretaryMech_isEPIC {n : ℕ} (mode : AgentMode) {t0 t1 : ℕ} (ht01 : t0 ≤ t1)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ i, Monotone (v i)) :
    let x := (secretaryMechStrictRule t0 t1 v).toOnlineAllocation
    let p := criticalPayment mode v x
    IsEPIC mode v x p ∧ IsIR mode v x p ∧ IsNonnegPayment p ∧ IsLoserPaysZero x p ∧
      (mode = .myopic → IsPromptPayment p) := by
  intro x p
  have hmonox : IsMonotoneAlloc x := secretaryMechStrict_isMonotoneAlloc ht01 hmono
  refine ⟨criticalPayment_isEPIC mode hmono hmonox, criticalPayment_isIR mode v x,
    criticalPayment_nonneg mode v x, criticalPayment_loserPaysZero mode v x, ?_⟩
  rintro rfl
  exact criticalPayment_isPrompt_of_myopic v x

/-- Lemma 4 for the tie-broken (`best_R`) version of Algorithm 4. -/
public theorem secretaryMechTieBreak_isEPIC {n : ℕ} (mode : AgentMode) {t0 t1 : ℕ} (ht01 : t0 ≤ t1)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ i, Monotone (v i)) :
    let x := (secretaryMechTieBreakRule t0 t1 v).toOnlineAllocation
    let p := criticalPayment mode v x
    IsEPIC mode v x p ∧ IsIR mode v x p ∧ IsNonnegPayment p ∧ IsLoserPaysZero x p ∧
      (mode = .myopic → IsPromptPayment p) := by
  intro x p
  have hmonox : IsMonotoneAlloc x := secretaryMechTieBreak_isMonotoneAlloc ht01 hmono
  refine ⟨criticalPayment_isEPIC mode hmono hmonox, criticalPayment_isIR mode v x,
    criticalPayment_nonneg mode v x, criticalPayment_loserPaysZero mode v x, ?_⟩
  rintro rfl
  exact criticalPayment_isPrompt_of_myopic v x

/-- Randomized online mechanism corresponding to the `Multinomial(n; 1/2, 1/(2e), 1/2 - 1/(2e))`
dummy-agent limit of Algorithm 4 (`main.tex:520,683,690-695`). -/
public noncomputable def secretaryMechMultinomialMechanism {n : ℕ} (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) :
    RandomizedOnlineMechanism n {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n} where
  weight p :=
    (Nat.choose n p.1.1.val : ℝ) * (Nat.choose (n - p.1.1.val) p.1.2.val : ℝ) *
      (1 / 2 : ℝ) ^ p.1.1.val * (1 / (2 * Real.exp 1)) ^ p.1.2.val *
      (1 / 2 - 1 / (2 * Real.exp 1)) ^ (n - p.1.1.val - p.1.2.val)
  weight_nonneg p := by
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hrem_nn : 0 ≤ (1 / 2 : ℝ) - 1 / (2 * Real.exp 1) := by
      have : 1 / (2 * Real.exp 1) ≤ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [he_gt])
      linarith only [this]
    positivity
  sum_weight := by
    classical
    let p0 : ℝ := 1 / 2
    let p1 : ℝ := 1 / (2 * Real.exp 1)
    let p2 : ℝ := 1 / 2 - 1 / (2 * Real.exp 1)
    have hbij :
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n},
          (Nat.choose n p.1.1.val : ℝ) * (Nat.choose (n - p.1.1.val) p.1.2.val : ℝ) *
            p0 ^ p.1.1.val * p1 ^ p.1.2.val * p2 ^ (n - p.1.1.val - p.1.2.val) =
        ∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
          (Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ) *
            p0 ^ k0 * p1 ^ k1 * p2 ^ (n - k0 - k1) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1.val, p.1.2.val⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p _
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr p.1.1.isLt, ?_⟩
        dsimp only
        exact Finset.mem_range.mpr (by have := p.2; omega)
      · intro p q _ _ heq
        apply Subtype.ext; apply Prod.ext
        · exact Fin.ext (congrArg Sigma.fst heq)
        · exact Fin.ext (by simpa using congrArg Sigma.snd heq)
      · intro ⟨k0, k1⟩ hk
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hk
        dsimp only at hk
        exact ⟨⟨(⟨k0, hk.1⟩, ⟨k1, by omega⟩), by dsimp; omega⟩, Finset.mem_univ _, rfl⟩
    change ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n},
      (Nat.choose n p.1.1.val : ℝ) * (Nat.choose (n - p.1.1.val) p.1.2.val : ℝ) *
        p0 ^ p.1.1.val * p1 ^ p.1.2.val * p2 ^ (n - p.1.1.val - p.1.2.val) = 1
    rw [hbij]
    have hinner : ∀ k0 ∈ Finset.range (n + 1),
        ∑ k1 ∈ Finset.range (n - k0 + 1),
          (Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ) *
            p0 ^ k0 * p1 ^ k1 * p2 ^ (n - k0 - k1) =
        (Nat.choose n k0 : ℝ) * p0 ^ k0 * (p1 + p2) ^ (n - k0) := fun k0 _ ↦ by
      have hbin := add_pow p1 p2 (n - k0)
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ ↦ by ring
    rw [Finset.sum_congr rfl hinner]
    have hbin2 := add_pow p0 (p1 + p2) n
    have hsum1 : p0 + (p1 + p2) = 1 := by dsimp [p0, p1, p2]; ring
    rw [hsum1, one_pow] at hbin2
    rw [hbin2]
    refine Finset.sum_congr rfl fun k0 _ ↦ by ring
  allocRule p := (secretaryMechTieBreakRule p.1.1.val (p.1.1.val + p.1.2.val) v).toOnlineAllocation
  payRule p :=
    criticalPayment mode v
      (secretaryMechTieBreakRule p.1.1.val (p.1.1.val + p.1.2.val) v).toOnlineAllocation

/-- Universal EPIC property (`main.tex:246,690-695`) for the randomized Multinomial-cutoff
mechanism of Algorithm 4. -/
public theorem secretaryMechMultinomial_isUniversallyEPIC {n : ℕ} (mode : AgentMode)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ i, Monotone (v i)) :
    IsUniversallyEPIC mode v (secretaryMechMultinomialMechanism mode v) :=
  fun p _ ↦ (secretaryMechTieBreak_isEPIC mode (Nat.le_add_right p.1.1.val p.1.2.val) hmono).1

end Papers.arxiv_2404_06293
