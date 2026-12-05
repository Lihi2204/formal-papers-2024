module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11779.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_11779.Semiflows

/-!
# Section 6.1: Parameterized Tiny Petri Net `TN(k)`

This module formalizes Section 6.1 ("A tiny example") of Gerard Memmi, *"Home Spaces and
Invariants to Analyze Parameterized Petri Nets"* (`arXiv:2403.11779`,
`main.tex:844-890`, Figure `\label{tinyk}`).

## Main definitions

- `TNPlace`, `TNTrans`, `tnNet`, `tnSemiflow`.

## Main results

- `tnSemiflow_isPosSemiflow`, `tnSemiflow_isMinimal`, `tnSemiflow_isGeneratingSet_nat`,
  `tnNet_structurallyBounded`.
- `tnNet_dead_of_lt`: if `gᵀ q₀ < k`, neither `t₁` nor `t₂` can ever fire (`main.tex:879`).
- `tnNet_isLive_iff` and `tnNet_not_isLive_iff`: for `k > 1`, `TN(k)` is live iff
  `gᵀ q₀ > k` and `k ∤ gᵀ q₀` (`main.tex:871,877,882`).
- `tnNet_one_no_live_transition`: for `k = 1`, `TN(1)` has no live transition for any initial
  marking (`main.tex:871`).
-/

public section

namespace Papers.arxiv_2403_11779

/-- Places of the tiny parameterized Petri net `TN(k)` (`main.tex:846`). -/
inductive TNPlace : Type
  | A
  | B
  deriving DecidableEq

/-- `Fintype` instance for `TNPlace`. -/
instance instFintypeTNPlace : Fintype TNPlace where
  elems := {.A, .B}
  complete p := by cases p <;> simp

/-- Transitions of the tiny parameterized Petri net `TN(k)` (`main.tex:846`). -/
inductive TNTrans : Type
  | t₁
  | t₂
  deriving DecidableEq

/-- `Fintype` instance for `TNTrans`. -/
instance instFintypeTNTrans : Fintype TNTrans where
  elems := {.t₁, .t₂}
  complete t := by cases t <;> simp

/-- The parameterized Petri net `TN(k)` (`main.tex:846-850`):
`Pre(·, t₁) = (k, 0)`, `Post(·, t₁) = (0, 1)`,
`Pre(·, t₂) = (1, 1)`, `Post(·, t₂) = (k + 1, 0)`. -/
def tnNet (k : ℕ) : PetriNet TNPlace TNTrans where
  pre p t :=
    match p, t with
    | .A, .t₁ => k
    | .B, .t₁ => 0
    | .A, .t₂ => 1
    | .B, .t₂ => 1
  post p t :=
    match p, t with
    | .A, .t₁ => 0
    | .B, .t₁ => 1
    | .A, .t₂ => k + 1
    | .B, .t₂ => 0

/-- Minimal semiflow `gᵀ = (1, k)` of `TN(k)` (`main.tex:877`). -/
def tnSemiflow (k : ℕ) : TNPlace → ℕ
  | .A => 1
  | .B => k

private theorem tnPlace_sum (f : TNPlace → ℕ) :
    ∑ p : TNPlace, f p = f .A + f .B := by
  have huniv : (Finset.univ : Finset TNPlace) = {.A, .B} := by
    ext p; cases p <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

/-- Evaluation of `gᵀ q` for `TN(k)`: `gᵀ q = q(A) + k * q(B)`. -/
theorem tnSemiflow_dotProduct (k : ℕ) (q : TNPlace → ℕ) :
    dotProduct (tnSemiflow k) q = q .A + k * q .B := by
  simp only [dotProduct, tnPlace_sum, tnSemiflow, one_mul]

/-- Every positive semiflow `f` of `TN(k)` satisfies `f(B) = k * f(A)`. -/
theorem tnNet_isPosSemiflow_iff (k : ℕ) (f : TNPlace → ℕ) :
    (tnNet k).IsPosSemiflow f ↔ f .B = k * f .A := by
  rw [(tnNet k).isPosSemiflow_iff]
  constructor
  · intro hf
    have h1 := hf .t₁
    simp only [dotProduct, tnPlace_sum, tnNet, mul_zero, add_zero, zero_add, mul_one] at h1
    nlinarith
  · intro hB t
    cases t <;> simp only [dotProduct, tnPlace_sum, tnNet] <;> nlinarith

/-- `g = (1, k)` is a positive semiflow of `TN(k)` (`main.tex:877`). -/
theorem tnSemiflow_isPosSemiflow (k : ℕ) : (tnNet k).IsPosSemiflow (tnSemiflow k) := by
  rw [tnNet_isPosSemiflow_iff]
  simp [tnSemiflow]

/-- `g = (1, k)` is a minimal semiflow of `TN(k)` (`main.tex:877`). -/
theorem tnSemiflow_isMinimal (k : ℕ) : (tnNet k).IsMinimalSemiflow (tnSemiflow k) := by
  rw [(tnNet k).isMinimalSemiflow_iff]
  refine ⟨tnSemiflow_isPosSemiflow k, ?_, fun h hh hh0 hle => ?_⟩
  · intro h0
    have := congrFun h0 .A
    simp [tnSemiflow] at this
  · have hB := (tnNet_isPosSemiflow_iff k h).mp hh
    have hA_le : h .A ≤ 1 := hle .A
    have hA_ne0 : h .A ≠ 0 := by
      intro h0
      apply hh0
      funext p
      cases p
      · exact h0
      · simp [hB, h0]
    have hA1 : h .A = 1 := by omega
    funext p
    cases p
    · exact hA1
    · simp [hB, hA1, tnSemiflow]

/-- `{g}` is a generating set of `ℱ⁺(TN(k))` over `ℕ`. -/
theorem tnSemiflow_isGeneratingSet_nat (k : ℕ) :
    (tnNet k).IsGeneratingSetOver ℕ {tnSemiflow k} := by
  rw [(tnNet k).isGeneratingSetOver_iff]
  refine ⟨fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact tnSemiflow_isPosSemiflow k,
    fun f hf => ?_⟩
  have hB := (tnNet_isPosSemiflow_iff k f).mp hf
  refine ⟨{tnSemiflow k}, fun _ => f .A, by simp, fun p => ?_⟩
  cases p
  · simp [tnSemiflow]
  · simp [tnSemiflow, hB, mul_comm]

/-- For `k > 0`, `TN(k)` is structurally bounded (`main.tex:859`). -/
theorem tnNet_structurallyBounded {k : ℕ} (hk : 0 < k) : (tnNet k).IsStructurallyBoundedNet := by
  apply structurallyBoundedNet_of_pos_subSemiflow (tnSemiflow_isPosSemiflow k).isSubSemiflow
  intro p
  cases p
  · exact Nat.zero_lt_one
  · exact hk

/-- If `gᵀ q₀ < k`, neither `t₁` nor `t₂` can ever be enabled from any marking reachable from
`q₀` (`main.tex:879`). -/
theorem tnNet_dead_of_lt (k : ℕ) (q₀ : TNPlace → ℕ)
    (hlt : dotProduct (tnSemiflow k) q₀ < k) :
    ∀ q ∈ ReachabilitySet (tnNet k).toLTS {q₀}, ∀ t : TNTrans, ¬ (tnNet k).IsEnabled q t := by
  intro q hq t
  cases t
  · have hthresh : dotProduct (tnSemiflow k) q₀ <
        dotProduct (tnSemiflow k) (fun p => (tnNet k).pre p .t₁) := by
      have hpre : dotProduct (tnSemiflow k) (fun p => (tnNet k).pre p .t₁) = k := by
        simp [tnSemiflow_dotProduct, tnNet]
      omega
    exact not_enabled_of_lt_enablingThreshold (tnSemiflow_isPosSemiflow k) hthresh q hq
  · intro hen
    have hen' := ((tnNet k).isEnabled_iff q .t₂).mp hen
    have hinv := (tnSemiflow_isPosSemiflow k).dotProduct_eq hq
    rw [tnSemiflow_dotProduct, tnSemiflow_dotProduct] at hinv
    rw [tnSemiflow_dotProduct] at hlt
    have hB : 1 ≤ q .B := hen' .B
    have hkB : k ≤ k * q .B := Nat.le_mul_of_pos_right k hB
    omega

private def tnMk (a b : ℕ) : TNPlace → ℕ
  | .A => a
  | .B => b

private theorem tnNet_fire_t₁ (k a b : ℕ) :
    (tnNet k).toLTS.Tr (tnMk (a + k) b) .t₁ (tnMk a (b + 1)) := by
  rw [(tnNet k).toLTS_tr_iff, (tnNet k).isEnabled_iff]
  refine ⟨fun p => by cases p <;> simp [tnNet, tnMk], fun p => ?_⟩
  cases p <;> simp [tnNet, tnMk]

private theorem tnNet_fire_t₂ (k a b : ℕ) :
    (tnNet k).toLTS.Tr (tnMk (a + 1) (b + 1)) .t₂ (tnMk (a + k + 1) b) := by
  rw [(tnNet k).toLTS_tr_iff, (tnNet k).isEnabled_iff]
  refine ⟨fun p => by cases p <;> simp [tnNet, tnMk], fun p => ?_⟩
  cases p
  · simp only [tnNet, tnMk]; omega
  · simp [tnNet, tnMk]

private theorem tnNet_iter_t₁ (k : ℕ) :
    ∀ n a b : ℕ, (tnNet k).toLTS.CanReach (tnMk (a + n * k) b) (tnMk a (b + n))
  | 0, a, b => by
    simpa using Cslib.LTS.CanReach.refl (tnNet k).toLTS (tnMk a b)
  | n + 1, a, b => by
    have h1 : (tnNet k).toLTS.Tr (tnMk (a + n * k + k) b) .t₁ (tnMk (a + n * k) (b + 1)) :=
      tnNet_fire_t₁ k (a + n * k) b
    have h2 : (tnNet k).toLTS.CanReach (tnMk (a + n * k) (b + 1)) (tnMk a (b + 1 + n)) :=
      tnNet_iter_t₁ k n a (b + 1)
    have heq1 : a + (n + 1) * k = a + n * k + k := by ring
    have heq2 : b + (n + 1) = b + 1 + n := by ring
    rw [heq1, heq2]
    exact canReach_stepL h1 h2

private theorem tnNet_iter_t₂ (k : ℕ) :
    ∀ n a b : ℕ, 1 ≤ a →
      (tnNet k).toLTS.CanReach (tnMk a (b + n)) (tnMk (a + n * k) b)
  | 0, a, b, _ => by
    simpa using Cslib.LTS.CanReach.refl (tnNet k).toLTS (tnMk a b)
  | n + 1, a, b, ha => by
    rcases Nat.exists_eq_add_of_le' ha with ⟨a', rfl⟩
    have h1 : (tnNet k).toLTS.Tr (tnMk (a' + 1) (b + n + 1)) .t₂
        (tnMk (a' + k + 1) (b + n)) := tnNet_fire_t₂ k a' (b + n)
    have h2 : (tnNet k).toLTS.CanReach (tnMk (a' + k + 1) (b + n))
        (tnMk (a' + k + 1 + n * k) b) :=
      tnNet_iter_t₂ k n (a' + k + 1) b (by omega)
    have heq1 : b + (n + 1) = b + n + 1 := by ring
    have heq2 : a' + 1 + (n + 1) * k = a' + k + 1 + n * k := by ring
    rw [heq1, heq2]
    exact canReach_stepL h1 h2

private theorem tnNet_sink_zero_A {k : ℕ} (hk : 0 < k) (b : ℕ) :
    IsSink (tnNet k).toLTS (tnMk 0 b) := by
  intro t q' htr
  have hen := ((tnNet k).isEnabled_iff _ _).mp ((tnNet k).toLTS_tr_iff _ _ _ |>.mp htr).1
  cases t
  · have := hen .A; simp [tnNet, tnMk] at this; omega
  · have := hen .A; simp [tnNet, tnMk] at this

/-- Main liveness characterization for `TN(k)` (`main.tex:871,877-882`):
for `k > 1`, `TN(k)` is live from `q₀` iff `gᵀ q₀ > k` and `gᵀ q₀` is not a multiple of `k`. -/
theorem tnNet_isLive_iff {k : ℕ} (hk : 1 < k) (q₀ : TNPlace → ℕ) :
    (tnNet k).IsLiveNet q₀ ↔
      k < dotProduct (tnSemiflow k) q₀ ∧ ¬ k ∣ dotProduct (tnSemiflow k) q₀ := by
  rw [(tnNet k).isLiveNet_iff]
  constructor
  · intro hlive
    have hgt : k < dotProduct (tnSemiflow k) q₀ := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · rcases ((isLiveTransition_iff).mp (hlive .t₁)).2 q₀
            (subset_reachabilitySet _ _ rfl) with ⟨q₁, q₂, hq₀q₁, htr⟩
        have hen := ((tnNet k).toLTS_tr_iff _ _ _).mp htr |>.1
        exact tnNet_dead_of_lt k q₀ hlt q₁ (mem_reachabilitySet_singleton_iff.mpr hq₀q₁) .t₁ hen
      · have hsum : q₀ .A + k * q₀ .B = k := by
          rwa [tnSemiflow_dotProduct] at heq
        have hreach_sink : (tnNet k).toLTS.CanReach q₀ (tnMk 0 1) := by
          by_cases hB : q₀ .B = 0
          · have hA : q₀ .A = k := by rw [hB, mul_zero, add_zero] at hsum; exact hsum
            have hq₀_eq : q₀ = tnMk (0 + k) 0 := by
              funext p; cases p <;> simp [tnMk, hA, hB]
            rw [hq₀_eq]
            exact canReach_of_tr (tnNet_fire_t₁ k 0 0)
          · have hB_ge : 1 ≤ q₀ .B := Nat.pos_of_ne_zero hB
            have hB1 : q₀ .B = 1 := by nlinarith
            have hA0 : q₀ .A = 0 := by rw [hB1, mul_one] at hsum; omega
            have hq₀_eq : q₀ = tnMk 0 1 := by
              funext p; cases p <;> simp [tnMk, hA0, hB1]
            rw [hq₀_eq]
            exact Cslib.LTS.CanReach.refl (tnNet k).toLTS (tnMk 0 1)
        rcases ((isLiveTransition_iff).mp (hlive .t₁)).2 (tnMk 0 1)
            (mem_reachabilitySet_singleton_iff.mpr hreach_sink) with ⟨q₁, q₂, hreach, htr⟩
        have hq₁ := eq_of_isSink_of_canReach (tnNet_sink_zero_A (by omega) 1) hreach
        subst hq₁
        exact tnNet_sink_zero_A (by omega) 1 .t₁ q₂ htr
    refine ⟨hgt, ?_⟩
    rintro ⟨n, hn⟩
    rw [tnSemiflow_dotProduct] at hn
    have hqA : q₀ .A = (n - q₀ .B) * k := by
      have hB_le : q₀ .B ≤ n := by nlinarith
      have : q₀ .A + q₀ .B * k = n * k := by linarith
      have : q₀ .A = n * k - q₀ .B * k := by omega
      rw [this, Nat.mul_sub_right_distrib]
    let m := n - q₀ .B
    let b₀ := q₀ .B
    have hq₀_eq : q₀ = tnMk (0 + m * k) b₀ := by
      funext p; cases p
      · simp [tnMk, m, hqA]
      · rfl
    have hreach_sink : (tnNet k).toLTS.CanReach q₀ (tnMk 0 (b₀ + m)) := by
      rw [hq₀_eq]
      exact tnNet_iter_t₁ k m 0 b₀
    rcases ((isLiveTransition_iff).mp (hlive .t₁)).2 _
        (mem_reachabilitySet_singleton_iff.mpr hreach_sink) with ⟨q₁, q₂, hreach, htr⟩
    have hq₁ := eq_of_isSink_of_canReach (tnNet_sink_zero_A (by omega) _) hreach
    subst hq₁
    exact tnNet_sink_zero_A (by omega) _ .t₁ q₂ htr
  · rintro ⟨hgt, hndvd⟩ t
    rw [isLiveTransition_iff]
    refine ⟨Set.singleton_nonempty q₀, fun q hq => ?_⟩
    have hinv := (tnSemiflow_isPosSemiflow k).dotProduct_eq hq
    have hq_gt : k < q .A + k * q .B := by
      rw [← tnSemiflow_dotProduct, hinv]; exact hgt
    have hq_ndvd : ¬ k ∣ (q .A + k * q .B) := by
      rw [← tnSemiflow_dotProduct, hinv]; exact hndvd
    have hA_pos : 1 ≤ q .A := by
      by_contra hA0
      have hA : q .A = 0 := by omega
      apply hq_ndvd
      exact ⟨q .B, by omega⟩
    cases t
    · let qa := q .A
      let qb := q .B
      have hq_eq : q = tnMk qa (0 + qb) := by
        funext p; cases p <;> simp [tnMk, qa, qb]
      have hreach : (tnNet k).toLTS.CanReach q (tnMk (qa + qb * k) 0) := by
        rw [hq_eq]
        exact tnNet_iter_t₂ k qb qa 0 hA_pos
      have hen : (tnNet k).IsEnabled (tnMk (qa + qb * k) 0) .t₁ := by
        rw [(tnNet k).isEnabled_iff]
        intro p
        cases p
        · simp only [tnNet, tnMk, qa, qb]; nlinarith
        · simp [tnNet, tnMk]
      exact ⟨_, _, hreach, (tnNet k).toLTS_tr_fire hen⟩
    · by_cases hB : 1 ≤ q .B
      · have hen : (tnNet k).IsEnabled q .t₂ := by
          rw [(tnNet k).isEnabled_iff]
          intro p; cases p <;> simp [tnNet] <;> omega
        exact ⟨q, _, Cslib.LTS.CanReach.refl _ q, (tnNet k).toLTS_tr_fire hen⟩
      · have hB0 : q .B = 0 := by omega
        have hA_gt_k : k < q .A := by rw [hB0, mul_zero, add_zero] at hq_gt; exact hq_gt
        let qa := q .A
        have hq_eq : q = tnMk ((qa - k) + k) 0 := by
          funext p; cases p
          · simp [tnMk, qa, Nat.sub_add_cancel (le_of_lt hA_gt_k)]
          · simp [tnMk, hB0]
        have hstep : (tnNet k).toLTS.Tr q .t₁ (tnMk (qa - k) 1) := by
          rw [hq_eq]
          exact tnNet_fire_t₁ k (qa - k) 0
        have hen : (tnNet k).IsEnabled (tnMk (qa - k) 1) .t₂ := by
          rw [(tnNet k).isEnabled_iff]
          intro p
          cases p
          · simp only [tnNet, tnMk, qa]; omega
          · simp [tnNet, tnMk]
        exact ⟨_, _, canReach_of_tr hstep, (tnNet k).toLTS_tr_fire hen⟩

/-- Negated form of the liveness characterization (`main.tex:877`):
for `k > 1`, `TN(k)` is not live iff `gᵀ q₀ ≤ k` or `gᵀ q₀ = n * k` for some `n ∈ ℕ`. -/
theorem tnNet_not_isLive_iff {k : ℕ} (hk : 1 < k) (q₀ : TNPlace → ℕ) :
    ¬ (tnNet k).IsLiveNet q₀ ↔
      dotProduct (tnSemiflow k) q₀ ≤ k ∨ ∃ n : ℕ, dotProduct (tnSemiflow k) q₀ = n * k := by
  rw [tnNet_isLive_iff hk q₀, not_and_or, not_lt, not_not]
  constructor
  · rintro (hle | ⟨n, hn⟩)
    · exact Or.inl hle
    · exact Or.inr ⟨n, by linarith⟩
  · rintro (hle | ⟨n, hn⟩)
    · exact Or.inl hle
    · exact Or.inr ⟨n, by linarith⟩

/-- Figure `\label{tinyk}` caption (`main.tex:871`): for `k = 1`, `TN(1)` has no live transition
for any initial marking `q₀`. -/
theorem tnNet_one_no_live_transition (q₀ : TNPlace → ℕ) (t : TNTrans) :
    ¬ IsLiveTransition (tnNet 1).toLTS {q₀} t := by
  rw [isLiveTransition_iff]
  rintro ⟨_, hlive⟩
  let qa := q₀ .A
  let qb := q₀ .B
  have hq₀_eq : q₀ = tnMk (0 + qa * 1) qb := by
    funext p; cases p <;> simp [tnMk, qa, qb]
  have hreach_sink : (tnNet 1).toLTS.CanReach q₀ (tnMk 0 (qb + qa)) := by
    rw [hq₀_eq]
    exact tnNet_iter_t₁ 1 qa 0 qb
  rcases hlive (tnMk 0 (qb + qa)) (mem_reachabilitySet_singleton_iff.mpr hreach_sink) with
    ⟨q₁, q₂, hreach, htr⟩
  have hq₁ := eq_of_isSink_of_canReach (tnNet_sink_zero_A Nat.zero_lt_one _) hreach
  subst hq₁
  exact tnNet_sink_zero_A Nat.zero_lt_one _ t q₂ htr

end Papers.arxiv_2403_11779
