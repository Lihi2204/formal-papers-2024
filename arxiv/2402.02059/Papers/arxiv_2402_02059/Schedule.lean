module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Olgica Milenkovic,
   "Multiple sequences Prophet Inequality Under Observation Constraints", arXiv:2402.02059v1,
   https://arxiv.org/abs/2402.02059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02059.Defs

/-!
# Deterministic Wraparound Sampling Schedules and Decoupled Policy Lifting

This module constructs the deterministic McNaughton wraparound sampling schedule
`roundRobinSchedule K c` realizing any integer observation-budget vector `c ∈ ZeroBudgetSet M n K`
(and hence in particular any `c ∈ BudgetSet M n K`), under standard Lean axioms.

For any `c : Fin M → ℕ` satisfying `∀ i, c i ≤ n` and `∑ i, c i = K * n`, `roundRobinSchedule K c`
assigns sequence `i` to step `m : Fin n` whenever `m.1 + r * n` lies in the contiguous prefix-sum
interval `[scheduleOffset c i, scheduleOffset c i + c i)` for some `r < K`. We prove:

1. Every step `m : Fin n` observes exactly `K` distinct sequences (`card_roundRobinSchedule`).
2. Every sequence `i : Fin M` is observed at exactly `c i` steps across the horizon `Fin n`
   (`card_filter_mem_roundRobinSchedule`).
3. Any tuple of single-sequence stopping times adapted to the observed subsequences lifts along a
   deterministic schedule of per-step size `K` to an admissible joint policy
   (`isAdmissiblePolicy_constSamplingRule_lift`), establishing nonemptiness of `IsAdmissiblePolicy`
   whenever `0 < n`, `K ≤ M`, and `M ≤ K * n` (`exists_isAdmissiblePolicy`).

## Main declarations

* `Papers.arxiv_2402_02059.scheduleOffset`,
  `Papers.arxiv_2402_02059.existsUnique_scheduleOffset_interval`: prefix-sum interval partition of
  `{0, ..., (∑ i, c i) - 1}`.
* `Papers.arxiv_2402_02059.roundRobinSchedule`,
  `Papers.arxiv_2402_02059.card_roundRobinSchedule`,
  `Papers.arxiv_2402_02059.card_filter_mem_roundRobinSchedule`: McNaughton wraparound schedule and
  exact per-step and per-sequence cardinality identities on `ZeroBudgetSet M n K` and
  `BudgetSet M n K`.
* `Papers.arxiv_2402_02059.constSamplingRule`,
  `Papers.arxiv_2402_02059.decoupledSamplingRule`: deterministic sequential sampling rules.
* `Papers.arxiv_2402_02059.obsSteps`, `Papers.arxiv_2402_02059.subseqProcess`,
  `Papers.arxiv_2402_02059.seqFiltration`, `Papers.arxiv_2402_02059.identDistrib_sup'_of_iid`,
  `Papers.arxiv_2402_02059.integral_sup'_eq_seqMaxReward`,
  `Papers.arxiv_2402_02059.isAdmissiblePolicy_constSamplingRule_lift`: compressed observed
  subsequences, i.i.d. subsequence maximum invariance, and lifting of single-sequence stopping times
  to admissible joint policies.
* `Papers.arxiv_2402_02059.exists_isAdmissiblePolicy`,
  `Papers.arxiv_2402_02059.nonempty_admissiblePolicyRewards`,
  `Papers.arxiv_2402_02059.jointOptValue_le_iff`: non-vacuity and least-upper-bound
  characterization of `jointOptValue`.

## Source correspondence

* `multi_prophet.tex`, Section III ("The Decoupling Approach",
  lines 185–215): deterministic schedule `R^d` satisfying per-step budget `K` and per-sequence
  observation counts `N_i^{R^d}(n) = N_i(n)`, and decoupled stopping rules `τ_i^{R^d}`.
* `multi_prophet.tex`, Section IV ("Maximization Problem",
  lines 295–301): schedules for `ZeroBudgetSet M n K`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2402_02059

/-! ### 1. Prefix-sum interval partition and McNaughton wraparound schedule -/

/-- Prefix sum `∑_{j < i} c j` marking the start of sequence `i`'s contiguous block in
`{0, ..., (∑ j, c j) - 1}` for the McNaughton wraparound schedule. -/
def scheduleOffset {M : ℕ} (c : Fin M → ℕ) (i : Fin M) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), c j

/-- Definitional unfolding of `scheduleOffset`. -/
theorem scheduleOffset_def {M : ℕ} (c : Fin M → ℕ) (i : Fin M) :
    scheduleOffset c i = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), c j :=
  rfl

private theorem scheduleOffset_add_eq_sum_le {M : ℕ} (c : Fin M → ℕ) (i : Fin M) :
    scheduleOffset c i + c i = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j ≤ i), c j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin M ↦ j < i)) {i} := by simp
  have hunion : (Finset.univ.filter (fun j : Fin M ↦ j < i)) ∪ {i} =
      Finset.univ.filter (fun j : Fin M ↦ j ≤ i) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, le_iff_lt_or_eq]
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton, scheduleOffset_def]

private theorem scheduleOffset_add_le_of_lt {M : ℕ} (c : Fin M → ℕ) {i₁ i₂ : Fin M}
    (hlt : i₁ < i₂) :
    scheduleOffset c i₁ + c i₁ ≤ scheduleOffset c i₂ := by
  rw [scheduleOffset_add_eq_sum_le, scheduleOffset_def]
  exact Finset.sum_le_sum_of_subset fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hlt⟩

private theorem scheduleOffset_add_le_sum {M : ℕ} (c : Fin M → ℕ) (i : Fin M) :
    scheduleOffset c i + c i ≤ ∑ j : Fin M, c j := by
  rw [scheduleOffset_add_eq_sum_le]
  exact Finset.sum_le_sum_of_subset fun j _ ↦ Finset.mem_univ j

/-- Every position `p < ∑ i : Fin M, c i` lies in the half-open interval
`[scheduleOffset c i, scheduleOffset c i + c i)` for a unique `i : Fin M`. -/
theorem existsUnique_scheduleOffset_interval {M : ℕ} (c : Fin M → ℕ) {p : ℕ}
    (hp : p < ∑ i : Fin M, c i) :
    ∃! i : Fin M, scheduleOffset c i ≤ p ∧ p < scheduleOffset c i + c i := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp at hp
    · exact hpos
  let last : Fin M := ⟨M - 1, by omega⟩
  have hlast_sum : scheduleOffset c last + c last = ∑ j : Fin M, c j := by
    rw [scheduleOffset_add_eq_sum_le]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, last]
    exact Nat.le_sub_one_of_lt j.2
  let S := Finset.univ.filter (fun i : Fin M ↦ p < scheduleOffset c i + c i)
  have hS_ne : S.Nonempty := ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_sum ▸ hp⟩⟩
  let i₀ := S.min' hS_ne
  have hi₀_lt : p < scheduleOffset c i₀ + c i₀ :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hi₀_le : scheduleOffset c i₀ ≤ p := by
    rcases Nat.eq_zero_or_pos i₀.1 with h0 | hpos
    · have hemp : Finset.univ.filter (fun j : Fin M ↦ j < i₀) = ∅ := by
        ext j
        simp [Fin.lt_def, h0]
      simp [scheduleOffset_def, hemp]
    · let prev : Fin M := ⟨i₀.1 - 1, by omega⟩
      have hprev_lt : prev < i₀ := by
        simp only [Fin.lt_def, prev]
        omega
      have hnot_mem : prev ∉ S := fun hmem ↦ not_le_of_gt hprev_lt (Finset.min'_le S prev hmem)
      have hle_p : scheduleOffset c prev + c prev ≤ p := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_mem
        exact hnot_mem
      have heq_off : scheduleOffset c prev + c prev = scheduleOffset c i₀ := by
        rw [scheduleOffset_add_eq_sum_le, scheduleOffset_def]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.le_def, Fin.lt_def]
        dsimp [prev]
        omega
      omega
  refine ⟨i₀, ⟨hi₀_le, hi₀_lt⟩, fun j ⟨hj_le, hj_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy j i₀ with hlt | rfl | hgt
  · have := scheduleOffset_add_le_of_lt c hlt
    omega
  · rfl
  · have := scheduleOffset_add_le_of_lt c hgt
    omega

/-- Deterministic McNaughton wraparound sampling schedule assigning sequence `i` to step
`m : Fin n` iff `m.1 + r * n ∈ [scheduleOffset c i, scheduleOffset c i + c i)` for some `r < K`. -/
def roundRobinSchedule {M n : ℕ} (K : ℕ) (c : Fin M → ℕ) (m : Fin n) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦
    ∃ r ∈ Finset.range K,
      scheduleOffset c i ≤ m.1 + r * n ∧ m.1 + r * n < scheduleOffset c i + c i

/-- Definitional unfolding of `roundRobinSchedule`. -/
theorem roundRobinSchedule_def {M n : ℕ} (K : ℕ) (c : Fin M → ℕ) (m : Fin n) :
    roundRobinSchedule K c m =
      Finset.univ.filter fun i : Fin M ↦
        ∃ r ∈ Finset.range K,
          scheduleOffset c i ≤ m.1 + r * n ∧ m.1 + r * n < scheduleOffset c i + c i :=
  rfl

/-- Membership characterization for `roundRobinSchedule K c m`. -/
@[simp, grind =]
theorem mem_roundRobinSchedule_iff {M n K : ℕ} {c : Fin M → ℕ} {m : Fin n} {i : Fin M} :
    i ∈ roundRobinSchedule K c m ↔
      ∃ r < K, scheduleOffset c i ≤ m.1 + r * n ∧ m.1 + r * n < scheduleOffset c i + c i := by
  simp [roundRobinSchedule_def]

/-- For every `c ∈ ZeroBudgetSet M n K` and step `m : Fin n`, `roundRobinSchedule K c m` has exact
cardinality `K`. -/
theorem card_roundRobinSchedule {M n K : ℕ} {c : Fin M → ℕ}
    (hc : c ∈ ZeroBudgetSet M n K) (m : Fin n) :
    (roundRobinSchedule K c m).card = K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp [roundRobinSchedule_def]
  · obtain ⟨hc_le, hc_sum⟩ := hc
    have hex : ∀ r : ℕ, r ∈ Finset.range K → ∃! i : Fin M,
        scheduleOffset c i ≤ m.1 + r * n ∧ m.1 + r * n < scheduleOffset c i + c i := by
      intro r hr
      have hr' : r < K := Finset.mem_range.mp hr
      have hlt : m.1 + r * n < ∑ i : Fin M, c i := by
        rw [hc_sum]
        calc m.1 + r * n < n + r * n := Nat.add_lt_add_right m.2 (r * n)
          _ = (r + 1) * n := by ring
          _ ≤ K * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr')
      exact existsUnique_scheduleOffset_interval c hlt
    let i_def : Fin M := (hex 0 (Finset.mem_range.mpr hK_pos)).exists.choose
    let φ : ℕ → Fin M := fun r ↦
      if hr : r ∈ Finset.range K then (hex r hr).exists.choose else i_def
    have hφ_spec : ∀ r (hr : r ∈ Finset.range K),
        scheduleOffset c (φ r) ≤ m.1 + r * n ∧ m.1 + r * n < scheduleOffset c (φ r) + c (φ r) := by
      intro r hr
      have hdef : φ r = (hex r hr).exists.choose := by simp only [φ, hr, ↓reduceDIte]
      rw [hdef]
      exact (hex r hr).exists.choose_spec
    have hinj : Set.InjOn φ (Finset.range K) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · have h₁ := (hφ_spec r₁ hr₁).1
        have h₂ := (hφ_spec r₂ hr₂).2
        rw [← heq] at h₂
        have hci : c (φ r₁) ≤ n := hc_le (φ r₁)
        have hstep : m.1 + r₁ * n + n ≤ m.1 + r₂ * n := by
          have : (r₁ + 1) * n ≤ r₂ * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
          linarith
        omega
      · rfl
      · have h₁ := (hφ_spec r₂ hr₂).1
        have h₂ := (hφ_spec r₁ hr₁).2
        rw [heq] at h₂
        have hci : c (φ r₂) ≤ n := hc_le (φ r₂)
        have hstep : m.1 + r₂ * n + n ≤ m.1 + r₁ * n := by
          have : (r₂ + 1) * n ≤ r₁ * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
          linarith
        omega
    have himg : (Finset.range K).image φ = roundRobinSchedule K c m := by
      ext i
      simp only [Finset.mem_image, mem_roundRobinSchedule_iff, Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r, hr, hφ_spec r (Finset.mem_range.mpr hr)⟩
      · rintro ⟨r, hr, hint⟩
        have hr_mem : r ∈ Finset.range K := Finset.mem_range.mpr hr
        have huniq := (hex r hr_mem).unique hint (hφ_spec r hr_mem)
        exact ⟨r, hr, huniq.symm⟩
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- For every `c ∈ ZeroBudgetSet M n K` and sequence `i : Fin M`, `roundRobinSchedule K c`
observes sequence `i` at exactly `c i` steps. -/
theorem card_filter_mem_roundRobinSchedule {M n K : ℕ} {c : Fin M → ℕ}
    (hc : c ∈ ZeroBudgetSet M n K) (i : Fin M) :
    (Finset.univ.filter (fun m : Fin n ↦ i ∈ roundRobinSchedule K c m)).card = c i := by
  obtain ⟨hc_le, hc_sum⟩ := hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hci : c i = 0 := Nat.eq_zero_of_le_zero (hc_le i)
    simp [hci]
  · let ψ : ℕ → Fin n := fun k ↦ ⟨(scheduleOffset c i + k) % n, Nat.mod_lt _ hn⟩
    have hinj : Set.InjOn ψ (Finset.range (c i)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁' : k₁ < c i := Finset.mem_range.mp hk₁
      have hk₂' : k₂ < c i := Finset.mem_range.mp hk₂
      have hmod : (scheduleOffset c i + k₁) % n = (scheduleOffset c i + k₂) % n := Fin.mk.inj heq
      have hci : c i ≤ n := hc_le i
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hdiv1 := (Nat.div_add_mod (scheduleOffset c i + k₁) n).symm
        have hdiv2 := (Nat.div_add_mod (scheduleOffset c i + k₂) n).symm
        have hq : (scheduleOffset c i + k₁) / n < (scheduleOffset c i + k₂) / n := by
          by_contra! hle
          have : n * ((scheduleOffset c i + k₂) / n) ≤ n * ((scheduleOffset c i + k₁) / n) :=
            Nat.mul_le_mul_left n hle
          omega
        have hq_step : n * ((scheduleOffset c i + k₁) / n + 1) ≤
            n * ((scheduleOffset c i + k₂) / n) :=
          Nat.mul_le_mul_left n (Nat.succ_le_of_lt hq)
        have hexpand : n * ((scheduleOffset c i + k₁) / n + 1) =
            n * ((scheduleOffset c i + k₁) / n) + n := by ring
        omega
      · rfl
      · have hdiv1 := (Nat.div_add_mod (scheduleOffset c i + k₁) n).symm
        have hdiv2 := (Nat.div_add_mod (scheduleOffset c i + k₂) n).symm
        have hq : (scheduleOffset c i + k₂) / n < (scheduleOffset c i + k₁) / n := by
          by_contra! hle
          have : n * ((scheduleOffset c i + k₁) / n) ≤ n * ((scheduleOffset c i + k₂) / n) :=
            Nat.mul_le_mul_left n hle
          omega
        have hq_step : n * ((scheduleOffset c i + k₂) / n + 1) ≤
            n * ((scheduleOffset c i + k₁) / n) :=
          Nat.mul_le_mul_left n (Nat.succ_le_of_lt hq)
        have hexpand : n * ((scheduleOffset c i + k₂) / n + 1) =
            n * ((scheduleOffset c i + k₂) / n) + n := by ring
        omega
    have himg : (Finset.range (c i)).image ψ =
        Finset.univ.filter (fun m : Fin n ↦ i ∈ roundRobinSchedule K c m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_roundRobinSchedule_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        let p := scheduleOffset c i + k
        let r := p / n
        have hp_lt : p < K * n := by
          calc p < scheduleOffset c i + c i := Nat.add_lt_add_left hk _
            _ ≤ ∑ j : Fin M, c j := scheduleOffset_add_le_sum c i
            _ = K * n := hc_sum
        have hr_lt : r < K := (Nat.div_lt_iff_lt_mul hn).mpr hp_lt
        have hm_eq : (ψ k).1 + r * n = p := by
          dsimp [ψ, r, p]
          have h := Nat.div_add_mod (scheduleOffset c i + k) n
          linarith
        exact ⟨r, hr_lt, by omega, by omega⟩
      · rintro ⟨r, _, hlo, hhi⟩
        let k := m.1 + r * n - scheduleOffset c i
        have hk_lt : k < c i := by omega
        have hpk : scheduleOffset c i + k = m.1 + r * n := by omega
        refine ⟨k, hk_lt, Fin.ext ?_⟩
        dsimp [ψ]
        rw [hpk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2]
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Specialization of `card_roundRobinSchedule` to `c ∈ BudgetSet M n K`. -/
theorem card_roundRobinSchedule_of_mem_budgetSet {M n K : ℕ} {c : Fin M → ℕ}
    (hc : c ∈ BudgetSet M n K) (m : Fin n) :
    (roundRobinSchedule K c m).card = K :=
  card_roundRobinSchedule (budgetSet_subset_zeroBudgetSet M n K hc) m

/-- Specialization of `card_filter_mem_roundRobinSchedule` to `c ∈ BudgetSet M n K`. -/
theorem card_filter_mem_roundRobinSchedule_of_mem_budgetSet {M n K : ℕ} {c : Fin M → ℕ}
    (hc : c ∈ BudgetSet M n K) (i : Fin M) :
    (Finset.univ.filter (fun m : Fin n ↦ i ∈ roundRobinSchedule K c m)).card = c i :=
  card_filter_mem_roundRobinSchedule (budgetSet_subset_zeroBudgetSet M n K hc) i

/-! ### 2. Deterministic sampling rules and decoupled stopping-time lifting -/

/-- Deterministic sampling rule ignoring `ω` and returning `S m` at step `m`. -/
def constSamplingRule {Ω : Type*} {M n : ℕ} (S : Fin n → Finset (Fin M))
    (m : Fin n) : Ω → Finset (Fin M) :=
  Function.const Ω (S m)

/-- Definitional unfolding of `constSamplingRule`. -/
theorem constSamplingRule_def {Ω : Type*} {M n : ℕ} (S : Fin n → Finset (Fin M)) :
    constSamplingRule (Ω := Ω) S = fun m _ ↦ S m :=
  rfl

/-- Evaluation of `constSamplingRule`. -/
@[simp, grind =]
theorem constSamplingRule_apply {Ω : Type*} {M n : ℕ} (S : Fin n → Finset (Fin M))
    (m : Fin n) (ω : Ω) :
    constSamplingRule S m ω = S m :=
  rfl

/-- Every deterministic schedule `constSamplingRule S` is an adapted sampling rule. -/
theorem isSamplingRule_constSamplingRule {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (S : Fin n → Finset (Fin M)) :
    IsSamplingRule X (constSamplingRule S) :=
  fun _ ↦ measurable_const

/-- `constSamplingRule S` satisfies `IsValidSamplingConstraint K` whenever `(S m).card = K` for
all `m`. -/
theorem isValidSamplingConstraint_constSamplingRule {Ω : Type*} {M n K : ℕ}
    {S : Fin n → Finset (Fin M)} (hS : ∀ m, (S m).card = K) :
    IsValidSamplingConstraint K (constSamplingRule (Ω := Ω) S) :=
  fun m _ ↦ hS m

/-- Decoupled deterministic sampling rule `R^d` over horizon `n` associated to budget vector `c`
via `roundRobinSchedule K c`. -/
def decoupledSamplingRule {Ω : Type*} {M : ℕ} (n K : ℕ) (c : Fin M → ℕ) :
    Fin n → Ω → Finset (Fin M) :=
  constSamplingRule (roundRobinSchedule (n := n) K c)

/-- Definitional unfolding of `decoupledSamplingRule`. -/
theorem decoupledSamplingRule_def {Ω : Type*} {M : ℕ} (n K : ℕ) (c : Fin M → ℕ) :
    decoupledSamplingRule (Ω := Ω) n K c =
      constSamplingRule (roundRobinSchedule (n := n) K c) :=
  rfl

/-- Evaluation of `decoupledSamplingRule`. -/
@[simp, grind =]
theorem decoupledSamplingRule_apply {Ω : Type*} {M n : ℕ} (K : ℕ) (c : Fin M → ℕ)
    (m : Fin n) (ω : Ω) :
    decoupledSamplingRule n K c m ω = roundRobinSchedule K c m :=
  rfl

/-- `decoupledSamplingRule n K c` is always an adapted sampling rule. -/
theorem isSamplingRule_decoupledSamplingRule {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (K : ℕ) (c : Fin M → ℕ) :
    IsSamplingRule X (decoupledSamplingRule n K c) :=
  isSamplingRule_constSamplingRule X (roundRobinSchedule (n := n) K c)

/-- For `c ∈ ZeroBudgetSet M n K`, `decoupledSamplingRule n K c` satisfies the per-step cardinality
constraint `K`. -/
theorem isValidSamplingConstraint_decoupledSamplingRule {Ω : Type*} {M n K : ℕ}
    {c : Fin M → ℕ} (hc : c ∈ ZeroBudgetSet M n K) :
    IsValidSamplingConstraint K (decoupledSamplingRule (Ω := Ω) n K c) :=
  isValidSamplingConstraint_constSamplingRule (card_roundRobinSchedule hc)

/-- For `c ∈ ZeroBudgetSet M n K`, `decoupledSamplingRule n K c` gives sequence `i` exact total
observation count `c i` on every sample path `ω`. -/
@[simp]
theorem totalObsCount_decoupledSamplingRule {Ω : Type*} {M n K : ℕ}
    {c : Fin M → ℕ} (hc : c ∈ ZeroBudgetSet M n K) (i : Fin M) (ω : Ω) :
    totalObsCount (decoupledSamplingRule n K c) i ω = c i := by
  simpa [totalObsCount_def] using card_filter_mem_roundRobinSchedule hc i

/-- Deterministic set of steps `m : Fin n` at which schedule `S` observes sequence `i`. -/
def obsSteps {M n : ℕ} (S : Fin n → Finset (Fin M)) (i : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun m : Fin n ↦ i ∈ S m

/-- Definitional unfolding of `obsSteps`. -/
theorem obsSteps_def {M n : ℕ} (S : Fin n → Finset (Fin M)) (i : Fin M) :
    obsSteps S i = Finset.univ.filter fun m : Fin n ↦ i ∈ S m :=
  rfl

/-- Compressed subsequence of `X i` along the ordered observation steps `obsSteps S i`. -/
def subseqProcess {Ω : Type*} {M n : ℕ} (X : Fin M → Fin n → Ω → ℝ)
    (S : Fin n → Finset (Fin M)) (i : Fin M)
    (r : Fin (obsSteps S i).card) (ω : Ω) : ℝ :=
  X i ((obsSteps S i).orderEmbOfFin rfl r) ω

/-- Definitional unfolding of `subseqProcess`. -/
@[simp, grind =]
theorem subseqProcess_apply {Ω : Type*} {M n : ℕ} (X : Fin M → Fin n → Ω → ℝ)
    (S : Fin n → Finset (Fin M)) (i : Fin M)
    (r : Fin (obsSteps S i).card) (ω : Ω) :
    subseqProcess X S i r ω = X i ((obsSteps S i).orderEmbOfFin rfl r) ω :=
  rfl

/-- Natural 1-based filtration of a single finite sequence `Y : Fin k → Ω → ℝ` intersected with
`m0`. -/
def seqFiltration {Ω : Type*} [m0 : MeasurableSpace Ω] {k : ℕ}
    (Y : Fin k → Ω → ℝ) : Filtration ℕ m0 where
  seq r := (⨆ (j : Fin k) (_ : j.1 + 1 ≤ r), MeasurableSpace.comap (Y j) inferInstance) ⊓ m0
  mono' _ _ hij := inf_le_inf_right m0 (biSup_mono fun _ hj ↦ hj.trans hij)
  le' _ := inf_le_right

/-- Application of `seqFiltration Y` at time `r : ℕ`. -/
theorem seqFiltration_apply {Ω : Type*} [m0 : MeasurableSpace Ω] {k : ℕ}
    (Y : Fin k → Ω → ℝ) (r : ℕ) :
    seqFiltration Y r =
      (⨆ (j : Fin k) (_ : j.1 + 1 ≤ r), MeasurableSpace.comap (Y j) inferInstance) ⊓ m0 :=
  rfl

/-- Within-sequence mutual independence transfers to `subseqProcess X S i`. -/
theorem iIndepFun_subseqProcess {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (S : Fin n → Finset (Fin M))
    {i : Fin M} (h : iIndepFun (X i) P) :
    iIndepFun (subseqProcess X S i) P :=
  h.precomp (g := (obsSteps S i).orderEmbOfFin rfl) ((obsSteps S i).orderEmbOfFin rfl).injective

/-- Within-sequence identical distribution transfers to `subseqProcess X S i`. -/
theorem identDistrib_subseqProcess {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (S : Fin n → Finset (Fin M))
    {i : Fin M} (h : ∀ m₁ m₂, IdentDistrib (X i m₁) (X i m₂) P P)
    (r₁ r₂ : Fin (obsSteps S i).card) :
    IdentDistrib (subseqProcess X S i r₁) (subseqProcess X S i r₂) P P :=
  h _ _

/-- For an i.i.d. sequence `X i`, the maximum over any nonempty subset `S : Finset (Fin n)` is
identically distributed with `seqPrefixMax X i S.card`. -/
theorem identDistrib_sup'_of_iid {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} {i : Fin M}
    (hX_meas : ∀ j, Measurable (X i j)) (h_indep : iIndepFun (X i) P)
    (h_id : ∀ j₁ j₂, IdentDistrib (X i j₁) (X i j₂) P P)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    IdentDistrib (fun ω ↦ S.sup' hS (fun j ↦ X i j ω)) (seqPrefixMax X i S.card) P P := by
  let _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hS
  have hk_le : k ≤ n := by simpa [k] using S.card_le_univ
  have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hk_le
  let e : Fin k ↪o Fin n := S.orderEmbOfFin rfl
  let f₀ : Fin k ↪ Fin n :=
    ⟨fun r ↦ ⟨r.1, r.2.trans_le hk_le⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hind₁ : iIndepFun (fun r : Fin k ↦ X i (e r)) P := h_indep.precomp e.injective
  have hind₂ : iIndepFun (fun r : Fin k ↦ X i (f₀ r)) P := h_indep.precomp f₀.injective
  have hmap_eq : P.map (fun ω (r : Fin k) ↦ X i (e r) ω) =
      P.map (fun ω (r : Fin k) ↦ X i (f₀ r) ω) := by
    rw [hind₁.map_fun_eq_pi_map (fun r ↦ (hX_meas (e r)).aemeasurable),
      hind₂.map_fun_eq_pi_map (fun r ↦ (hX_meas (f₀ r)).aemeasurable)]
    exact congrArg Measure.pi (funext fun r ↦ (h_id (e r) (f₀ r)).map_eq)
  have htuple : IdentDistrib (fun ω (r : Fin k) ↦ X i (e r) ω)
      (fun ω (r : Fin k) ↦ X i (f₀ r) ω) P P :=
    { aemeasurable_fst := (measurable_pi_iff.mpr fun r ↦ hX_meas (e r)).aemeasurable
      aemeasurable_snd := (measurable_pi_iff.mpr fun r ↦ hX_meas (f₀ r)).aemeasurable
      map_eq := hmap_eq }
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let φ : (Fin k → ℝ) → ℝ := Finset.univ.sup' huniv_ne fun r u ↦ u r
  have hφ_meas : Measurable φ := Finset.measurable_sup' huniv_ne fun r _ ↦ measurable_pi_apply r
  have hcomp : IdentDistrib (φ ∘ fun ω (r : Fin k) ↦ X i (e r) ω)
      (φ ∘ fun ω (r : Fin k) ↦ X i (f₀ r) ω) P P := htuple.comp hφ_meas
  have hleft : (φ ∘ fun ω (r : Fin k) ↦ X i (e r) ω) = fun ω ↦ S.sup' hS (fun j ↦ X i j ω) := by
    ext ω
    simp only [Function.comp_apply, φ, Finset.sup'_apply]
    apply le_antisymm
    · exact Finset.sup'_le huniv_ne _ fun r _ ↦
        Finset.le_sup' (fun j : Fin n ↦ X i j ω) (S.orderEmbOfFin_mem rfl r)
    · refine Finset.sup'_le hS _ fun j hj ↦ ?_
      have hmem : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin S rfl]
        exact hj
      obtain ⟨r, rfl⟩ := hmem
      exact Finset.le_sup' (fun r' : Fin k ↦ X i (e r') ω) (Finset.mem_univ r)
  have hright : (φ ∘ fun ω (r : Fin k) ↦ X i (f₀ r) ω) = seqPrefixMax X i k := by
    ext ω
    rw [seqPrefixMax_eq_sup' X i hk_pos hn_pos ω]
    simp only [Function.comp_apply, φ, Finset.sup'_apply]
    apply le_antisymm
    · exact Finset.sup'_le huniv_ne _ fun r _ ↦
        Finset.le_sup' (fun j : Fin n ↦ X i j ω)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (f₀ r), r.2⟩)
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
      have hj_eq : j = f₀ ⟨j.1, hjk⟩ := rfl
      rw [hj_eq]
      exact Finset.le_sup' (fun r : Fin k ↦ X i (f₀ r) ω) (Finset.mem_univ ⟨j.1, hjk⟩)
  rwa [hleft, hright] at hcomp

/-- For an i.i.d. sequence `X i`, the expected maximum over any nonempty subset `S : Finset (Fin n)`
equals `seqMaxReward X P i S.card`. -/
theorem integral_sup'_eq_seqMaxReward {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} {i : Fin M}
    (hX_meas : ∀ j, Measurable (X i j)) (h_indep : iIndepFun (X i) P)
    (h_id : ∀ j₁ j₂, IdentDistrib (X i j₁) (X i j₂) P P)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (∫ ω, S.sup' hS (fun j ↦ X i j ω) ∂P) = seqMaxReward X P i S.card :=
  (identDistrib_sup'_of_iid hX_meas h_indep h_id hS).integral_eq

/-- Lifting any family of single-sequence stopping rules `σ i : Ω → Fin (obsSteps S i).card`
adapted to `seqFiltration (subseqProcess X S i)` along a deterministic schedule `S` of per-step
size `K` produces an admissible joint policy `(constSamplingRule S, T)` with identical reward. -/
theorem isAdmissiblePolicy_constSamplingRule_lift {Ω : Type*} [m0 : MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {S : Fin n → Finset (Fin M)}
    (hS_card : ∀ m, (S m).card = K)
    (σ : ∀ i : Fin M, Ω → Fin (obsSteps S i).card)
    (hσ : ∀ i : Fin M, IsStoppingTime (seqFiltration (subseqProcess X S i))
      (stoppingTimeOfFin (σ i))) :
    let T : Fin M → Ω → Fin n := fun i ω ↦ (obsSteps S i).orderEmbOfFin rfl (σ i ω)
    IsAdmissiblePolicy X (constSamplingRule S) T K ∧
      ∀ P : Measure Ω,
        policyReward X P T = ∑ i : Fin M, ∫ ω, subseqProcess X S i (σ i ω) ω ∂P := by
  intro T
  refine ⟨⟨isSamplingRule_constSamplingRule X S,
    isValidSamplingConstraint_constSamplingRule hS_card,
    fun i ↦ ?_, fun i ω ↦ ?_⟩, fun P ↦ rfl⟩
  · rw [← stoppingTimeOfFin_def, isStoppingTime_stoppingTimeOfFin_iff]
    intro m
    by_cases hm_mem : m ∈ obsSteps S i
    · have hrange : m ∈ Set.range ((obsSteps S i).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin (obsSteps S i) rfl]
        exact hm_mem
      obtain ⟨r, hr_eq⟩ := hrange
      have heq_set : {ω : Ω | T i ω = m} = {ω : Ω | σ i ω = r} := by
        ext ω
        simp only [Set.mem_ofPred_eq, T, ← hr_eq, EmbeddingLike.apply_eq_iff_eq]
      rw [heq_set]
      have hr_meas : MeasurableSet[seqFiltration (subseqProcess X S i) (r.1 + 1)]
          {ω : Ω | σ i ω = r} :=
        (isStoppingTime_stoppingTimeOfFin_iff _ _).mp (hσ i) r
      have hsub : seqFiltration (subseqProcess X S i) (r.1 + 1) ≤
          obsFiltration X (constSamplingRule S) (m.1 + 1) := by
        rw [seqFiltration_apply, obsFiltration_apply]
        refine inf_le_inf_right m0 (iSup₂_le fun j hj ↦ ?_)
        have hjr : j ≤ r := by omega
        let m_j : Fin n := (obsSteps S i).orderEmbOfFin rfl j
        have hjem : m_j ≤ m := hr_eq ▸ ((obsSteps S i).orderEmbOfFin rfl).monotone hjr
        have hj_mem : m_j ∈ obsSteps S i := (obsSteps S i).orderEmbOfFin_mem rfl j
        have hi_in : i ∈ S m_j := (Finset.mem_filter.mp hj_mem).2
        have hmask_eq : subseqProcess X S i j = obsMasked X (constSamplingRule S) i m_j := by
          ext ω
          simp [obsMasked_def, hi_in, m_j]
        rw [hmask_eq, obsSigmaAlgebra_eq_iSup]
        refine le_trans ?_
          (le_iSup₂_of_le m_j (Nat.add_le_add_right hjem 1)
            (le_iSup (fun l : Fin M ↦ MeasurableSpace.comap
              (obsPair X (constSamplingRule S) l m_j) inferInstance) i))
        rw [comap_obsPair_eq]
        exact le_sup_right
      exact hsub _ hr_meas
    · have hemp : {ω : Ω | T i ω = m} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hm_mem (hEq ▸ (obsSteps S i).orderEmbOfFin_mem rfl (σ i ω))
      rw [hemp]
      exact @MeasurableSet.empty Ω (obsFiltration X (constSamplingRule S) (m.1 + 1))
  · rw [constSamplingRule_apply]
    exact (Finset.mem_filter.mp ((obsSteps S i).orderEmbOfFin_mem rfl (σ i ω))).2

/-- Whenever `K ≤ M` and `M ≤ K * n` (for instance `1 ≤ K`, `K ≤ M`, and `M ≤ K * n` with
`0 < M`), there exists an admissible joint policy `(R, T)` for any process `X`. -/
theorem exists_isAdmissiblePolicy {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    ∃ R T, IsAdmissiblePolicy X R T K := by
  have hKn_le : K * n ≤ M * n := Nat.mul_le_mul_right n hKM
  obtain ⟨c, hc⟩ := (budgetSet_nonempty_iff M n K).mpr ⟨hMKn, hKn_le⟩
  let S : Fin n → Finset (Fin M) := roundRobinSchedule K c
  have hcard_pos : ∀ i : Fin M, 0 < (obsSteps S i).card := by
    intro i
    have heq : (obsSteps S i).card = c i :=
      card_filter_mem_roundRobinSchedule_of_mem_budgetSet hc i
    rw [heq]
    exact (hc.1 i).1
  let σ : ∀ i : Fin M, Ω → Fin (obsSteps S i).card := fun i _ ↦ ⟨0, hcard_pos i⟩
  have hσ : ∀ i : Fin M, IsStoppingTime (seqFiltration (subseqProcess X S i))
      (stoppingTimeOfFin (σ i)) :=
    fun _ ↦ isStoppingTime_const _ 1
  have hlift := isAdmissiblePolicy_constSamplingRule_lift (X := X)
    (card_roundRobinSchedule_of_mem_budgetSet hc) σ hσ
  exact ⟨constSamplingRule S, _, hlift.1⟩

/-- Nonemptiness of the set of admissible policy rewards whenever `K ≤ M` and `M ≤ K * n`. -/
theorem nonempty_admissiblePolicyRewards {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    (X : Fin M → Fin n → Ω → ℝ) (P : Measure Ω)
    (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    {v : ℝ | ∃ R T, IsAdmissiblePolicy X R T K ∧ v = policyReward X P T}.Nonempty := by
  have hKn_le : K * n ≤ M * n := Nat.mul_le_mul_right n hKM
  obtain ⟨c, hc⟩ := (budgetSet_nonempty_iff M n K).mpr ⟨hMKn, hKn_le⟩
  let S : Fin n → Finset (Fin M) := roundRobinSchedule K c
  have hcard_pos : ∀ i : Fin M, 0 < (obsSteps S i).card := fun i ↦ by
    rw [show (obsSteps S i).card = c i from
      card_filter_mem_roundRobinSchedule_of_mem_budgetSet hc i]
    exact (hc.1 i).1
  let σ : ∀ i : Fin M, Ω → Fin (obsSteps S i).card := fun i _ ↦ ⟨0, hcard_pos i⟩
  have hσ : ∀ i : Fin M, IsStoppingTime (seqFiltration (subseqProcess X S i))
      (stoppingTimeOfFin (σ i)) := fun _ ↦ isStoppingTime_const _ 1
  obtain ⟨hpol, _⟩ := isAdmissiblePolicy_constSamplingRule_lift (X := X)
    (card_roundRobinSchedule_of_mem_budgetSet hc) σ hσ
  exact ⟨policyReward X P _, constSamplingRule S, _, hpol, rfl⟩

/-- Least-upper-bound characterization of `jointOptValue X P K ≤ B` when `K ≤ M` and
`M ≤ K * n`. -/
theorem jointOptValue_le_iff {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} {B : ℝ}
    (hX_nonneg : ∀ i m ω, 0 ≤ X i m ω) (hX_int : ∀ i m, Integrable (X i m) P)
    (hKM : K ≤ M) (hMKn : M ≤ K * n) :
    jointOptValue X P K ≤ B ↔
      ∀ R T, IsAdmissiblePolicy X R T K → policyReward X P T ≤ B := by
  rw [jointOptValue_def,
    csSup_le_iff (bddAbove_admissiblePolicyRewards K hX_nonneg hX_int)
      (nonempty_admissiblePolicyRewards X P hKM hMKn)]
  constructor
  · exact fun h R T hpol ↦ h (policyReward X P T) ⟨R, T, hpol, rfl⟩
  · rintro h _ ⟨R, T, hpol, rfl⟩
    exact h R T hpol

end Papers.arxiv_2402_02059
