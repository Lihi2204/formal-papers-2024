module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Yige Hong, Mor
   Harchol-Balter, "Analysis of Markovian Arrivals and Service with Applications to Intermittent
   Overload", arXiv:2405.04102 (v4), https://arxiv.org/abs/2405.04102. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04102.TwoLevelDefs
public import Papers.arxiv_2405_04102.MamsResults
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Distribution, Mean Queue Length, Heavy Traffic, and Bounds for Two-Level Queues

Stationary analysis, exact mean queue length (`thm:e-q-exp-two`), heavy-traffic limit
(`cor:heavy-traffic-e-q-two-level`), empty-queue bounds (`thm:two-level-bounds`), mean queue
length bounds (`cor:two-level-e-q-bounds`), and intermittent-overload benchmark for
`TwoLevelQueue` (`arXiv:2405.04102v4`, Sections 1, 3, 7, 8).
All declarations hold under standard Lean axioms.

## Main declarations

* `TwoLevelQueue.stationary`, `TwoLevelQueue.expected_gen_eq_zero`,
  `TwoLevelQueue.probQueueZero_eq`, `TwoLevelQueue.meanQueueLength_eq`,
  `TwoLevelQueue.meanQueueLength_eq_closed`
* `TwoLevelQueue.tendsto_one_sub_load_mul_meanQueueLength`,
  `TwoLevelQueue.tendsto_one_sub_load_mul_meanQueueLength_withServiceRate`,
  `TwoLevelQueue.tendsto_one_sub_load_mul_meanQueueLength_scaleLoad`
* `TwoLevelQueue.two_level_bounds`, `TwoLevelQueue.meanQueueLength_bounds`,
  `TwoLevelQueue.meanQueueLength_bounds_of_overload`, `intermittentOverloadTwoLevel`
-/

public section

namespace Papers.arxiv_2405_04102

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace TwoLevelQueue

section Stationary

variable (sys : TwoLevelQueue)

private def stateEquiv : (ℕ × Fin 2) ≃ (ℕ × Fin 2 × Unit) :=
  ⟨fun s ↦ (s.1, s.2, ()), fun t ↦ (t.1, t.2.1), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, ⟨⟩⟩ ↦ rfl⟩

@[simp] private lemma stateEquiv_apply (s : ℕ × Fin 2) : stateEquiv s = (s.1, s.2, ()) := rfl
@[simp] private lemma stateEquiv_symm_apply (t : ℕ × Fin 2 × Unit) :
    stateEquiv.symm t = (t.1, t.2.1) := rfl

private lemma countableExitRate_jumpKernel (y : ℕ × Fin 2) :
    countableExitRate sys.jumpKernel y =
      countableExitRate sys.toMamsQueue.jumpKernel (y.1, y.2, ()) := by
  rw [countableExitRate_apply, countableExitRate_apply]
  simp_rw [sys.jumpKernel_def]
  exact stateEquiv.tsum_eq fun t ↦ sys.toMamsQueue.jumpKernel (y.1, y.2, ()) t

/-- Unique stationary probability distribution $\pi$ on $\mathbb{N} \times \mathrm{Fin}\,2$. -/
noncomputable def stationary (s : ℕ × Fin 2) : ℝ :=
  sys.toMamsQueue.stationary (s.1, s.2, ())

theorem stationary_def (s : ℕ × Fin 2) :
    sys.stationary s = sys.toMamsQueue.stationary (s.1, s.2, ()) := by rfl

/-- Global-balance stationarity of `TwoLevelQueue.stationary` for `TwoLevelQueue.jumpKernel`. -/
theorem isCountableJumpStationary_stationary :
    IsCountableJumpStationary sys.jumpKernel sys.stationary := by
  have hm := sys.toMamsQueue.isCountableJumpStationary_stationary
  rw [isCountableJumpStationary_iff] at hm ⊢
  refine ⟨fun s ↦ hm.1 (stateEquiv s), stateEquiv.hasSum_iff.mpr hm.2.1, fun ⟨q, y⟩ ↦ ?_⟩
  rw [countableExitRate_jumpKernel]
  simpa only [Function.comp_def, stateEquiv_apply, stationary_def, sys.jumpKernel_def] using
    stateEquiv.hasSum_iff.mpr (hm.2.2 (q, y, ()))

/-- Uniqueness: every stationary distribution of `TwoLevelQueue.jumpKernel` equals
`sys.stationary`. -/
theorem eq_stationary {π : ℕ × Fin 2 → ℝ} (hπ : IsCountableJumpStationary sys.jumpKernel π) :
    π = sys.stationary := by
  let π' : ℕ × Fin 2 × Unit → ℝ := fun t ↦ π (t.1, t.2.1)
  rw [isCountableJumpStationary_iff] at hπ
  have hπ' : IsCountableJumpStationary sys.toMamsQueue.jumpKernel π' := by
    rw [isCountableJumpStationary_iff]
    refine ⟨fun t ↦ hπ.1 (t.1, t.2.1), stateEquiv.symm.hasSum_iff.mpr hπ.2.1, fun ⟨q, y, ⟨⟩⟩ ↦ ?_⟩
    have hbal := hπ.2.2 (q, y)
    rw [countableExitRate_jumpKernel] at hbal
    exact (stateEquiv.hasSum_iff (f := fun x ↦ π' x * sys.toMamsQueue.jumpKernel x (q, y, ()))).mp
      (by simpa only [π', Function.comp_def, stateEquiv_apply, sys.jumpKernel_def] using hbal)
  ext s
  simpa only [π', stationary_def] using
    congr_fun (sys.toMamsQueue.eq_stationary hπ') (s.1, s.2, ())

theorem stationary_nonneg (s : ℕ × Fin 2) : 0 ≤ sys.stationary s :=
  sys.isCountableJumpStationary_stationary.nonneg s
theorem stationary_pos (s : ℕ × Fin 2) : 0 < sys.stationary s :=
  sys.toMamsQueue.stationary_pos (s.1, s.2, ())
theorem summable_stationary : Summable sys.stationary :=
  sys.isCountableJumpStationary_stationary.summable
theorem tsum_stationary : ∑' s, sys.stationary s = 1 :=
  sys.isCountableJumpStationary_stationary.tsum_eq_one
theorem stationary_le_one (s : ℕ × Fin 2) : sys.stationary s ≤ 1 :=
  sys.isCountableJumpStationary_stationary.le_one s

private lemma summable_stationary_col (y : Fin 2) :
    Summable (fun q : ℕ ↦ sys.stationary (q, y)) :=
  sys.summable_stationary.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- Stationary phase marginal $\sum_{q=0}^\infty \pi(q, y) = P(Y = y)$. -/
theorem phase_marginal (y : Fin 2) : ∑' q : ℕ, sys.stationary (q, y) = sys.phaseDist y := by
  have hm := sys.toMamsQueue.phaseMarginal_eq y ()
  rw [MamsQueue.phaseMarginal_def, toMamsQueue_arr, toMamsQueue_comp, compChain_stationary,
    mul_one, ← phaseDist_def] at hm
  simpa [stationary_def] using hm

/-- Polynomial integrability for `TwoLevelQueue` (`lem:polynomial-finite-expectation`). -/
theorem summable_stationary_mul_poly {f : ℕ × Fin 2 → ℝ} {C₀ : ℝ} {k : ℕ} (hC₀ : 0 ≤ C₀)
    (hf : ∀ s, |f s| ≤ C₀ * (1 + (s.1 : ℝ) ^ k)) :
    Summable (fun s ↦ sys.stationary s * |f s|) :=
  (stateEquiv.summable_iff.mpr (sys.toMamsQueue.summable_stationary_mul_poly
    (f := fun t ↦ f (t.1, t.2.1)) hC₀ fun t ↦ hf (t.1, t.2.1))).congr
    fun s ↦ by simp [stationary_def]

/-- Stationary integrability of uniformly bounded observables. -/
theorem summable_stationary_mul_of_bdd {f : ℕ × Fin 2 → ℝ} {B : ℝ} (hf : ∀ s, |f s| ≤ B) :
    Summable (fun s ↦ sys.stationary s * |f s|) :=
  Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (sys.stationary_nonneg s) (abs_nonneg _))
    (fun s ↦ mul_le_mul_of_nonneg_left (hf s) (sys.stationary_nonneg s))
    (sys.summable_stationary.mul_right B)

private lemma summable_stationary_mul_id :
    Summable (fun s : ℕ × Fin 2 ↦ sys.stationary s * (s.1 : ℝ)) :=
  (sys.summable_stationary_mul_poly (f := fun s ↦ (s.1 : ℝ)) (C₀ := 1) (k := 1) zero_le_one
    fun s ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _), pow_one, one_mul]; linarith).congr
    fun s ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)]

private lemma summable_stationary_mul_phaseFun (g : Fin 2 → ℝ) :
    Summable (fun s : ℕ × Fin 2 ↦ sys.stationary s * g s.2) :=
  (sys.summable_stationary_mul_of_bdd (f := fun s ↦ g s.2) (B := max |g 0| |g 1|)
    fun ⟨_, y⟩ ↦ by fin_cases y <;> simp).of_norm_bounded fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sys.stationary_nonneg s)]

private lemma tsum_stationary_mul_phase (g : Fin 2 → ℝ) :
    ∑' s : ℕ × Fin 2, sys.stationary s * g s.2 = ∑ y : Fin 2, sys.phaseDist y * g y := by
  have heq := stateEquiv.tsum_eq fun t ↦ sys.toMamsQueue.stationary t * g t.2.1
  simp only [stateEquiv, Equiv.coe_fn_mk, ← stationary_def] at heq
  rw [heq, sys.toMamsQueue.expected_arrPhase_eq g, toMamsQueue_arr]; simp_rw [phaseDist_def]

private lemma summable_toMamsQueue_mul_abs {f : ℕ × Fin 2 → ℝ}
    (hf : Summable (fun s ↦ sys.stationary s * |f s|)) :
    Summable (fun t : ℕ × Fin 2 × Unit ↦ sys.toMamsQueue.stationary t * |f (t.1, t.2.1)|) :=
  stateEquiv.summable_iff.mp (hf.congr fun s ↦ by simp [stationary_def])

/-- Two-level drift lemma (`lem:drift-lemma-two`, `main.tex:405-412`): $\mathbb{E}[G \circ f] = 0$
for every $\pi$-integrable test function $f$. -/
theorem expected_gen_eq_zero {f : ℕ × Fin 2 → ℝ}
    (hf : Summable (fun s ↦ sys.stationary s * |f s|)) :
    ∑' s, sys.stationary s * sys.gen f s = 0 := by
  have heq := stateEquiv.tsum_eq fun t ↦
    sys.toMamsQueue.stationary t * sys.toMamsQueue.gen (fun x ↦ f (x.1, x.2.1)) t
  have hgen : ∀ t : ℕ × Fin 2 × Unit,
      sys.toMamsQueue.gen (fun x ↦ f (x.1, x.2.1)) t = sys.gen f (t.1, t.2.1) :=
    fun ⟨q, y, ⟨⟩⟩ ↦ (sys.gen_eq_toMamsQueue_gen f q y).symm
  simpa [stateEquiv, stationary_def, hgen] using
    heq.trans (sys.toMamsQueue.expected_gen_eq_zero (sys.summable_toMamsQueue_mul_abs hf))

private lemma summable_stationary_mul_gen {f : ℕ × Fin 2 → ℝ}
    (hf : Summable (fun s ↦ sys.stationary s * |f s|)) :
    Summable (fun s ↦ sys.stationary s * sys.gen f s) :=
  (stateEquiv.summable_iff.mpr
    (sys.toMamsQueue.summable_stationary_mul_gen (sys.summable_toMamsQueue_mul_abs hf))).congr
    fun ⟨q, y⟩ ↦ by simp [stationary_def, sys.gen_eq_toMamsQueue_gen f q y]

private lemma summable_stationary_mul_testFunc :
    Summable (fun s ↦ sys.stationary s * |sys.testFunc s|) :=
  (stateEquiv.summable_iff.mpr sys.toMamsQueue.summable_stationary_mul_testFunc).congr
    fun ⟨q, y⟩ ↦ by simp [stationary_def, sys.testFunc_eq_toMamsQueue_testFunc]

/-- Probability $P(Q = 0) = \pi(0, H) + \pi(0, L)$ that the queue is empty. -/
noncomputable def probQueueZero : ℝ :=
  sys.stationary (0, highPhase) + sys.stationary (0, lowPhase)
theorem probQueueZero_def :
    sys.probQueueZero = sys.stationary (0, highPhase) + sys.stationary (0, lowPhase) := by rfl

/-- Probability $P(Q > 0) = \sum_{q > 0, y} \pi(q, y)$ that the queue is nonempty. -/
noncomputable def probQueuePos : ℝ :=
  ∑' s : ℕ × Fin 2, if 0 < s.1 then sys.stationary s else 0
theorem probQueuePos_def :
    sys.probQueuePos = ∑' s : ℕ × Fin 2, if 0 < s.1 then sys.stationary s else 0 := by rfl

private lemma summable_stationary_zero_mul_phase (g : Fin 2 → ℝ) :
    Summable (fun s : ℕ × Fin 2 ↦ if s.1 = 0 then sys.stationary s * g s.2 else 0) :=
  summable_of_ne_finset_zero (s := {(0, highPhase), (0, lowPhase)}) fun ⟨q, y⟩ hm ↦ by
    by_cases hq : q = 0 <;> [subst hq; simp [hq]]; fin_cases y <;> simp at hm

private lemma tsum_stationary_zero_mul_phase (g : Fin 2 → ℝ) :
    ∑' s : ℕ × Fin 2, (if s.1 = 0 then sys.stationary s * g s.2 else 0) =
      sys.stationary (0, highPhase) * g highPhase +
        sys.stationary (0, lowPhase) * g lowPhase := by
  rw [tsum_eq_sum (s := {(0, highPhase), (0, lowPhase)}) fun ⟨q, y⟩ hm ↦ by
    by_cases hq : q = 0 <;> [subst hq; simp [hq]]; fin_cases y <;> simp at hm,
    Finset.sum_pair (by decide)]
  simp

private lemma summable_stationary_pos_part :
    Summable (fun s : ℕ × Fin 2 ↦ if 0 < s.1 then sys.stationary s else 0) :=
  Summable.of_nonneg_of_le (fun s ↦ by split_ifs <;> [exact sys.stationary_nonneg s; exact le_rfl])
    (fun s ↦ by split_ifs <;> [exact le_rfl; exact sys.stationary_nonneg s]) sys.summable_stationary

/-- Empty-queue probability $P(Q = 0) = 1 - \rho$ (`main.tex:636, 1416`). -/
theorem probQueueZero_eq : sys.probQueueZero = 1 - sys.load := by
  have hu := sys.toMamsQueue.unused_service_rate_eq
  rw [toMamsQueue_compRate, toMamsQueue_arrRate] at hu
  have hpt : (fun t : ℕ × Fin 2 × Unit ↦ sys.toMamsQueue.stationary t *
      (if t.1 = 0 then sys.toMamsQueue.comp.instRate t.2.2 else 0)) = fun t ↦
      sys.serviceRate * (if t.1 = 0 then sys.toMamsQueue.stationary t else 0) := by
    ext t; rw [toMamsQueue_comp, compChain_instRate]; split_ifs <;> ring
  have h0 : ∑' t : ℕ × Fin 2 × Unit,
      (if t.1 = 0 then sys.toMamsQueue.stationary t else 0) = sys.probQueueZero := by
    rw [← stateEquiv.tsum_eq fun t ↦ if t.1 = 0 then sys.toMamsQueue.stationary t else 0]
    simpa only [stateEquiv, Equiv.coe_fn_mk, ← stationary_def, mul_one, probQueueZero_def] using
      sys.tsum_stationary_zero_mul_phase (fun _ ↦ 1)
  rw [hpt, tsum_mul_left, h0] at hu
  rw [(eq_div_iff sys.serviceRate_pos.ne').mpr (by linarith : sys.probQueueZero *
    sys.serviceRate = sys.serviceRate - sys.avgArrivalRate), load_def]
  field_simp [sys.serviceRate_pos.ne']

/-- Nonempty-queue probability $P(Q > 0) = \rho$ (`main.tex:636`). -/
theorem probQueuePos_eq : sys.probQueuePos = sys.load := by
  have hsum : (fun s : ℕ × Fin 2 ↦ (if s.1 = 0 then sys.stationary s * 1 else 0) +
      if 0 < s.1 then sys.stationary s else 0) = sys.stationary := by
    ext s; by_cases hq : s.1 = 0 <;> [simp [hq]; simp [hq, Nat.pos_of_ne_zero hq]]
  have htot := (sys.summable_stationary_zero_mul_phase (fun _ ↦ 1)).tsum_add
    sys.summable_stationary_pos_part
  rw [hsum, sys.tsum_stationary, sys.tsum_stationary_zero_mul_phase (fun _ ↦ 1), mul_one,
    mul_one, ← probQueueZero_def, ← probQueuePos_def, sys.probQueueZero_eq] at htot
  linarith

theorem probQueueZero_pos : 0 < sys.probQueueZero := by
  rw [sys.probQueueZero_eq]; exact sys.one_sub_load_pos
theorem phaseDist_pos (y : Fin 2) : 0 < sys.phaseDist y := by
  rw [phaseDist_def]; exact sys.arrChain.stationary_pos y

/-- Conditional probability $P(Y = H \mid Q = 0) = \pi(0, H) / P(Q = 0)$. -/
noncomputable def probHighGivenQueueZero : ℝ := sys.stationary (0, highPhase) / sys.probQueueZero
theorem probHighGivenQueueZero_def :
    sys.probHighGivenQueueZero = sys.stationary (0, highPhase) / sys.probQueueZero := by rfl
theorem probHighGivenQueueZero_nonneg : 0 ≤ sys.probHighGivenQueueZero :=
  div_nonneg (sys.stationary_nonneg _) sys.probQueueZero_pos.le
theorem probHighGivenQueueZero_pos : 0 < sys.probHighGivenQueueZero :=
  div_pos (sys.stationary_pos _) sys.probQueueZero_pos
theorem probHighGivenQueueZero_le_one : sys.probHighGivenQueueZero ≤ 1 := by
  rw [probHighGivenQueueZero_def, div_le_one sys.probQueueZero_pos, probQueueZero_def]
  linarith [sys.stationary_nonneg (0, lowPhase)]

/-- Conditional empty-queue probability $P(Q = 0 \mid Y = y) = \pi(0, y) / P(Y = y)$. -/
noncomputable def probQueueZeroGivenPhase (y : Fin 2) : ℝ :=
  sys.stationary (0, y) / sys.phaseDist y
theorem probQueueZeroGivenPhase_def (y : Fin 2) :
    sys.probQueueZeroGivenPhase y = sys.stationary (0, y) / sys.phaseDist y := by rfl
theorem probQueueZeroGivenPhase_pos (y : Fin 2) : 0 < sys.probQueueZeroGivenPhase y :=
  div_pos (sys.stationary_pos (0, y)) (sys.phaseDist_pos y)

/-- Conditional expectation $\mathbb{E}[\Delta(Y) \mid Q = 0]$ given an empty queue. -/
noncomputable def expectedRelArrivalGivenQueueZero : ℝ :=
  (sys.stationary (0, highPhase) * sys.relArrival highPhase +
    sys.stationary (0, lowPhase) * sys.relArrival lowPhase) / sys.probQueueZero
theorem expectedRelArrivalGivenQueueZero_def :
    sys.expectedRelArrivalGivenQueueZero =
      (sys.stationary (0, highPhase) * sys.relArrival highPhase +
        sys.stationary (0, lowPhase) * sys.relArrival lowPhase) / sys.probQueueZero := by rfl

/-- Closed-form conditional bias $\mathbb{E}[\Delta(Y) \mid Q = 0]$ (`main.tex:601`). -/
theorem expectedRelArrivalGivenQueueZero_eq :
    sys.expectedRelArrivalGivenQueueZero =
      (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
        (sys.probHighGivenQueueZero - sys.switchL / (sys.switchH + sys.switchL)) := by
  rw [expectedRelArrivalGivenQueueZero_def, probHighGivenQueueZero_def, relArrival_high,
    relArrival_low, show sys.stationary (0, lowPhase) =
      sys.probQueueZero - sys.stationary (0, highPhase) from by rw [probQueueZero_def]; ring]
  field_simp [sys.probQueueZero_pos.ne', sys.switchH_add_switchL_pos.ne']; ring

end Stationary

/-! ### 2. Exact Two-Level Mean Queue Length (`thm:e-q-exp-two`) & Heavy Traffic -/

section MeanQueueLength

variable (sys : TwoLevelQueue)

/-- Steady-state mean queue length $\mathbb{E}[Q] = \sum_{q, y} \pi(q, y) q$. -/
noncomputable def meanQueueLength : ℝ := ∑' s : ℕ × Fin 2, sys.stationary s * (s.1 : ℝ)
theorem meanQueueLength_def :
    sys.meanQueueLength = ∑' s : ℕ × Fin 2, sys.stationary s * (s.1 : ℝ) := by rfl
theorem meanQueueLength_nonneg : 0 ≤ sys.meanQueueLength :=
  tsum_nonneg fun s ↦ mul_nonneg (sys.stationary_nonneg s) (Nat.cast_nonneg s.1)
theorem meanQueueLength_eq_toMamsQueue :
    sys.meanQueueLength = sys.toMamsQueue.meanQueueLength := by
  rw [meanQueueLength_def, MamsQueue.meanQueueLength_def]
  exact stateEquiv.tsum_eq fun t ↦ sys.toMamsQueue.stationary t * (t.1 : ℝ)

/-- Exact two-level mean queue length (`thm:e-q-exp-two`, `main.tex:590-603`), proved directly via
`TwoLevelQueue.expected_gen_eq_zero` on `TwoLevelQueue.testFunc`. -/
theorem meanQueueLength_eq :
    sys.meanQueueLength =
      sys.load * (sys.arrChain.expectedRelEventsAtEvent + 1) / (1 - sys.load) +
        sys.expectedRelArrivalGivenQueueZero := by
  have hzero := sys.expected_gen_eq_zero sys.summable_stationary_mul_testFunc
  have hgen : ∀ s : ℕ × Fin 2, sys.stationary s * sys.gen sys.testFunc s =
      2 * (sys.avgArrivalRate - sys.serviceRate) * (sys.stationary s * (s.1 : ℝ)) +
        (2 * (sys.stationary s * (sys.phaseArrivalRate s.2 * sys.relArrival s.2)) -
          2 * sys.serviceRate * (sys.stationary s * sys.relArrival s.2) +
          2 * sys.serviceRate * (if s.1 = 0 then sys.stationary s * sys.relArrival s.2 else 0)) +
        (sys.stationary s * sys.phaseArrivalRate s.2 +
          sys.serviceRate * (if 0 < s.1 then sys.stationary s else 0)) := fun ⟨q, y⟩ ↦ by
    rw [sys.gen_testFunc]
    by_cases hq : q = 0
    · subst hq; simp only [Nat.cast_zero, unusedService_zero_right, Nat.cast_one, sub_self,
        mul_zero, add_zero, ↓reduceIte, lt_self_iff_false]; ring
    · have hp : 0 < q := Nat.pos_of_ne_zero hq
      simp only [unusedService_one_of_pos hp, Nat.cast_zero, sub_zero, hq, ↓reduceIte, hp]; ring
  have hs1 := sys.summable_stationary_mul_id.mul_left (2 * (sys.avgArrivalRate - sys.serviceRate))
  have hs2 := (summable_stationary_mul_phaseFun sys
    fun y ↦ sys.phaseArrivalRate y * sys.relArrival y).mul_left 2
  have hs3 := (summable_stationary_mul_phaseFun sys sys.relArrival).mul_left (2 * sys.serviceRate)
  have hs4 :=
    (sys.summable_stationary_zero_mul_phase sys.relArrival).mul_left (2 * sys.serviceRate)
  have hs5 := summable_stationary_mul_phaseFun sys sys.phaseArrivalRate
  have hs6 := sys.summable_stationary_pos_part.mul_left sys.serviceRate
  simp_rw [hgen] at hzero
  rw [(hs1.add ((hs2.sub hs3).add hs4)).tsum_add (hs5.add hs6),
    hs1.tsum_add ((hs2.sub hs3).add hs4), (hs2.sub hs3).tsum_add hs4, hs2.tsum_sub hs3,
    hs5.tsum_add hs6] at hzero
  have ht2 : ∑' s : ℕ × Fin 2, 2 * (sys.stationary s * (sys.phaseArrivalRate s.2 *
      sys.relArrival s.2)) = 2 * sys.avgArrivalRate * sys.arrChain.expectedRelEventsAtEvent := by
    rw [tsum_mul_left, tsum_stationary_mul_phase sys
      fun y ↦ sys.phaseArrivalRate y * sys.relArrival y,
      MarkovEventChain.expectedRelEventsAtEvent_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← sys.arrivalWeightedDist_def, sys.arrivalWeightedDist_eq,
      sys.relArrival_eq_arrChain_relEvents]
    field_simp [sys.avgArrivalRate_pos.ne']
  have ht4 : ∑' s : ℕ × Fin 2, 2 * sys.serviceRate *
      (if s.1 = 0 then sys.stationary s * sys.relArrival s.2 else 0) =
      2 * sys.serviceRate * (sys.probQueueZero * sys.expectedRelArrivalGivenQueueZero) := by
    rw [tsum_mul_left, sys.tsum_stationary_zero_mul_phase sys.relArrival,
      expectedRelArrivalGivenQueueZero_def, mul_div_cancel₀ _ sys.probQueueZero_pos.ne']
  have ht5 : ∑' s : ℕ × Fin 2, sys.stationary s * sys.phaseArrivalRate s.2 =
      sys.avgArrivalRate := by
    rw [tsum_stationary_mul_phase sys sys.phaseArrivalRate]
    simp_rw [phaseDist_def, ← arrChain_instRate]
    exact sys.arrChain_avgRate ▸ sys.arrChain.avgRate_eq_sum.symm
  rw [tsum_mul_left, ← meanQueueLength_def, ht2, tsum_mul_left,
    tsum_stationary_mul_phase sys sys.relArrival, sys.expected_relArrival_eq_zero, mul_zero,
    ht4, ht5, tsum_mul_left, ← probQueuePos_def, sys.probQueuePos_eq, load_def,
    mul_div_cancel₀ _ sys.serviceRate_pos.ne', sys.probQueueZero_eq, show sys.avgArrivalRate =
    sys.load * sys.serviceRate from by rw [load_def, div_mul_cancel₀ _ sys.serviceRate_pos.ne']]
    at hzero
  rw [← mul_left_inj' sys.one_sub_load_pos.ne', add_mul,
    div_mul_cancel₀ _ sys.one_sub_load_pos.ne', ← mul_left_inj' sys.serviceRate_pos.ne']
  linear_combination -hzero / 2

/-- Closed-form two-level mean queue length (`thm:e-q-exp-two`, `main.tex:596-602`). -/
theorem meanQueueLength_eq_closed :
    sys.meanQueueLength =
      sys.load / (1 - sys.load) *
          ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
            (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) +
        (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
          (sys.probHighGivenQueueZero - sys.switchL / (sys.switchH + sys.switchL)) := by
  rw [sys.meanQueueLength_eq, sys.expectedRelArrivalAtArrival_eq,
    sys.expectedRelArrivalGivenQueueZero_eq]; ring

end MeanQueueLength

section HeavyTraffic

private lemma abs_expectedRelArrivalGivenQueueZero_le (sys : TwoLevelQueue) :
    |sys.expectedRelArrivalGivenQueueZero| ≤
      max |sys.relArrival highPhase| |sys.relArrival lowPhase| := by
  rw [sys.expectedRelArrivalGivenQueueZero_def, abs_div, abs_of_pos sys.probQueueZero_pos,
    div_le_iff₀ sys.probQueueZero_pos, sys.probQueueZero_def]
  have htri := abs_add_le (sys.stationary (0, highPhase) * sys.relArrival highPhase)
    (sys.stationary (0, lowPhase) * sys.relArrival lowPhase)
  rw [abs_mul, abs_mul, abs_of_nonneg (sys.stationary_nonneg _),
    abs_of_nonneg (sys.stationary_nonneg _)] at htri
  have hmax1 : |sys.relArrival highPhase| ≤
      max |sys.relArrival highPhase| |sys.relArrival lowPhase| := le_max_left _ _
  have hmax2 : |sys.relArrival lowPhase| ≤
      max |sys.relArrival highPhase| |sys.relArrival lowPhase| := le_max_right _ _
  exact htri.trans (by nlinarith [hmax1, hmax2,
    sys.stationary_nonneg (0, highPhase), sys.stationary_nonneg (0, lowPhase)])

/-- General filter heavy-traffic bias-centered convergence (`cor:heavy-traffic-e-q-two-level`). -/
theorem tendsto_one_sub_load_mul_meanQueueLength_sub {ι : Type*} (Q : ι → TwoLevelQueue)
    {l : Filter ι} (hload : Tendsto (fun x ↦ (Q x).load) l (𝓝 1))
    (hbdd : IsBoundedUnder (· ≤ ·) l
      (fun x ↦ max |(Q x).relArrival highPhase| |(Q x).relArrival lowPhase|)) :
    Tendsto (fun x ↦ (1 - (Q x).load) * (Q x).meanQueueLength -
        (Q x).load * ((Q x).arrChain.expectedRelEventsAtEvent + 1)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := hbdd
  refine squeeze_zero_norm' (a := fun x ↦ |1 - (Q x).load| * R) ?_
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hload).abs.mul_const R)
  filter_upwards [hR] with x hx
  rw [show (1 - (Q x).load) * (Q x).meanQueueLength - (Q x).load *
      ((Q x).arrChain.expectedRelEventsAtEvent + 1) = (1 - (Q x).load) *
      (Q x).expectedRelArrivalGivenQueueZero from by
      rw [(Q x).meanQueueLength_eq, mul_add, mul_div_cancel₀ _ (Q x).one_sub_load_pos.ne']; ring,
    Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_expectedRelArrivalGivenQueueZero_le (Q x)).trans hx) (abs_nonneg _)

/-- General filter heavy-traffic limit (`cor:heavy-traffic-e-q-two-level`, `main.tex:663-665`):
$\lim_{\rho \to 1} (1 - \rho) \mathbb{E}[Q] = \mathbb{E}[\Delta(Y^{\mathrm{arrival}})] + 1$. -/
theorem tendsto_one_sub_load_mul_meanQueueLength {ι : Type*} (Q : ι → TwoLevelQueue)
    {l : Filter ι} {L_A : ℝ} (hload : Tendsto (fun x ↦ (Q x).load) l (𝓝 1))
    (hbdd : IsBoundedUnder (· ≤ ·) l
      (fun x ↦ max |(Q x).relArrival highPhase| |(Q x).relArrival lowPhase|))
    (hA : Tendsto (fun x ↦ (Q x).arrChain.expectedRelEventsAtEvent) l (𝓝 L_A)) :
    Tendsto (fun x ↦ (1 - (Q x).load) * (Q x).meanQueueLength) l (𝓝 (L_A + 1)) := by
  have hsum := (tendsto_one_sub_load_mul_meanQueueLength_sub Q hload hbdd).add
    (hload.mul (hA.add (tendsto_const_nhds (x := (1 : ℝ)))))
  rw [zero_add, one_mul] at hsum; exact hsum.congr fun x ↦ by ring

/-- Vary service rate $\mu > \lambda$ while keeping the arrival process fixed. -/
def withServiceRate (sys : TwoLevelQueue) (μ : ℝ) (hμ : sys.avgArrivalRate < μ) :
    TwoLevelQueue where
  rateH := sys.rateH; rateL := sys.rateL; switchH := sys.switchH; switchL := sys.switchL
  serviceRate := μ; rateL_nonneg := sys.rateL_nonneg; rateL_le_rateH := sys.rateL_le_rateH
  rateH_pos := sys.rateH_pos; switchH_pos := sys.switchH_pos; switchL_pos := sys.switchL_pos
  avgArrivalRate_lt_serviceRate := by rw [← sys.avgArrivalRate_def]; exact hμ

@[simp, grind =] theorem withServiceRate_rateH (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) : (sys.withServiceRate μ hμ).rateH = sys.rateH := by rfl
@[simp, grind =] theorem withServiceRate_rateL (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) : (sys.withServiceRate μ hμ).rateL = sys.rateL := by rfl
@[simp, grind =] theorem withServiceRate_switchH (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) : (sys.withServiceRate μ hμ).switchH = sys.switchH := by rfl
@[simp, grind =] theorem withServiceRate_switchL (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) : (sys.withServiceRate μ hμ).switchL = sys.switchL := by rfl
@[simp, grind =] theorem withServiceRate_serviceRate (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) : (sys.withServiceRate μ hμ).serviceRate = μ := by rfl

theorem withServiceRate_avgArrivalRate (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) :
    (sys.withServiceRate μ hμ).avgArrivalRate = sys.avgArrivalRate := by
  rw [avgArrivalRate_def, withServiceRate_rateH, withServiceRate_rateL, withServiceRate_switchH,
    withServiceRate_switchL, ← avgArrivalRate_def]

theorem withServiceRate_load (sys : TwoLevelQueue) (μ : ℝ) (hμ : sys.avgArrivalRate < μ) :
    (sys.withServiceRate μ hμ).load = sys.avgArrivalRate / μ := by
  rw [load_def, withServiceRate_avgArrivalRate, withServiceRate_serviceRate]

theorem withServiceRate_relArrival (sys : TwoLevelQueue) (μ : ℝ) (hμ : sys.avgArrivalRate < μ) :
    ∀ y : Fin 2, (sys.withServiceRate μ hμ).relArrival y = sys.relArrival y := by
  intro y
  match y with
  | 0 =>
    rw [relArrival_high, relArrival_high, sys.withServiceRate_rateH, sys.withServiceRate_rateL,
      sys.withServiceRate_switchH, sys.withServiceRate_switchL]
  | 1 =>
    rw [relArrival_low, relArrival_low, sys.withServiceRate_rateH, sys.withServiceRate_rateL,
      sys.withServiceRate_switchH, sys.withServiceRate_switchL]

theorem withServiceRate_expectedRelEventsAtEvent (sys : TwoLevelQueue) (μ : ℝ)
    (hμ : sys.avgArrivalRate < μ) :
    (sys.withServiceRate μ hμ).arrChain.expectedRelEventsAtEvent =
      sys.arrChain.expectedRelEventsAtEvent := by
  rw [expectedRelArrivalAtArrival_eq, expectedRelArrivalAtArrival_eq,
    sys.withServiceRate_avgArrivalRate, sys.withServiceRate_rateH, sys.withServiceRate_rateL,
    sys.withServiceRate_switchH, sys.withServiceRate_switchL]

/-- Concrete heavy-traffic limit under varying service rate $\mu \downarrow \lambda$
(`cor:heavy-traffic-e-q-two-level`). -/
theorem tendsto_one_sub_load_mul_meanQueueLength_withServiceRate (sys : TwoLevelQueue) :
    Tendsto (fun μ : ℝ ↦ if hμ : sys.avgArrivalRate < μ then
        (1 - (sys.withServiceRate μ hμ).load) * (sys.withServiceRate μ hμ).meanQueueLength
      else 0) (𝓝[>] sys.avgArrivalRate) (𝓝 (sys.arrChain.expectedRelEventsAtEvent + 1)) := by
  let Q : ℝ → TwoLevelQueue := fun μ ↦ if hμ : sys.avgArrivalRate < μ then
    sys.withServiceRate μ hμ else sys
  have hev : ∀ᶠ μ in 𝓝[>] sys.avgArrivalRate, sys.avgArrivalRate < μ := eventually_mem_nhdsWithin
  have hload : Tendsto (fun μ ↦ (Q μ).load) (𝓝[>] sys.avgArrivalRate) (𝓝 1) :=
    (div_self sys.avgArrivalRate_pos.ne' ▸ ((tendsto_const_nhds.div tendsto_id
      sys.avgArrivalRate_pos.ne').mono_left nhdsWithin_le_nhds)).congr' (hev.mono fun μ hμ ↦ by
        dsimp only [Q]; split_ifs; exact (sys.withServiceRate_load μ hμ).symm)
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] sys.avgArrivalRate)
      (fun μ ↦ max |(Q μ).relArrival highPhase| |(Q μ).relArrival lowPhase|) :=
    ⟨max |sys.relArrival highPhase| |sys.relArrival lowPhase|, Filter.eventually_map.mpr
      (hev.mono fun μ hμ ↦ by
        dsimp only [Q]; split_ifs
        rw [sys.withServiceRate_relArrival μ hμ 0, sys.withServiceRate_relArrival μ hμ 1])⟩
  have hA : Tendsto (fun μ ↦ (Q μ).arrChain.expectedRelEventsAtEvent) (𝓝[>] sys.avgArrivalRate)
      (𝓝 sys.arrChain.expectedRelEventsAtEvent) :=
    tendsto_const_nhds.congr' (hev.mono fun μ hμ ↦ by
      dsimp only [Q]; split_ifs; exact (sys.withServiceRate_expectedRelEventsAtEvent μ hμ).symm)
  exact (tendsto_one_sub_load_mul_meanQueueLength Q hload hbdd hA).congr'
    (hev.mono fun μ _ ↦ by dsimp only [Q]; split_ifs; rfl)

/-- Proportionally scale arrival rates $(\lambda_H, \lambda_L)$ so that the load becomes
$\rho \in (0, 1)$, matching $\lambda_H(\rho) = c_H \rho, \lambda_L(\rho) = c_L \rho$
(`fig:bounds-rho-two`). -/
noncomputable def scaleLoad (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    TwoLevelQueue where
  rateH := (ρ / sys.load) * sys.rateH; rateL := (ρ / sys.load) * sys.rateL
  switchH := sys.switchH; switchL := sys.switchL; serviceRate := sys.serviceRate
  rateL_nonneg := mul_nonneg (div_pos hρ0 sys.load_pos).le sys.rateL_nonneg
  rateL_le_rateH := mul_le_mul_of_nonneg_left sys.rateL_le_rateH (div_pos hρ0 sys.load_pos).le
  rateH_pos := mul_pos (div_pos hρ0 sys.load_pos) sys.rateH_pos
  switchH_pos := sys.switchH_pos; switchL_pos := sys.switchL_pos
  avgArrivalRate_lt_serviceRate := by
    rw [show ((ρ / sys.load) * sys.rateH * sys.switchL + (ρ / sys.load) * sys.rateL *
        sys.switchH) / (sys.switchL + sys.switchH) = ρ * sys.serviceRate from by
      rw [show ((ρ / sys.load) * sys.rateH * sys.switchL + (ρ / sys.load) * sys.rateL *
          sys.switchH) / (sys.switchL + sys.switchH) = (ρ / sys.load) * sys.avgArrivalRate from by
        rw [avgArrivalRate_def]; ring, load_def]
      field_simp [sys.avgArrivalRate_pos.ne', sys.serviceRate_pos.ne']]
    nlinarith [sys.serviceRate_pos]

@[simp, grind =] theorem scaleLoad_rateH (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : (sys.scaleLoad ρ hρ0 hρ1).rateH = (ρ / sys.load) * sys.rateH := by rfl
@[simp, grind =] theorem scaleLoad_rateL (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : (sys.scaleLoad ρ hρ0 hρ1).rateL = (ρ / sys.load) * sys.rateL := by rfl
@[simp, grind =] theorem scaleLoad_switchH (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : (sys.scaleLoad ρ hρ0 hρ1).switchH = sys.switchH := by rfl
@[simp, grind =] theorem scaleLoad_switchL (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : (sys.scaleLoad ρ hρ0 hρ1).switchL = sys.switchL := by rfl
@[simp, grind =] theorem scaleLoad_serviceRate (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : (sys.scaleLoad ρ hρ0 hρ1).serviceRate = sys.serviceRate := by rfl

theorem scaleLoad_avgArrivalRate (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (sys.scaleLoad ρ hρ0 hρ1).avgArrivalRate = ρ * sys.serviceRate := by
  rw [avgArrivalRate_def, scaleLoad_rateH, scaleLoad_rateL, scaleLoad_switchH, scaleLoad_switchL,
    show ((ρ / sys.load) * sys.rateH * sys.switchL + (ρ / sys.load) * sys.rateL * sys.switchH) /
      (sys.switchL + sys.switchH) = (ρ / sys.load) * sys.avgArrivalRate from by
      rw [avgArrivalRate_def]; ring, load_def]
  field_simp [sys.avgArrivalRate_pos.ne', sys.serviceRate_pos.ne']

theorem scaleLoad_load (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (sys.scaleLoad ρ hρ0 hρ1).load = ρ := by
  rw [load_def, scaleLoad_avgArrivalRate, scaleLoad_serviceRate,
    mul_div_cancel_right₀ _ sys.serviceRate_pos.ne']

theorem scaleLoad_relArrival (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ y : Fin 2, (sys.scaleLoad ρ hρ0 hρ1).relArrival y = (ρ / sys.load) * sys.relArrival y := by
  intro y
  match y with
  | 0 =>
    rw [relArrival_high, relArrival_high, sys.scaleLoad_rateH, sys.scaleLoad_rateL,
      sys.scaleLoad_switchH, sys.scaleLoad_switchL]; ring
  | 1 =>
    rw [relArrival_low, relArrival_low, sys.scaleLoad_rateH, sys.scaleLoad_rateL,
      sys.scaleLoad_switchH, sys.scaleLoad_switchL]; ring

theorem scaleLoad_expectedRelEventsAtEvent (sys : TwoLevelQueue) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    (sys.scaleLoad ρ hρ0 hρ1).arrChain.expectedRelEventsAtEvent =
      (ρ / sys.load) * sys.arrChain.expectedRelEventsAtEvent := by
  rw [expectedRelArrivalAtArrival_eq, expectedRelArrivalAtArrival_eq, scaleLoad_rateH,
    scaleLoad_rateL, scaleLoad_switchH, scaleLoad_switchL, scaleLoad_avgArrivalRate,
    show sys.avgArrivalRate = sys.load * sys.serviceRate from by
      rw [load_def, div_mul_cancel₀ _ sys.serviceRate_pos.ne']]
  field_simp [sys.load_pos.ne', sys.serviceRate_pos.ne', sys.switchH_add_switchL_pos.ne', hρ0.ne']

/-- Concrete heavy-traffic limit under proportional arrival scaling $\rho \uparrow 1$
(`cor:heavy-traffic-e-q-two-level`, `fig:bounds-rho-two`). -/
theorem tendsto_one_sub_load_mul_meanQueueLength_scaleLoad (sys : TwoLevelQueue) :
    Tendsto (fun ρ : ℝ ↦ if hρ : 0 < ρ ∧ ρ < 1 then
        (1 - (sys.scaleLoad ρ hρ.1 hρ.2).load) * (sys.scaleLoad ρ hρ.1 hρ.2).meanQueueLength
      else 0) (𝓝[<] 1) (𝓝 (sys.arrChain.expectedRelEventsAtEvent / sys.load + 1)) := by
  let Q : ℝ → TwoLevelQueue := fun ρ ↦ if hρ : 0 < ρ ∧ ρ < 1 then
    sys.scaleLoad ρ hρ.1 hρ.2 else sys
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := Ioo_mem_nhdsLT zero_lt_one
  have hload : Tendsto (fun ρ ↦ (Q ρ).load) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun ρ hρ ↦ by
      dsimp only [Q]; split_ifs; exact (sys.scaleLoad_load ρ hρ.1 hρ.2).symm)
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[<] 1)
      (fun ρ ↦ max |(Q ρ).relArrival highPhase| |(Q ρ).relArrival lowPhase|) :=
    ⟨(1 / sys.load) * max |sys.relArrival highPhase| |sys.relArrival lowPhase|,
      Filter.eventually_map.mpr (hev.mono fun ρ hρ ↦ by
        dsimp only [Q]; split_ifs
        rw [sys.scaleLoad_relArrival ρ hρ.1 hρ.2 0, sys.scaleLoad_relArrival ρ hρ.1 hρ.2 1,
          abs_mul, abs_mul, abs_of_pos (div_pos hρ.1 sys.load_pos),
          ← mul_max_of_nonneg _ _ (div_pos hρ.1 sys.load_pos).le]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ.2.le sys.load_pos.le)
          (le_max_of_le_left (abs_nonneg _)))⟩
  have hA : Tendsto (fun ρ ↦ (Q ρ).arrChain.expectedRelEventsAtEvent) (𝓝[<] 1)
      (𝓝 (sys.arrChain.expectedRelEventsAtEvent / sys.load)) := by
    have hlim : Tendsto (fun ρ : ℝ ↦ (ρ / sys.load) * sys.arrChain.expectedRelEventsAtEvent)
        (𝓝[<] 1) (𝓝 ((1 / sys.load) * sys.arrChain.expectedRelEventsAtEvent)) :=
      ((tendsto_id.div_const sys.load).mul_const
        sys.arrChain.expectedRelEventsAtEvent).mono_left nhdsWithin_le_nhds
    rw [one_div_mul_eq_div] at hlim
    exact hlim.congr' (hev.mono fun ρ hρ ↦ by
      dsimp only [Q]; split_ifs; exact (sys.scaleLoad_expectedRelEventsAtEvent ρ hρ.1 hρ.2).symm)
  exact (tendsto_one_sub_load_mul_meanQueueLength Q hload hbdd hA).congr'
    (hev.mono fun ρ _ ↦ by dsimp only [Q]; split_ifs; rfl)

end HeavyTraffic

/-! ### 3. Empty-Queue Conditional Bounds (`thm:two-level-bounds`) & Mean Queue Length Bounds -/

section Bounds

variable (sys : TwoLevelQueue)

/-- Partial generating function $P_H(z) = \sum_{q=0}^\infty \pi(q, H) z^q$. -/
noncomputable def pgfHigh (z : ℝ) : ℝ := ∑' q : ℕ, sys.stationary (q, highPhase) * z ^ q
theorem pgfHigh_def (z : ℝ) :
    sys.pgfHigh z = ∑' q : ℕ, sys.stationary (q, highPhase) * z ^ q := by rfl

/-- Partial generating function $P_L(z) = \sum_{q=0}^\infty \pi(q, L) z^q$. -/
noncomputable def pgfLow (z : ℝ) : ℝ := ∑' q : ℕ, sys.stationary (q, lowPhase) * z ^ q
theorem pgfLow_def (z : ℝ) :
    sys.pgfLow z = ∑' q : ℕ, sys.stationary (q, lowPhase) * z ^ q := by rfl

private lemma summable_stationary_col_mul_pow (y : Fin 2) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun q : ℕ ↦ sys.stationary (q, y) * z ^ q) :=
  Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (sys.stationary_nonneg _) (pow_nonneg hz.1.le q))
    (fun _ ↦ mul_le_of_le_one_right (sys.stationary_nonneg _) (pow_le_one₀ hz.1.le hz.2.le))
    (sys.summable_stationary_col y)

private lemma pgf_pos_of_mem_Ioo (y : Fin 2) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∑' q : ℕ, sys.stationary (q, y) * z ^ q := by
  have hle := (sys.summable_stationary_col_mul_pow y hz).le_tsum 0 fun q _ ↦
    mul_nonneg (sys.stationary_nonneg _) (pow_nonneg hz.1.le q)
  rw [pow_zero, mul_one] at hle; exact (sys.stationary_pos (0, y)).trans_le hle

private lemma pgfLow_le_phaseDist_low {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    sys.pgfLow z ≤ sys.phaseDist lowPhase := by
  rw [pgfLow_def, ← sys.phase_marginal lowPhase]
  exact (sys.summable_stationary_col_mul_pow lowPhase hz).tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (sys.stationary_nonneg _) (pow_le_one₀ hz.1.le hz.2.le))
    (sys.summable_stationary_col lowPhase)

private lemma tsum_prod_nat_fin2 {g : ℕ × Fin 2 → ℝ} (hg : Summable g) :
    ∑' s : ℕ × Fin 2, g s = (∑' q : ℕ, g (q, 0)) + (∑' q : ℕ, g (q, 1)) := by
  have heq : ∑' s : ℕ × Fin 2, g s = ∑' u : Fin 2 × ℕ, g (u.2, u.1) :=
    ((Equiv.prodComm (Fin 2) ℕ).tsum_eq g).symm
  have hswap : Summable (fun u : Fin 2 × ℕ ↦ g (u.2, u.1)) :=
    (Equiv.prodComm (Fin 2) ℕ).summable_iff.mpr hg
  rw [heq, hswap.tsum_prod' fun y ↦ hg.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1,
    tsum_fintype, Fin.sum_univ_two]

private lemma pgfPhase_balance (y : Fin 2) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - z) * (sys.serviceRate - sys.phaseArrivalRate y * z) - sys.phaseSwitchRate y * z) *
        (∑' q : ℕ, sys.stationary (q, y) * z ^ q) +
      (sys.phaseSwitchRate (oppPhase y) * z) *
        (∑' q : ℕ, sys.stationary (q, oppPhase y) * z ^ q) =
      sys.serviceRate * (1 - z) * sys.stationary (0, y) := by
  let f : ℕ × Fin 2 → ℝ := fun s ↦ if s.2 = y then z ^ s.1 else 0
  have hf_sum : Summable (fun s ↦ sys.stationary s * |f s|) :=
    sys.summable_stationary_mul_of_bdd (B := 1) fun s ↦ by
      dsimp only [f]; split_ifs
      · rw [abs_of_nonneg (pow_nonneg hz.1.le _)]; exact pow_le_one₀ hz.1.le hz.2.le
      · norm_num
  have hzero := sys.expected_gen_eq_zero hf_sum
  rw [tsum_prod_nat_fin2 (sys.summable_stationary_mul_gen hf_sum), show
    (∑' q : ℕ, sys.stationary (q, 0) * sys.gen f (q, 0)) +
      (∑' q : ℕ, sys.stationary (q, 1) * sys.gen f (q, 1)) =
      (∑' q : ℕ, sys.stationary (q, y) * sys.gen f (q, y)) +
      (∑' q : ℕ, sys.stationary (q, oppPhase y) * sys.gen f (q, oppPhase y)) from by
    fin_cases y <;> simp [oppPhase_zero, oppPhase_one, add_comm]] at hzero
  simp_rw [show ∀ q : ℕ, sys.stationary (q, oppPhase y) * sys.gen f (q, oppPhase y) =
      sys.phaseSwitchRate (oppPhase y) * (sys.stationary (q, oppPhase y) * z ^ q) from fun q ↦ by
    rw [sys.gen_eq]; simp only [f, oppPhase_oppPhase, oppPhase_ne_self, ↓reduceIte, sub_zero,
      mul_zero, zero_add, add_zero]; ring, tsum_mul_left] at hzero
  have hsum_y := sys.summable_stationary_col_mul_pow y hz
  have hsum_comp : Summable (fun q : ℕ ↦
      sys.stationary (q, y) * (z ^ postCompQueue q 1 - z ^ q)) :=
    ((Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sys.stationary_nonneg _) (pow_nonneg hz.1.le _))
      (fun q ↦ mul_le_of_le_one_right (sys.stationary_nonneg _)
        (pow_le_one₀ hz.1.le hz.2.le : z ^ postCompQueue q 1 ≤ 1))
      (sys.summable_stationary_col y)).sub hsum_y).congr fun _ ↦ by ring
  have hcomp_calc : z * ∑' q : ℕ, sys.stationary (q, y) * (z ^ postCompQueue q 1 - z ^ q) =
      (1 - z) * ((∑' q : ℕ, sys.stationary (q, y) * z ^ q) - sys.stationary (0, y)) := by
    rw [hsum_comp.tsum_eq_zero_add, postCompQueue_zero_left, sub_self, mul_zero, zero_add,
      ← tsum_mul_left, show (fun k : ℕ ↦ z * (sys.stationary (k + 1, y) *
        (z ^ postCompQueue (k + 1) 1 - z ^ (k + 1)))) =
        fun k : ℕ ↦ (1 - z) * (sys.stationary (k + 1, y) * z ^ (k + 1)) from by
        ext k; rw [postCompQueue_one_of_pos (Nat.succ_pos k), Nat.succ_sub_one, pow_succ]; ring,
      tsum_mul_left, hsum_y.tsum_eq_zero_add, pow_zero, mul_one]; ring
  have hrow_calc : ∑' q : ℕ, sys.stationary (q, y) * sys.gen f (q, y) =
      (sys.phaseArrivalRate y * (z - 1) - sys.phaseSwitchRate y) *
          (∑' q : ℕ, sys.stationary (q, y) * z ^ q) +
        sys.serviceRate * ∑' q : ℕ, sys.stationary (q, y) * (z ^ postCompQueue q 1 - z ^ q) := by
    simp_rw [show ∀ q : ℕ, sys.stationary (q, y) * sys.gen f (q, y) =
        (sys.phaseArrivalRate y * (z - 1) - sys.phaseSwitchRate y) *
            (sys.stationary (q, y) * z ^ q) +
          sys.serviceRate * (sys.stationary (q, y) * (z ^ postCompQueue q 1 - z ^ q)) from
      fun q ↦ by rw [sys.gen_eq]; simp only [f, ↓reduceIte, oppPhase_ne_self y, zero_sub,
        pow_succ]; ring]
    rw [(hsum_y.mul_left _).tsum_add (hsum_comp.mul_left _), tsum_mul_left, tsum_mul_left]
  rw [hrow_calc] at hzero
  have hmulz := congr_arg (fun t ↦ z * t) hzero; rw [mul_zero] at hmulz
  linear_combination hmulz - sys.serviceRate * hcomp_calc

/-- First PGF balance equation (`Eq 1`) on $z \in (0, 1)$. -/
theorem pgf_balance_high {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - z) * (sys.serviceRate - sys.rateH * z) - sys.switchH * z) * sys.pgfHigh z +
        (sys.switchL * z) * sys.pgfLow z =
      sys.serviceRate * (1 - z) * sys.stationary (0, highPhase) := by
  simpa [pgfHigh_def, pgfLow_def] using sys.pgfPhase_balance highPhase hz

/-- Second PGF balance equation (`Eq 2`) on $z \in (0, 1)$. -/
theorem pgf_balance_low {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - z) * (sys.serviceRate - sys.rateL * z) - sys.switchL * z) * sys.pgfLow z +
        (sys.switchH * z) * sys.pgfHigh z =
      sys.serviceRate * (1 - z) * sys.stationary (0, lowPhase) := by
  simpa [pgfHigh_def, pgfLow_def] using sys.pgfPhase_balance lowPhase hz

/-- Summed PGF balance equation (`Eq 3`) on $z \in (0, 1)$. -/
theorem pgf_balance_sum {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (sys.serviceRate - sys.rateH * z) * sys.pgfHigh z +
        (sys.serviceRate - sys.rateL * z) * sys.pgfLow z =
      sys.serviceRate * sys.probQueueZero := by
  have hsum := congr_arg₂ (· + ·) (sys.pgf_balance_high hz) (sys.pgf_balance_low hz)
  rw [← mul_add, ← sys.probQueueZero_def] at hsum
  exact mul_left_cancel₀ (sub_pos.mpr hz.2).ne' (by linear_combination hsum)

/-- Yechiali–Naor / Gupta cubic determinant polynomial $D(z)$. -/
noncomputable def cubicDet (z : ℝ) : ℝ :=
  (1 - z) * (sys.serviceRate - sys.rateH * z) * (sys.serviceRate - sys.rateL * z) -
    z * (sys.switchH * (sys.serviceRate - sys.rateL * z) +
      sys.switchL * (sys.serviceRate - sys.rateH * z))

theorem cubicDet_def (z : ℝ) :
    sys.cubicDet z =
      (1 - z) * (sys.serviceRate - sys.rateH * z) * (sys.serviceRate - sys.rateL * z) -
        z * (sys.switchH * (sys.serviceRate - sys.rateL * z) +
          sys.switchL * (sys.serviceRate - sys.rateH * z)) := by rfl

private lemma exists_cubicDet_eq_zero : ∃ χ ∈ Set.Ioo (0 : ℝ) 1, sys.cubicDet χ = 0 := by
  have hcont : Continuous sys.cubicDet := by rw [funext sys.cubicDet_def]; fun_prop
  have h0 : -sys.cubicDet 0 < 0 := by
    rw [cubicDet_def]; ring_nf; exact neg_lt_zero.mpr (sq_pos_of_pos sys.serviceRate_pos)
  have h1 : 0 < -sys.cubicDet 1 := by
    rw [show sys.cubicDet 1 = -(sys.switchH + sys.switchL) *
        (sys.serviceRate - sys.avgArrivalRate) from by
      rw [cubicDet_def, avgArrivalRate_def]; field_simp [sys.switchL_add_switchH_pos.ne']; ring,
      neg_mul, neg_neg]
    exact mul_pos sys.switchH_add_switchL_pos sys.serviceRate_sub_avgArrivalRate_pos
  obtain ⟨χ, hχ_mem, hχ_eq⟩ :=
    intermediate_value_Ioo (zero_le_one' ℝ) hcont.neg.continuousOn ⟨h0, h1⟩
  rw [Pi.neg_apply, neg_eq_zero] at hχ_eq; exact ⟨χ, hχ_mem, hχ_eq⟩

/-- Yechiali–Naor / Gupta root $\chi \in (0, 1)$ (`main.tex:1405-1409`). -/
theorem exists_yechialiNaor_root :
    ∃ χ ∈ Set.Ioo (0 : ℝ) 1, 0 < sys.serviceRate - sys.rateH * χ ∧
      sys.probQueueZeroGivenPhase lowPhase / sys.probQueueZeroGivenPhase highPhase =
        (sys.serviceRate - χ * sys.rateL) / (sys.serviceRate - χ * sys.rateH) := by
  obtain ⟨χ, hχ, hD⟩ := sys.exists_cubicDet_eq_zero
  have heq1 := sys.pgf_balance_high hχ
  have heq2 := sys.pgf_balance_low hχ
  have heq3 := sys.pgf_balance_sum hχ
  have hH_rel : (1 - χ) * (sys.serviceRate - sys.rateL * χ) * sys.stationary (0, highPhase) =
      sys.switchL * χ * sys.probQueueZero := by
    have hc : sys.cubicDet χ * sys.pgfHigh χ = sys.serviceRate * ((1 - χ) *
        (sys.serviceRate - sys.rateL * χ) * sys.stationary (0, highPhase) -
        sys.switchL * χ * sys.probQueueZero) := by
      rw [cubicDet_def]
      linear_combination (sys.serviceRate - sys.rateL * χ) * heq1 - (sys.switchL * χ) * heq3
    rw [hD, zero_mul] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left sys.serviceRate_pos.ne')
  have hL_rel : (1 - χ) * (sys.serviceRate - sys.rateH * χ) * sys.stationary (0, lowPhase) =
      sys.switchH * χ * sys.probQueueZero := by
    have hc : sys.cubicDet χ * sys.pgfLow χ = sys.serviceRate * ((1 - χ) *
        (sys.serviceRate - sys.rateH * χ) * sys.stationary (0, lowPhase) -
        sys.switchH * χ * sys.probQueueZero) := by
      rw [cubicDet_def]
      linear_combination (sys.serviceRate - sys.rateH * χ) * heq2 - (sys.switchH * χ) * heq3
    rw [hD, zero_mul] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left sys.serviceRate_pos.ne')
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ.2
  have hpos_L : 0 < sys.serviceRate - sys.rateL * χ := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1χ.le hle)
      (sys.stationary_nonneg (0, highPhase))
    linarith [mul_pos (mul_pos sys.switchL_pos hχ.1) sys.probQueueZero_pos]
  have hpos_H : 0 < sys.serviceRate - sys.rateH * χ := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1χ.le hle)
      (sys.stationary_nonneg (0, lowPhase))
    linarith [mul_pos (mul_pos sys.switchH_pos hχ.1) sys.probQueueZero_pos]
  refine ⟨χ, hχ, hpos_H, ?_⟩
  rw [probQueueZeroGivenPhase_def, probQueueZeroGivenPhase_def, phaseDist_high, phaseDist_low,
    eq_div_of_mul_eq (mul_pos h1χ hpos_L).ne' (by linarith : sys.stationary (0, highPhase) *
      ((1 - χ) * (sys.serviceRate - sys.rateL * χ)) = sys.switchL * χ * sys.probQueueZero),
    eq_div_of_mul_eq (mul_pos h1χ hpos_H).ne' (by linarith : sys.stationary (0, lowPhase) *
      ((1 - χ) * (sys.serviceRate - sys.rateH * χ)) = sys.switchH * χ * sys.probQueueZero)]
  field_simp [sys.switchH_pos.ne', sys.switchL_pos.ne', sys.switchH_add_switchL_pos.ne',
    hχ.1.ne', h1χ.ne', sys.probQueueZero_pos.ne', hpos_L.ne', hpos_H.ne']

/-- Empty-queue phase monotonicity $P(Q = 0 \mid Y = H) \le P(Q = 0 \mid Y = L)$
(`main.tex:1412`). -/
theorem probQueueZeroGivenPhase_high_le_low :
    sys.probQueueZeroGivenPhase highPhase ≤ sys.probQueueZeroGivenPhase lowPhase := by
  obtain ⟨χ, hχ, hpos_H, hrat⟩ := sys.exists_yechialiNaor_root
  have hge :
      1 ≤ sys.probQueueZeroGivenPhase lowPhase / sys.probQueueZeroGivenPhase highPhase := by
    rw [hrat, one_le_div (by linarith)]; nlinarith [hχ.1, sys.rateL_le_rateH]
  exact (one_le_div (sys.probQueueZeroGivenPhase_pos highPhase)).mp hge

/-- Fast-switching empty-queue bound $P(Y = H \mid Q = 0) \le P(Y = H)$ (`eq:rep-fast-bound`). -/
theorem probHighGivenQueueZero_le_phaseDist_high :
    sys.probHighGivenQueueZero ≤ sys.phaseDist highPhase := by
  have hmono := sys.probQueueZeroGivenPhase_high_le_low
  rw [probQueueZeroGivenPhase_def, probQueueZeroGivenPhase_def, phaseDist_high,
    phaseDist_low] at hmono
  have h1 := (div_le_div_iff₀ (div_pos sys.switchL_pos sys.switchH_add_switchL_pos)
    (div_pos sys.switchH_pos sys.switchH_add_switchL_pos)).mp hmono
  rw [mul_div_assoc', mul_div_assoc'] at h1
  have hcross := (div_le_div_iff_of_pos_right sys.switchH_add_switchL_pos).mp h1
  rw [probHighGivenQueueZero_def, phaseDist_high, div_le_div_iff₀ sys.probQueueZero_pos
    sys.switchH_add_switchL_pos, probQueueZero_def]
  nlinarith

/-- Fast-switching empty-queue bound in explicit switching-rate ratio form
(`eq:rep-fast-bound`, `main.tex:1293`). -/
theorem probHighGivenQueueZero_le_fast :
    sys.probHighGivenQueueZero ≤ sys.switchL / (sys.switchL + sys.switchH) := by
  simpa [add_comm, sys.phaseDist_high] using sys.probHighGivenQueueZero_le_phaseDist_high

/-- Slow-switching intermittent-overload bound (`eq:rep-slow-bound`, `main.tex:1299`). -/
theorem probHighGivenQueueZero_le_of_overload (hov : sys.serviceRate < sys.rateH) :
    sys.probHighGivenQueueZero ≤
      1 / (1 - sys.load) * (1 / (sys.rateH - sys.serviceRate)) *
        (sys.switchH * sys.switchL / (sys.switchH + sys.switchL)) := by
  let z₀ : ℝ := sys.serviceRate / sys.rateH
  have hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos sys.serviceRate_pos sys.rateH_pos, (div_lt_one sys.rateH_pos).mpr hov⟩
  have heq := sys.pgf_balance_high hz₀
  rw [show sys.serviceRate - sys.rateH * z₀ = 0 from by
      dsimp only [z₀]; rw [mul_div_cancel₀ _ sys.rateH_pos.ne', sub_self],
    mul_zero, zero_sub] at heq
  have hcancel : (sys.rateH - sys.serviceRate) * sys.stationary (0, highPhase) =
      sys.switchL * sys.pgfLow z₀ - sys.switchH * sys.pgfHigh z₀ := by
    refine mul_left_cancel₀ hz₀.1.ne' ?_
    calc z₀ * ((sys.rateH - sys.serviceRate) * sys.stationary (0, highPhase))
        = sys.serviceRate * (1 - z₀) * sys.stationary (0, highPhase) := by
            rw [show 1 - z₀ = (sys.rateH - sys.serviceRate) / sys.rateH from by
              dsimp only [z₀]; field_simp [sys.rateH_pos.ne']]; dsimp only [z₀]; ring
      _ = -(sys.switchH * z₀) * sys.pgfHigh z₀ + (sys.switchL * z₀) * sys.pgfLow z₀ := heq.symm
      _ = z₀ * (sys.switchL * sys.pgfLow z₀ - sys.switchH * sys.pgfHigh z₀) := by ring
  have hpgfH_nn : 0 ≤ sys.pgfHigh z₀ := (sys.pgf_pos_of_mem_Ioo highPhase hz₀).le
  have hbound : (sys.rateH - sys.serviceRate) * sys.stationary (0, highPhase) ≤
      sys.switchH * sys.switchL / (sys.switchH + sys.switchL) := by
    have h1 : sys.switchL * sys.pgfLow z₀ - sys.switchH * sys.pgfHigh z₀ ≤
        sys.switchL * sys.phaseDist lowPhase := by
      nlinarith [sys.pgfLow_le_phaseDist_low hz₀, sys.switchH_pos, sys.switchL_pos]
    rw [sys.phaseDist_low] at h1
    linarith [show sys.switchL * (sys.switchH / (sys.switchH + sys.switchL)) =
      sys.switchH * sys.switchL / (sys.switchH + sys.switchL) from by ring]
  rw [probHighGivenQueueZero_def, sys.probQueueZero_eq]
  have hle := div_le_div_of_nonneg_right hbound (mul_pos sys.one_sub_load_pos (sub_pos.mpr hov)).le
  rw [show ((sys.rateH - sys.serviceRate) * sys.stationary (0, highPhase)) /
      ((1 - sys.load) * (sys.rateH - sys.serviceRate)) =
      sys.stationary (0, highPhase) / (1 - sys.load) from by
        field_simp [sys.one_sub_load_pos.ne', (sub_pos.mpr hov).ne']] at hle
  exact hle.trans_eq (by
    field_simp [sys.one_sub_load_pos.ne', (sub_pos.mpr hov).ne', sys.switchH_add_switchL_pos.ne'])

/-- Combined empty-queue conditional probability bounds (`thm:two-level-bounds`,
`main.tex:1287-1300`). -/
theorem two_level_bounds :
    sys.probHighGivenQueueZero ≤ sys.phaseDist highPhase ∧
      sys.probHighGivenQueueZero ≤ sys.switchL / (sys.switchL + sys.switchH) ∧
      (sys.serviceRate < sys.rateH →
        sys.probHighGivenQueueZero ≤
          1 / (1 - sys.load) * (1 / (sys.rateH - sys.serviceRate)) *
            (sys.switchH * sys.switchL / (sys.switchH + sys.switchL))) :=
  ⟨sys.probHighGivenQueueZero_le_phaseDist_high, sys.probHighGivenQueueZero_le_fast,
    fun hov ↦ sys.probHighGivenQueueZero_le_of_overload hov⟩

/-- Lower bound on two-level mean queue length (`eq:two-level-e-q-lower`). -/
theorem meanQueueLength_ge_lower :
    sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
          (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) -
      (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
        (sys.switchL / (sys.switchH + sys.switchL)) ≤ sys.meanQueueLength := by
  rw [sys.meanQueueLength_eq_closed]
  have hnonneg := div_nonneg (sub_nonneg.mpr sys.rateL_le_rateH) sys.switchH_add_switchL_pos.le
  nlinarith [sys.probHighGivenQueueZero_nonneg]

/-- Fast-switching upper bound on two-level mean queue length (`eq:two-level-e-q-upper-fast`). -/
theorem meanQueueLength_le_upper_fast :
    sys.meanQueueLength ≤
      sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
          (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) := by
  rw [sys.meanQueueLength_eq_closed]
  have hnonneg := div_nonneg (sub_nonneg.mpr sys.rateL_le_rateH) sys.switchH_add_switchL_pos.le
  have hf := sys.probHighGivenQueueZero_le_fast
  rw [add_comm sys.switchL sys.switchH] at hf; nlinarith

/-- Slow-switching intermittent-overload upper bound on two-level mean queue length
(`eq:two-level-e-q-upper-slow`). -/
theorem meanQueueLength_le_upper_slow (hov : sys.serviceRate < sys.rateH) :
    sys.meanQueueLength ≤
      sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
            (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) -
        (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
          (sys.switchL / (sys.switchH + sys.switchL)) *
          (1 - sys.switchH / ((1 - sys.load) * (sys.rateH - sys.serviceRate))) := by
  rw [sys.meanQueueLength_eq_closed]
  have hnonneg := div_nonneg (sub_nonneg.mpr sys.rateL_le_rateH) sys.switchH_add_switchL_pos.le
  have hslow := sys.probHighGivenQueueZero_le_of_overload hov
  have hid : 1 / (1 - sys.load) * (1 / (sys.rateH - sys.serviceRate)) *
        (sys.switchH * sys.switchL / (sys.switchH + sys.switchL)) -
      sys.switchL / (sys.switchH + sys.switchL) =
      -(sys.switchL / (sys.switchH + sys.switchL) *
        (1 - sys.switchH / ((1 - sys.load) * (sys.rateH - sys.serviceRate)))) := by
    field_simp [sys.one_sub_load_pos.ne', (sub_pos.mpr hov).ne', sys.switchH_add_switchL_pos.ne']
    ring
  have hmul := mul_le_mul_of_nonneg_left (show sys.probHighGivenQueueZero -
      sys.switchL / (sys.switchH + sys.switchL) ≤ -(sys.switchL / (sys.switchH + sys.switchL) *
        (1 - sys.switchH / ((1 - sys.load) * (sys.rateH - sys.serviceRate)))) by linarith) hnonneg
  linarith

/-- General all-regime mean queue length bounds (`cor:two-level-e-q-bounds`). -/
theorem meanQueueLength_bounds :
    sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
          (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) -
      (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
        (sys.switchL / (sys.switchH + sys.switchL)) ≤ sys.meanQueueLength ∧
      sys.meanQueueLength ≤
        sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
            (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) :=
  ⟨sys.meanQueueLength_ge_lower, sys.meanQueueLength_le_upper_fast⟩

/-- Combined mean queue length bounds under intermittent overload (`cor:two-level-e-q-bounds`,
`main.tex:1342-1359`). -/
theorem meanQueueLength_bounds_of_overload (hov : sys.serviceRate < sys.rateH) :
    sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
          (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) -
      (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
        (sys.switchL / (sys.switchH + sys.switchL)) ≤ sys.meanQueueLength ∧
      sys.meanQueueLength ≤
        sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
            (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) ∧
      sys.meanQueueLength ≤
        sys.load / (1 - sys.load) * ((sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
              (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) + 1) -
          (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) *
            (sys.switchL / (sys.switchH + sys.switchL)) *
            (1 - sys.switchH / ((1 - sys.load) * (sys.rateH - sys.serviceRate))) :=
  ⟨sys.meanQueueLength_ge_lower, sys.meanQueueLength_le_upper_fast,
    sys.meanQueueLength_le_upper_slow hov⟩

end Bounds

end TwoLevelQueue

/-! ### 4. Intermittent Overload Benchmark (`fig:timevarying`, `fig:rel-arr-two`,
`fig:bounds-alpha`) -/

/-- Two-level intermittent-overload benchmark with $\lambda_H = 2, \lambda_L = 0.2,
\alpha_H = 5\alpha_L, \mu = 1, \rho = 0.5$ (`main.tex:173-178, 437-442, 1508-1517`). -/
noncomputable def intermittentOverloadTwoLevel (αL : ℝ) (hαL : 0 < αL) : TwoLevelQueue where
  rateH := 2; rateL := 1 / 5; switchH := 5 * αL; switchL := αL; serviceRate := 1
  rateL_nonneg := by norm_num
  rateL_le_rateH := by norm_num
  rateH_pos := by norm_num
  switchH_pos := by linarith
  switchL_pos := hαL
  avgArrivalRate_lt_serviceRate := by rw [div_lt_one (by linarith)]; linarith

@[simp, grind =] theorem intermittentOverloadTwoLevel_rateH (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).rateH = 2 := by rfl
@[simp, grind =] theorem intermittentOverloadTwoLevel_rateL (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).rateL = 1 / 5 := by rfl
@[simp, grind =] theorem intermittentOverloadTwoLevel_switchH (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).switchH = 5 * αL := by rfl
@[simp, grind =] theorem intermittentOverloadTwoLevel_switchL (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).switchL = αL := by rfl
@[simp, grind =] theorem intermittentOverloadTwoLevel_serviceRate (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).serviceRate = 1 := by rfl

theorem intermittentOverloadTwoLevel_avgArrivalRate (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).avgArrivalRate = 1 / 2 := by
  rw [TwoLevelQueue.avgArrivalRate_def]
  simp only [intermittentOverloadTwoLevel_rateH, intermittentOverloadTwoLevel_rateL,
    intermittentOverloadTwoLevel_switchH, intermittentOverloadTwoLevel_switchL]
  field_simp [hαL.ne']; ring

theorem intermittentOverloadTwoLevel_load (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).load = 1 / 2 := by
  rw [TwoLevelQueue.load_def, intermittentOverloadTwoLevel_avgArrivalRate,
    intermittentOverloadTwoLevel_serviceRate, div_one]

theorem intermittentOverloadTwoLevel_serviceRate_lt_rateH (αL : ℝ) (hαL : 0 < αL) :
    (intermittentOverloadTwoLevel αL hαL).serviceRate <
      (intermittentOverloadTwoLevel αL hαL).rateH := by simp

/-- Non-vacuity check instantiating `TwoLevelQueue.meanQueueLength_eq` on `fig:rel-arr-two`
($\alpha_L = 0.1, \alpha_H = 0.5$). -/
theorem intermittentOverloadTwoLevel_tenth_meanQueueLength_eq :
    let Q := intermittentOverloadTwoLevel (1 / 10) (by norm_num)
    Q.meanQueueLength =
      Q.load * (Q.arrChain.expectedRelEventsAtEvent + 1) / (1 - Q.load) +
        Q.expectedRelArrivalGivenQueueZero :=
  (intermittentOverloadTwoLevel (1 / 10) (by norm_num)).meanQueueLength_eq

/-- Non-vacuity check instantiating `TwoLevelQueue.meanQueueLength_bounds_of_overload` on
`fig:rel-arr-two` ($\alpha_L = 0.1, \alpha_H = 0.5$), yielding $2 \le \mathbb{E}[Q] \le 5 / 2$. -/
theorem intermittentOverloadTwoLevel_tenth_bounds :
    let Q := intermittentOverloadTwoLevel (1 / 10) (by norm_num)
    2 ≤ Q.meanQueueLength ∧ Q.meanQueueLength ≤ 5 / 2 := by
  let Q := intermittentOverloadTwoLevel (1 / 10) (by norm_num)
  have h := Q.meanQueueLength_bounds_of_overload
    (intermittentOverloadTwoLevel_serviceRate_lt_rateH (1 / 10) (by norm_num))
  simp only [Q, intermittentOverloadTwoLevel_avgArrivalRate, intermittentOverloadTwoLevel_load,
    intermittentOverloadTwoLevel_rateH, intermittentOverloadTwoLevel_rateL,
    intermittentOverloadTwoLevel_switchH, intermittentOverloadTwoLevel_switchL,
    intermittentOverloadTwoLevel_serviceRate] at h
  norm_num at h; exact h

end Papers.arxiv_2405_04102
