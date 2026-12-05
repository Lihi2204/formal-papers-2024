module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Max Mercer, "Limiting
   behavior of a kindness model", arXiv:2402.02579, https://arxiv.org/abs/2402.02579. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02579.Defs
public import Papers.arxiv_2402_02579.Subordination

/-!
# Kindness Process Dynamics, Aggregate Submartingale, and Stopped Exponential Supermartingale

This module constructs the discrete embedded Markov chain `embeddedKindness` and continuous-time
interacting particle system `kindnessProcess` on a finite simple graph `G : SimpleGraph V`, proves
that the aggregate kindness $X_t = \sum_{x \in V} \xi_t(x)$ is a submartingale (Lemma 2),
establishes the connected-graph neighbor-product drift bound prior to $T_\varepsilon$ (Lemma 4),
and proves that the stopped exponential tilt $c_\varepsilon^{-Y_t}$ is a supermartingale
(Lemma 5), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2402.02579».kindnessStep`, `embeddedKindness`, `kindnessProcess`: single-step
  graphical update, discrete embedded Markov chain, and continuous-time kindness process.
* `Papers.«arxiv-2402.02579».discreteTotalKindness`, `totalKindness`: discrete and continuous-time
  aggregate kindness $X_t = \sum_{x \in V} \xi_t(x)$.
* `Papers.«arxiv-2402.02579».discreteHitLower`, `discreteHitUpper`, `discreteExitTime`,
  `discreteStoppedTotalKindness`, `hitLowerTime`, `hitUpperTime`, `exitTime`,
  `stoppedTotalKindness`: lower/upper hitting times $T_\varepsilon^-, T_\varepsilon^+$, exit
  time $T_\varepsilon = \min(T_\varepsilon^-, T_\varepsilon^+)$, and stopped process
  $Y_t = X_t^{T_\varepsilon}$.
* `Papers.«arxiv-2402.02579».discreteTotalKindness_submartingale`, `totalKindness_submartingale`,
  `integral_totalKindness_sub_eq`: submartingale property and continuous-time Dynkin drift identity
  for $X_t$ (Lemma 2).
* `Papers.«arxiv-2402.02579».exists_adj_mul_le_one_sub_of_lt_exitTime`: connected-graph neighbor
  product bound $\xi_t(x_t)\xi_t(y_t) \le 1 - \varepsilon$ for $t < T_\varepsilon$ (Lemma 4).
* `Papers.«arxiv-2402.02579».discreteStoppedTilt_supermartingale`, `stoppedTilt_supermartingale`,
  `exists_rpow_neg_stoppedTotalKindness_supermartingale`: supermartingale property of
  $c_\varepsilon^{-Y_t}$ for $1 < c \le \exp((\mu_+ - \mu_-)/3)$ (Lemma 5).

## Source correspondence

* `kindness.tex`, Section 1 (lines 74–94) and Section 2
  (lines 163, 183): process dynamics, aggregate kindness $X_t$, exit times $T_\varepsilon^-$,
  $T_\varepsilon^+$, $T_\varepsilon$, and stopped process $Y_t$.
* `kindness.tex`, Section 2, Lemma 2 (`\label{lem:X}`,
  lines 113–138): submartingale property of $X_t$.
* `kindness.tex`, Section 2, Lemma 4 (`\label{lem:drift}`,
  lines 165–182): connected-graph drift bound before $T_\varepsilon$.
* `kindness.tex`, Section 2, Lemma 5 (`\label{lem:Y}`,
  lines 184–219): supermartingale property of $c_\varepsilon^{-Y_t}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2402_02579

/-! ### Section 1: Discrete Embedded Markov Chain and Continuous-Time Kindness Process -/

/-- Single graphical transition of a configuration `ξ : V → ℝ` under a dart-mark pair
`q : DartChoice G × ℝ`: when `q.1.val = some d`, recipient `d.snd` updates via `kindUpdate`
if `q.2 ≤ kindProb (ξ d.fst)` and via `unkindUpdate` otherwise. -/
def kindnessStep {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (q : DartChoice G × ℝ) : V → ℝ := by
  classical
  exact match q.1.val with
  | none => ξ
  | some d => Function.update ξ d.snd
      (if q.2 ≤ kindProb (ξ d.fst) then
        kindUpdate μ_pos (ξ d.snd)
      else
        unkindUpdate μ_neg (ξ d.snd))

/-- Definitional unfolding of `kindnessStep`. -/
theorem kindnessStep_def {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    (q : DartChoice G × ℝ) :
    kindnessStep G μ_neg μ_pos ξ q = by
      classical
      exact match q.1.val with
      | none => ξ
      | some d => Function.update ξ d.snd
          (if q.2 ≤ kindProb (ξ d.fst) then
            kindUpdate μ_pos (ξ d.snd)
          else
            unkindUpdate μ_neg (ξ d.snd)) := rfl

/-- Evaluation of `kindnessStep` when `q.1.val = none`. -/
@[simp]
theorem kindnessStep_none {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    {q : DartChoice G × ℝ} (hq : q.1.val = none) :
    kindnessStep G μ_neg μ_pos ξ q = ξ := by
  classical
  rw [kindnessStep_def, hq]

/-- Evaluation of `kindnessStep` when `q.1.val = some d`. -/
theorem kindnessStep_some {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) (ξ : V → ℝ)
    {q : DartChoice G × ℝ} {d : G.Dart} (hq : q.1.val = some d) :
    kindnessStep G μ_neg μ_pos ξ q = by
      classical
      exact Function.update ξ d.snd
        (if q.2 ≤ kindProb (ξ d.fst) then
          kindUpdate μ_pos (ξ d.snd)
        else
          unkindUpdate μ_neg (ξ d.snd)) := by
  classical
  rw [kindnessStep_def, hq]

/-- `kindnessStep` preserves `[-1, 1]^V` whenever `μ_neg, μ_pos ∈ [0, 1]`. -/
theorem kindnessStep_mem_Icc {V : Type*} (G : SimpleGraph V) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) (q : DartChoice G × ℝ) (x : V) :
    kindnessStep G μ_neg μ_pos ξ q x ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  cases hq : q.1.val with
  | none =>
    rw [kindnessStep_none G μ_neg μ_pos ξ hq]
    exact hξ x
  | some d =>
    rw [kindnessStep_some G μ_neg μ_pos ξ hq]
    by_cases hxd : x = d.snd
    · subst hxd
      simp only [Function.update_self]
      split_ifs
      · exact kindUpdate_mem_Icc hμ_pos (hξ d.snd)
      · exact unkindUpdate_mem_Icc hμ_neg (hξ d.snd)
    · rw [Function.update_of_ne hxd]
      exact hξ x

/-- Discrete-time embedded Markov chain `embeddedKindness G μ_neg μ_pos n ω_m : V → ℝ` obtained
by clamping `ω_m.1` at step `0` and iterating `kindnessStep` along `stepPair G k ω_m`. -/
def embeddedKindness {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) :
    ℕ → KindnessMarks G → V → ℝ
  | 0, ω_m => fun x ↦ clampUnit (ω_m.1 x)
  | n + 1, ω_m => kindnessStep G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos n ω_m)
      (stepPair G n ω_m)

/-- At step `0`, `embeddedKindness` clamps `ω_m.1`. -/
@[simp]
theorem embeddedKindness_zero {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ω_m : KindnessMarks G) :
    embeddedKindness G μ_neg μ_pos 0 ω_m = fun x ↦ clampUnit (ω_m.1 x) := rfl

/-- Step-`n + 1` recurrence for `embeddedKindness`. -/
@[simp]
theorem embeddedKindness_succ {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (n : ℕ) (ω_m : KindnessMarks G) :
    embeddedKindness G μ_neg μ_pos (n + 1) ω_m =
      kindnessStep G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos n ω_m)
        (stepPair G n ω_m) := rfl

/-- `embeddedKindness` remains inside `[-1, 1]^V` at every step `n` for `μ_neg, μ_pos ∈ [0, 1]`. -/
theorem embeddedKindness_mem_Icc {V : Type*} (G : SimpleGraph V) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (ω_m : KindnessMarks G) (x : V) :
    embeddedKindness G μ_neg μ_pos n ω_m x ∈ Set.Icc (-1 : ℝ) 1 := by
  induction n generalizing x with
  | zero => exact clampUnit_mem_Icc (ω_m.1 x)
  | succ n ih => exact kindnessStep_mem_Icc G hμ_neg hμ_pos ih (stepPair G n ω_m) x

private def prefixState {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) :
    (n : ℕ) → ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → V → ℝ
  | 0, p => fun x ↦ clampUnit (p.1 x)
  | n + 1, p =>
      kindnessStep G μ_neg μ_pos
        (prefixState G μ_neg μ_pos n (p.1, fun i : Fin n ↦ p.2 i.castSucc))
        (p.2 (Fin.last n))

private theorem embeddedKindness_eq_prefixState {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (n : ℕ) (ω_m : KindnessMarks G) :
    embeddedKindness G μ_neg μ_pos n ω_m = prefixState G μ_neg μ_pos n (marksPrefix G n ω_m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [embeddedKindness_succ, ih]
    rfl

private theorem measurable_kindnessStep_eval {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (x : V) :
    Measurable
      (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ kindnessStep G μ_neg μ_pos pq.1 pq.2 x) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  cases nonempty_fintype G.Dart
  have heq : (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦
      kindnessStep G μ_neg μ_pos pq.1 pq.2 x) =
      fun pq ↦
        if pq.2.1.val = none then pq.1 x
        else ∑ d : G.Dart,
          if pq.2.1.val = some d then
            if x = d.snd then
              if pq.2.2 ≤ kindProb (pq.1 d.fst) then
                kindUpdate μ_pos (pq.1 d.snd)
              else
                unkindUpdate μ_neg (pq.1 d.snd)
            else pq.1 x
          else 0 := by
    funext ⟨ξ, q⟩
    cases hq : q.1.val with
    | none => simp [kindnessStep_none G μ_neg μ_pos ξ (q := q) hq]
    | some d =>
      rw [kindnessStep_some G μ_neg μ_pos ξ hq]
      simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [Finset.sum_eq_single d]
      · by_cases hxd : x = d.snd <;> simp [hxd]
      · intro b _ hbd
        simp [hbd.symm]
      · intro hmem
        exact absurd (Finset.mem_univ d) hmem
  rw [heq]
  have hnone_set : MeasurableSet {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = none} := by
    have hpre : {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = none} =
        (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.2.1) ⁻¹' {⟨none⟩} := by
      ext pq
      simp [DartChoice.ext_iff]
    rw [hpre]
    exact (measurable_snd.fst) (measurableSet_singleton _)
  refine Measurable.ite hnone_set
    ((measurable_pi_apply x).comp measurable_fst)
    (Finset.measurable_fun_sum _ fun d _ ↦ ?_)
  have hd_set : MeasurableSet {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = some d} := by
    have hpre : {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = some d} =
        (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.2.1) ⁻¹' {⟨some d⟩} := by
      ext pq
      simp [DartChoice.ext_iff]
    rw [hpre]
    exact (measurable_snd.fst) (measurableSet_singleton _)
  refine Measurable.ite hd_set ?_ measurable_const
  by_cases hxd : x = d.snd
  · simp only [hxd, ↓reduceIte]
    have hm_fst : Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.1 d.fst) :=
      (measurable_pi_apply d.fst).comp measurable_fst
    have hm_snd : Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.1 d.snd) :=
      (measurable_pi_apply d.snd).comp measurable_fst
    have hm_kp : Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ kindProb (pq.1 d.fst)) :=
      measurable_const.add (hm_fst.div measurable_const)
    refine Measurable.ite (measurableSet_le measurable_snd.snd hm_kp) ?_ ?_
    · exact hm_snd.add (measurable_const.mul (measurable_const.sub hm_snd))
    · exact hm_snd.sub (measurable_const.mul (measurable_const.add hm_snd))
  · simp only [hxd, ↓reduceIte]
    exact (measurable_pi_apply x).comp measurable_fst

private theorem measurable_kindnessStep {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) :
    Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ kindnessStep G μ_neg μ_pos pq.1 pq.2) :=
  measurable_pi_iff.mpr fun x ↦ measurable_kindnessStep_eval G μ_neg μ_pos x

private theorem measurable_prefixState {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (n : ℕ) :
    Measurable (prefixState G μ_neg μ_pos n) := by
  induction n with
  | zero =>
    refine measurable_pi_iff.mpr fun x ↦ ?_
    exact measurable_clampUnit.comp ((measurable_pi_apply x).comp measurable_fst)
  | succ n ih =>
    refine measurable_pi_iff.mpr fun x ↦ ?_
    have hm_prev : Measurable
        (fun p : (V → ℝ) × (Fin (n + 1) → DartChoice G × ℝ) ↦
          prefixState G μ_neg μ_pos n (p.1, fun i : Fin n ↦ p.2 i.castSucc)) :=
      ih.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd))
    have hm_last : Measurable
        (fun p : (V → ℝ) × (Fin (n + 1) → DartChoice G × ℝ) ↦ p.2 (Fin.last n)) :=
      (measurable_pi_apply (Fin.last n)).comp measurable_snd
    exact (measurable_kindnessStep_eval G μ_neg μ_pos x).comp (hm_prev.prodMk hm_last)

/-- Continuous-time kindness process $\xi_t : V \to [-1, 1]$ constructed by subordinating
`embeddedKindness` to the network Poisson clock `networkJumpCount G`. -/
def kindnessProcess {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (t : ℝ≥0) (ω : KindnessSample G) : V → ℝ :=
  embeddedKindness G μ_neg μ_pos (networkJumpCount G t ω) ω.1

/-- Unfolding lemma for `kindnessProcess`. -/
theorem kindnessProcess_def {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (t : ℝ≥0) (ω : KindnessSample G) :
    kindnessProcess G μ_neg μ_pos t ω =
      embeddedKindness G μ_neg μ_pos (networkJumpCount G t ω) ω.1 := rfl

/-- At time `t = 0`, `kindnessProcess` coincides with `initialKindness G`. -/
@[simp]
theorem kindnessProcess_zero {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (ω : KindnessSample G) :
    kindnessProcess G μ_neg μ_pos 0 ω = initialKindness G ω := by
  ext x
  simp only [kindnessProcess_def, networkJumpCount_zero, embeddedKindness_zero,
    initialKindness_def, clampUnit_def]
  rfl

/-- `kindnessProcess` takes values in `[-1, 1]^V` for all `t`, `ω`, `x` when
`μ_neg, μ_pos ∈ [0, 1]`. -/
theorem kindnessProcess_mem_Icc {V : Type*} (G : SimpleGraph V) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ≥0) (ω : KindnessSample G) (x : V) :
    kindnessProcess G μ_neg μ_pos t ω x ∈ Set.Icc (-1 : ℝ) 1 :=
  embeddedKindness_mem_Icc G hμ_neg hμ_pos (networkJumpCount G t ω) ω.1 x

/-! ### Section 2: Aggregate Kindness, Exit Times, and Submartingale Property (Lemma 2) -/

/-- Discrete aggregate kindness $X_n = \sum_{x \in V} \xi_n(x)$ on `KindnessMarks G`. -/
def discreteTotalKindness {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (n : ℕ) (ω_m : KindnessMarks G) : ℝ :=
  configSum (embeddedKindness G μ_neg μ_pos n ω_m)

/-- Unfolding lemma for `discreteTotalKindness`. -/
theorem discreteTotalKindness_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (n : ℕ) (ω_m : KindnessMarks G) :
    discreteTotalKindness G μ_neg μ_pos n ω_m =
      configSum (embeddedKindness G μ_neg μ_pos n ω_m) := rfl

/-- Continuous-time aggregate kindness $X_t = \sum_{x \in V} \xi_t(x)$ on `KindnessSample G`. -/
def totalKindness {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (t : ℝ≥0) (ω : KindnessSample G) : ℝ :=
  configSum (kindnessProcess G μ_neg μ_pos t ω)

/-- Definitional unfolding of `totalKindness`. -/
theorem totalKindness_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (t : ℝ≥0) (ω : KindnessSample G) :
    totalKindness G μ_neg μ_pos t ω = configSum (kindnessProcess G μ_neg μ_pos t ω) := rfl

/-- `totalKindness` is the Poisson-subordinated process of `discreteTotalKindness`. -/
theorem totalKindness_eq_subordinateProcess {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (t : ℝ≥0) (ω : KindnessSample G) :
    totalKindness G μ_neg μ_pos t ω =
      subordinateProcess G (discreteTotalKindness G μ_neg μ_pos) t ω := rfl

/-- Pathwise bound $|X_n(\omega_m)| \le |V|$ on discrete aggregate kindness. -/
theorem abs_discreteTotalKindness_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (ω_m : KindnessMarks G) :
    |discreteTotalKindness G μ_neg μ_pos n ω_m| ≤ (Fintype.card V : ℝ) :=
  abs_configSum_le_card (embeddedKindness_mem_Icc G hμ_neg hμ_pos n ω_m)

/-- Pathwise bound $|X_t(\omega)| \le |V|$ on continuous-time aggregate kindness. -/
theorem abs_totalKindness_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ≥0) (ω : KindnessSample G) :
    |totalKindness G μ_neg μ_pos t ω| ≤ (Fintype.card V : ℝ) :=
  abs_configSum_le_card (kindnessProcess_mem_Icc G hμ_neg hμ_pos t ω)

/-- Single-step jump bound
$|`configSum`(\text{kindnessStep } \xi\, q) - `configSum`\,\xi| \le 2$. -/
theorem abs_configSum_kindnessStep_sub_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) (q : DartChoice G × ℝ) :
    |configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ| ≤ 2 := by
  classical
  cases hq : q.1.val with
  | none =>
    simp [kindnessStep_none G μ_neg μ_pos ξ hq]
  | some d =>
    have hstep := kindnessStep_mem_Icc G hμ_neg hμ_pos hξ q d.snd
    have hdiff : configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ =
        kindnessStep G μ_neg μ_pos ξ q d.snd - ξ d.snd := by
      simp only [configSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single d.snd ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro x _ hxd
      rw [kindnessStep_some G μ_neg μ_pos ξ hq, Function.update_of_ne hxd, sub_self]
    rw [hdiff, abs_le]
    exact ⟨by linarith [hstep.1, (hξ d.snd).2], by linarith [hstep.2, (hξ d.snd).1]⟩

/-- Single-step increment bound $|X_{n+1} - X_n| \le 2$ for discrete aggregate kindness. -/
theorem abs_discreteTotalKindness_succ_sub_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (ω_m : KindnessMarks G) :
    |discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
      discreteTotalKindness G μ_neg μ_pos n ω_m| ≤ 2 :=
  abs_configSum_kindnessStep_sub_le_two G hμ_neg hμ_pos
    (embeddedKindness_mem_Icc G hμ_neg hμ_pos n ω_m) (stepPair G n ω_m)

/-- `discreteTotalKindness` is a bounded prefix-adapted process (`IsMarksPrefixProcess`). -/
theorem isMarksPrefixProcess_discreteTotalKindness {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1) :
    IsMarksPrefixProcess G (discreteTotalKindness G μ_neg μ_pos) where
  adapted n := by
    have hm : Measurable (fun p : (V → ℝ) × (Fin n → DartChoice G × ℝ) ↦
        configSum (prefixState G μ_neg μ_pos n p)) :=
      (measurable_configSum V).comp (measurable_prefixState G μ_neg μ_pos n)
    have hcomp : discreteTotalKindness G μ_neg μ_pos n =
        (fun p ↦ configSum (prefixState G μ_neg μ_pos n p)) ∘ marksPrefix G n := by
      funext ω_m
      rw [discreteTotalKindness_def, embeddedKindness_eq_prefixState]
      rfl
    rw [hcomp]
    exact (hm.comp (comap_measurable (marksPrefix G n))).stronglyMeasurable
  bdd := ⟨(Fintype.card V : ℝ), fun n ω_m ↦
    abs_discreteTotalKindness_le_card G hμ_neg hμ_pos n ω_m⟩

/-- Exact single-step expected increment of `configSum` under `(dartChoiceMeasure G).prod
unitMarkMeasure`: equals `(Nat.card G.Dart : ℝ)⁻¹ * totalDrift` (which is `0` when `G` has
no darts). -/
theorem integral_configSum_kindnessStep_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ q, (configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ)
      ∂((dartChoiceMeasure G).prod unitMarkMeasure)) =
      (Nat.card G.Dart : ℝ)⁻¹ * totalDrift G μ_neg μ_pos ξ := by
  classical
  let μ_step := (dartChoiceMeasure G).prod unitMarkMeasure
  have hm_step : Measurable (fun q : DartChoice G × ℝ ↦
      configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ) :=
    ((measurable_configSum V).comp
      ((measurable_kindnessStep G μ_neg μ_pos).comp
        (measurable_const.prodMk measurable_id))).sub measurable_const
  have hint_step : Integrable (fun q : DartChoice G × ℝ ↦
      configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ) μ_step :=
    Integrable.of_bound hm_step.aestronglyMeasurable 2 (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]
      exact abs_configSum_kindnessStep_sub_le_two G hμ_neg hμ_pos hξ q)
  rw [integral_prod _ hint_step]
  have hinner : ∀ c : DartChoice G,
      (∫ u, (configSum (kindnessStep G μ_neg μ_pos ξ (c, u)) - configSum ξ) ∂unitMarkMeasure) =
        match c.val with
        | none => 0
        | some d => edgeDrift μ_neg μ_pos ξ d := by
    intro c
    cases hc : c.val with
    | none =>
      have hconst : ∀ u : ℝ,
          configSum (kindnessStep G μ_neg μ_pos ξ (c, u)) - configSum ξ = 0 :=
        fun u ↦ by simp [kindnessStep_none G μ_neg μ_pos ξ (q := (c, u)) hc]
      simp_rw [hconst]
      simp
    | some d =>
      have hdiff : ∀ u : ℝ,
          configSum (kindnessStep G μ_neg μ_pos ξ (c, u)) - configSum ξ =
            if u ≤ kindProb (ξ d.fst) then
              kindUpdate μ_pos (ξ d.snd) - ξ d.snd
            else
              unkindUpdate μ_neg (ξ d.snd) - ξ d.snd := by
        intro u
        have hsum : configSum (kindnessStep G μ_neg μ_pos ξ (c, u)) - configSum ξ =
            kindnessStep G μ_neg μ_pos ξ (c, u) d.snd - ξ d.snd := by
          simp only [configSum_def, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_single d.snd ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
          intro x _ hxd
          rw [kindnessStep_some G μ_neg μ_pos ξ hc, Function.update_of_ne hxd, sub_self]
        rw [hsum, kindnessStep_some G μ_neg μ_pos ξ hc, Function.update_self]
        split_ifs <;> rfl
      simp_rw [hdiff]
      have huk : 1 - kindProb (ξ d.fst) = unkindProb (ξ d.fst) := by
        linarith [kindProb_add_unkindProb (ξ d.fst)]
      rw [integral_ite_le_unitMarkMeasure
        ⟨kindProb_nonneg (hξ d.fst), kindProb_le_one (hξ d.fst)⟩, huk,
        edgeDrift_eq_expected_increment]
  simp_rw [hinner]
  by_cases hne : Nonempty G.Dart
  · rw [integral_dartChoiceMeasure_of_nonempty G hne]
    simp [totalDrift_def]
  · have hemp : IsEmpty G.Dart := not_nonempty_iff.mp hne
    rw [integral_dartChoiceMeasure_of_isEmpty G hemp,
      Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero, inv_zero, zero_mul]

/-- **Lemma 2 (discrete form).** When $0 \le \mu_- \le \mu_+ \le 1$, the discrete aggregate
kindness $X_n = \sum_{x \in V} \xi_n(x)$ is a submartingale with respect to `marksFiltration G`
under `kindnessMarksMeasure G`. -/
theorem discreteTotalKindness_submartingale {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg ≤ μ_pos) :
    MeasureTheory.Submartingale (discreteTotalKindness G μ_neg μ_pos)
      (marksFiltration G) (kindnessMarksMeasure G) := by
  classical
  refine (isMarksPrefixProcess_discreteTotalKindness G hμ_neg
    hμ_pos).submartingale_of_step_drift_nonneg fun n ↦ ?_
  refine ⟨fun p ↦ configSum (prefixState G μ_neg μ_pos n p),
    fun p q ↦ configSum (kindnessStep G μ_neg μ_pos (prefixState G μ_neg μ_pos n p) q),
    (measurable_configSum V).comp (measurable_prefixState G μ_neg μ_pos n),
    (measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
      (((measurable_prefixState G μ_neg μ_pos n).comp measurable_fst).prodMk measurable_snd)),
    ⟨(Fintype.card V : ℝ), fun p q ↦ ?_⟩,
    fun ω_m ↦ by rw [discreteTotalKindness_def, embeddedKindness_eq_prefixState],
    fun ω_m ↦ by
      rw [discreteTotalKindness_def, embeddedKindness_succ, embeddedKindness_eq_prefixState],
    fun p ↦ ?_⟩
  · have hp_mem : ∀ x, prefixState G μ_neg μ_pos n p x ∈ Set.Icc (-1 : ℝ) 1 := by
      induction n with
      | zero => intro x; exact clampUnit_mem_Icc (p.1 x)
      | succ k ih =>
        intro x
        exact kindnessStep_mem_Icc G hμ_neg hμ_pos
          (ih (p.1, fun i : Fin k ↦ p.2 i.castSucc)) (p.2 (Fin.last k)) x
    exact abs_configSum_le_card (kindnessStep_mem_Icc G hμ_neg hμ_pos hp_mem q)
  · have hp_mem : ∀ x, prefixState G μ_neg μ_pos n p x ∈ Set.Icc (-1 : ℝ) 1 := by
      induction n with
      | zero => intro x; exact clampUnit_mem_Icc (p.1 x)
      | succ k ih =>
        intro x
        exact kindnessStep_mem_Icc G hμ_neg hμ_pos
          (ih (p.1, fun i : Fin k ↦ p.2 i.castSucc)) (p.2 (Fin.last k)) x
    have hstep_int : Integrable (fun q : DartChoice G × ℝ ↦
        configSum (kindnessStep G μ_neg μ_pos (prefixState G μ_neg μ_pos n p) q))
        ((dartChoiceMeasure G).prod unitMarkMeasure) := by
      refine Integrable.of_bound
        ((measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Fintype.card V : ℝ) (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_configSum_le_card (kindnessStep_mem_Icc G hμ_neg hμ_pos hp_mem q)
    have hsub := integral_sub hstep_int
      (integrable_const (configSum (prefixState G μ_neg μ_pos n p)))
    have huniv : ((dartChoiceMeasure G).prod unitMarkMeasure).real Set.univ = 1 := by
      simp [measureReal_def]
    rw [integral_const, smul_eq_mul, huniv, one_mul] at hsub
    have hdrift := integral_configSum_kindnessStep_sub G hμ_neg hμ_pos hp_mem
    have hnonneg : 0 ≤ (∫ q, (configSum (kindnessStep G μ_neg μ_pos
        (prefixState G μ_neg μ_pos n p) q) - configSum (prefixState G μ_neg μ_pos n p))
        ∂((dartChoiceMeasure G).prod unitMarkMeasure)) := by
      rw [hdrift]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (totalDrift_nonneg G hμ hp_mem)
    linarith

/-- **Lemma 2 (`\label{lem:X}`, continuous time).** When $0 \le \mu_- \le \mu_+ \le 1$, the
continuous-time aggregate kindness process $X_t = \sum_{x \in V} \xi_t(x)$ is a submartingale
with respect to `kindnessFiltration G` under `kindnessMeasure G`. -/
theorem totalKindness_submartingale {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg ≤ μ_pos) :
    MeasureTheory.Submartingale (totalKindness G μ_neg μ_pos)
      (kindnessFiltration G) (kindnessMeasure G) :=
  (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).submartingale_subordinateProcess
    (discreteTotalKindness_submartingale G hμ_neg hμ_pos hμ)

/-- **Continuous-time Dynkin drift identity for $X_t$ (Lemma 2).** The expected net change of
$X_t$ over $[0, t]$ equals the time integral of the expected instantaneous drift
$(\mu_+ - \mu_-) \sum_{xy \in E} (1 - \xi_s(x)\xi_s(y))$. -/
theorem integral_totalKindness_sub_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ≥0) :
    (∫ ω, totalKindness G μ_neg μ_pos t ω ∂kindnessMeasure G) -
        (∫ ω, totalKindness G μ_neg μ_pos 0 ω ∂kindnessMeasure G) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (∫ ω, totalDrift G μ_neg μ_pos
          (kindnessProcess G μ_neg μ_pos (Real.toNNReal s) ω) ∂kindnessMeasure G) := by
  classical
  have hdyn := integral_subordinateProcess_sub_eq
    (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos) t
  change (∫ ω, totalKindness G μ_neg μ_pos t ω ∂kindnessMeasure G) -
      (∫ ω, totalKindness G μ_neg μ_pos 0 ω ∂kindnessMeasure G) =
    (clockRate G : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ),
      (∫ ω, (discreteTotalKindness G μ_neg μ_pos
          (networkJumpCount G (Real.toNNReal s) ω + 1) ω.1 -
        discreteTotalKindness G μ_neg μ_pos
          (networkJumpCount G (Real.toNNReal s) ω) ω.1) ∂kindnessMeasure G) at hdyn
  rw [hdyn, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  set u : ℝ≥0 := Real.toNNReal s
  by_cases hne : Nonempty G.Dart
  · have hstep_n : ∀ n : ℕ,
        (∫ ω_m, (discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
            discreteTotalKindness G μ_neg μ_pos n ω_m) ∂kindnessMarksMeasure G) =
          (Nat.card G.Dart : ℝ)⁻¹ *
            ∫ ω_m, totalDrift G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos n ω_m)
              ∂kindnessMarksMeasure G := by
      intro n
      let f : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → ℝ := fun p ↦
        (Nat.card G.Dart : ℝ)⁻¹ * totalDrift G μ_neg μ_pos (prefixState G μ_neg μ_pos n p)
      let g : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → DartChoice G × ℝ → ℝ := fun p q ↦
        configSum (kindnessStep G μ_neg μ_pos (prefixState G μ_neg μ_pos n p) q) -
          configSum (prefixState G μ_neg μ_pos n p)
      have hp_mem : ∀ p x, prefixState G μ_neg μ_pos n p x ∈ Set.Icc (-1 : ℝ) 1 := by
        intro p
        induction n with
        | zero => intro x; exact clampUnit_mem_Icc (p.1 x)
        | succ k ih =>
          intro x
          exact kindnessStep_mem_Icc G hμ_neg hμ_pos
            (ih (p.1, fun i : Fin k ↦ p.2 i.castSucc)) (p.2 (Fin.last k)) x
      have hf_eq : ∀ p, (∫ q, g p q ∂((dartChoiceMeasure G).prod unitMarkMeasure)) = f p := by
        intro p
        dsimp only [f, g]
        exact integral_configSum_kindnessStep_sub G hμ_neg hμ_pos (hp_mem p)
      have h_lhs : (∫ ω_m, (discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
          discreteTotalKindness G μ_neg μ_pos n ω_m) ∂kindnessMarksMeasure G) =
          ∫ p, ∫ q, g p q ∂((dartChoiceMeasure G).prod unitMarkMeasure)
            ∂(kindnessMarksMeasure G).map (marksPrefix G n) := by
        have hcomp : (fun ω_m ↦ discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
            discreteTotalKindness G μ_neg μ_pos n ω_m) =
            (Function.uncurry g) ∘ (fun ω_m ↦ (marksPrefix G n ω_m, stepPair G n ω_m)) := by
          funext ω_m
          simp [g, Function.uncurry, discreteTotalKindness_def, embeddedKindness_succ,
            embeddedKindness_eq_prefixState]
        have hm_g : Measurable (Function.uncurry g) :=
          ((measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
            (((measurable_prefixState G μ_neg μ_pos n).comp measurable_fst).prodMk
              measurable_snd))).sub
            ((measurable_configSum V).comp
              ((measurable_prefixState G μ_neg μ_pos n).comp measurable_fst))
        have hg_int : Integrable (Function.uncurry g)
            (((kindnessMarksMeasure G).map (marksPrefix G n)).prod
              ((dartChoiceMeasure G).prod unitMarkMeasure)) :=
          Integrable.of_bound hm_g.aestronglyMeasurable 2 (Eventually.of_forall fun ⟨p, q⟩ ↦ by
            rw [Real.norm_eq_abs]
            exact abs_configSum_kindnessStep_sub_le_two G hμ_neg hμ_pos (hp_mem p) q)
        have hmp :
            (kindnessMarksMeasure G).map (fun ω_m ↦ (marksPrefix G n ω_m, stepPair G n ω_m)) =
            ((kindnessMarksMeasure G).map (marksPrefix G n)).prod
              ((dartChoiceMeasure G).prod unitMarkMeasure) := by
          have hind := indepFun_marksPrefix_stepPair G n
          have hlaw := hasLaw_stepPair G n
          rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind,
            hlaw.map_eq]
        rw [hcomp]
        change (∫ ω_m, Function.uncurry g (marksPrefix G n ω_m, stepPair G n ω_m)
            ∂kindnessMarksMeasure G) = _
        rw [← integral_map
              ((measurable_marksPrefix G n).prodMk (measurable_stepPair G n)).aemeasurable
              (hmp ▸ hg_int.aestronglyMeasurable),
            hmp, integral_prod _ hg_int]
        rfl
      have h_rhs : (Nat.card G.Dart : ℝ)⁻¹ *
          (∫ ω_m, totalDrift G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos n ω_m)
            ∂kindnessMarksMeasure G) =
          ∫ p, f p ∂(kindnessMarksMeasure G).map (marksPrefix G n) := by
        have hcomp : (fun ω_m ↦ (Nat.card G.Dart : ℝ)⁻¹ *
            totalDrift G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos n ω_m)) =
            f ∘ marksPrefix G n := by
          funext ω_m
          simp [f, embeddedKindness_eq_prefixState]
        have hm_f : Measurable f := by
          refine measurable_const.mul ?_
          have _ : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
          cases nonempty_fintype G.Dart
          simp_rw [totalDrift_def, tsum_fintype]
          refine Finset.measurable_fun_sum _ fun d _ ↦ ?_
          simp_rw [edgeDrift_def, kindProb_def, unkindProb_def]
          have hm1 : Measurable (fun p : (V → ℝ) × (Fin n → DartChoice G × ℝ) ↦
              prefixState G μ_neg μ_pos n p d.fst) :=
            (measurable_pi_apply d.fst).comp (measurable_prefixState G μ_neg μ_pos n)
          have hm2 : Measurable (fun p : (V → ℝ) × (Fin n → DartChoice G × ℝ) ↦
              prefixState G μ_neg μ_pos n p d.snd) :=
            (measurable_pi_apply d.snd).comp (measurable_prefixState G μ_neg μ_pos n)
          fun_prop
        rw [← integral_const_mul, hcomp]
        change (∫ ω_m, f (marksPrefix G n ω_m) ∂kindnessMarksMeasure G) = _
        rw [← integral_map (measurable_marksPrefix G n).aemeasurable hm_f.aestronglyMeasurable]
      rw [h_lhs, h_rhs]
      exact integral_congr_ae (Eventually.of_forall hf_eq)
    have hprod_lhs : (∫ ω, (discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω + 1) ω.1 -
        discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω) ω.1) ∂kindnessMeasure G) =
        ∫ ω_c, ∫ ω_m, (discreteTotalKindness G μ_neg μ_pos (clockCountOnStream G u ω_c + 1) ω_m -
          discreteTotalKindness G μ_neg μ_pos (clockCountOnStream G u ω_c) ω_m)
          ∂kindnessMarksMeasure G ∂clockStreamMeasure G := by
      have hm_sub : Measurable (fun ω : KindnessSample G ↦
          discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω + 1) ω.1 -
            discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω) ω.1) := by
        have hcomp : (fun ω : KindnessSample G ↦
            discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω + 1) ω.1 -
              discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω) ω.1) =
            (fun p : ℕ × KindnessMarks G ↦
              discreteTotalKindness G μ_neg μ_pos (p.1 + 1) p.2 -
                discreteTotalKindness G μ_neg μ_pos p.1 p.2) ∘
              (fun ω : KindnessSample G ↦ (networkJumpCount G u ω, ω.1)) := rfl
        rw [hcomp]
        refine (measurable_from_prod_countable_right fun k ↦ ?_).comp
          ((measurable_networkJumpCount G u).prodMk measurable_fst)
        exact ((isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).measurable_step
          (k + 1)).sub
          ((isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).measurable_step k)
      have hint : Integrable (fun ω : KindnessSample G ↦
          discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω + 1) ω.1 -
            discreteTotalKindness G μ_neg μ_pos (networkJumpCount G u ω) ω.1)
          (kindnessMeasure G) :=
        Integrable.of_bound hm_sub.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_discreteTotalKindness_succ_sub_le_two G hμ_neg hμ_pos _ ω.1)
      rw [kindnessMeasure_def, integral_prod_symm _ hint]
      rfl
    have hprod_rhs : (∫ ω, totalDrift G μ_neg μ_pos (kindnessProcess G μ_neg μ_pos u ω)
        ∂kindnessMeasure G) =
        ∫ ω_c, ∫ ω_m, totalDrift G μ_neg μ_pos
          (embeddedKindness G μ_neg μ_pos (clockCountOnStream G u ω_c) ω_m)
          ∂kindnessMarksMeasure G ∂clockStreamMeasure G := by
      have _ : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
      cases nonempty_fintype G.Dart
      have hm_step_drift : ∀ k : ℕ, Measurable (fun ω_m : KindnessMarks G ↦
          totalDrift G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos k ω_m)) := by
        intro k
        simp_rw [totalDrift_def, tsum_fintype]
        refine Finset.measurable_fun_sum _ fun d _ ↦ ?_
        simp_rw [edgeDrift_def, kindProb_def, unkindProb_def]
        have hm1 : Measurable (fun ω_m : KindnessMarks G ↦
            embeddedKindness G μ_neg μ_pos k ω_m d.fst) := by
          have heq : (fun ω_m ↦ embeddedKindness G μ_neg μ_pos k ω_m d.fst) =
              (fun p ↦ prefixState G μ_neg μ_pos k p d.fst) ∘ marksPrefix G k := by
            funext ω_m; rw [embeddedKindness_eq_prefixState]; rfl
          rw [heq]
          exact ((measurable_pi_apply d.fst).comp (measurable_prefixState G μ_neg μ_pos k)).comp
            (measurable_marksPrefix G k)
        have hm2 : Measurable (fun ω_m : KindnessMarks G ↦
            embeddedKindness G μ_neg μ_pos k ω_m d.snd) := by
          have heq : (fun ω_m ↦ embeddedKindness G μ_neg μ_pos k ω_m d.snd) =
              (fun p ↦ prefixState G μ_neg μ_pos k p d.snd) ∘ marksPrefix G k := by
            funext ω_m; rw [embeddedKindness_eq_prefixState]; rfl
          rw [heq]
          exact ((measurable_pi_apply d.snd).comp (measurable_prefixState G μ_neg μ_pos k)).comp
            (measurable_marksPrefix G k)
        fun_prop
      have hm_tot : Measurable (fun ω : KindnessSample G ↦
          totalDrift G μ_neg μ_pos (kindnessProcess G μ_neg μ_pos u ω)) := by
        have hcomp : (fun ω : KindnessSample G ↦
            totalDrift G μ_neg μ_pos (kindnessProcess G μ_neg μ_pos u ω)) =
            (fun p : ℕ × KindnessMarks G ↦
              totalDrift G μ_neg μ_pos (embeddedKindness G μ_neg μ_pos p.1 p.2)) ∘
              (fun ω : KindnessSample G ↦ (networkJumpCount G u ω, ω.1)) := rfl
        rw [hcomp]
        exact (measurable_from_prod_countable_right hm_step_drift).comp
          ((measurable_networkJumpCount G u).prodMk measurable_fst)
      have hint : Integrable (fun ω : KindnessSample G ↦
          totalDrift G μ_neg μ_pos (kindnessProcess G μ_neg μ_pos u ω)) (kindnessMeasure G) := by
        refine Integrable.of_bound hm_tot.aestronglyMeasurable
          ((Fintype.card G.Dart : ℝ) * (|μ_pos| * 2 + |μ_neg| * 2))
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, totalDrift_def, tsum_fintype]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ d ∈ (Finset.univ : Finset G.Dart),
            |edgeDrift μ_neg μ_pos (kindnessProcess G μ_neg μ_pos u ω) d| ≤
              |μ_pos| * 2 + |μ_neg| * 2 := by
          intro d _
          have h1 := kindnessProcess_mem_Icc G hμ_neg hμ_pos u ω d.fst
          have h2 := kindnessProcess_mem_Icc G hμ_neg hμ_pos u ω d.snd
          have hkp : |kindProb (kindnessProcess G μ_neg μ_pos u ω d.fst)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [kindProb_nonneg h1], kindProb_le_one h1⟩
          have hukp : |unkindProb (kindnessProcess G μ_neg μ_pos u ω d.fst)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [unkindProb_nonneg h1], unkindProb_le_one h1⟩
          have ha1 : |1 - kindnessProcess G μ_neg μ_pos u ω d.snd| ≤ 2 :=
            abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
          have ha2 : |1 + kindnessProcess G μ_neg μ_pos u ω d.snd| ≤ 2 :=
            abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
          set a := kindnessProcess G μ_neg μ_pos u ω d.fst
          set b := kindnessProcess G μ_neg μ_pos u ω d.snd
          rw [edgeDrift_def]
          calc |kindProb a * (μ_pos * (1 - b)) - unkindProb a * (μ_neg * (1 + b))|
              ≤ |kindProb a * (μ_pos * (1 - b))| + |unkindProb a * (μ_neg * (1 + b))| :=
                abs_sub _ _
            _ = |kindProb a| * (|μ_pos| * |1 - b|) + |unkindProb a| * (|μ_neg| * |1 + b|) := by
                simp [abs_mul]
            _ ≤ 1 * (|μ_pos| * 2) + 1 * (|μ_neg| * 2) := by gcongr
            _ = |μ_pos| * 2 + |μ_neg| * 2 := by ring
        calc ∑ d : G.Dart, |edgeDrift μ_neg μ_pos (kindnessProcess G μ_neg μ_pos u ω) d|
            ≤ ∑ _d : G.Dart, (|μ_pos| * 2 + |μ_neg| * 2) := Finset.sum_le_sum hterm
          _ = (Fintype.card G.Dart : ℝ) * (|μ_pos| * 2 + |μ_neg| * 2) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [kindnessMeasure_def, integral_prod_symm _ hint]
      rfl
    rw [hprod_lhs, hprod_rhs]
    simp_rw [hstep_n, integral_const_mul]
    rw [coe_clockRate]
    have hM_ne : (Nat.card G.Dart : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  · have hemp : IsEmpty G.Dart := not_nonempty_iff.mp hne
    have hr0 : (clockRate G : ℝ) = 0 := by
      rw [coe_clockRate, Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero]
    have hd0 : ∀ ξ, totalDrift G μ_neg μ_pos ξ = 0 := fun ξ ↦ by
      rw [totalDrift_def, tsum_empty]
    simp [hr0, hd0]

/-! ### Section 3: Hitting Times $T_\varepsilon^-, T_\varepsilon^+, T_\varepsilon$ and Lemma 4 -/

/-- Discrete lower hitting time $\inf\{n : X_n < -\varepsilon |V|\}$ on `KindnessMarks G`. -/
def discreteHitLower {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    KindnessMarks G → WithTop ℕ :=
  MeasureTheory.hittingAfter (discreteTotalKindness G μ_neg μ_pos)
    (Set.Iio (-ε * (Fintype.card V : ℝ))) 0

/-- Discrete upper hitting time $\inf\{n : X_n > (1 - \varepsilon) |V|\}$ on `KindnessMarks G`. -/
def discreteHitUpper {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    KindnessMarks G → WithTop ℕ :=
  MeasureTheory.hittingAfter (discreteTotalKindness G μ_neg μ_pos)
    (Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) 0

/-- Discrete exit time
$\inf\{n : X_n < -\varepsilon |V| \text{ or } X_n > (1 - \varepsilon)|V|\}$. -/
def discreteExitTime {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    KindnessMarks G → WithTop ℕ :=
  MeasureTheory.hittingAfter (discreteTotalKindness G μ_neg μ_pos)
    (Set.Iio (-ε * (Fintype.card V : ℝ)) ∪ Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) 0

/-- Discrete stopped aggregate kindness $Y_n = X_{n \wedge \tau_\varepsilon}$ on
`KindnessMarks G`. -/
def discreteStoppedTotalKindness {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) : ℕ → KindnessMarks G → ℝ :=
  MeasureTheory.stoppedProcess (discreteTotalKindness G μ_neg μ_pos)
    (discreteExitTime G μ_neg μ_pos ε)

/-- Continuous-time lower hitting time $T_\varepsilon^- = \inf\{t : X_t < -\varepsilon |V|\}$. -/
def hitLowerTime {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    KindnessSample G → WithTop ℝ≥0 :=
  MeasureTheory.hittingAfter (totalKindness G μ_neg μ_pos)
    (Set.Iio (-ε * (Fintype.card V : ℝ))) 0

/-- Continuous-time upper hitting time
$T_\varepsilon^+ = \inf\{t : X_t > (1 - \varepsilon) |V|\}$. -/
def hitUpperTime {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    KindnessSample G → WithTop ℝ≥0 :=
  MeasureTheory.hittingAfter (totalKindness G μ_neg μ_pos)
    (Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) 0

/-- Continuous-time exit time
$T_\varepsilon = \inf\{t : X_t \notin [-\varepsilon|V|, (1-\varepsilon)|V|]\}$. -/
def exitTime {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    KindnessSample G → WithTop ℝ≥0 :=
  MeasureTheory.hittingAfter (totalKindness G μ_neg μ_pos)
    (Set.Iio (-ε * (Fintype.card V : ℝ)) ∪ Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) 0

/-- Continuous-time stopped aggregate kindness $Y_t = X_t^{T_\varepsilon}$. -/
def stoppedTotalKindness {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) : ℝ≥0 → KindnessSample G → ℝ :=
  MeasureTheory.stoppedProcess (totalKindness G μ_neg μ_pos) (exitTime G μ_neg μ_pos ε)

/-- Definitional unfolding of `hitLowerTime`. -/
theorem hitLowerTime_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    hitLowerTime G μ_neg μ_pos ε =
      MeasureTheory.hittingAfter (totalKindness G μ_neg μ_pos)
        (Set.Iio (-ε * (Fintype.card V : ℝ))) 0 := rfl

/-- Definitional unfolding of `hitUpperTime`. -/
theorem hitUpperTime_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    hitUpperTime G μ_neg μ_pos ε =
      MeasureTheory.hittingAfter (totalKindness G μ_neg μ_pos)
        (Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) 0 := rfl

/-- Definitional unfolding of `exitTime`. -/
theorem exitTime_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) :
    exitTime G μ_neg μ_pos ε =
      MeasureTheory.hittingAfter (totalKindness G μ_neg μ_pos)
        (Set.Iio (-ε * (Fintype.card V : ℝ)) ∪ Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) 0 := rfl

/-- Definitional unfolding of `stoppedTotalKindness`. -/
theorem stoppedTotalKindness_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) :
    stoppedTotalKindness G μ_neg μ_pos ε =
      MeasureTheory.stoppedProcess (totalKindness G μ_neg μ_pos)
        (exitTime G μ_neg μ_pos ε) := rfl

/-- Continuous-time stopped aggregate kindness equals the subordinated discrete stopped process. -/
theorem stoppedTotalKindness_eq_subordinateProcess {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) (t : ℝ≥0) (ω : KindnessSample G) :
    stoppedTotalKindness G μ_neg μ_pos ε t ω =
      subordinateProcess G (discreteStoppedTotalKindness G μ_neg μ_pos ε) t ω :=
  stoppedProcess_hittingAfter_subordinateProcess G (discreteTotalKindness G μ_neg μ_pos)
    (Set.Iio (-ε * (Fintype.card V : ℝ)) ∪ Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))) t ω

/-- `exitTime G μ_neg μ_pos ε` is a stopping time with respect to `kindnessFiltration G`. -/
theorem isStoppingTime_exitTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) :
    MeasureTheory.IsStoppingTime (kindnessFiltration G) (exitTime G μ_neg μ_pos ε) :=
  isStoppingTime_hittingAfter_subordinateProcess
    (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos)
    (measurableSet_Iio.union measurableSet_Ioi)

/-- `discreteExitTime G μ_neg μ_pos ε` is a stopping time with respect to `marksFiltration G`. -/
theorem isStoppingTime_discreteExitTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) :
    MeasureTheory.IsStoppingTime (marksFiltration G) (discreteExitTime G μ_neg μ_pos ε) :=
  (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).isStoppingTime_hittingAfter
    (measurableSet_Iio.union measurableSet_Ioi)

/-- Prior to `exitTime`, the aggregate kindness lies in
$[-\varepsilon |V|, (1 - \varepsilon) |V|]$. -/
theorem totalKindness_mem_Icc_of_lt_exitTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos ε : ℝ} {t : ℝ≥0} {ω : KindnessSample G}
    (ht : (t : WithTop ℝ≥0) < exitTime G μ_neg μ_pos ε ω) :
    -ε * (Fintype.card V : ℝ) ≤ totalKindness G μ_neg μ_pos t ω ∧
      totalKindness G μ_neg μ_pos t ω ≤ (1 - ε) * (Fintype.card V : ℝ) := by
  have hnot := MeasureTheory.notMem_of_lt_hittingAfter ht NNReal.zero_le_coe
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hnot
  exact hnot

/-- **Lemma 4 (`\label{lem:drift}`).** On a finite connected nontrivial graph $G$, for all times
$t < T_\varepsilon$ and $0 < \varepsilon \le 1/2$, there exist neighbors $x_t \sim y_t$ such that
$\xi_t(x_t) \xi_t(y_t) \le 1 - \varepsilon$. -/
theorem exists_adj_mul_le_one_sub_of_lt_exitTime {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) {t : ℝ≥0} {ω : KindnessSample G}
    (ht : (t : WithTop ℝ≥0) < exitTime G μ_neg μ_pos ε ω) :
    ∃ x y : V, G.Adj x y ∧
      kindnessProcess G μ_neg μ_pos t ω x * kindnessProcess G μ_neg μ_pos t ω y ≤ 1 - ε := by
  obtain ⟨hlo, hhi⟩ := totalKindness_mem_Icc_of_lt_exitTime G ht
  exact exists_adj_mul_le_one_sub_of_configSum_mem_Icc hG
    (kindnessProcess_mem_Icc G hμ_neg hμ_pos t ω) hε₀ hε₁ hlo hhi

/-! ### Section 4: Stopped Exponential Supermartingale (Lemma 5) -/

private theorem measurable_const_rpow_of_pos {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc : 0 < c) {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ c ^ f x) := by
  have heq : (fun x ↦ c ^ f x) = fun x ↦ Real.exp (Real.log c * f x) := by
    funext x
    rw [Real.rpow_def_of_pos hc, mul_comm]
  rw [heq]
  exact Real.measurable_exp.comp (measurable_const.mul hf)

/-- Exact one-step expectation of $c^{-`configSum`(\text{kindnessStep } \xi\, q)}$ under
`(dartChoiceMeasure G).prod unitMarkMeasure`. -/
theorem integral_rpow_neg_configSum_kindnessStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    (∫ q, c ^ (-configSum (kindnessStep G μ_neg μ_pos ξ q))
      ∂((dartChoiceMeasure G).prod unitMarkMeasure)) =
      c ^ (-configSum ξ) +
        (Nat.card G.Dart : ℝ)⁻¹ * c ^ (-configSum ξ) * totalExpTilt G μ_neg μ_pos ξ c := by
  classical
  let μ_step := (dartChoiceMeasure G).prod unitMarkMeasure
  let B : ℝ := max (c ^ ((Fintype.card V : ℝ))) (c ^ (-(Fintype.card V : ℝ)))
  have hm_step : Measurable (fun q : DartChoice G × ℝ ↦
      c ^ (-configSum (kindnessStep G μ_neg μ_pos ξ q))) :=
    measurable_const_rpow_of_pos hc
      (((measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
        (measurable_const.prodMk measurable_id))).neg)
  have hint_step : Integrable (fun q : DartChoice G × ℝ ↦
      c ^ (-configSum (kindnessStep G μ_neg μ_pos ξ q))) μ_step := by
    refine Integrable.of_bound hm_step.aestronglyMeasurable B (Eventually.of_forall fun q ↦ ?_)
    have habs := abs_le.mp (abs_configSum_le_card (kindnessStep_mem_Icc G hμ_neg hμ_pos hξ q))
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hc _)]
    by_cases hc1 : 1 ≤ c
    · exact (Real.rpow_le_rpow_of_exponent_le hc1 (by linarith [habs.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hc (le_of_lt (not_le.mp hc1))
        (by linarith [habs.2])).trans (le_max_right _ _)
  rw [integral_prod _ hint_step]
  have hinner : ∀ c_d : DartChoice G,
      (∫ u, c ^ (-configSum (kindnessStep G μ_neg μ_pos ξ (c_d, u))) ∂unitMarkMeasure) =
        match c_d.val with
        | none => c ^ (-configSum ξ)
        | some d => c ^ (-configSum ξ) + c ^ (-configSum ξ) * edgeExpTilt μ_neg μ_pos ξ d c := by
    intro c_d
    cases hcd : c_d.val with
    | none =>
      have hconst : ∀ u : ℝ,
          c ^ (-configSum (kindnessStep G μ_neg μ_pos ξ (c_d, u))) = c ^ (-configSum ξ) :=
        fun u ↦ by simp [kindnessStep_none G μ_neg μ_pos ξ (q := (c_d, u)) hcd]
      simp_rw [hconst]
      simp
    | some d =>
      have hval : ∀ u : ℝ,
          c ^ (-configSum (kindnessStep G μ_neg μ_pos ξ (c_d, u))) =
            if u ≤ kindProb (ξ d.fst) then
              c ^ (-configSum ξ - μ_pos * (1 - ξ d.snd))
            else
              c ^ (-configSum ξ + μ_neg * (1 + ξ d.snd)) := by
        intro u
        have hsum : configSum (kindnessStep G μ_neg μ_pos ξ (c_d, u)) =
            configSum ξ + (kindnessStep G μ_neg μ_pos ξ (c_d, u) d.snd - ξ d.snd) := by
          have hd := configSum_def (kindnessStep G μ_neg μ_pos ξ (c_d, u))
          have hd0 := configSum_def ξ
          have hsub : configSum (kindnessStep G μ_neg μ_pos ξ (c_d, u)) - configSum ξ =
              kindnessStep G μ_neg μ_pos ξ (c_d, u) d.snd - ξ d.snd := by
            rw [hd, hd0, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_single d.snd ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
            intro x _ hxd
            rw [kindnessStep_some G μ_neg μ_pos ξ hcd, Function.update_of_ne hxd, sub_self]
          linarith
        rw [hsum, kindnessStep_some G μ_neg μ_pos ξ hcd, Function.update_self]
        split_ifs
        · rw [kindUpdate_def]; congr 1; ring
        · rw [unkindUpdate_def]; congr 1; ring
      simp_rw [hval]
      have huk : 1 - kindProb (ξ d.fst) = unkindProb (ξ d.fst) := by
        linarith [kindProb_add_unkindProb (ξ d.fst)]
      rw [integral_ite_le_unitMarkMeasure
        ⟨kindProb_nonneg (hξ d.fst), kindProb_le_one (hξ d.fst)⟩, huk]
      linarith [expected_rpow_jump_eq_mul_edgeExpTilt μ_neg μ_pos ξ d hc (configSum ξ)]
  simp_rw [hinner]
  by_cases hne : Nonempty G.Dart
  · rw [integral_dartChoiceMeasure_of_nonempty G hne]
    have _ : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
    cases nonempty_fintype G.Dart
    simp_rw [tsum_fintype]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add]
    have hM_ne : (Fintype.card G.Dart : ℝ) ≠ 0 := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [Nat.card_eq_fintype_card, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul, totalExpTilt_def,
      tsum_fintype]
    ring
  · have hemp : IsEmpty G.Dart := not_nonempty_iff.mp hne
    rw [integral_dartChoiceMeasure_of_isEmpty G hemp,
      Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero, inv_zero, zero_mul, zero_mul, add_zero]

private def firstHitPrefix {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ)
    (n : ℕ) : (m : ℕ) → (hm : m ≤ n) → ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → ℝ
  | 0, _hm, p =>
      configSum (prefixState G μ_neg μ_pos 0 (p.1, fun i : Fin 0 ↦ Fin.elim0 i))
  | m + 1, hm, p =>
      let prev := firstHitPrefix G μ_neg μ_pos ε n m (Nat.le_of_succ_le hm) p
      if prev < -ε * (Fintype.card V : ℝ) ∨ (1 - ε) * (Fintype.card V : ℝ) < prev then
        prev
      else
        configSum (prefixState G μ_neg μ_pos (m + 1)
          (p.1, fun i : Fin (m + 1) ↦ p.2 (Fin.castLE hm i)))

private theorem measurable_firstHitPrefix {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) (n m : ℕ) (hm : m ≤ n) :
    Measurable (firstHitPrefix G μ_neg μ_pos ε n m hm) := by
  induction m with
  | zero =>
    exact (measurable_configSum V).comp ((measurable_prefixState G μ_neg μ_pos 0).comp
      (measurable_fst.prodMk measurable_const))
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    have hcurr : Measurable (fun p : (V → ℝ) × (Fin n → DartChoice G × ℝ) ↦
        configSum (prefixState G μ_neg μ_pos (m + 1)
          (p.1, fun i : Fin (m + 1) ↦ p.2 (Fin.castLE hm i)))) :=
      (measurable_configSum V).comp ((measurable_prefixState G μ_neg μ_pos (m + 1)).comp
        (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (Fin.castLE hm i)).comp measurable_snd)))
    have hset : MeasurableSet {p : (V → ℝ) × (Fin n → DartChoice G × ℝ) |
        firstHitPrefix G μ_neg μ_pos ε n m (Nat.le_of_succ_le hm) p <
          -ε * (Fintype.card V : ℝ) ∨
        (1 - ε) * (Fintype.card V : ℝ) <
          firstHitPrefix G μ_neg μ_pos ε n m (Nat.le_of_succ_le hm) p} :=
      (ih' measurableSet_Iio).union (ih' measurableSet_Ioi)
    exact Measurable.ite hset ih' hcurr

private theorem firstHitPrefix_abs_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (n m : ℕ) (hm : m ≤ n) (p : (V → ℝ) × (Fin n → DartChoice G × ℝ)) :
    |firstHitPrefix G μ_neg μ_pos ε n m hm p| ≤ (Fintype.card V : ℝ) := by
  have hp_mem : ∀ (k : ℕ) (r : (V → ℝ) × (Fin k → DartChoice G × ℝ)) (x : V),
      prefixState G μ_neg μ_pos k r x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    induction k with
    | zero => intro r x; exact clampUnit_mem_Icc (r.1 x)
    | succ k ih =>
      intro r x
      exact kindnessStep_mem_Icc G hμ_neg hμ_pos
        (ih (r.1, fun i : Fin k ↦ r.2 i.castSucc)) (r.2 (Fin.last k)) x
  induction m with
  | zero => exact abs_configSum_le_card (hp_mem 0 _)
  | succ m ih =>
    dsimp only [firstHitPrefix]
    split_ifs
    · exact ih (Nat.le_of_succ_le hm)
    · exact abs_configSum_le_card (hp_mem (m + 1) _)

private theorem firstHitPrefix_marksPrefix_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) (n m : ℕ) (hm : m ≤ n) (ω_m : KindnessMarks G) :
    firstHitPrefix G μ_neg μ_pos ε (n + 1) m (Nat.le_succ_of_le hm) (marksPrefix G (n + 1) ω_m) =
      firstHitPrefix G μ_neg μ_pos ε n m hm (marksPrefix G n ω_m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [firstHitPrefix]
    rw [ih (Nat.le_of_succ_le hm)]
    rfl

private theorem firstHitPrefix_eq_stoppedProcess {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) (n m : ℕ) (hm : m ≤ n) (ω_m : KindnessMarks G) :
    firstHitPrefix G μ_neg μ_pos ε n m hm (marksPrefix G n ω_m) =
      discreteStoppedTotalKindness G μ_neg μ_pos ε m ω_m := by
  set S : Set ℝ :=
    Set.Iio (-ε * (Fintype.card V : ℝ)) ∪ Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))
  set τ := discreteExitTime G μ_neg μ_pos ε
  induction m with
  | zero =>
    have h0 : discreteStoppedTotalKindness G μ_neg μ_pos ε 0 ω_m =
        discreteTotalKindness G μ_neg μ_pos 0 ω_m :=
      MeasureTheory.stoppedProcess_eq_of_le
        (u := discreteTotalKindness G μ_neg μ_pos) (bot_le : (0 : WithTop ℕ) ≤ τ ω_m)
    rw [h0]
    rfl
  | succ m ih =>
    dsimp only [firstHitPrefix]
    rw [ih (Nat.le_of_succ_le hm)]
    set prev := discreteStoppedTotalKindness G μ_neg μ_pos ε m ω_m
    by_cases hmem : prev < -ε * (Fintype.card V : ℝ) ∨ (1 - ε) * (Fintype.card V : ℝ) < prev
    · rw [ite_eq_left hmem]
      have hprevS : prev ∈ S := hmem
      have hτ_le_m : τ ω_m ≤ (m : WithTop ℕ) := by
        by_contra hlt
        have hlt' : (m : WithTop ℕ) < τ ω_m := not_le.mp hlt
        have hstop_m : prev = discreteTotalKindness G μ_neg μ_pos m ω_m :=
          MeasureTheory.stoppedProcess_eq_of_le
            (u := discreteTotalKindness G μ_neg μ_pos) hlt'.le
        rw [hstop_m] at hprevS
        exact MeasureTheory.notMem_of_lt_hittingAfter hlt' (Nat.zero_le m) hprevS
      have hτ_le_succ : τ ω_m ≤ ((m + 1 : ℕ) : WithTop ℕ) :=
        hτ_le_m.trans (WithTop.coe_le_coe.mpr (Nat.le_succ m))
      have h1 := MeasureTheory.stoppedProcess_eq_of_ge
        (u := discreteTotalKindness G μ_neg μ_pos) (τ := τ) (i := m) (ω := ω_m) hτ_le_m
      have h2 := MeasureTheory.stoppedProcess_eq_of_ge
        (u := discreteTotalKindness G μ_neg μ_pos) (τ := τ) (i := m + 1) (ω := ω_m) hτ_le_succ
      dsimp only [prev, discreteStoppedTotalKindness] at h1 ⊢
      rw [h1, h2]
    · rw [ite_eq_right hmem]
      have hprevNotS : prev ∉ S := hmem
      have hτ_gt_m : (m : WithTop ℕ) < τ ω_m := by
        by_contra hle
        have hle' : τ ω_m ≤ (m : WithTop ℕ) := not_lt.mp hle
        have hne_top : τ ω_m ≠ ⊤ :=
          lt_top_iff_ne_top.mp (lt_of_le_of_lt hle' (WithTop.coe_lt_top m))
        have hstop_m : prev = discreteTotalKindness G μ_neg μ_pos
            (hittingAfter (discreteTotalKindness G μ_neg μ_pos) S 0 ω_m).untopA ω_m :=
          MeasureTheory.stoppedProcess_eq_of_ge
            (u := discreteTotalKindness G μ_neg μ_pos) (τ := τ) (i := m) (ω := ω_m) hle'
        have hhit_mem := MeasureTheory.hittingAfter_mem_set_of_ne_top
          (u := discreteTotalKindness G μ_neg μ_pos) (s := S) (n := 0) (ω := ω_m) hne_top
        exact hprevNotS (hstop_m ▸ hhit_mem)
      have hτ_ge_succ : ((m + 1 : ℕ) : WithTop ℕ) ≤ τ ω_m := by
        cases hτ : τ ω_m with
        | top => exact le_top
        | coe k =>
          rw [hτ] at hτ_gt_m
          have hmk : m < k := WithTop.coe_lt_coe.mp hτ_gt_m
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hmk)
      have hstop_succ :
          stoppedProcess (discreteTotalKindness G μ_neg μ_pos)
            (discreteExitTime G μ_neg μ_pos ε) (m + 1) ω_m =
          discreteTotalKindness G μ_neg μ_pos (m + 1) ω_m :=
        MeasureTheory.stoppedProcess_eq_of_le
          (u := discreteTotalKindness G μ_neg μ_pos) (i := m + 1) hτ_ge_succ
      dsimp only [discreteStoppedTotalKindness]
      rw [hstop_succ, discreteTotalKindness_def, embeddedKindness_eq_prefixState]
      rfl

/-- **Lemma 5 (discrete form).** For any $1 < c \le \exp((\mu_+ - \mu_-)/3)$ and any
$\varepsilon \in \mathbb{R}$, the stopped exponential tilt $c^{-Y_n}$ is a supermartingale with
respect to `marksFiltration G` under `kindnessMarksMeasure G`. -/
theorem discreteStoppedTilt_supermartingale {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) {c : ℝ} (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    MeasureTheory.Supermartingale
      (fun n ω_m ↦ c ^ (-discreteStoppedTotalKindness G μ_neg μ_pos ε n ω_m))
      (marksFiltration G) (kindnessMarksMeasure G) := by
  classical
  have hc₀ : 0 < c := by linarith
  let Z : ℕ → KindnessMarks G → ℝ := fun n ω_m ↦
    c ^ (-discreteStoppedTotalKindness G μ_neg μ_pos ε n ω_m)
  have hY_pref : IsMarksPrefixProcess G (discreteStoppedTotalKindness G μ_neg μ_pos ε) :=
    (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).stoppedProcess
      (isStoppingTime_discreteExitTime G hμ_neg hμ_pos ε)
  have hZ_pref : IsMarksPrefixProcess G Z := by
    refine ⟨fun n ↦
      (@measurable_const_rpow_of_pos _ (marksFiltration G n) _ hc₀ _
        (hY_pref.adapted n).measurable.neg).stronglyMeasurable,
      ⟨c ^ (Fintype.card V : ℝ), fun n ω_m ↦ ?_⟩⟩
    dsimp only [Z]
    have habs : |discreteStoppedTotalKindness G μ_neg μ_pos ε n ω_m| ≤ (Fintype.card V : ℝ) :=
      abs_discreteTotalKindness_le_card G hμ_neg hμ_pos _ ω_m
    rw [abs_of_pos (Real.rpow_pos_of_pos hc₀ _)]
    exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith [(abs_le.mp habs).1])
  refine hZ_pref.supermartingale_of_step_drift_nonpos fun n ↦ ?_
  have hp_mem : ∀ (k : ℕ) (r : (V → ℝ) × (Fin k → DartChoice G × ℝ)) (x : V),
      prefixState G μ_neg μ_pos k r x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    induction k with
    | zero => intro r x; exact clampUnit_mem_Icc (r.1 x)
    | succ k ih =>
      intro r x
      exact kindnessStep_mem_Icc G hμ_neg hμ_pos
        (ih (r.1, fun i : Fin k ↦ r.2 i.castSucc)) (r.2 (Fin.last k)) x
  let stoppedPre : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → ℝ :=
    firstHitPrefix G μ_neg μ_pos ε n n le_rfl
  let hitCond : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → Prop := fun p ↦
    stoppedPre p < -ε * (Fintype.card V : ℝ) ∨ (1 - ε) * (Fintype.card V : ℝ) < stoppedPre p
  let f : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → ℝ := fun p ↦ c ^ (-stoppedPre p)
  let g : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → DartChoice G × ℝ → ℝ := fun p q ↦
    if hitCond p then
      c ^ (-stoppedPre p)
    else
      c ^ (-configSum (kindnessStep G μ_neg μ_pos (prefixState G μ_neg μ_pos n p) q))
  have hm_stoppedPre : Measurable stoppedPre :=
    measurable_firstHitPrefix G μ_neg μ_pos ε n n le_rfl
  have hm_hit : MeasurableSet {p : (V → ℝ) × (Fin n → DartChoice G × ℝ) | hitCond p} :=
    (hm_stoppedPre measurableSet_Iio).union (hm_stoppedPre measurableSet_Ioi)
  have hm_f : Measurable f := measurable_const_rpow_of_pos hc₀ hm_stoppedPre.neg
  refine ⟨f, g, hm_f, ?_, ⟨c ^ (Fintype.card V : ℝ), fun p q ↦ ?_⟩,
    fun ω_m ↦ by simp [Z, f, stoppedPre, firstHitPrefix_eq_stoppedProcess],
    fun ω_m ↦ ?_, fun p ↦ ?_⟩
  · refine Measurable.ite (hm_hit.preimage measurable_fst) (hm_f.comp measurable_fst) ?_
    exact measurable_const_rpow_of_pos hc₀
      (((measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
        (((measurable_prefixState G μ_neg μ_pos n).comp measurable_fst).prodMk
          measurable_snd))).neg)
  · dsimp only [g]
    split_ifs
    · rw [abs_of_pos (Real.rpow_pos_of_pos hc₀ _)]
      have habs := firstHitPrefix_abs_le_card G hμ_neg hμ_pos ε n n le_rfl p
      exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith [(abs_le.mp habs).1])
    · rw [abs_of_pos (Real.rpow_pos_of_pos hc₀ _)]
      have habs := abs_configSum_le_card (kindnessStep_mem_Icc G hμ_neg hμ_pos (hp_mem n p) q)
      exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith [(abs_le.mp habs).1])
  · dsimp only [Z, g, hitCond, stoppedPre]
    rw [← firstHitPrefix_eq_stoppedProcess G μ_neg μ_pos ε (n + 1) (n + 1) le_rfl ω_m]
    dsimp only [firstHitPrefix]
    rw [firstHitPrefix_marksPrefix_succ G μ_neg μ_pos ε n n le_rfl ω_m]
    split_ifs <;> rfl
  · dsimp only [f, g]
    by_cases hhit : hitCond p
    · simp only [ite_eq_left hhit, integral_const, smul_eq_mul]
      have huniv : ((dartChoiceMeasure G).prod unitMarkMeasure).real Set.univ = 1 := by
        simp [measureReal_def]
      rw [huniv, one_mul]
    · simp only [ite_eq_right hhit]
      have hsp_eq : stoppedPre p = configSum (prefixState G μ_neg μ_pos n p) := by
        cases n with
        | zero => rfl
        | succ k =>
          dsimp only [stoppedPre, firstHitPrefix]
          split_ifs with hprev
          · exfalso
            apply hhit
            dsimp only [hitCond, stoppedPre, firstHitPrefix]
            rw [ite_eq_left hprev]
            exact hprev
          · rfl
      rw [hsp_eq, integral_rpow_neg_configSum_kindnessStep G hμ_neg hμ_pos (hp_mem n p) hc₀]
      have htilt := totalExpTilt_nonpos G hμ_neg hμ_pos (hp_mem n p) hc₁ hc₂
      have hpos : 0 ≤ (Nat.card G.Dart : ℝ)⁻¹ *
          c ^ (-configSum (prefixState G μ_neg μ_pos n p)) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.rpow_pos_of_pos hc₀ _).le
      nlinarith

/-- **Lemma 5 (`\label{lem:Y}`, explicit $c$).** For any $1 < c \le \exp((\mu_+ - \mu_-)/3)$ and
any $\varepsilon \in \mathbb{R}$, the continuous-time stopped exponential tilt $c^{-Y_t}$ is a
supermartingale with respect to `kindnessFiltration G` under `kindnessMeasure G`. -/
theorem stoppedTilt_supermartingale {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) {c : ℝ} (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    MeasureTheory.Supermartingale
      (fun t ω ↦ c ^ (-stoppedTotalKindness G μ_neg μ_pos ε t ω))
      (kindnessFiltration G) (kindnessMeasure G) := by
  have hc₀ : 0 < c := by linarith
  let Z_d : ℕ → KindnessMarks G → ℝ := fun n ω_m ↦
    c ^ (-discreteStoppedTotalKindness G μ_neg μ_pos ε n ω_m)
  have hY_pref : IsMarksPrefixProcess G (discreteStoppedTotalKindness G μ_neg μ_pos ε) :=
    (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).stoppedProcess
      (isStoppingTime_discreteExitTime G hμ_neg hμ_pos ε)
  have hZd_pref : IsMarksPrefixProcess G Z_d := by
    refine ⟨fun n ↦
      (@measurable_const_rpow_of_pos _ (marksFiltration G n) _ hc₀ _
        (hY_pref.adapted n).measurable.neg).stronglyMeasurable,
      ⟨c ^ (Fintype.card V : ℝ), fun n ω_m ↦ ?_⟩⟩
    dsimp only [Z_d]
    have habs : |discreteStoppedTotalKindness G μ_neg μ_pos ε n ω_m| ≤ (Fintype.card V : ℝ) :=
      abs_discreteTotalKindness_le_card G hμ_neg hμ_pos _ ω_m
    rw [abs_of_pos (Real.rpow_pos_of_pos hc₀ _)]
    exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith [(abs_le.mp habs).1])
  have hsub_eq : (fun t ω ↦ c ^ (-stoppedTotalKindness G μ_neg μ_pos ε t ω)) =
      subordinateProcess G Z_d := by
    funext t ω
    simp [Z_d, subordinateProcess_def, stoppedTotalKindness_eq_subordinateProcess]
  rw [hsub_eq]
  exact hZd_pref.supermartingale_subordinateProcess
    (discreteStoppedTilt_supermartingale G hμ_neg hμ_pos ε hc₁ hc₂)

/-- **Lemma 5 (`\label{lem:Y}`, existential form).** When $0 \le \mu_- < \mu_+ \le 1$, for
every $\varepsilon > 0$ there exists $c_\varepsilon > 1$ such that $c_\varepsilon^{-Y_t}$ is a
supermartingale. -/
theorem exists_rpow_neg_stoppedTotalKindness_supermartingale {V : Type*} [Fintype V]
    (G : SimpleGraph V) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) (ε : ℝ) :
    ∃ c_ε > (1 : ℝ), MeasureTheory.Supermartingale
      (fun t ω ↦ c_ε ^ (-stoppedTotalKindness G μ_neg μ_pos ε t ω))
      (kindnessFiltration G) (kindnessMeasure G) :=
  ⟨Real.exp ((μ_pos - μ_neg) / 3), Real.one_lt_exp_iff.mpr (by linarith),
    stoppedTilt_supermartingale G hμ_neg hμ_pos ε
      (Real.one_lt_exp_iff.mpr (by linarith)) le_rfl⟩

end Papers.arxiv_2402_02579
