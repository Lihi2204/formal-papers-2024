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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2404_06293.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prophet Model: Stopping Rules and Impossibility Results

Online stopping rules, product-measure independence lemmas, and the two `Ω(n)` impossibility
results in Section 3 of Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser,
*Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`).

## Main definitions

- `firstIndex`, `OnlineStoppingRule`: deterministic online stopping rules and stopping times.
- `OnlineStoppingRule.welfare`, `OnlineStoppingRule.expectedWelfare`: realized and expected
  welfare of an online stopping rule under independent prior distributions `Measure.pi μ`.
- `RandomizedStoppingRule`: randomized online stopping rule (distribution over deterministic
  online stopping rules).
- `uniformUnitNNReal`, `farsightedHardDist`, `farsightedHardVal`: the continuous uniform-`[0, 1]`
  farsighted hardness instance of Theorem 1 (`main.tex:268`).
- `uniformZeroTwo`, `myopicHardDist`, `myopicHardVal`: the i.i.d. uniform-`{0, 2}` myopic
  hardness instance of Proposition 1 (`main.tex:290`).

## Main results

- `integral_mul_of_disjoint_coords`: expectation of a product of functions depending on disjoint
  sets of coordinates factors under `Measure.pi μ`.
- `prophet_farsighted_hardness` and `prophet_farsighted_hardness_randomized`: Theorem 1
  (`thm:prophet_farsighted_hard`, `main.tex:264-276`), showing competitive ratio at least
  `(n + 1) / 2` for farsighted agents even under monotone, subadditive, submodular valuations.
- `prophet_general_myopic_hardness` and `prophet_general_myopic_hardness_randomized`:
  Proposition 1 (`prop:prophet_general_hardness`, `main.tex:286-291`), showing competitive ratio
  at least `(n + 1) / 2` for myopic agents under general monotone valuations.
-/

public section

namespace Papers.arxiv_2404_06293

open MeasureTheory
open scoped NNReal ENNReal

/-! ### Online stopping rules and product-measure factorization -/

/-- The least index `t : Fin n` with `p t = true`, or `none` if no such index exists. -/
public def firstIndex {n : ℕ} (p : Fin n → Bool) : Option (Fin n) :=
  if h : (Finset.univ.filter fun t ↦ p t = true).Nonempty then
    some ((Finset.univ.filter fun t ↦ p t = true).min' h)
  else
    none

/-- Characterization of `firstIndex p = some t`. -/
public theorem firstIndex_eq_some_iff {n : ℕ} {p : Fin n → Bool} {t : Fin n} :
    firstIndex p = some t ↔ p t = true ∧ ∀ j < t, p j = false := by
  unfold firstIndex
  constructor
  · intro h
    split_ifs at h with hne
    have ht : (Finset.univ.filter fun i ↦ p i = true).min' hne = t := Option.some.inj h
    have hmem := Finset.min'_mem (Finset.univ.filter fun i ↦ p i = true) hne
    rw [ht, Finset.mem_filter] at hmem
    refine ⟨hmem.2, fun j hj ↦ ?_⟩
    by_contra hne_f
    have hpt : p j = true := by cases hp : p j <;> simp_all
    have hle := Finset.min'_le (Finset.univ.filter fun i ↦ p i = true) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpt⟩)
    rw [ht] at hle
    exact not_lt.mpr hle hj
  · rintro ⟨ht, hlt⟩
    have hmem : t ∈ Finset.univ.filter fun i ↦ p i = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
    have hne : (Finset.univ.filter fun i ↦ p i = true).Nonempty := ⟨t, hmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    refine le_antisymm (Finset.min'_le _ t hmem) ?_
    refine Finset.le_min' _ _ _ fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    by_contra hnot
    push Not at hnot
    exact Bool.false_ne_true ((hlt j hnot).symm.trans hj.2)

/-- Characterization of `firstIndex p = none`. -/
public theorem firstIndex_eq_none_iff {n : ℕ} {p : Fin n → Bool} :
    firstIndex p = none ↔ ∀ t : Fin n, p t = false := by
  unfold firstIndex
  constructor
  · intro h t
    split_ifs at h with hne
    · by_contra hne_f
      have hpt : p t = true := by cases hp : p t <;> simp_all
      exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩⟩
  · intro hall
    have hempty : ¬ (Finset.univ.filter fun t ↦ p t = true).Nonempty := by
      rintro ⟨t, ht⟩
      rw [Finset.mem_filter] at ht
      exact Bool.false_ne_true ((hall t).symm.trans ht.2)
    simp [hempty]

/-- A deterministic online stopping rule: at each arrival `t : Fin n`, `stop t s` decides whether
to accept agent `t`, depending only on the signals `s_{[t]}` observed so far. -/
@[ext]
public structure OnlineStoppingRule (n : ℕ) where
  /-- Decision predicate at step `t`: `true` to accept if not already stopped. -/
  stop : Fin n → SignalProfile (Fin n) → Bool
  /-- Online property: the step-`t` decision depends only on signals `j ≤ t`. -/
  dependsOnPrefix : ∀ (t : Fin n) (s s' : SignalProfile (Fin n)),
    (∀ j ≤ t, s j = s' j) → stop t s = stop t s'

/-- The stopping time `T ∈ Fin n ∪ {∞}` (encoded as `Option (Fin n)`) of an online rule. -/
public def OnlineStoppingRule.stoppingTime {n : ℕ} (rule : OnlineStoppingRule n)
    (s : SignalProfile (Fin n)) : Option (Fin n) :=
  firstIndex fun t ↦ rule.stop t s

/-- Characterization of `rule.stoppingTime s = some t`. -/
public theorem OnlineStoppingRule.stoppingTime_eq_some_iff {n : ℕ} (rule : OnlineStoppingRule n)
    {s : SignalProfile (Fin n)} {t : Fin n} :
    rule.stoppingTime s = some t ↔ rule.stop t s = true ∧ ∀ j < t, rule.stop j s = false :=
  firstIndex_eq_some_iff

/-- Characterization of `rule.stoppingTime s = none`. -/
public theorem OnlineStoppingRule.stoppingTime_eq_none_iff {n : ℕ} (rule : OnlineStoppingRule n)
    {s : SignalProfile (Fin n)} :
    rule.stoppingTime s = none ↔ ∀ t : Fin n, rule.stop t s = false :=
  firstIndex_eq_none_iff

/-- Whether `rule` stops at time `t` depends only on the prefix `s_{[t]}`. -/
public theorem OnlineStoppingRule.stoppingTime_eq_some_congr {n : ℕ} (rule : OnlineStoppingRule n)
    {t : Fin n} {s s' : SignalProfile (Fin n)} (h : ∀ j ≤ t, s j = s' j) :
    (rule.stoppingTime s = some t) ↔ (rule.stoppingTime s' = some t) := by
  simp only [OnlineStoppingRule.stoppingTime, firstIndex_eq_some_iff]
  have h1 : rule.stop t s = rule.stop t s' := rule.dependsOnPrefix t s s' h
  have h2 : ∀ j < t, rule.stop j s = rule.stop j s' := fun j hj ↦
    rule.dependsOnPrefix j s s' fun k hk ↦ h k (hk.trans hj.le)
  constructor <;> rintro ⟨ht, hlt⟩ <;> refine ⟨by simpa [h1] using ht, fun j hj ↦ ?_⟩
  · rw [← h2 j hj]; exact hlt j hj
  · rw [h2 j hj]; exact hlt j hj

/-- Convert an `OnlineStoppingRule` into an `OnlineAllocation`. -/
public def OnlineStoppingRule.toOnlineAllocation {n : ℕ} (rule : OnlineStoppingRule n) :
    OnlineAllocation n where
  alloc s i := decide (rule.stoppingTime s = some i)
  dependsOnPrefix i s s' h := by
    simp only [decide_eq_decide]
    exact rule.stoppingTime_eq_some_congr h
  atMostOne s i j hi hj := by
    simp only [decide_eq_true_eq] at hi hj
    exact Option.some.inj (hi.symm.trans hj)

/-- Characterization of winning under `rule.toOnlineAllocation`. -/
public theorem OnlineStoppingRule.toOnlineAllocation_alloc_eq_true_iff {n : ℕ}
    (rule : OnlineStoppingRule n) (s : SignalProfile (Fin n)) (i : Fin n) :
    rule.toOnlineAllocation.alloc s i = true ↔ rule.stoppingTime s = some i := by
  simp [OnlineStoppingRule.toOnlineAllocation]

/-- Realized welfare of an online stopping rule on signal profile `s` in mode `mode`. -/
public def OnlineStoppingRule.welfare {n : ℕ} (rule : OnlineStoppingRule n) (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) : ℝ≥0 :=
  match rule.stoppingTime s with
  | none => 0
  | some t => effectiveVal mode v t s

/-- Realized welfare when the rule does not stop is `0`. -/
public theorem OnlineStoppingRule.welfare_of_stoppingTime_eq_none {n : ℕ}
    (rule : OnlineStoppingRule n) (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    {s : SignalProfile (Fin n)} (h : rule.stoppingTime s = none) :
    rule.welfare mode v s = 0 := by
  simp [OnlineStoppingRule.welfare, h]

/-- Realized welfare when the rule stops at `t` equals `effectiveVal mode v t s`. -/
public theorem OnlineStoppingRule.welfare_of_stoppingTime_eq_some {n : ℕ}
    (rule : OnlineStoppingRule n) (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    {s : SignalProfile (Fin n)} {t : Fin n} (h : rule.stoppingTime s = some t) :
    rule.welfare mode v s = effectiveVal mode v t s := by
  simp [OnlineStoppingRule.welfare, h]

/-- Realized myopic welfare is always bounded by `maxMyopicVal`. -/
public theorem OnlineStoppingRule.welfare_le_maxMyopicVal {n : ℕ} (rule : OnlineStoppingRule n)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    rule.welfare .myopic v s ≤ maxMyopicVal v s := by
  unfold OnlineStoppingRule.welfare
  cases rule.stoppingTime s with
  | none => exact zero_le
  | some t =>
    exact Finset.le_sup (f := fun i ↦ v i (restrictPrefix s i)) (Finset.mem_univ t)

/-- Welfare written as a finite sum over indicator events `T = t`. -/
public theorem OnlineStoppingRule.welfare_eq_sum {n : ℕ} (rule : OnlineStoppingRule n)
    (mode : AgentMode) (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    (rule.welfare mode v s : ℝ) =
      ∑ t : Fin n, if rule.stoppingTime s = some t then (effectiveVal mode v t s : ℝ) else 0 := by
  unfold OnlineStoppingRule.welfare
  cases h : rule.stoppingTime s with
  | none => simp
  | some t₀ =>
    rw [Finset.sum_eq_single t₀]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_univ t₀) hmem

/-- Expected welfare of a deterministic online stopping rule under independent priors `μ`. -/
public noncomputable def OnlineStoppingRule.expectedWelfare {n : ℕ} (rule : OnlineStoppingRule n)
    (μ : Fin n → Measure ℝ≥0) (mode : AgentMode) (v : Fin n → Valuation (Fin n)) : ℝ :=
  ∫ s, (rule.welfare mode v s : ℝ) ∂(Measure.pi μ)

/-- Integral formula for `OnlineStoppingRule.expectedWelfare`. -/
public theorem OnlineStoppingRule.expectedWelfare_eq {n : ℕ} (rule : OnlineStoppingRule n)
    (μ : Fin n → Measure ℝ≥0) (mode : AgentMode) (v : Fin n → Valuation (Fin n)) :
    rule.expectedWelfare μ mode v = ∫ s, (rule.welfare mode v s : ℝ) ∂(Measure.pi μ) := by
  rfl

/-- Expected optimal benchmark (`maxMyopicVal` or `maxFarsightedVal`) under `Measure.pi μ`. -/
public noncomputable def expectedOpt {n : ℕ} (μ : Fin n → Measure ℝ≥0) (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) : ℝ :=
  match mode with
  | .myopic => ∫ s, (maxMyopicVal v s : ℝ) ∂(Measure.pi μ)
  | .farsighted => ∫ s, (maxFarsightedVal v s : ℝ) ∂(Measure.pi μ)

/-- Integral formula for `expectedOpt` in myopic mode. -/
public theorem expectedOpt_myopic {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) :
    expectedOpt μ .myopic v = ∫ s, (maxMyopicVal v s : ℝ) ∂(Measure.pi μ) := by
  rfl

/-- Integral formula for `expectedOpt` in farsighted mode. -/
public theorem expectedOpt_farsighted {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) :
    expectedOpt μ .farsighted v = ∫ s, (maxFarsightedVal v s : ℝ) ∂(Measure.pi μ) := by
  rfl

/-- A randomized online stopping rule represented as a probability space `(Ω, ν)` indexing
deterministic online stopping rules (`main.tex:275`). -/
public structure RandomizedStoppingRule (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Probability distribution over deterministic stopping rules. -/
  law : Measure Ω
  /-- `law` is a probability measure. -/
  isProb : IsProbabilityMeasure law
  /-- Deterministic online stopping rule selected for each realization `ω : Ω`. -/
  rule : Ω → OnlineStoppingRule n

/-- Expected welfare of a randomized online stopping rule. -/
public noncomputable def RandomizedStoppingRule.expectedWelfare {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (R : RandomizedStoppingRule n Ω) (μ : Fin n → Measure ℝ≥0)
    (mode : AgentMode) (v : Fin n → Valuation (Fin n)) : ℝ :=
  ∫ ω, (R.rule ω).expectedWelfare μ mode v ∂R.law

/-- Yao's averaging lemma: if every deterministic online stopping rule obtains expected welfare at
most `B`, then every randomized online stopping rule also obtains expected welfare at most `B`. -/
public theorem RandomizedStoppingRule.expectedWelfare_le_of_det {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (R : RandomizedStoppingRule n Ω) (μ : Fin n → Measure ℝ≥0)
    (mode : AgentMode) (v : Fin n → Valuation (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hdet : ∀ r : OnlineStoppingRule n, r.expectedWelfare μ mode v ≤ B) :
    R.expectedWelfare μ mode v ≤ B := by
  have : IsProbabilityMeasure R.law := R.isProb
  unfold RandomizedStoppingRule.expectedWelfare
  by_cases hint : Integrable (fun ω ↦ (R.rule ω).expectedWelfare μ mode v) R.law
  · calc ∫ ω, (R.rule ω).expectedWelfare μ mode v ∂R.law
        ≤ ∫ _ω, B ∂R.law :=
          integral_mono hint (integrable_const B) fun ω ↦ hdet (R.rule ω)
      _ = B := by simp
  · rw [integral_undef hint]
    exact hB

/-- Product-measure factorization: under `Measure.pi μ`, if `f` depends only on coordinates
satisfying `p` and `g` depends only on coordinates violating `p`, then
`∫ f * g = (∫ f) * (∫ g)`. -/
public theorem integral_mul_of_disjoint_coords {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (μ i)] (p : Fin n → Prop)
    (f g : SignalProfile (Fin n) → ℝ)
    (hf : ∀ s s', (∀ i, p i → s i = s' i) → f s = f s')
    (hg : ∀ s s', (∀ i, ¬ p i → s i = s' i) → g s = g s') :
    ∫ s, f s * g s ∂(Measure.pi μ) =
      (∫ s, f s ∂(Measure.pi μ)) * (∫ s, g s ∂(Measure.pi μ)) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ≥0) p
  let μ₁ : Measure ({i : Fin n // p i} → ℝ≥0) := Measure.pi (fun i : {i : Fin n // p i} ↦ μ i.1)
  let μ₂ : Measure ({i : Fin n // ¬ p i} → ℝ≥0) := Measure.pi (fun i : {i : Fin n // ¬ p i} ↦ μ i.1)
  have hmp : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd (μ := μ) p
  let f₁ : ({i : Fin n // p i} → ℝ≥0) → ℝ := fun x ↦ f (e.symm (x, 0))
  let g₂ : ({i : Fin n // ¬ p i} → ℝ≥0) → ℝ := fun y ↦ g (e.symm (0, y))
  have hf_eq : ∀ s, f s = f₁ (e s).1 := fun s ↦ by
    refine hf s (e.symm ((e s).1, 0)) fun i hi ↦ ?_
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hg_eq : ∀ s, g s = g₂ (e s).2 := fun s ↦ by
    refine hg s (e.symm (0, (e s).2)) fun i hi ↦ ?_
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hfg : ∫ s, f s * g s ∂(Measure.pi μ) = (∫ x, f₁ x ∂μ₁) * (∫ y, g₂ y ∂μ₂) := by
    calc ∫ s, f s * g s ∂(Measure.pi μ)
        = ∫ s, (fun z : ({i : Fin n // p i} → ℝ≥0) × ({i : Fin n // ¬ p i} → ℝ≥0) ↦
            f₁ z.1 * g₂ z.2) (e s) ∂(Measure.pi μ) := by
          congr 1; ext s; rw [hf_eq s, hg_eq s]
      _ = ∫ z, f₁ z.1 * g₂ z.2 ∂(μ₁.prod μ₂) :=
          hmp.integral_comp' (g := fun z ↦ f₁ z.1 * g₂ z.2)
      _ = (∫ x, f₁ x ∂μ₁) * (∫ y, g₂ y ∂μ₂) := integral_prod_mul f₁ g₂
  have hf_int : ∫ s, f s ∂(Measure.pi μ) = ∫ x, f₁ x ∂μ₁ := by
    calc ∫ s, f s ∂(Measure.pi μ)
        = ∫ s, (fun z : ({i : Fin n // p i} → ℝ≥0) × ({i : Fin n // ¬ p i} → ℝ≥0) ↦
            f₁ z.1 * (1 : ℝ)) (e s) ∂(Measure.pi μ) := by
          congr 1; ext s; simp [hf_eq s]
      _ = ∫ z, f₁ z.1 * (1 : ℝ) ∂(μ₁.prod μ₂) :=
          hmp.integral_comp' (g := fun z ↦ f₁ z.1 * (1 : ℝ))
      _ = (∫ x, f₁ x ∂μ₁) * (∫ _y, (1 : ℝ) ∂μ₂) := integral_prod_mul f₁ (fun _ ↦ (1 : ℝ))
      _ = ∫ x, f₁ x ∂μ₁ := by simp
  have hg_int : ∫ s, g s ∂(Measure.pi μ) = ∫ y, g₂ y ∂μ₂ := by
    calc ∫ s, g s ∂(Measure.pi μ)
        = ∫ s, (fun z : ({i : Fin n // p i} → ℝ≥0) × ({i : Fin n // ¬ p i} → ℝ≥0) ↦
            (1 : ℝ) * g₂ z.2) (e s) ∂(Measure.pi μ) := by
          congr 1; ext s; simp [hg_eq s]
      _ = ∫ z, (1 : ℝ) * g₂ z.2 ∂(μ₁.prod μ₂) :=
          hmp.integral_comp' (g := fun z ↦ (1 : ℝ) * g₂ z.2)
      _ = (∫ _x, (1 : ℝ) ∂μ₁) * (∫ y, g₂ y ∂μ₂) := integral_prod_mul (fun _ ↦ (1 : ℝ)) g₂
      _ = ∫ y, g₂ y ∂μ₂ := by simp
  rw [hfg, hf_int, hg_int]

/-- Helper: finite supremum of measurable `ℝ≥0`-valued functions is measurable. -/
private theorem measurable_finset_sup_nnreal {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → α → ℝ≥0) (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable fun x ↦ S.sup (fun i ↦ f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Theorem 1: Impossibility for farsighted agents in the prophet model -/

/-- The uniform distribution on `[0, 1]` pushed forward to `ℝ≥0` via `Real.toNNReal`. -/
public noncomputable def uniformUnitNNReal : Measure ℝ≥0 :=
  Measure.map Real.toNNReal (volume.restrict (Set.Icc (0 : ℝ) 1))

private theorem isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- `uniformUnitNNReal` is a probability measure on `ℝ≥0`. -/
public theorem isProbabilityMeasure_uniformUnitNNReal :
    IsProbabilityMeasure uniformUnitNNReal := by
  have := isProbabilityMeasure_volume_Icc_zero_one
  constructor
  rw [uniformUnitNNReal, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Prior distributions for Theorem 1 (`main.tex:268`): `s_i = 0` deterministically for `i < n - 1`
and `s_{n - 1} ~ Uniform[0, 1]`. -/
public noncomputable def farsightedHardDist (m : ℕ) : Fin (m + 1) → Measure ℝ≥0 :=
  fun i ↦ if i = Fin.last m then uniformUnitNNReal else Measure.dirac 0

/-- Each marginal in `farsightedHardDist` is a probability measure. -/
public theorem isProbabilityMeasure_farsightedHardDist (m : ℕ) (i : Fin (m + 1)) :
    IsProbabilityMeasure (farsightedHardDist m i) := by
  unfold farsightedHardDist
  split_ifs
  · exact isProbabilityMeasure_uniformUnitNNReal
  · infer_instance

/-- Valuations for Theorem 1 (`main.tex:268`): for agent `i ∈ {0, ..., m}` (corresponding to
1-indexed `i + 1 ∈ {1, ..., n}`), `v_i(s) = 2^(i+1) · 1[s_n ≥ 1 - 1 / 2^(i+1)]`. -/
public noncomputable def farsightedHardVal (m : ℕ) (i : Fin (m + 1)) : Valuation (Fin (m + 1)) :=
  fun s ↦
    if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ (s (Fin.last m) : ℝ) then
      (2 : ℝ≥0) ^ (i.val + 1)
    else
      0

/-- Each valuation in `farsightedHardVal` is monotone. -/
public theorem farsightedHardVal_mono (m : ℕ) (i : Fin (m + 1)) :
    Monotone (farsightedHardVal m i) := by
  intro s s' hss'
  unfold farsightedHardVal
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 (h1.trans (NNReal.coe_le_coe.mpr (hss' (Fin.last m))))
  · exact zero_le
  · exact le_rfl

/-- Each valuation in `farsightedHardVal` is submodular over signals (hence also subadditive). -/
public theorem farsightedHardVal_isSubmodular (m : ℕ) (i : Fin (m + 1)) :
    IsSubmodular (farsightedHardVal m i) := by
  intro j s s' _
  by_cases hj : j = Fin.last m
  · subst hj
    simp [farsightedHardVal]
  · simp [farsightedHardVal, Ne.symm hj]

/-- Each valuation in `farsightedHardVal` is subadditive over signals. -/
public theorem farsightedHardVal_isSubadditive (m : ℕ) (i : Fin (m + 1)) :
    IsSubadditive (farsightedHardVal m i) :=
  (farsightedHardVal_isSubmodular m i).isSubadditive

/-- Indicator integral over `[0, 1]`: for `0 ≤ a ≤ 1`,
`∫ r in Icc 0 1, (if a ≤ r then c else 0) = c * (1 - a)`. -/
private theorem setIntegral_ite_le_Icc {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ r in Set.Icc (0 : ℝ) 1, (if a ≤ r then c else 0) = c * (1 - a) := by
  have heq : (fun r : ℝ ↦ if a ≤ r then c else 0) = (Set.Ici a).indicator (fun _ ↦ c) := by
    ext r; simp [Set.indicator]
  rw [heq, setIntegral_indicator measurableSet_Ici]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici a = Set.Icc a 1 := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨ha0.trans h1, h2⟩, h1⟩
  rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha1), mul_comm]

/-- Expected value of each `farsightedHardVal m i` under `uniformUnitNNReal` is `1`
(`main.tex:274`). -/
private theorem integral_farsightedHardVal_oneD (m : ℕ) (i : Fin (m + 1)) :
    ∫ x, (if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ (x : ℝ) then
      ((2 : ℝ) ^ (i.val + 1)) else 0) ∂uniformUnitNNReal = 1 := by
  have := isProbabilityMeasure_volume_Icc_zero_one
  let a : ℝ := 1 - 1 / (2 : ℝ) ^ (i.val + 1)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (i.val + 1) := by positivity
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i.val + 1) := one_le_pow₀ (by norm_num)
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    rw [sub_nonneg, div_le_one h2pos]
    exact h2ge1
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) h2pos.le]
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ≥0 ↦ if a ≤ (x : ℝ) then (2 : ℝ) ^ (i.val + 1) else 0) uniformUnitNNReal := by
    have hs : MeasurableSet {x : ℝ≥0 | a ≤ (x : ℝ)} :=
      measurableSet_le measurable_const NNReal.continuous_coe.measurable
    exact (measurable_const.ite hs measurable_const).aestronglyMeasurable
  rw [uniformUnitNNReal, integral_map measurable_real_toNNReal.aemeasurable hmeas]
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ if a ≤ ((r.toNNReal : ℝ≥0) : ℝ) then (2 : ℝ) ^ (i.val + 1) else 0)
      (fun r : ℝ ↦ if a ≤ r then (2 : ℝ) ^ (i.val + 1) else 0) (Set.Icc 0 1) := by
    intro r hr
    simp [Real.coe_toNNReal r hr.1]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_ite_le_Icc ha0 ha1]
  dsimp only [a]
  field_simp
  ring

/-- 1D expectation of the maximum of the first `k + 1` valuations in Theorem 1 equals
`(k + 2) / 2` (`main.tex:270`). -/
private theorem integral_farsightedHardMax_oneD (k : ℕ) :
    ∫ r in Set.Icc (0 : ℝ) 1,
      ((Finset.univ.sup fun i : Fin (k + 1) ↦
        if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ r then (2 : ℝ≥0) ^ (i.val + 1) else 0 : ℝ≥0) :
        ℝ) = ((k + 1 : ℕ) + 1 : ℝ) / 2 := by
  induction k with
  | zero =>
    have hfun : ∀ r : ℝ,
        ((Finset.univ.sup fun i : Fin 1 ↦
          if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ r then (2 : ℝ≥0) ^ (i.val + 1) else 0 : ℝ≥0) :
          ℝ) = if (1 - (1 : ℝ) / 2) ≤ r then 2 else 0 := by
      intro r
      rw [Finset.univ_unique, Finset.sup_singleton]
      have h0 : (default : Fin 1).val = 0 := rfl
      rw [h0]
      norm_num
      split_ifs <;> norm_num
    simp_rw [hfun]
    rw [setIntegral_ite_le_Icc (by norm_num) (by norm_num)]
    norm_num
  | succ k ih =>
    let g : (m : ℕ) → ℝ → ℝ≥0 := fun m r ↦
      Finset.univ.sup fun i : Fin (m + 1) ↦
        if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ r then (2 : ℝ≥0) ^ (i.val + 1) else 0
    have hstep : ∀ r : ℝ, (g (k + 1) r : ℝ) = (g k r : ℝ) +
        if (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2)) ≤ r then (2 : ℝ) ^ (k + 1) else 0 := by
      intro r
      have huniv : (Finset.univ : Finset (Fin (k + 2))) =
          insert (Fin.last (k + 1)) (Finset.univ.image Fin.castSucc) := by
        ext i
        cases i using Fin.lastCases <;> simp
      have hsup : g (k + 1) r =
          g k r ⊔ (if (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2)) ≤ r then (2 : ℝ≥0) ^ (k + 2) else 0) := by
        dsimp only [g]
        rw [huniv, Finset.sup_insert, sup_comm]
        congr 1
        rw [Finset.sup_image]
        rfl
      rw [hsup]
      by_cases hr : 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ r
      · have hprev_le : 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ r := by
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hdiv : (1 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ 1 / (2 : ℝ) ^ (k + 1) :=
            one_div_le_one_div_of_le (by positivity) hpow
          linarith
        have hgk_eq : g k r = (2 : ℝ≥0) ^ (k + 1) := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup_le fun i _ ↦ ?_
            split_ifs
            · exact pow_le_pow_right₀ (by norm_num) (by omega)
            · exact zero_le
          · have hlast := Finset.le_sup (f := fun i : Fin (k + 1) ↦
              if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ r then (2 : ℝ≥0) ^ (i.val + 1) else 0)
              (Finset.mem_univ (Fin.last k))
            dsimp only [Fin.val_last] at hlast
            simp only [hprev_le, ↓reduceIte] at hlast
            exact hlast
        have hpow_le : (2 : ℝ≥0) ^ (k + 1) ≤ (2 : ℝ≥0) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [hr, ↓reduceIte, hgk_eq, sup_eq_right.mpr hpow_le]
        push_cast
        ring
      · simp only [hr, ↓reduceIte, add_zero]
        have : g k r ⊔ 0 = g k r := sup_eq_left.mpr zero_le
        rw [this]
    have hg_int : IntegrableOn (fun r : ℝ ↦ (g k r : ℝ)) (Set.Icc 0 1) volume := by
      have hmeas : Measurable (fun r : ℝ ↦ (g k r : ℝ)) := by
        refine NNReal.continuous_coe.measurable.comp ?_
        refine measurable_finset_sup_nnreal Finset.univ _ fun i _ ↦ ?_
        exact measurable_const.ite
          (measurableSet_le measurable_const measurable_id) measurable_const
      refine Integrable.mono' (integrableOn_const (C := (2 : ℝ) ^ (k + 1)) (by simp))
        hmeas.aestronglyMeasurable ?_
      refine ae_of_all _ fun r ↦ ?_
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      have hle : g k r ≤ (2 : ℝ≥0) ^ (k + 1) := Finset.sup_le fun i _ ↦ by
        split_ifs
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
        · exact zero_le
      exact_mod_cast hle
    have hterm_int : IntegrableOn
        (fun r : ℝ ↦ if (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2)) ≤ r then (2 : ℝ) ^ (k + 1) else 0)
        (Set.Icc 0 1) volume := by
      have hmeas : Measurable
          (fun r : ℝ ↦ if (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2)) ≤ r then (2 : ℝ) ^ (k + 1) else 0) :=
        measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
      refine Integrable.mono' (integrableOn_const (C := (2 : ℝ) ^ (k + 1)) (by simp))
        hmeas.aestronglyMeasurable ?_
      refine ae_of_all _ fun r ↦ ?_
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
      · simp only [norm_zero]; positivity
    change ∫ r in Set.Icc (0 : ℝ) 1, (g (k + 1) r : ℝ) = _
    simp_rw [hstep]
    rw [integral_add hg_int hterm_int, ih]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
    have ha0 : 0 ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2) := by
      rw [sub_nonneg, div_le_one h2pos]; exact h2ge1
    have ha1 : 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ 1 := by
      linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) h2pos.le]
    rw [setIntegral_ite_le_Icc ha0 ha1]
    have hcalc : (2 : ℝ) ^ (k + 1) * (1 - (1 - 1 / (2 : ℝ) ^ (k + 2))) = 1 / 2 := by
      rw [show (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) by ring]
      field_simp
      ring
    rw [hcalc]
    push_cast
    ring

/-- Expected farsighted optimum of Theorem 1 equals `(n + 1) / 2` (with `n = m + 1`,
`main.tex:270`). -/
public theorem farsightedHard_expectedOpt (m : ℕ) :
    expectedOpt (farsightedHardDist m) .farsighted (farsightedHardVal m) =
      ((m + 1 : ℕ) + 1 : ℝ) / 2 := by
  have : ∀ i, IsProbabilityMeasure (farsightedHardDist m i) :=
    isProbabilityMeasure_farsightedHardDist m
  have := isProbabilityMeasure_volume_Icc_zero_one
  change ∫ s, (maxFarsightedVal (farsightedHardVal m) s : ℝ)
      ∂(Measure.pi (farsightedHardDist m)) = _
  let F : ℝ≥0 → ℝ := fun x ↦
    ((Finset.univ.sup fun i : Fin (m + 1) ↦
      if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ (x : ℝ) then (2 : ℝ≥0) ^ (i.val + 1) else 0 :
      ℝ≥0) : ℝ)
  have hmp : MeasurePreserving (Function.eval (Fin.last m)) (Measure.pi (farsightedHardDist m))
      uniformUnitNNReal := by
    simpa [farsightedHardDist] using
      measurePreserving_eval (μ := farsightedHardDist m) (Fin.last m)
  have hFmeas : Measurable F := by
    refine NNReal.continuous_coe.measurable.comp ?_
    refine measurable_finset_sup_nnreal Finset.univ _ fun i _ ↦ ?_
    exact measurable_const.ite (measurableSet_le measurable_const NNReal.continuous_coe.measurable)
      measurable_const
  have heval_int : ∫ s, F (s (Fin.last m)) ∂(Measure.pi (farsightedHardDist m)) =
      ∫ x, F x ∂uniformUnitNNReal := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply (Fin.last m)).aemeasurable
      (by rw [hmp.map_eq]; exact hFmeas.aestronglyMeasurable)]
  change ∫ s, F (s (Fin.last m)) ∂(Measure.pi (farsightedHardDist m)) = _
  rw [heval_int]
  rw [uniformUnitNNReal, integral_map measurable_real_toNNReal.aemeasurable
    hFmeas.aestronglyMeasurable]
  have hcongr : Set.EqOn (fun r : ℝ ↦ F r.toNNReal)
      (fun r : ℝ ↦ ((Finset.univ.sup fun i : Fin (m + 1) ↦
        if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ r then (2 : ℝ≥0) ^ (i.val + 1) else 0 : ℝ≥0) :
        ℝ)) (Set.Icc 0 1) := by
    intro r hr
    simp [F, Real.coe_toNNReal r hr.1]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  exact integral_farsightedHardMax_oneD m

/-- Almost everywhere under `Measure.pi (farsightedHardDist m)`, all signals `i < Fin.last m`
are equal to `0`. -/
private theorem ae_farsightedHardDist_zero_prefix (m : ℕ) :
    ∀ᵐ s ∂(Measure.pi (farsightedHardDist m)), ∀ i : Fin (m + 1), i ≠ Fin.last m → s i = 0 := by
  have : ∀ i, IsProbabilityMeasure (farsightedHardDist m i) :=
    isProbabilityMeasure_farsightedHardDist m
  rw [ae_all_iff]
  intro i
  by_cases hi : i = Fin.last m
  · exact ae_of_all _ fun _ h ↦ absurd hi h
  · have hmp : MeasurePreserving (Function.eval i) (Measure.pi (farsightedHardDist m))
        (Measure.dirac 0) := by
      simpa [farsightedHardDist, hi] using
        measurePreserving_eval (μ := farsightedHardDist m) i
    have hnull : (Measure.pi (farsightedHardDist m)) {s | s i ≠ 0} = 0 := by
      have hpre : {s : SignalProfile (Fin (m + 1)) | s i ≠ 0} =
          Function.eval i ⁻¹' ({0}ᶜ : Set ℝ≥0) := rfl
      rw [hpre, hmp.measure_preimage (measurableSet_singleton 0).compl.nullMeasurableSet]
      simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs _
    simpa using hs

/-- Every deterministic online stopping rule achieves expected farsighted welfare at most `1` on
the Theorem 1 instance (`main.tex:274`). -/
public theorem farsightedHard_expectedAlg_le_one (m : ℕ) (rule : OnlineStoppingRule (m + 1)) :
    rule.expectedWelfare (farsightedHardDist m) .farsighted (farsightedHardVal m) ≤ 1 := by
  have : ∀ i, IsProbabilityMeasure (farsightedHardDist m i) :=
    isProbabilityMeasure_farsightedHardDist m
  have heval_i : ∀ i : Fin (m + 1),
      ∫ s, (farsightedHardVal m i s : ℝ) ∂(Measure.pi (farsightedHardDist m)) = 1 := by
    intro i
    have hmp : MeasurePreserving (Function.eval (Fin.last m)) (Measure.pi (farsightedHardDist m))
        uniformUnitNNReal := by
      simpa [farsightedHardDist] using
        measurePreserving_eval (μ := farsightedHardDist m) (Fin.last m)
    let f : ℝ≥0 → ℝ := fun x ↦
      if (1 - (1 : ℝ) / (2 : ℝ) ^ (i.val + 1)) ≤ (x : ℝ) then (2 : ℝ) ^ (i.val + 1) else 0
    have hf_meas : Measurable f :=
      measurable_const.ite (measurableSet_le measurable_const NNReal.continuous_coe.measurable)
        measurable_const
    have hcomp : (fun s : SignalProfile (Fin (m + 1)) ↦ (farsightedHardVal m i s : ℝ)) =
        fun s ↦ f (s (Fin.last m)) := by
      ext s
      simp only [farsightedHardVal, f]
      split_ifs <;> simp
    rw [hcomp]
    have hmap : ∫ s, f (s (Fin.last m)) ∂(Measure.pi (farsightedHardDist m)) =
        ∫ x, f x ∂uniformUnitNNReal := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply (Fin.last m)).aemeasurable
        (by rw [hmp.map_eq]; exact hf_meas.aestronglyMeasurable)]
    rw [hmap]
    exact integral_farsightedHardVal_oneD m i
  have hint_last : Integrable
      (fun s : SignalProfile (Fin (m + 1)) ↦ (farsightedHardVal m (Fin.last m) s : ℝ))
      (Measure.pi (farsightedHardDist m)) := by
    have hmeas : Measurable
        (fun s : SignalProfile (Fin (m + 1)) ↦ (farsightedHardVal m (Fin.last m) s : ℝ)) := by
      have hs : MeasurableSet {s : SignalProfile (Fin (m + 1)) |
          1 - (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (s (Fin.last m) : ℝ)} :=
        measurableSet_le measurable_const
          (NNReal.continuous_coe.measurable.comp (measurable_pi_apply (Fin.last m)))
      have heq : (fun s : SignalProfile (Fin (m + 1)) ↦ (farsightedHardVal m (Fin.last m) s : ℝ)) =
          fun s ↦ if 1 - (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (s (Fin.last m) : ℝ) then
            (2 : ℝ) ^ (m + 1) else 0 := by
        ext s
        simp only [farsightedHardVal, Fin.val_last]
        split_ifs <;> simp
      rw [heq]
      exact measurable_const.ite hs measurable_const
    refine Integrable.mono' (integrable_const ((2 : ℝ) ^ (m + 1))) hmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    simp only [farsightedHardVal, Fin.val_last]
    split_ifs <;> norm_num
  unfold OnlineStoppingRule.expectedWelfare
  by_cases hpre : ∃ t : Fin (m + 1), t ≠ Fin.last m ∧ rule.stop t 0 = true
  · let S : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ t ≠ Fin.last m ∧ rule.stop t 0 = true
    have hSne : S.Nonempty := by
      rcases hpre with ⟨t, ht1, ht2⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, ht2⟩⟩
    let t₀ := S.min' hSne
    have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hSne
    rw [Finset.mem_filter] at ht₀_mem
    have hae : (fun s ↦ (rule.welfare .farsighted (farsightedHardVal m) s : ℝ)) =ᵐ[
        Measure.pi (farsightedHardDist m)] fun s ↦ (farsightedHardVal m t₀ s : ℝ) := by
      filter_upwards [ae_farsightedHardDist_zero_prefix m] with s hs
      have hstop : rule.stoppingTime s = some t₀ := by
        rw [OnlineStoppingRule.stoppingTime, firstIndex_eq_some_iff]
        have hagree : ∀ j ≤ t₀, s j = (0 : SignalProfile (Fin (m + 1))) j := by
          intro j hj
          have hne : j ≠ Fin.last m := by
            intro hjeq
            have := Fin.le_last t₀
            exact ht₀_mem.2.1 (le_antisymm this (hjeq ▸ hj))
          exact hs j hne
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rw [rule.dependsOnPrefix t₀ s 0 hagree]
          exact ht₀_mem.2.2
        · have hjne : j ≠ Fin.last m := ne_of_lt (hj.trans_le (Fin.le_last t₀))
          rw [rule.dependsOnPrefix j s 0 fun k hk ↦ hagree k (hk.trans hj.le)]
          by_contra hnot
          have htrue : rule.stop j 0 = true := by cases hp : rule.stop j 0 <;> simp_all
          have hle := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne, htrue⟩)
          exact not_lt.mpr hle hj
      simp [OnlineStoppingRule.welfare, hstop]
    rw [integral_congr_ae hae, heval_i t₀]
  · push Not at hpre
    by_cases hint : Integrable
        (fun s ↦ (rule.welfare .farsighted (farsightedHardVal m) s : ℝ))
        (Measure.pi (farsightedHardDist m))
    · have hae : ∀ᵐ s ∂(Measure.pi (farsightedHardDist m)),
          (rule.welfare .farsighted (farsightedHardVal m) s : ℝ) ≤
            (farsightedHardVal m (Fin.last m) s : ℝ) := by
        filter_upwards [ae_farsightedHardDist_zero_prefix m] with s hs
        unfold OnlineStoppingRule.welfare
        cases hst : rule.stoppingTime s with
        | none => simp
        | some t =>
          by_cases ht : t = Fin.last m
          · subst ht; simp
          · exfalso
            rw [OnlineStoppingRule.stoppingTime, firstIndex_eq_some_iff] at hst
            have hagree : ∀ j ≤ t, s j = (0 : SignalProfile (Fin (m + 1))) j := fun j hj ↦
              hs j fun hjeq ↦ ht (le_antisymm (Fin.le_last t) (hjeq ▸ hj))
            rw [rule.dependsOnPrefix t s 0 hagree] at hst
            exact hpre t ht hst.1
      calc ∫ s, (rule.welfare .farsighted (farsightedHardVal m) s : ℝ)
            ∂(Measure.pi (farsightedHardDist m))
          ≤ ∫ s, (farsightedHardVal m (Fin.last m) s : ℝ)
            ∂(Measure.pi (farsightedHardDist m)) := integral_mono_ae hint hint_last hae
        _ = 1 := heval_i (Fin.last m)
    · rw [integral_undef hint]
      norm_num

/-- **Theorem 1 (`thm:prophet_farsighted_hard`, `main.tex:264-276`, deterministic rules)**:
in the prophet setting with `n = m + 1` farsighted agents (even with monotone, subadditive,
submodular valuations), there exists an instance where every deterministic online stopping rule
has competitive ratio at least `(n + 1) / 2`. -/
public theorem prophet_farsighted_hardness (m : ℕ) (rule : OnlineStoppingRule (m + 1)) :
    (((m + 1 : ℕ) + 1 : ℝ) / 2) *
        rule.expectedWelfare (farsightedHardDist m) .farsighted (farsightedHardVal m) ≤
      expectedOpt (farsightedHardDist m) .farsighted (farsightedHardVal m) := by
  rw [farsightedHard_expectedOpt]
  have h1 := farsightedHard_expectedAlg_le_one m rule
  have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) / 2 := by positivity
  nlinarith

/-- **Theorem 1 (`thm:prophet_farsighted_hard`, `main.tex:264-276`, randomized rules via Yao's
Lemma)**: every randomized online stopping rule has competitive ratio at least `(n + 1) / 2` on the
Theorem 1 instance. -/
public theorem prophet_farsighted_hardness_randomized {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (R : RandomizedStoppingRule (m + 1) Ω) :
    (((m + 1 : ℕ) + 1 : ℝ) / 2) *
        R.expectedWelfare (farsightedHardDist m) .farsighted (farsightedHardVal m) ≤
      expectedOpt (farsightedHardDist m) .farsighted (farsightedHardVal m) := by
  rw [farsightedHard_expectedOpt]
  have h1 := R.expectedWelfare_le_of_det (farsightedHardDist m) .farsighted (farsightedHardVal m)
    (by norm_num) (farsightedHard_expectedAlg_le_one m)
  have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) / 2 := by positivity
  nlinarith

/-! ### Proposition 1: Impossibility for myopic agents with general valuations -/

/-- The uniform distribution on `{0, 2} ⊆ ℝ≥0`. -/
public noncomputable def uniformZeroTwo : Measure ℝ≥0 :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- `uniformZeroTwo` is a probability measure on `ℝ≥0`. -/
public theorem isProbabilityMeasure_uniformZeroTwo : IsProbabilityMeasure uniformZeroTwo := by
  constructor
  simp only [uniformZeroTwo, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

/-- Integrating any function against `uniformZeroTwo` averages its values at `0` and `2`. -/
private theorem integral_uniformZeroTwo (f : ℝ≥0 → ℝ) :
    ∫ x, f x ∂uniformZeroTwo = (f 0 + f 2) / 2 := by
  have h0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ≥0)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [uniformZeroTwo, integral_add_measure h0 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  simp only [smul_eq_mul]
  ring

/-- Prior distributions for Proposition 1 (`main.tex:290`): i.i.d. `Uniform{0, 2}`. -/
public noncomputable def myopicHardDist (n : ℕ) : Fin n → Measure ℝ≥0 :=
  fun _ ↦ uniformZeroTwo

/-- Each marginal in `myopicHardDist` is a probability measure. -/
public theorem isProbabilityMeasure_myopicHardDist (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (myopicHardDist n i) :=
  isProbabilityMeasure_uniformZeroTwo

/-- Valuations for Proposition 1 (`main.tex:290`): `v_i(s) = ∏_{j ≤ i} s_j`. -/
public def myopicHardVal (n : ℕ) (i : Fin n) : Valuation (Fin n) :=
  fun s ↦ ∏ j ∈ Finset.Iic i, s j

/-- Each valuation in `myopicHardVal` is monotone. -/
public theorem myopicHardVal_mono (n : ℕ) (i : Fin n) : Monotone (myopicHardVal n i) := by
  intro s s' hss'
  unfold myopicHardVal
  exact Finset.prod_le_prod fun j _ ↦ hss' j

/-- Each valuation in `myopicHardVal` depends only on `s_{[i]}` (already myopic). -/
public theorem myopicHardVal_restrictPrefix (n : ℕ) (i : Fin n) (s : SignalProfile (Fin n)) :
    myopicHardVal n i (restrictPrefix s i) = myopicHardVal n i s := by
  unfold myopicHardVal
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [Finset.mem_Iic.mp hj]

/-- Product of coordinates over any `Finset (Fin n)` has expectation `1` under
`Measure.pi (myopicHardDist n)`. -/
private theorem integral_prod_myopicHardDist (n : ℕ) (S : Finset (Fin n)) :
    ∫ s, (∏ j ∈ S, (s j : ℝ)) ∂(Measure.pi (myopicHardDist n)) = 1 := by
  have : ∀ i, IsProbabilityMeasure (myopicHardDist n i) := isProbabilityMeasure_myopicHardDist n
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have hfac := integral_mul_of_disjoint_coords (myopicHardDist n) (fun i ↦ i = a)
      (fun s ↦ (s a : ℝ)) (fun s ↦ ∏ j ∈ S', (s j : ℝ))
      (fun s s' h ↦ by rw [h a rfl])
      (fun s s' h ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [h j (fun hja ↦ ha (hja ▸ hj))])
    simp_rw [Finset.prod_insert ha]
    rw [hfac, ih, mul_one]
    have hmp : MeasurePreserving (Function.eval a) (Measure.pi (myopicHardDist n))
        uniformZeroTwo := measurePreserving_eval (μ := myopicHardDist n) a
    have hmap : ∫ s, (s a : ℝ) ∂(Measure.pi (myopicHardDist n)) =
        ∫ x : ℝ≥0, (x : ℝ) ∂uniformZeroTwo := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply a).aemeasurable
        NNReal.continuous_coe.measurable.aestronglyMeasurable]
    rw [hmap, integral_uniformZeroTwo]
    norm_num

/-- Almost everywhere under `Measure.pi (myopicHardDist n)`, every coordinate takes value in
`{0, 2}`. -/
private theorem ae_myopicHardDist_zero_or_two (n : ℕ) :
    ∀ᵐ s ∂(Measure.pi (myopicHardDist n)), ∀ i : Fin n, s i = 0 ∨ s i = 2 := by
  have : ∀ i, IsProbabilityMeasure (myopicHardDist n i) := isProbabilityMeasure_myopicHardDist n
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (Measure.pi (myopicHardDist n)) uniformZeroTwo :=
    measurePreserving_eval (μ := myopicHardDist n) i
  have hset : MeasurableSet ({(0 : ℝ≥0), 2} : Set ℝ≥0) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 2)
  have hnull : (Measure.pi (myopicHardDist n)) {s | ¬ (s i = 0 ∨ s i = 2)} = 0 := by
    have hpre : {s : SignalProfile (Fin n) | ¬ (s i = 0 ∨ s i = 2)} =
        Function.eval i ⁻¹' ({(0 : ℝ≥0), 2}ᶜ : Set ℝ≥0) := by
      ext s; simp
    rw [hpre, hmp.measure_preimage hset.compl.nullMeasurableSet]
    simp [uniformZeroTwo]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
  by_contra hnot
  exact hs hnot

/-- Every function on `SignalProfile (Fin n)` bounded on `{0, 2}^n` is integrable under
`Measure.pi (myopicHardDist n)`. -/
private theorem integrable_of_bdd_on_zeroTwo {n : ℕ} (f : SignalProfile (Fin n) → ℝ)
    (hmeas : AEStronglyMeasurable f (Measure.pi (myopicHardDist n)))
    {C : ℝ} (hC : ∀ s, (∀ i, s i = 0 ∨ s i = 2) → ‖f s‖ ≤ C) :
    Integrable f (Measure.pi (myopicHardDist n)) := by
  have : ∀ i, IsProbabilityMeasure (myopicHardDist n i) := isProbabilityMeasure_myopicHardDist n
  refine Integrable.mono' (integrable_const C) hmeas ?_
  filter_upwards [ae_myopicHardDist_zero_or_two n] with s hs
  exact hC s hs

/-- On `Measure.pi (myopicHardDist n)`, every function `f : SignalProfile (Fin n) → ℝ` is
`AEStronglyMeasurable` because the measure is supported on the finite set `{0, 2}^n`. -/
private theorem aestronglyMeasurable_myopicHardDist {n : ℕ} (f : SignalProfile (Fin n) → ℝ) :
    AEStronglyMeasurable f (Measure.pi (myopicHardDist n)) := by
  have : ∀ i, IsProbabilityMeasure (myopicHardDist n i) := isProbabilityMeasure_myopicHardDist n
  let S : Finset (SignalProfile (Fin n)) :=
    Finset.univ.image (fun b : Fin n → Bool ↦ fun i ↦ if b i then (2 : ℝ≥0) else 0)
  let g : SignalProfile (Fin n) → ℝ := fun s ↦ ∑ x ∈ S, if s = x then f x else 0
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum S fun x _ ↦ ?_
    exact measurable_const.ite (measurableSet_singleton x) measurable_const
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_myopicHardDist_zero_or_two n] with s hs
  have hs_mem : s ∈ S := by
    rw [Finset.mem_image]
    refine ⟨fun i ↦ decide (s i = 2), Finset.mem_univ _, ?_⟩
    ext i
    rcases hs i with h0 | h2
    · simp [h0]
    · simp [h2]
  dsimp only [g]
  rw [Finset.sum_eq_single s]
  · simp
  · intro x _ hxs; simp [hxs.symm]
  · intro hnot; exact absurd hs_mem hnot

/-- Expected myopic optimum of Proposition 1 equals `(n + 1) / 2` (with `n = m + 1`,
`main.tex:290`). -/
public theorem myopicHard_expectedOpt (m : ℕ) :
    expectedOpt (myopicHardDist (m + 1)) .myopic (myopicHardVal (m + 1)) =
      ((m + 1 : ℕ) + 1 : ℝ) / 2 := by
  have : ∀ i, IsProbabilityMeasure (myopicHardDist (m + 1) i) :=
    isProbabilityMeasure_myopicHardDist (m + 1)
  unfold expectedOpt
  let M : (k : ℕ) → k ≤ m → SignalProfile (Fin (m + 1)) → ℝ≥0 := fun k hk s ↦
    (Finset.Iic ⟨k, by omega⟩).sup fun i ↦ myopicHardVal (m + 1) i s
  have hM_int : ∀ (k : ℕ) (hk : k ≤ m),
      ∫ s, (M k hk s : ℝ) ∂(Measure.pi (myopicHardDist (m + 1))) = ((k + 1 : ℕ) + 1 : ℝ) / 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : ∀ s, (M 0 hk s : ℝ) =
          (∏ j ∈ Finset.Iic (⟨0, by omega⟩ : Fin (m + 1)), (s j : ℝ)) := by
        intro s
        have hIic : Finset.Iic (⟨0, by omega⟩ : Fin (m + 1)) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
        dsimp only [M]
        rw [hIic, Finset.sup_singleton, Finset.prod_singleton, myopicHardVal, hIic,
          Finset.prod_singleton]
      simp_rw [h0]
      rw [integral_prod_myopicHardDist]
      norm_num
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := by omega
      let i_k : Fin (m + 1) := ⟨k, by omega⟩
      let i_k1 : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hae : (fun s ↦ (M (k + 1) hk s : ℝ)) =ᵐ[Measure.pi (myopicHardDist (m + 1))]
          fun s ↦ (M k hk' s : ℝ) + (1 / 2 : ℝ) * ∏ j ∈ Finset.Iic i_k1, (s j : ℝ) := by
        filter_upwards [ae_myopicHardDist_zero_or_two (m + 1)] with s hs
        have hIic_eq : Finset.Iic i_k1 = insert i_k1 (Finset.Iic i_k) := by
          ext j
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, i_k, i_k1]
          omega
        have hM_step : M (k + 1) hk s = M k hk' s ⊔ myopicHardVal (m + 1) i_k1 s := by
          dsimp only [M]
          rw [hIic_eq, Finset.sup_insert, sup_comm]
        rw [hM_step]
        by_cases hall : ∀ j ≤ i_k1, s j = 2
        · have hprod1 : ∀ j ≤ i_k1, myopicHardVal (m + 1) j s = (2 : ℝ≥0) ^ (j.val + 1) := by
            intro j hj
            unfold myopicHardVal
            have hcongr : ∏ l ∈ Finset.Iic j, s l = ∏ _l ∈ Finset.Iic j, (2 : ℝ≥0) :=
              Finset.prod_congr rfl fun l hl ↦ hall l ((Finset.mem_Iic.mp hl).trans hj)
            rw [hcongr, Finset.prod_const]
            have hcard : (Finset.Iic j).card = j.val + 1 := by
              rw [Fin.card_Iic]
            rw [hcard]
          have hMk_eq : M k hk' s = (2 : ℝ≥0) ^ (k + 1) := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup_le fun j hj ↦ ?_
              have hjk : j ≤ i_k := Finset.mem_Iic.mp hj
              rw [hprod1 j (hjk.trans (show i_k ≤ i_k1 by simp [Fin.le_def, i_k, i_k1]))]
              exact pow_le_pow_right₀ (by norm_num) (by
                have : j.val ≤ k := hjk
                omega)
            · have hle := Finset.le_sup (f := fun j ↦ myopicHardVal (m + 1) j s)
                (Finset.mem_Iic.mpr (le_refl i_k))
              rw [hprod1 i_k (by simp [Fin.le_def, i_k, i_k1])] at hle
              exact hle
          have hval_k1 : myopicHardVal (m + 1) i_k1 s = (2 : ℝ≥0) ^ (k + 2) :=
            hprod1 i_k1 le_rfl
          have hpow_le : (2 : ℝ≥0) ^ (k + 1) ≤ (2 : ℝ≥0) ^ (k + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rw [hMk_eq, hval_k1, sup_eq_right.mpr hpow_le]
          have hprodR : ∏ j ∈ Finset.Iic i_k1, (s j : ℝ) = (2 : ℝ) ^ (k + 2) := by
            have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hval_k1
            simpa [myopicHardVal] using this
          rw [hprodR]
          push_cast
          ring
        · push Not at hall
          rcases hall with ⟨j₀, hj₀le, hj₀ne⟩
          have hj₀zero : s j₀ = 0 := (hs j₀).resolve_right hj₀ne
          have hval_zero : myopicHardVal (m + 1) i_k1 s = 0 := by
            unfold myopicHardVal
            exact Finset.prod_eq_zero (Finset.mem_Iic.mpr hj₀le) hj₀zero
          have hprodR_zero : ∏ j ∈ Finset.Iic i_k1, (s j : ℝ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_Iic.mpr hj₀le) (by simp [hj₀zero])
          simp [hval_zero, hprodR_zero]
      have hint1 : Integrable (fun s ↦ (M k hk' s : ℝ)) (Measure.pi (myopicHardDist (m + 1))) := by
        refine integrable_of_bdd_on_zeroTwo _ (aestronglyMeasurable_myopicHardDist _)
          (C := (2 : ℝ) ^ (m + 1)) fun s hs ↦ ?_
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        have hle : M k hk' s ≤ (2 : ℝ≥0) ^ (m + 1) := by
          refine Finset.sup_le fun j _ ↦ ?_
          unfold myopicHardVal
          calc ∏ l ∈ Finset.Iic j, s l
              ≤ ∏ _l ∈ Finset.Iic j, (2 : ℝ≥0) :=
                Finset.prod_le_prod fun l _ ↦ by
                  rcases hs l with h | h <;> simp [h]
            _ = (2 : ℝ≥0) ^ (j.val + 1) := by rw [Finset.prod_const, Fin.card_Iic]
            _ ≤ (2 : ℝ≥0) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact_mod_cast hle
      have hint2 : Integrable
          (fun s : SignalProfile (Fin (m + 1)) ↦ (1 / 2 : ℝ) * ∏ j ∈ Finset.Iic i_k1, (s j : ℝ))
          (Measure.pi (myopicHardDist (m + 1))) := by
        refine integrable_of_bdd_on_zeroTwo _ (aestronglyMeasurable_myopicHardDist _)
          (C := (2 : ℝ) ^ (m + 1)) fun s hs ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have hle_nn : ∏ j ∈ Finset.Iic i_k1, s j ≤ (2 : ℝ≥0) ^ (m + 1) := by
          calc ∏ j ∈ Finset.Iic i_k1, s j
              ≤ ∏ _j ∈ Finset.Iic i_k1, (2 : ℝ≥0) := Finset.prod_le_prod fun j _ ↦ by
                  rcases hs j with h | h <;> simp [h]
            _ = (2 : ℝ≥0) ^ (i_k1.val + 1) := by rw [Finset.prod_const, Fin.card_Iic]
            _ ≤ (2 : ℝ≥0) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by
                have : i_k1.val = k + 1 := rfl; omega)
        have hle : ∏ j ∈ Finset.Iic i_k1, (s j : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast hle_nn
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
        linarith
      rw [integral_congr_ae hae, integral_add hint1 hint2, integral_const_mul,
        ih hk', integral_prod_myopicHardDist]
      push_cast
      ring
  have heq : (fun s ↦ (maxMyopicVal (myopicHardVal (m + 1)) s : ℝ)) =
      fun s ↦ (M m le_rfl s : ℝ) := by
    ext s
    have hIic : Finset.Iic (⟨m, by omega⟩ : Fin (m + 1)) = Finset.univ := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
    simp only [maxMyopicVal_eq_sup, M, hIic, myopicHardVal_restrictPrefix]
  rw [heq]
  exact hM_int m le_rfl

/-- Every deterministic online stopping rule achieves expected myopic welfare at most `1` on the
Proposition 1 instance (`main.tex:290`). -/
public theorem myopicHard_expectedAlg_le_one (n : ℕ) (rule : OnlineStoppingRule n) :
    rule.expectedWelfare (myopicHardDist n) .myopic (myopicHardVal n) ≤ 1 := by
  have : ∀ i, IsProbabilityMeasure (myopicHardDist n i) := isProbabilityMeasure_myopicHardDist n
  unfold OnlineStoppingRule.expectedWelfare
  simp_rw [OnlineStoppingRule.welfare_eq_sum]
  have hint_term : ∀ t : Fin n, Integrable
      (fun s ↦ if rule.stoppingTime s = some t then
        (effectiveVal .myopic (myopicHardVal n) t s : ℝ) else 0)
      (Measure.pi (myopicHardDist n)) := by
    intro t
    refine integrable_of_bdd_on_zeroTwo _ (aestronglyMeasurable_myopicHardDist _)
      (C := (2 : ℝ) ^ n) fun s hs ↦ ?_
    split_ifs
    · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      have hle : effectiveVal .myopic (myopicHardVal n) t s ≤ (2 : ℝ≥0) ^ n := by
        rw [effectiveVal_myopic, myopicHardVal_restrictPrefix]
        unfold myopicHardVal
        calc ∏ j ∈ Finset.Iic t, s j
            ≤ ∏ _j ∈ Finset.Iic t, (2 : ℝ≥0) :=
              Finset.prod_le_prod fun j _ ↦ by
                rcases hs j with h | h <;> simp [h]
          _ = (2 : ℝ≥0) ^ (t.val + 1) := by rw [Finset.prod_const, Fin.card_Iic]
          _ ≤ (2 : ℝ≥0) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast hle
    · simp only [norm_zero]; positivity
  rw [integral_finsetSum _ fun t _ ↦ hint_term t]
  -- Martingale identity: for each `t`, `E[1[T = t] * ∏_{j ≤ t} s_j] = E[1[T = t] * ∏_j s_j]`.
  have hmart : ∀ t : Fin n,
      ∫ s, (if rule.stoppingTime s = some t then
        (effectiveVal .myopic (myopicHardVal n) t s : ℝ) else 0) ∂(Measure.pi (myopicHardDist n)) =
      ∫ s, (if rule.stoppingTime s = some t then ∏ j : Fin n, (s j : ℝ) else 0)
        ∂(Measure.pi (myopicHardDist n)) := by
    intro t
    let f : SignalProfile (Fin n) → ℝ := fun s ↦
      if rule.stoppingTime s = some t then ∏ j ∈ Finset.Iic t, (s j : ℝ) else 0
    let g : SignalProfile (Fin n) → ℝ := fun s ↦ ∏ j ∈ Finset.Ioi t, (s j : ℝ)
    have hfac := integral_mul_of_disjoint_coords (myopicHardDist n) (fun j ↦ j ≤ t) f g
      (fun s s' h ↦ by
        dsimp only [f]
        have hst := rule.stoppingTime_eq_some_congr h
        by_cases ht : rule.stoppingTime s = some t
        · simp only [ht, hst.mp ht, ↓reduceIte]
          exact Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.mem_Iic.mp hj)]
        · simp only [ht, mt hst.mpr ht, ↓reduceIte])
      (fun s s' h ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [h j (not_le.mpr (Finset.mem_Ioi.mp hj))])
    have hg1 : ∫ s, g s ∂(Measure.pi (myopicHardDist n)) = 1 :=
      integral_prod_myopicHardDist n (Finset.Ioi t)
    have hfg_eq : ∀ s, f s * g s =
        if rule.stoppingTime s = some t then ∏ j : Fin n, (s j : ℝ) else 0 := by
      intro s
      dsimp only [f, g]
      split_ifs
      · rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
          not_lt.mpr (Finset.mem_Iic.mp h1) (Finset.mem_Ioi.mp h2))]
        congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
        exact le_or_gt j t
      · simp
    have hf_eq : ∀ s, (if rule.stoppingTime s = some t then
        (effectiveVal .myopic (myopicHardVal n) t s : ℝ) else 0) = f s := by
      intro s
      dsimp only [f]
      rw [effectiveVal_myopic]
      split_ifs
      · rw [myopicHardVal_restrictPrefix]; simp [myopicHardVal]
      · rfl
    simp_rw [hf_eq, ← hfg_eq]
    rw [hfac, hg1, mul_one]
  simp_rw [hmart]
  have hint_full : ∀ t : Fin n, Integrable
      (fun s ↦ if rule.stoppingTime s = some t then ∏ j : Fin n, (s j : ℝ) else 0)
      (Measure.pi (myopicHardDist n)) := by
    intro t
    refine integrable_of_bdd_on_zeroTwo _ (aestronglyMeasurable_myopicHardDist _)
      (C := (2 : ℝ) ^ n) fun s hs ↦ ?_
    split_ifs
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ NNReal.coe_nonneg _)]
      have hle_nn : ∏ j : Fin n, s j ≤ (2 : ℝ≥0) ^ n := by
        calc ∏ j : Fin n, s j
            ≤ ∏ _j : Fin n, (2 : ℝ≥0) := Finset.prod_le_prod fun j _ ↦ by
              rcases hs j with h | h <;> simp [h]
          _ = (2 : ℝ≥0) ^ n := by simp
      exact_mod_cast hle_nn
    · simp only [norm_zero]; positivity
  have hint_prod : Integrable (fun s : SignalProfile (Fin n) ↦ ∏ j : Fin n, (s j : ℝ))
      (Measure.pi (myopicHardDist n)) := by
    refine integrable_of_bdd_on_zeroTwo _ (aestronglyMeasurable_myopicHardDist _)
      (C := (2 : ℝ) ^ n) fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ NNReal.coe_nonneg _)]
    have hle_nn : ∏ j : Fin n, s j ≤ (2 : ℝ≥0) ^ n := by
      calc ∏ j : Fin n, s j
          ≤ ∏ _j : Fin n, (2 : ℝ≥0) := Finset.prod_le_prod fun j _ ↦ by
            rcases hs j with h | h <;> simp [h]
        _ = (2 : ℝ≥0) ^ n := by simp
    exact_mod_cast hle_nn
  rw [← integral_finsetSum _ fun t _ ↦ hint_full t]
  calc ∫ s, ∑ t : Fin n, (if rule.stoppingTime s = some t then ∏ j : Fin n, (s j : ℝ) else 0)
        ∂(Measure.pi (myopicHardDist n))
      ≤ ∫ s, (∏ j : Fin n, (s j : ℝ)) ∂(Measure.pi (myopicHardDist n)) := by
        refine integral_mono (integrable_finsetSum _ fun t _ ↦ hint_full t) hint_prod fun s ↦ ?_
        cases h : rule.stoppingTime s with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
          exact Finset.prod_nonneg fun j _ ↦ NNReal.coe_nonneg _
        | some t₀ =>
          rw [Finset.sum_eq_single t₀]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    _ = 1 := integral_prod_myopicHardDist n Finset.univ

/-- **Proposition 1 (`prop:prophet_general_hardness`, `main.tex:286-291`, deterministic rules)**:
in the prophet setting with `n = m + 1` myopic agents and general monotone valuations (without
subadditivity), there exists an instance where every deterministic online stopping rule has
competitive ratio at least `(n + 1) / 2`. -/
public theorem prophet_general_myopic_hardness (m : ℕ) (rule : OnlineStoppingRule (m + 1)) :
    (((m + 1 : ℕ) + 1 : ℝ) / 2) *
        rule.expectedWelfare (myopicHardDist (m + 1)) .myopic (myopicHardVal (m + 1)) ≤
      expectedOpt (myopicHardDist (m + 1)) .myopic (myopicHardVal (m + 1)) := by
  rw [myopicHard_expectedOpt]
  have h1 := myopicHard_expectedAlg_le_one (m + 1) rule
  have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) / 2 := by positivity
  nlinarith

/-- **Proposition 1 (`prop:prophet_general_hardness`, `main.tex:286-291`, randomized rules)**:
every randomized online stopping rule has competitive ratio at least `(n + 1) / 2` on the
Proposition 1 instance. -/
public theorem prophet_general_myopic_hardness_randomized {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (R : RandomizedStoppingRule (m + 1) Ω) :
    (((m + 1 : ℕ) + 1 : ℝ) / 2) *
        R.expectedWelfare (myopicHardDist (m + 1)) .myopic (myopicHardVal (m + 1)) ≤
      expectedOpt (myopicHardDist (m + 1)) .myopic (myopicHardVal (m + 1)) := by
  rw [myopicHard_expectedOpt]
  have h1 := R.expectedWelfare_le_of_det (myopicHardDist (m + 1)) .myopic (myopicHardVal (m + 1))
    (by norm_num) (myopicHard_expectedAlg_le_one (m + 1))
  have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) / 2 := by positivity
  nlinarith

end Papers.arxiv_2404_06293
