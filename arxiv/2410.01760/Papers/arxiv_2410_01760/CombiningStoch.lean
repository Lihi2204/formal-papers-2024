module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.CombiningDet
public import CslibFrontier.DataStructure.Online.Behavioral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Combining of Online Paging Strategies (Theorem 2.2)

This module formalizes the Blum–Burch multiplicative-weights / optimal-transport switching combiner
for online caching strategies cited in Section 2 (`theorem_combining_stohastic`) of Skachkov,
Ponomaryov, Dorn, and Demin (arXiv:2410.01760).

Given two behavioral randomized paging strategies `B₁, B₂ : BehavioralStrategy (problem α k)` and
any parameter `γ ∈ (0, 1/4)`, we construct `combineStochastic B₁ B₂ η` (with `η = γ / (2(k + 1))`)
which simulates lazy single-eviction tightenings of `B₁` and `B₂` in parallel, maintains the
exponential-weights probability `p = exp(-η L₁) / (exp(-η L₁) + exp(-η L₂))` of tracking `B₁`,
switches between `B₁` and `B₂` via the minimal-switching optimal-transport Boolean kernel, and
follows the currently active simulated cache via `lazyEvictStep`.

## Main definitions

* `Papers.arxiv_2410_01760.bernoulliPMF`: Bernoulli `PMF Bool` parameterized by `p ∈ [0, 1]`.
* `Papers.arxiv_2410_01760.lazyOfBehavioral`: lazy single-page tightening of a behavioral paging
  strategy.
* `Papers.arxiv_2410_01760.hedgeProb`, `Papers.arxiv_2410_01760.hedgePsi`: exponential-weights
  selection probability and nonnegative log-partition potential.
* `Papers.arxiv_2410_01760.switchKernel`: optimal-transport Boolean switching kernel from
  `Bernoulli(p)` to `Bernoulli(q)` with exact switch probability `|q - p|`.
* `Papers.arxiv_2410_01760.combineStochastic`: behavioral randomized combining strategy.

## Main results

* `Papers.arxiv_2410_01760.theorem_combining_stohastic`: Theorem 2.2
  (`theorem_combining_stohastic` in `main.tex`), giving expected cost at most
  `(1 + γ) · min(E[OBJ_{B₁}], E[OBJ_{B₂}]) + 4 γ⁻¹ k` for any two behavioral paging strategies
  and any `γ ∈ (0, 1/4)`.
* `Papers.arxiv_2410_01760.theorem_combining_stohastic_det`: specialization to deterministic
  paging strategies via `BehavioralStrategy.ofDetStrategy`.
-/

open Cslib.DataStructure.Online Cslib.DataStructure.Paging Cslib.Probability.PMF
open scoped ENNReal

public section

namespace Papers.arxiv_2410_01760

/-! ### Bernoulli distributions and Hedge arithmetic -/

/-- Bernoulli probability mass function on `Bool` placing mass `p` on `true` and `1 - p` on
`false`, for `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem bernoulliPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  rfl

@[simp]
theorem bernoulliPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  rfl

/-- Hedge selection probability for expert 1 given cumulative costs `L₁, L₂` and rate `η`. -/
noncomputable def hedgeProb (η : ℝ) (L₁ L₂ : ℕ) : ℝ :=
  Real.exp (-η * (L₁ : ℝ)) / (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ)))

theorem hedgeProb_pos (η : ℝ) (L₁ L₂ : ℕ) : 0 < hedgeProb η L₁ L₂ := by
  unfold hedgeProb; positivity

theorem hedgeProb_lt_one (η : ℝ) (L₁ L₂ : ℕ) : hedgeProb η L₁ L₂ < 1 := by
  unfold hedgeProb
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-η * (L₂ : ℝ))]

theorem one_sub_hedgeProb (η : ℝ) (L₁ L₂ : ℕ) :
    1 - hedgeProb η L₁ L₂ =
      Real.exp (-η * (L₂ : ℝ)) / (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ))) := by
  unfold hedgeProb
  have hden : Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ)) ≠ 0 := by positivity
  field_simp [hden]; ring

theorem hedgeProb_zero_zero (η : ℝ) : hedgeProb η 0 0 = 1 / 2 := by
  unfold hedgeProb; norm_num

/-- One-step `ℓ₁` movement of the Hedge probability is bounded by `η` times the expected step
cost `(p · c₁ + (1 - p) · c₂)`. -/
theorem abs_hedgeProb_step_le {η : ℝ} (hη : 0 < η) (L₁ L₂ : ℕ) {c₁ c₂ : ℕ}
    (hc₁ : c₁ ≤ 1) (hc₂ : c₂ ≤ 1) :
    |hedgeProb η (L₁ + c₁) (L₂ + c₂) - hedgeProb η L₁ L₂| ≤
      η * (hedgeProb η L₁ L₂ * (c₁ : ℝ) + (1 - hedgeProb η L₁ L₂) * (c₂ : ℝ)) := by
  have h1e : 1 - Real.exp (-η) ≤ η := by linarith [Real.add_one_le_exp (-η)]
  have h1e_pos : 0 ≤ 1 - Real.exp (-η) := by
    have : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith
  set w₁ := Real.exp (-η * (L₁ : ℝ))
  set w₂ := Real.exp (-η * (L₂ : ℝ))
  have hw₁ : 0 < w₁ := Real.exp_pos _
  have hw₂ : 0 < w₂ := Real.exp_pos _
  have hp : hedgeProb η L₁ L₂ = w₁ / (w₁ + w₂) := rfl
  have hq : 1 - hedgeProb η L₁ L₂ = w₂ / (w₁ + w₂) := one_sub_hedgeProb η L₁ L₂
  have hstep1 : Real.exp (-η * ((L₁ + 1 : ℕ) : ℝ)) = w₁ * Real.exp (-η) := by
    push_cast; rw [mul_add, mul_one, Real.exp_add]
  have hstep2 : Real.exp (-η * ((L₂ + 1 : ℕ) : ℝ)) = w₂ * Real.exp (-η) := by
    push_cast; rw [mul_add, mul_one, Real.exp_add]
  interval_cases c₁ <;> interval_cases c₂
  · simp
  · have hnew : hedgeProb η L₁ (L₂ + 1) = w₁ / (w₁ + w₂ * Real.exp (-η)) := by
      unfold hedgeProb; rw [hstep2]
    have hd1 : 0 < w₁ + w₂ * Real.exp (-η) := by positivity
    have hd2 : 0 < w₁ + w₂ := by positivity
    have hdiff : hedgeProb η L₁ (L₂ + 1) - hedgeProb η L₁ L₂ =
        (w₁ / (w₁ + w₂ * Real.exp (-η))) * (w₂ / (w₁ + w₂)) * (1 - Real.exp (-η)) := by
      rw [hnew, hp]; field_simp [hd1.ne', hd2.ne']; ring
    rw [Nat.add_zero, abs_of_nonneg (by rw [hdiff]; positivity), hdiff, hq]
    simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, zero_add]
    have hfrac : w₁ / (w₁ + w₂ * Real.exp (-η)) ≤ 1 :=
      (div_le_one hd1).mpr (by linarith [mul_pos hw₂ (Real.exp_pos (-η))])
    calc (w₁ / (w₁ + w₂ * Real.exp (-η))) * (w₂ / (w₁ + w₂)) * (1 - Real.exp (-η))
        ≤ 1 * (w₂ / (w₁ + w₂)) * η := by gcongr
      _ = η * (w₂ / (w₁ + w₂)) := by ring
  · have hnew : hedgeProb η (L₁ + 1) L₂ = w₁ * Real.exp (-η) / (w₁ * Real.exp (-η) + w₂) := by
      unfold hedgeProb; rw [hstep1]
    have hd1 : 0 < w₁ * Real.exp (-η) + w₂ := by positivity
    have hd2 : 0 < w₁ + w₂ := by positivity
    have hdiff : hedgeProb η L₁ L₂ - hedgeProb η (L₁ + 1) L₂ =
        (w₂ / (w₁ * Real.exp (-η) + w₂)) * (w₁ / (w₁ + w₂)) * (1 - Real.exp (-η)) := by
      rw [hnew, hp]; field_simp [hd1.ne', hd2.ne']; ring
    have hnp : hedgeProb η (L₁ + 1) L₂ - hedgeProb η L₁ L₂ ≤ 0 := by
      have : 0 ≤ hedgeProb η L₁ L₂ - hedgeProb η (L₁ + 1) L₂ := by rw [hdiff]; positivity
      linarith
    rw [Nat.add_zero L₂, abs_of_nonpos hnp, neg_sub, hdiff, hp]
    simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, add_zero]
    have hfrac : w₂ / (w₁ * Real.exp (-η) + w₂) ≤ 1 :=
      (div_le_one hd1).mpr (by linarith [mul_pos hw₁ (Real.exp_pos (-η))])
    calc (w₂ / (w₁ * Real.exp (-η) + w₂)) * (w₁ / (w₁ + w₂)) * (1 - Real.exp (-η))
        ≤ 1 * (w₁ / (w₁ + w₂)) * η := by gcongr
      _ = η * (w₁ / (w₁ + w₂)) := by ring
  · have hnew : hedgeProb η (L₁ + 1) (L₂ + 1) = hedgeProb η L₁ L₂ := by
      unfold hedgeProb
      rw [hstep1, hstep2, ← add_mul, mul_div_mul_right _ _ (Real.exp_ne_zero (-η))]
    rw [hnew, sub_self, abs_zero]
    simp only [Nat.cast_one, mul_one, add_sub_cancel]; linarith

/-- Nonnegative Hedge log-partition potential `ln 2 - ln (exp(-η L₁) + exp(-η L₂))`. -/
noncomputable def hedgePsi (η : ℝ) (L₁ L₂ : ℕ) : ℝ :=
  Real.log 2 - Real.log (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ)))

theorem hedgePsi_zero_zero (η : ℝ) : hedgePsi η 0 0 = 0 := by
  unfold hedgePsi; norm_num

theorem hedgePsi_nonneg {η : ℝ} (hη : 0 ≤ η) (L₁ L₂ : ℕ) : 0 ≤ hedgePsi η L₁ L₂ := by
  unfold hedgePsi
  have h1 : Real.exp (-η * (L₁ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-η * (L₂ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith [Real.log_le_log (by positivity) (show Real.exp (-η * (L₁ : ℝ)) +
    Real.exp (-η * (L₂ : ℝ)) ≤ 2 by linarith)]

theorem hedgePsi_le_left (η : ℝ) (L₁ L₂ : ℕ) :
    hedgePsi η L₁ L₂ ≤ Real.log 2 + η * (L₁ : ℝ) := by
  unfold hedgePsi
  have hle : -η * (L₁ : ℝ) ≤ Real.log (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ))) :=
    calc -η * (L₁ : ℝ) = Real.log (Real.exp (-η * (L₁ : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ))) :=
          Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (-η * (L₂ : ℝ))])
  linarith

theorem hedgePsi_le_right (η : ℝ) (L₁ L₂ : ℕ) :
    hedgePsi η L₁ L₂ ≤ Real.log 2 + η * (L₂ : ℝ) := by
  unfold hedgePsi
  have hle : -η * (L₂ : ℝ) ≤ Real.log (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ))) :=
    calc -η * (L₂ : ℝ) = Real.log (Real.exp (-η * (L₂ : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ))) :=
          Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (-η * (L₁ : ℝ))])
  linarith

/-- One-step Hedge log-potential gain for binary costs `c₁, c₂ ∈ {0, 1}`. -/
theorem hedgePsi_step (η : ℝ) (L₁ L₂ : ℕ) {c₁ c₂ : ℕ}
    (hc₁ : c₁ ≤ 1) (hc₂ : c₂ ≤ 1) :
    (1 - Real.exp (-η)) *
        (hedgeProb η L₁ L₂ * (c₁ : ℝ) + (1 - hedgeProb η L₁ L₂) * (c₂ : ℝ)) +
      hedgePsi η L₁ L₂ ≤ hedgePsi η (L₁ + c₁) (L₂ + c₂) := by
  set W := Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ))
  set W' := Real.exp (-η * ((L₁ + c₁ : ℕ) : ℝ)) + Real.exp (-η * ((L₂ + c₂ : ℕ) : ℝ))
  have hW : 0 < W := by positivity
  have hW' : 0 < W' := by positivity
  have hc_eq : ∀ (L c : ℕ), c ≤ 1 →
      Real.exp (-η * ((L + c : ℕ) : ℝ)) =
        Real.exp (-η * (L : ℝ)) * (1 - (1 - Real.exp (-η)) * (c : ℝ)) := by
    intro L c hc
    interval_cases c
    · simp
    · push_cast; rw [mul_add, mul_one, Real.exp_add]; ring
  have hratio : W' / W =
      1 - (1 - Real.exp (-η)) *
        (hedgeProb η L₁ L₂ * (c₁ : ℝ) + (1 - hedgeProb η L₁ L₂) * (c₂ : ℝ)) := by
    rw [one_sub_hedgeProb η L₁ L₂]
    unfold hedgeProb
    dsimp only [W, W']
    rw [hc_eq L₁ c₁ hc₁, hc_eq L₂ c₂ hc₂]
    have hWne : Real.exp (-η * (L₁ : ℝ)) + Real.exp (-η * (L₂ : ℝ)) ≠ 0 := by positivity
    field_simp [hWne]; ring
  have hexp : W' / W ≤ Real.exp (-(1 - Real.exp (-η)) *
      (hedgeProb η L₁ L₂ * (c₁ : ℝ) + (1 - hedgeProb η L₁ L₂) * (c₂ : ℝ))) := by
    rw [hratio]
    linarith [Real.add_one_le_exp (-(1 - Real.exp (-η)) *
      (hedgeProb η L₁ L₂ * (c₁ : ℝ) + (1 - hedgeProb η L₁ L₂) * (c₂ : ℝ)))]
  have hlog : Real.log W' - Real.log W ≤
      -(1 - Real.exp (-η)) *
        (hedgeProb η L₁ L₂ * (c₁ : ℝ) + (1 - hedgeProb η L₁ L₂) * (c₂ : ℝ)) := by
    rw [← Real.log_div hW'.ne' hW.ne']
    exact (Real.log_le_log (div_pos hW' hW) hexp).trans_eq (Real.log_exp _)
  unfold hedgePsi
  change _ + (Real.log 2 - Real.log W) ≤ Real.log 2 - Real.log W'
  linarith

/-! ### Optimal-transport Boolean switching kernel -/

/-- Minimal-switching Boolean Markov kernel pushing `Bernoulli(p)` forward to `Bernoulli(q)` with
exact total switching probability `|q - p|`. -/
noncomputable def switchKernel (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) : PMF Bool :=
  if h : p ≤ q then
    match b with
    | true => PMF.pure true
    | false =>
      bernoulliPMF ((q - p) / (1 - p))
        (div_nonneg (sub_nonneg.mpr h) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
  else
    match b with
    | false => PMF.pure false
    | true =>
      bernoulliPMF (q / p)
        (div_nonneg hq0 hp0.le)
        ((div_le_one hp0).mpr (by linarith))

/-- `switchKernel p q` pushes `bernoulliPMF p` forward to `bernoulliPMF q`. -/
theorem switchKernel_pushforward (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliPMF p hp0.le hp1.le).bind (switchKernel p q hp0 hp1 hq0 hq1) =
      bernoulliPMF q hq0 hq1 := by
  apply ext_bool
  rw [PMF.bind_apply, tsum_bool]
  simp only [bernoulliPMF_true, bernoulliPMF_false]
  by_cases h : p ≤ q
  · simp only [switchKernel, h, ↓reduceDIte, PMF.pure_apply, ↓reduceIte, mul_one, bernoulliPMF_true]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hne : 1 - p ≠ 0 := by linarith
    field_simp [hne]
    ring
  · simp only [switchKernel, h, ↓reduceDIte, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      mul_zero, zero_add, bernoulliPMF_true]
    rw [← ENNReal.ofReal_mul hp0.le]
    congr 1
    field_simp [hp0.ne']

/-- Exact switching probability under `Bernoulli(p)` followed by `switchKernel p q`. -/
theorem switchKernel_switch_expect (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ENNReal.ofReal p * switchKernel p q hp0 hp1 hq0 hq1 true false +
      ENNReal.ofReal (1 - p) * switchKernel p q hp0 hp1 hq0 hq1 false true =
        ENNReal.ofReal |q - p| := by
  by_cases h : p ≤ q
  · simp only [switchKernel, h, ↓reduceDIte, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
      mul_zero, zero_add, bernoulliPMF_true]
    rw [← ENNReal.ofReal_mul (by linarith), abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    have hne : 1 - p ≠ 0 := by linarith
    field_simp [hne]
  · simp only [switchKernel, h, ↓reduceDIte, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero, bernoulliPMF_false]
    rw [← ENNReal.ofReal_mul hp0.le, abs_of_neg (by linarith)]
    congr 1
    field_simp [hp0.ne']
    ring

/-! ### Lazy tightening for behavioral paging strategies -/

section LazyBehavioral

variable {α : Type} [DecidableEq α]

/-- Internal memory of the lazy single-page tightening of a behavioral paging strategy `B`. -/
structure LazyBMem {k : ℕ} (B : BehavioralStrategy (problem α k)) where
  /-- Simulated memory of `B`. -/
  mem : B.Mem
  /-- Lazy cache state, maintained as a superset of `B.project mem` of size `≤ k`. -/
  cache : Finset α

/-- Lazy single-page tightening of a behavioral paging strategy `B`: incurs at most as much
expected cost as `B`, never evicts when `cache.card < k`, and evicts at most one page per miss. -/
@[expose]
noncomputable def lazyOfBehavioral {k : ℕ} (B : BehavioralStrategy (problem α k)) :
    BehavioralStrategy (problem α k) where
  Mem := LazyBMem B
  ValidMem m := B.ValidMem m.mem ∧ B.project m.mem ⊆ m.cache ∧ m.cache.card ≤ k
  project m := m.cache
  init s₀ := ⟨B.init s₀, s₀⟩
  step m p := (B.step m.mem p).map fun m' ↦ ⟨m', lazyEvictStep k m.cache (B.project m') p⟩
  valid_init {s₀} hs₀ := by
    have ⟨hv, hp⟩ := B.valid_init hs₀
    exact ⟨⟨hv, by rw [hp], hs₀⟩, rfl⟩
  valid_step {m} p hm := by
    obtain ⟨hv, hsub, hC⟩ := hm
    intro x hx
    obtain ⟨m', hm', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have ⟨hv', hst⟩ := B.valid_step p hv m' hm'
    have hsub_step : B.project m' ⊆ insert p (B.project m.mem) := by
      by_cases hp : p ∈ B.project m.mem
      · rw [validStep_hit_eq hst hp]; exact Finset.subset_insert _ _
      · exact validStep_miss_subset hst hp
    exact ⟨⟨hv', subset_lazyEvictStep hC hst.2.1 hst.2.2.1 hsub hsub_step,
        (validStep_lazyEvictStep hC hst.2.1 hst.2.2.1).2.1⟩,
      validStep_lazyEvictStep hC hst.2.1 hst.2.2.1⟩

/-- `lazyOfBehavioral B` has expected cost at most that of `B` on every request sequence. -/
theorem lazyOfBehavioral_expectedCost_le {k : ℕ} (B : BehavioralStrategy (problem α k))
    {s₀ : Finset α} (hs₀ : ValidCache k s₀) (reqs : List α) :
    (lazyOfBehavioral B).expectedCost s₀ reqs ≤ B.expectedCost s₀ reqs := by
  have hgen : ∀ (rs : List α) (m : (lazyOfBehavioral B).Mem), (lazyOfBehavioral B).ValidMem m →
      (lazyOfBehavioral B).expectedCostFrom m rs ≤ B.expectedCostFrom m.mem rs := by
    intro rs
    induction rs with
    | nil => intro _ _; exact le_rfl
    | cons p rs ih =>
      intro m hm
      rw [BehavioralStrategy.expectedCostFrom_cons, BehavioralStrategy.expectedCostFrom_cons]
      change (∑' x, ((B.step m.mem p).map fun m' ↦
          (⟨m', lazyEvictStep k m.cache (B.project m') p⟩ : (lazyOfBehavioral B).Mem)) x * _) ≤ _
      rw [tsum_map_mul]
      refine tsum_le_tsum fun m' ↦ ?_
      by_cases hm' : m' ∈ (B.step m.mem p).support
      · gcongr
        · have hstep : stepCost m.cache p (lazyEvictStep k m.cache (B.project m') p) ≤
              stepCost (B.project m.mem) p (B.project m') := by
            by_cases h₁ : p ∈ m.cache
            · rw [stepCost_of_mem h₁]; exact Nat.zero_le _
            · have h₂ : p ∉ B.project m.mem := fun h ↦ h₁ (hm.2.1 h)
              rw [stepCost_of_notMem h₁, stepCost_of_notMem h₂]
          exact_mod_cast hstep
        · refine ih ⟨m', lazyEvictStep k m.cache (B.project m') p⟩ ?_
          exact ((lazyOfBehavioral B).valid_step p hm _
            ((PMF.mem_support_map_iff _ _ _).mpr ⟨m', hm', rfl⟩)).1
      · simp [(PMF.apply_eq_zero_iff (B.step m.mem p) m').mpr hm']
  exact hgen reqs ((lazyOfBehavioral B).init s₀) ((lazyOfBehavioral B).valid_init hs₀).1

end LazyBehavioral

/-! ### Stochastic combining strategy and potential analysis -/

section StochasticCombining

variable {α : Type} [DecidableEq α]

/-- Internal controller memory of `combineStochastic B₁ B₂ η`. -/
structure CombineStochMem {k : ℕ} (B₁ B₂ : BehavioralStrategy (problem α k)) where
  /-- Lazy simulated memory of `B₁`. -/
  mem₁ : (lazyOfBehavioral B₁).Mem
  /-- Lazy simulated memory of `B₂`. -/
  mem₂ : (lazyOfBehavioral B₂).Mem
  /-- Cumulative fault count of simulated `lazyOfBehavioral B₁`. -/
  cost₁ : ℕ
  /-- Cumulative fault count of simulated `lazyOfBehavioral B₂`. -/
  cost₂ : ℕ
  /-- Currently tracked strategy (`none` before the first request, `some true` for `B₁`,
  `some false` for `B₂`). -/
  mode : Option Bool
  /-- Current combined cache. -/
  cache : Finset α

/-- Active step transition of `combineStochastic` given current tracked mode `b : Bool`. -/
noncomputable def combineStochStepWithMode {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) (η : ℝ)
    (m : CombineStochMem B₁ B₂) (b : Bool) (p : α) : PMF (CombineStochMem B₁ B₂) :=
  ((lazyOfBehavioral B₁).step m.mem₁ p).bind fun m₁' ↦
    ((lazyOfBehavioral B₂).step m.mem₂ p).bind fun m₂' ↦
      let c₁ := stepCost m.mem₁.cache p m₁'.cache
      let c₂ := stepCost m.mem₂.cache p m₂'.cache
      let pOld := hedgeProb η m.cost₁ m.cost₂
      let pNew := hedgeProb η (m.cost₁ + c₁) (m.cost₂ + c₂)
      (switchKernel pOld pNew (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
        (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b).map fun b' ↦
          let target := if b' then m₁'.cache else m₂'.cache
          ⟨m₁', m₂', m.cost₁ + c₁, m.cost₂ + c₂, some b', lazyEvictStep k m.cache target p⟩

/-- Behavioral randomized combining strategy (Blum–Burch Hedge with optimal-transport switching)
for two paging strategies `B₁, B₂` with learning rate `η > 0`. -/
@[expose]
noncomputable def combineStochastic {k : ℕ} (B₁ B₂ : BehavioralStrategy (problem α k))
    (η : ℝ) : BehavioralStrategy (problem α k) where
  Mem := CombineStochMem B₁ B₂
  ValidMem m :=
    (lazyOfBehavioral B₁).ValidMem m.mem₁ ∧
    (lazyOfBehavioral B₂).ValidMem m.mem₂ ∧
    m.cache.card ≤ k ∧
    (m.cache.card < k → m.mem₁.cache = m.cache ∧ m.mem₂.cache = m.cache) ∧
    (m.mem₁.cache.card = m.cache.card ∧ m.mem₂.cache.card = m.cache.card)
  project m := m.cache
  init s₀ := ⟨(lazyOfBehavioral B₁).init s₀, (lazyOfBehavioral B₂).init s₀, 0, 0, none, s₀⟩
  step m p :=
    match m.mode with
    | none => (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).bind fun b ↦
        combineStochStepWithMode B₁ B₂ η m b p
    | some b => combineStochStepWithMode B₁ B₂ η m b p
  valid_init {s₀} hs₀ := by
    refine ⟨⟨((lazyOfBehavioral B₁).valid_init hs₀).1,
      ((lazyOfBehavioral B₂).valid_init hs₀).1, hs₀, fun _ ↦ ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩
  valid_step {m} p hm := by
    obtain ⟨hv₁, hv₂, hC, hlt_eq, hcard₁, hcard₂⟩ := hm
    have hstep_mode : ∀ (b : Bool) (x : CombineStochMem B₁ B₂),
        x ∈ (combineStochStepWithMode B₁ B₂ η m b p).support →
          ((lazyOfBehavioral B₁).ValidMem x.mem₁ ∧
            (lazyOfBehavioral B₂).ValidMem x.mem₂ ∧
            x.cache.card ≤ k ∧
            (x.cache.card < k → x.mem₁.cache = x.cache ∧ x.mem₂.cache = x.cache) ∧
            (x.mem₁.cache.card = x.cache.card ∧ x.mem₂.cache.card = x.cache.card)) ∧
          ValidStep k m.cache p x.cache := by
      intro b x hx
      unfold combineStochStepWithMode at hx
      obtain ⟨m₁', hm₁', hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
      obtain ⟨m₂', hm₂', hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
      obtain ⟨b', _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      obtain ⟨hv₁', hst₁⟩ := (lazyOfBehavioral B₁).valid_step p hv₁ m₁' hm₁'
      obtain ⟨hv₂', hst₂⟩ := (lazyOfBehavioral B₂).valid_step p hv₂ m₂' hm₂'
      obtain ⟨bm₁', hbm₁', hm₁'eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm₁'
      obtain ⟨bm₂', hbm₂', hm₂'eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm₂'
      have hbm₁_st := (B₁.valid_step p hv₁.1 bm₁' hbm₁').2
      have hbm₂_st := (B₂.valid_step p hv₂.1 bm₂' hbm₂').2
      set target := if b' then m₁'.cache else m₂'.cache
      have ht_card : target.card ≤ k := by
        cases b' with | false => exact hst₂.2.1 | true => exact hst₁.2.1
      have hpt : p ∈ target := by
        cases b' with | false => exact hst₂.2.2.1 | true => exact hst₁.2.2.1
      have hst : ValidStep k m.cache p (lazyEvictStep k m.cache target p) :=
        validStep_lazyEvictStep hC ht_card hpt
      have hcard_C' : (lazyEvictStep k m.cache target p).card =
          if p ∈ m.cache then m.cache.card
          else if m.cache.card < k then m.cache.card + 1 else m.cache.card :=
        card_lazyEvictStep_eq hC ht_card hpt
      have hcard_C₁' : m₁'.cache.card =
          if p ∈ m.mem₁.cache then m.mem₁.cache.card
          else if m.mem₁.cache.card < k then m.mem₁.cache.card + 1 else m.mem₁.cache.card := by
        rw [← hm₁'eq]; exact card_lazyEvictStep_eq hv₁.2.2 hbm₁_st.2.1 hbm₁_st.2.2.1
      have hcard_C₂' : m₂'.cache.card =
          if p ∈ m.mem₂.cache then m.mem₂.cache.card
          else if m.mem₂.cache.card < k then m.mem₂.cache.card + 1 else m.mem₂.cache.card := by
        rw [← hm₂'eq]; exact card_lazyEvictStep_eq hv₂.2.2 hbm₂_st.2.1 hbm₂_st.2.2.1
      have hcards' : m₁'.cache.card = (lazyEvictStep k m.cache target p).card ∧
          m₂'.cache.card = (lazyEvictStep k m.cache target p).card := by
        by_cases hlt : m.cache.card < k
        · obtain ⟨heq₁, heq₂⟩ := hlt_eq hlt
          rw [hcard_C₁', hcard_C₂', hcard_C', heq₁, heq₂]; exact ⟨rfl, rfl⟩
        · have hCk : m.cache.card = k := le_antisymm hC (Nat.le_of_not_lt hlt)
          rw [hcard_C₁', hcard_C₂', hcard_C', hcard₁.trans hCk, hcard₂.trans hCk, hCk]; simp
      have hlt_eq' : (lazyEvictStep k m.cache target p).card < k →
          m₁'.cache = lazyEvictStep k m.cache target p ∧
          m₂'.cache = lazyEvictStep k m.cache target p := by
        intro hlt'
        have hlt : m.cache.card < k := by rw [hcard_C'] at hlt'; split_ifs at hlt' <;> omega
        obtain ⟨heq₁, heq₂⟩ := hlt_eq hlt
        by_cases hpC : p ∈ m.cache
        · have hC'eq : lazyEvictStep k m.cache target p = m.cache := lazyEvictStep_of_mem hpC
          have hp₁ : p ∈ m.mem₁.cache := heq₁ ▸ hpC
          have hp₂ : p ∈ m.mem₂.cache := heq₂ ▸ hpC
          have h₁ : m₁'.cache = m.mem₁.cache := validStep_hit_eq hst₁ hp₁
          have h₂ : m₂'.cache = m.mem₂.cache := validStep_hit_eq hst₂ hp₂
          rw [h₁, h₂, hC'eq]
          exact ⟨heq₁, heq₂⟩
        · have hC'eq : lazyEvictStep k m.cache target p = insert p m.cache :=
            lazyEvictStep_of_notMem_of_lt hpC hlt
          have h₁eq : m₁'.cache = insert p m.mem₁.cache := by
            rw [← hm₁'eq]; exact lazyEvictStep_of_notMem_of_lt (heq₁ ▸ hpC) (heq₁ ▸ hlt)
          have h₂eq : m₂'.cache = insert p m.mem₂.cache := by
            rw [← hm₂'eq]; exact lazyEvictStep_of_notMem_of_lt (heq₂ ▸ hpC) (heq₂ ▸ hlt)
          rw [hC'eq, h₁eq, h₂eq, heq₁, heq₂]; exact ⟨rfl, rfl⟩
      exact ⟨⟨hv₁', hv₂', hst.2.1, hlt_eq', hcards'⟩, hst⟩
    cases hmode : m.mode with
    | none =>
      intro x hx
      obtain ⟨b, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
      exact hstep_mode b x hx
    | some b =>
      intro x hx
      exact hstep_mode b x hx

/-- Deterministic single-step cache-difference potential inequality for following strategy `b` and
then optionally switching to `b'`. -/
private theorem lazy_follow_step_potential {k : ℕ}
    {C C₁ C₂ T₁ T₂ : Finset α} {p : α} (b b' : Bool)
    (hC : C.card ≤ k) (hC₁ : C₁.card ≤ k) (hC₂ : C₂.card ≤ k)
    (hT₁ : T₁.card ≤ k) (hpT₁ : p ∈ T₁) (hT₂ : T₂.card ≤ k) (hpT₂ : p ∈ T₂)
    (hlt_eq : C.card < k → C₁ = C ∧ C₂ = C) :
    let C₁' := lazyEvictStep k C₁ T₁ p
    let C₂' := lazyEvictStep k C₂ T₂ p
    let C' := lazyEvictStep k C (if b' then C₁' else C₂') p
    stepCost C p C' + (C' \ (if b' then C₁' else C₂')).card ≤
      (C \ (if b then C₁ else C₂)).card +
        (if b then stepCost C₁ p C₁' else stepCost C₂ p C₂') +
        if b' ≠ b then k else 0 := by
  intro C₁' C₂' C'
  have hst₁ : ValidStep k C₁ p C₁' := validStep_lazyEvictStep hC₁ hT₁ hpT₁
  have hst₂ : ValidStep k C₂ p C₂' := validStep_lazyEvictStep hC₂ hT₂ hpT₂
  have hdiff₁ : (C \ C₁').card ≤ (C \ C₁).card + stepCost C₁ p C₁' :=
    card_sdiff_lazy_step_le hC₁ hT₁ hpT₁
  have hdiff₂ : (C \ C₂').card ≤ (C \ C₂).card + stepCost C₂ p C₂' :=
    card_sdiff_lazy_step_le hC₂ hT₂ hpT₂
  by_cases hpC : p ∈ C
  · have hC' : C' = C := lazyEvictStep_of_mem hpC
    rw [hC', stepCost_of_mem hpC, Nat.zero_add]
    by_cases hbb : b' = b
    · subst hbb; cases b'
      · simpa using hdiff₂
      · simpa using hdiff₁
    · have hle_k : (C \ (if b' then C₁' else C₂')).card ≤ k :=
        (Finset.card_le_card Finset.sdiff_subset).trans hC
      simp only [ne_eq, hbb, not_false_eq_true, ↓reduceIte]; omega
  · by_cases hlt : C.card < k
    · obtain ⟨heq₁, heq₂⟩ := hlt_eq hlt
      have hp₁ : p ∉ C₁ := heq₁ ▸ hpC
      have hp₂ : p ∉ C₂ := heq₂ ▸ hpC
      have hC' : C' = insert p C := lazyEvictStep_of_notMem_of_lt hpC hlt
      have hC₁' : C₁' = insert p C := by
        rw [← heq₁]; exact lazyEvictStep_of_notMem_of_lt hp₁ (heq₁ ▸ hlt)
      have hC₂' : C₂' = insert p C := by
        rw [← heq₂]; exact lazyEvictStep_of_notMem_of_lt hp₂ (heq₂ ▸ hlt)
      rw [stepCost_of_notMem hpC, stepCost_of_notMem hp₁, stepCost_of_notMem hp₂, hC', hC₁', hC₂']
      cases b <;> cases b' <;> simp <;> omega
    · rw [stepCost_of_notMem hpC]
      set target := if b' then C₁' else C₂'
      have ht_card : target.card ≤ k := by
        cases b' with | false => exact hst₂.2.1 | true => exact hst₁.2.1
      have hpt : p ∈ target := by
        cases b' with | false => exact hst₂.2.2.1 | true => exact hst₁.2.2.1
      have hdec : (C' \ target).card + 1 = (C \ target).card :=
        card_sdiff_lazyEvictStep_dec hC hpC hlt ht_card hpt
      by_cases hbb : b' = b
      · subst hbb
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
        cases b'
        · have ht_eq : target = C₂' := by simp [target]
          have hdec' : (lazyEvictStep k C C₂' p \ C₂').card + 1 = (C \ C₂').card := by
            simpa [C', ht_eq] using hdec
          dsimp only [C', target]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · have ht_eq : target = C₁' := by simp [target]
          have hdec' : (lazyEvictStep k C C₁' p \ C₁').card + 1 = (C \ C₁').card := by
            simpa [C', ht_eq] using hdec
          dsimp only [C', target]
          simp only [↓reduceIte]
          omega
      · have hle_k : (C \ target).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hC
        simp only [ne_eq, hbb, not_false_eq_true, ↓reduceIte]; omega

private def cachePhi {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)} {η : ℝ}
    (m : (combineStochastic B₁ B₂ η).Mem) : ℕ :=
  match m.mode with
  | none => 0
  | some b => (m.cache \ (if b then m.mem₁.cache else m.mem₂.cache)).card

private def stripCache {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)} {η : ℝ}
    (m : (combineStochastic B₁ B₂ η).Mem) :
    (lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ × Option Bool :=
  (m.mem₁, m.mem₂, m.cost₁, m.cost₂, m.mode)

private def IsHedgeBalanced {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)}
    (η : ℝ) (μ : PMF (combineStochastic B₁ B₂ η).Mem) : Prop :=
  ∃ ν : PMF ((lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ),
    μ.map stripCache =
      ν.bind fun x ↦
        (bernoulliPMF (hedgeProb η x.2.2.1 x.2.2.2)
          (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le).map
            fun b ↦ (x.1, x.2.1, x.2.2.1, x.2.2.2, some b)

private theorem isHedgeBalanced_mode_isSome {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)}
    {η : ℝ} {μ : PMF (combineStochastic B₁ B₂ η).Mem} (hbal : IsHedgeBalanced η μ) :
    ∀ m ∈ μ.support, m.mode.isSome := by
  obtain ⟨ν, hν⟩ := hbal
  intro m hm
  have hmem : stripCache m ∈ (μ.map stripCache).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨m, hm, rfl⟩
  rw [hν] at hmem
  obtain ⟨x, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
  obtain ⟨b, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have hm_eq : m.mode = some b := by
    simpa [stripCache] using (congrArg (fun t ↦ t.2.2.2.2) heq).symm
  simp [hm_eq]

private theorem combineStochastic_step_some {k : ℕ} (B₁ B₂ : BehavioralStrategy (problem α k))
    (η : ℝ) {m : (combineStochastic B₁ B₂ η).Mem} {b : Bool} (hb : m.mode = some b) (p : α) :
    (combineStochastic B₁ B₂ η).step m p = combineStochStepWithMode B₁ B₂ η m b p := by
  change (match m.mode with
    | none => _
    | some b => combineStochStepWithMode B₁ B₂ η m b p) = _
  rw [hb]

private theorem pmf_map_combineStochStepWithMode {k : ℕ} {γ : Type}
    (B₁ B₂ : BehavioralStrategy (problem α k)) (η : ℝ)
    (m : (combineStochastic B₁ B₂ η).Mem) (b : Bool) (p : α)
    (f : (combineStochastic B₁ B₂ η).Mem → γ) :
    (combineStochStepWithMode B₁ B₂ η m b p : PMF (combineStochastic B₁ B₂ η).Mem).map f =
      ((lazyOfBehavioral B₁).step m.mem₁ p).bind fun m₁' ↦
        ((lazyOfBehavioral B₂).step m.mem₂ p).bind fun m₂' ↦
          (switchKernel (hedgeProb η m.cost₁ m.cost₂)
            (hedgeProb η (m.cost₁ + stepCost m.mem₁.cache p m₁'.cache)
              (m.cost₂ + stepCost m.mem₂.cache p m₂'.cache))
            (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
            (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b).map fun b' ↦
              f ⟨m₁', m₂', m.cost₁ + stepCost m.mem₁.cache p m₁'.cache,
                m.cost₂ + stepCost m.mem₂.cache p m₂'.cache, some b',
                lazyEvictStep k m.cache (if b' then m₁'.cache else m₂'.cache) p⟩ := by
  let m₀ : CombineStochMem B₁ B₂ := m
  let f₀ : CombineStochMem B₁ B₂ → γ := f
  change (combineStochStepWithMode B₁ B₂ η m₀ b p).map f₀ = _
  unfold combineStochStepWithMode
  rw [PMF.map_bind]; congr 1; funext m₁'
  rw [PMF.map_bind]; congr 1; funext m₂'
  rw [PMF.map_comp]; rfl

private theorem tsum_combineStochStep_some_mul {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) (η : ℝ)
    {m : (combineStochastic B₁ B₂ η).Mem} {b : Bool} (hb : m.mode = some b) (p : α)
    (f : (combineStochastic B₁ B₂ η).Mem → ℝ≥0∞) :
    (∑' x, (combineStochastic B₁ B₂ η).step m p x * f x) =
      ∑' m₁', (lazyOfBehavioral B₁).step m.mem₁ p m₁' *
        ∑' m₂', (lazyOfBehavioral B₂).step m.mem₂ p m₂' *
          ∑' b', switchKernel (hedgeProb η m.cost₁ m.cost₂)
            (hedgeProb η (m.cost₁ + stepCost m.mem₁.cache p m₁'.cache)
              (m.cost₂ + stepCost m.mem₂.cache p m₂'.cache))
            (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
            (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b b' *
            f ⟨m₁', m₂', m.cost₁ + stepCost m.mem₁.cache p m₁'.cache,
              m.cost₂ + stepCost m.mem₂.cache p m₂'.cache, some b',
              lazyEvictStep k m.cache (if b' then m₁'.cache else m₂'.cache) p⟩ := by
  rw [combineStochastic_step_some B₁ B₂ η hb p]
  let m₀ : CombineStochMem B₁ B₂ := m
  let f₀ : CombineStochMem B₁ B₂ → ℝ≥0∞ := f
  change (∑' x : CombineStochMem B₁ B₂, combineStochStepWithMode B₁ B₂ η m₀ b p x * f₀ x) = _
  unfold combineStochStepWithMode
  rw [tsum_bind_mul]; refine tsum_congr fun m₁' ↦ ?_; congr 1
  rw [tsum_bind_mul]; refine tsum_congr fun m₂' ↦ ?_; congr 1
  rw [tsum_map_mul]

private theorem isHedgeBalanced_step {k : ℕ} (B₁ B₂ : BehavioralStrategy (problem α k))
    (η : ℝ) {μ : PMF (combineStochastic B₁ B₂ η).Mem} (hbal : IsHedgeBalanced η μ) (p : α) :
    IsHedgeBalanced η (μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p) := by
  obtain ⟨ν, hν⟩ := hbal
  let stepProj :
      (lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ × Option Bool →
      PMF ((lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ × Option Bool) :=
    fun t ↦
      match t.2.2.2.2 with
      | none => PMF.pure t
      | some b =>
        ((lazyOfBehavioral B₁).step t.1 p).bind fun m₁' ↦
          ((lazyOfBehavioral B₂).step t.2.1 p).bind fun m₂' ↦
            let c₁ := stepCost t.1.cache p m₁'.cache
            let c₂ := stepCost t.2.1.cache p m₂'.cache
            (switchKernel (hedgeProb η t.2.2.1 t.2.2.2.1)
              (hedgeProb η (t.2.2.1 + c₁) (t.2.2.2.1 + c₂))
              (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
              (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b).map fun b' ↦
                (m₁', m₂', t.2.2.1 + c₁, t.2.2.2.1 + c₂, some b')
  have hcomm : (μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p).map stripCache =
      (μ.map stripCache).bind stepProj := by
    rw [PMF.map_bind, PMF.bind_map]
    refine PMF.ext fun z ↦ ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m ∈ μ.support
    · congr 1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isHedgeBalanced_mode_isSome ⟨ν, hν⟩ m hm)
      rw [combineStochastic_step_some B₁ B₂ η hb p,
        pmf_map_combineStochStepWithMode B₁ B₂ η m b p stripCache]
      simp only [Function.comp_def, stepProj, stripCache, hb]
    · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
  let ν' : PMF ((lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ) :=
    ν.bind fun x ↦
      ((lazyOfBehavioral B₁).step x.1 p).bind fun m₁' ↦
        ((lazyOfBehavioral B₂).step x.2.1 p).map fun m₂' ↦
          (m₁', m₂', x.2.2.1 + stepCost x.1.cache p m₁'.cache,
            x.2.2.2 + stepCost x.2.1.cache p m₂'.cache)
  refine ⟨ν', ?_⟩
  rw [hcomm, hν, PMF.bind_bind]
  dsimp only [ν']
  rw [PMF.bind_bind]
  congr 1; funext x
  rw [PMF.bind_map, PMF.bind_bind]
  have hswap : ∀ {γ δ ε : Type} (p₁ : PMF γ) (p₂ : PMF δ) (f : γ → δ → PMF ε),
      p₁.bind (fun a ↦ p₂.bind (fun b ↦ f a b)) =
        p₂.bind (fun b ↦ p₁.bind (fun a ↦ f a b)) := by
    intro γ δ ε p₁ p₂ f
    refine PMF.ext fun z ↦ ?_
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_left_comm]
    exact tsum_comm
  change (bernoulliPMF _ _ _).bind (fun b ↦ ((lazyOfBehavioral B₁).step x.1 p).bind fun m₁' ↦
    ((lazyOfBehavioral B₂).step x.2.1 p).bind fun m₂' ↦
      (switchKernel _ _ _ _ _ _ b).map fun b' ↦
        (m₁', m₂', x.2.2.1 + stepCost x.1.cache p m₁'.cache,
          x.2.2.2 + stepCost x.2.1.cache p m₂'.cache, some b')) = _
  rw [hswap]; congr 1; funext m₁'
  rw [PMF.bind_map, hswap]; congr 1; funext m₂'
  rw [← PMF.map_bind]
  congr 1
  exact (switchKernel_pushforward (hedgeProb η x.2.2.1 x.2.2.2)
    (hedgeProb η (x.2.2.1 + stepCost x.1.cache p m₁'.cache)
      (x.2.2.2 + stepCost x.2.1.cache p m₂'.cache))
    (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
    (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le)

private noncomputable def expPhi {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)}
    {η : ℝ} (μ : PMF (combineStochastic B₁ B₂ η).Mem) : ℝ≥0∞ :=
  ∑' m, μ m * (cachePhi m : ℝ≥0∞)

private noncomputable def expPsi {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)}
    (η : ℝ) (μ : PMF (combineStochastic B₁ B₂ η).Mem) : ℝ≥0∞ :=
  ∑' m, μ m * ENNReal.ofReal (hedgePsi η m.cost₁ m.cost₂)

private theorem expPhi_ne_top {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)}
    {η : ℝ} {μ : PMF (combineStochastic B₁ B₂ η).Mem}
    (hvalid : ∀ m ∈ μ.support, (combineStochastic B₁ B₂ η).ValidMem m) :
    expPhi μ ≠ ⊤ := by
  have hle : expPhi μ ≤ (k : ℝ≥0∞) := by
    calc expPhi μ
        ≤ ∑' m, μ m * (k : ℝ≥0∞) := by
          refine tsum_le_tsum fun m ↦ ?_
          by_cases hm : m ∈ μ.support
          · gcongr
            have hC : m.cache.card ≤ k := (hvalid m hm).2.2.1
            have hphi : cachePhi m ≤ k := by
              unfold cachePhi; cases m.mode with
              | none => exact Nat.zero_le k
              | some _ => exact (Finset.card_le_card Finset.sdiff_subset).trans hC
            exact_mod_cast hphi
          · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
      _ = (k : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) hle

private theorem expPsi_ne_top {k : ℕ} {B₁ B₂ : BehavioralStrategy (problem α k)}
    {η : ℝ} (hη : 0 < η) {μ : PMF (combineStochastic B₁ B₂ η).Mem} {N : ℕ}
    (hbnd : ∀ m ∈ μ.support, m.cost₁ ≤ N ∧ m.cost₂ ≤ N) :
    expPsi η μ ≠ ⊤ := by
  have hle : expPsi η μ ≤ ENNReal.ofReal (Real.log 2 + η * (N : ℝ)) := by
    calc expPsi η μ
        ≤ ∑' m, μ m * ENNReal.ofReal (Real.log 2 + η * (N : ℝ)) := by
          refine tsum_le_tsum fun m ↦ ?_
          by_cases hm : m ∈ μ.support
          · gcongr
            exact (hedgePsi_le_left η m.cost₁ m.cost₂).trans (by
              have h1 : (m.cost₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hbnd m hm).1
              linarith [mul_le_mul_of_nonneg_left h1 hη.le])
          · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
      _ = ENNReal.ofReal (Real.log 2 + η * (N : ℝ)) := by
          rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- One-step expected cost + potential inequality for `combineStochastic` in `ℝ≥0∞`. -/
private theorem combineStochastic_step_potential {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) {η : ℝ} (hη : 0 < η)
    {μ : PMF (combineStochastic B₁ B₂ η).Mem}
    (hvalid : ∀ m ∈ μ.support, (combineStochastic B₁ B₂ η).ValidMem m)
    (hbal : IsHedgeBalanced η μ) (p : α) :
    let μ' := μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p
    let A := (1 + η * (k : ℝ)) / (1 - Real.exp (-η))
    (∑' m, μ m * (combineStochastic B₁ B₂ η).stepExpectedCost m p) +
      expPhi μ' + ENNReal.ofReal A * expPsi η μ ≤
      expPhi μ + ENNReal.ofReal A * expPsi η μ' := by
  intro μ' A
  have h1e_pos : 0 < 1 - Real.exp (-η) := by
    have : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hA_pos : 0 < A := div_pos (by positivity) h1e_pos
  let chargeOf :
      (lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ × Option Bool → ℝ≥0∞ :=
    fun t ↦ match t.2.2.2.2 with
    | none => 0
    | some b =>
      ∑' m₁', (lazyOfBehavioral B₁).step t.1 p m₁' *
        ∑' m₂', (lazyOfBehavioral B₂).step t.2.1 p m₂' *
          let c₁ := stepCost t.1.cache p m₁'.cache
          let c₂ := stepCost t.2.1.cache p m₂'.cache
          ((if b then c₁ else c₂ : ℕ) : ℝ≥0∞) +
            (k : ℝ≥0∞) * switchKernel (hedgeProb η t.2.2.1 t.2.2.2.1)
              (hedgeProb η (t.2.2.1 + c₁) (t.2.2.2.1 + c₂))
              (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
              (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b (!b)
  have hpt : (∑' m, μ m * (combineStochastic B₁ B₂ η).stepExpectedCost m p) + expPhi μ' ≤
      expPhi μ + ∑' m, μ m * chargeOf (stripCache m) := by
    rw [expPhi, tsum_bind_mul, ← tsum_add, expPhi, ← tsum_add]
    refine tsum_le_tsum fun m ↦ ?_
    by_cases hm : m ∈ μ.support
    · rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      obtain ⟨hv₁, hv₂, hC, hlt_eq, _, _⟩ := hvalid m hm
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isHedgeBalanced_mode_isSome hbal m hm)
      rw [BehavioralStrategy.stepExpectedCost, ← tsum_add]
      simp_rw [← mul_add]
      rw [tsum_combineStochStep_some_mul B₁ B₂ η hb p]
      dsimp only [chargeOf, stripCache]; rw [hb]
      have hsum1 : ∀ (g : (lazyOfBehavioral B₁).Mem → ℝ≥0∞),
          (cachePhi m : ℝ≥0∞) + ∑' m₁', (lazyOfBehavioral B₁).step m.mem₁ p m₁' * g m₁' =
            ∑' m₁', (lazyOfBehavioral B₁).step m.mem₁ p m₁' * ((cachePhi m : ℝ≥0∞) + g m₁') := by
        intro g
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hsum1]
      refine tsum_le_tsum fun m₁' ↦ ?_
      by_cases hm₁' : m₁' ∈ ((lazyOfBehavioral B₁).step m.mem₁ p).support
      · gcongr
        have hsum2 : ∀ (g : (lazyOfBehavioral B₂).Mem → ℝ≥0∞),
            (cachePhi m : ℝ≥0∞) + ∑' m₂', (lazyOfBehavioral B₂).step m.mem₂ p m₂' * g m₂' =
              ∑' m₂', (lazyOfBehavioral B₂).step m.mem₂ p m₂' * ((cachePhi m : ℝ≥0∞) + g m₂') := by
          intro g
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hsum2]
        refine tsum_le_tsum fun m₂' ↦ ?_
        by_cases hm₂' : m₂' ∈ ((lazyOfBehavioral B₂).step m.mem₂ p).support
        · gcongr
          obtain ⟨bm₁', hbm₁', hm₁'eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm₁'
          obtain ⟨bm₂', hbm₂', hm₂'eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm₂'
          have hbm₁_st := (B₁.valid_step p hv₁.1 bm₁' hbm₁').2
          have hbm₂_st := (B₂.valid_step p hv₂.1 bm₂' hbm₂').2
          set K := switchKernel (hedgeProb η m.cost₁ m.cost₂)
            (hedgeProb η (m.cost₁ + stepCost m.mem₁.cache p m₁'.cache)
              (m.cost₂ + stepCost m.mem₂.cache p m₂'.cache))
            (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
            (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b
          have hrhs : (cachePhi m : ℝ≥0∞) +
              (((if b then stepCost m.mem₁.cache p m₁'.cache
                  else stepCost m.mem₂.cache p m₂'.cache) : ℕ) : ℝ≥0∞) +
              (k : ℝ≥0∞) * K (!b) =
              ∑' b', K b' * ((cachePhi m : ℝ≥0∞) +
                (((if b then stepCost m.mem₁.cache p m₁'.cache
                    else stepCost m.mem₂.cache p m₂'.cache) : ℕ) : ℝ≥0∞) +
                ((if b' ≠ b then k else 0 : ℕ) : ℝ≥0∞)) := by
            rw [tsum_bool]
            have hK1 : K true + K false = 1 := apply_true_add_apply_false K
            cases b
            · simp only [Bool.not_false, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
                not_false_eq_true, ↓reduceIte, not_true_eq_false, Nat.cast_zero, add_zero]
              calc (cachePhi m : ℝ≥0∞) + (stepCost m.mem₂.cache p m₂'.cache : ℝ≥0∞) +
                    (k : ℝ≥0∞) * K true
                  = (K false + K true) *
                      ((cachePhi m : ℝ≥0∞) + (stepCost m.mem₂.cache p m₂'.cache : ℝ≥0∞)) +
                    K true * (k : ℝ≥0∞) := by
                      rw [add_comm (K false), hK1, one_mul, mul_comm (k : ℝ≥0∞)]
                _ = _ := by ring
            · simp only [Bool.not_true, ne_eq, not_true_eq_false, ↓reduceIte, Nat.cast_zero,
                add_zero, Bool.false_eq_true, not_false_eq_true]
              calc (cachePhi m : ℝ≥0∞) + (stepCost m.mem₁.cache p m₁'.cache : ℝ≥0∞) +
                    (k : ℝ≥0∞) * K false
                  = (K false + K true) *
                      ((cachePhi m : ℝ≥0∞) + (stepCost m.mem₁.cache p m₁'.cache : ℝ≥0∞)) +
                    K false * (k : ℝ≥0∞) := by
                      rw [add_comm (K false), hK1, one_mul, mul_comm (k : ℝ≥0∞)]
                _ = _ := by ring
          rw [← add_assoc, hrhs]
          refine tsum_le_tsum fun b' ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hpot := lazy_follow_step_potential b b' hC hv₁.2.2 hv₂.2.2
            hbm₁_st.2.1 hbm₁_st.2.2.1 hbm₂_st.2.1 hbm₂_st.2.2.1 hlt_eq
          have hm₁'c : m₁'.cache = lazyEvictStep k m.mem₁.cache (B₁.project bm₁') p := by
            rw [← hm₁'eq]
          have hm₂'c : m₂'.cache = lazyEvictStep k m.mem₂.cache (B₂.project bm₂') p := by
            rw [← hm₂'eq]
          rw [← hm₁'c, ← hm₂'c] at hpot
          dsimp only [combineStochastic, cachePhi]; rw [hb]
          exact_mod_cast hpot
        · simp [(PMF.apply_eq_zero_iff _ m₂').mpr hm₂']
      · simp [(PMF.apply_eq_zero_iff _ m₁').mpr hm₁']
    · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
  obtain ⟨ν, hν⟩ := hbal
  have hcharge_eq : (∑' m, μ m * chargeOf (stripCache m)) =
      ∑' x, ν x * ∑' m₁', (lazyOfBehavioral B₁).step x.1 p m₁' *
        ∑' m₂', (lazyOfBehavioral B₂).step x.2.1 p m₂' *
          let c₁ := stepCost x.1.cache p m₁'.cache
          let c₂ := stepCost x.2.1.cache p m₂'.cache
          let pOld := hedgeProb η x.2.2.1 x.2.2.2
          let pNew := hedgeProb η (x.2.2.1 + c₁) (x.2.2.2 + c₂)
          ENNReal.ofReal (pOld * (c₁ : ℝ) + (1 - pOld) * (c₂ : ℝ) + (k : ℝ) * |pNew - pOld|) := by
    rw [← tsum_map_mul μ stripCache chargeOf, hν, tsum_bind_mul]
    refine tsum_congr fun x ↦ ?_; congr 1
    rw [tsum_map_mul, tsum_bool]
    simp only [bernoulliPMF_true, bernoulliPMF_false, chargeOf, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun m₁' ↦ ?_
    rw [mul_left_comm (ENNReal.ofReal (1 - hedgeProb η x.2.2.1 x.2.2.2)),
      mul_left_comm (ENNReal.ofReal (hedgeProb η x.2.2.1 x.2.2.2)), ← mul_add]; congr 1
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun m₂' ↦ ?_
    rw [mul_left_comm (ENNReal.ofReal (1 - hedgeProb η x.2.2.1 x.2.2.2)),
      mul_left_comm (ENNReal.ofReal (hedgeProb η x.2.2.1 x.2.2.2)), ← mul_add]; congr 1
    set c₁ := stepCost x.1.cache p m₁'.cache
    set c₂ := stepCost x.2.1.cache p m₂'.cache
    set pOld := hedgeProb η x.2.2.1 x.2.2.2
    set pNew := hedgeProb η (x.2.2.1 + c₁) (x.2.2.2 + c₂)
    have hp0 := hedgeProb_pos η x.2.2.1 x.2.2.2
    have hp1 := hedgeProb_lt_one η x.2.2.1 x.2.2.2
    have hsw := switchKernel_switch_expect pOld pNew hp0 hp1
      (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le
    have hrearr :
        ENNReal.ofReal (1 - pOld) * ((c₂ : ℝ≥0∞) + (k : ℝ≥0∞) *
          switchKernel pOld pNew hp0 hp1 (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le
            false true) +
        ENNReal.ofReal pOld * ((c₁ : ℝ≥0∞) + (k : ℝ≥0∞) *
          switchKernel pOld pNew hp0 hp1 (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le
            true false) =
        ENNReal.ofReal pOld * (c₁ : ℝ≥0∞) + ENNReal.ofReal (1 - pOld) * (c₂ : ℝ≥0∞) +
          (k : ℝ≥0∞) * (ENNReal.ofReal pOld *
            switchKernel pOld pNew hp0 hp1 (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le
              true false +
            ENNReal.ofReal (1 - pOld) *
            switchKernel pOld pNew hp0 hp1 (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le
              false true) := by ring
    rw [hrearr, hsw, ← ENNReal.ofReal_natCast c₁, ← ENNReal.ofReal_natCast c₂,
      ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hpsi_eq : ENNReal.ofReal A * expPsi η μ =
      ∑' x, ν x * ∑' m₁', (lazyOfBehavioral B₁).step x.1 p m₁' *
        ∑' m₂', (lazyOfBehavioral B₂).step x.2.1 p m₂' *
          ENNReal.ofReal (A * hedgePsi η x.2.2.1 x.2.2.2) := by
    have h1 : expPsi η μ =
        ∑' t, (μ.map stripCache) t * ENNReal.ofReal (hedgePsi η t.2.2.1 t.2.2.2.1) := by
      rw [tsum_map_mul]; rfl
    rw [h1, hν, tsum_bind_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_; rw [mul_left_comm]; congr 1
    rw [tsum_map_mul]
    dsimp only
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← ENNReal.ofReal_mul hA_pos.le]
    simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hpsi'_eq : ENNReal.ofReal A * expPsi η μ' =
      ∑' x, ν x * ∑' m₁', (lazyOfBehavioral B₁).step x.1 p m₁' *
        ∑' m₂', (lazyOfBehavioral B₂).step x.2.1 p m₂' *
          ENNReal.ofReal (A * hedgePsi η (x.2.2.1 + stepCost x.1.cache p m₁'.cache)
            (x.2.2.2 + stepCost x.2.1.cache p m₂'.cache)) := by
    let psiNext :
        (lazyOfBehavioral B₁).Mem × (lazyOfBehavioral B₂).Mem × ℕ × ℕ × Option Bool → ℝ≥0∞ :=
      fun t ↦ ∑' m₁', (lazyOfBehavioral B₁).step t.1 p m₁' *
        ∑' m₂', (lazyOfBehavioral B₂).step t.2.1 p m₂' *
          ENNReal.ofReal (hedgePsi η (t.2.2.1 + stepCost t.1.cache p m₁'.cache)
            (t.2.2.2.1 + stepCost t.2.1.cache p m₂'.cache))
    have h2 : expPsi η μ' = ∑' t, (μ.map stripCache) t * psiNext t := by
      unfold expPsi; rw [tsum_bind_mul, tsum_map_mul]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ μ.support
      · congr 1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isHedgeBalanced_mode_isSome ⟨ν, hν⟩ m hm)
        rw [tsum_combineStochStep_some_mul B₁ B₂ η hb p]
        simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rfl
      · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
    rw [h2, hν, tsum_bind_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_; rw [mul_left_comm]; congr 1
    rw [tsum_map_mul]
    dsimp only [psiNext]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun m₁' ↦ ?_; rw [mul_left_comm]; congr 1
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun m₂' ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul hA_pos.le]
  have hhedge : (∑' m, μ m * chargeOf (stripCache m)) + ENNReal.ofReal A * expPsi η μ ≤
      ENNReal.ofReal A * expPsi η μ' := by
    rw [hcharge_eq, hpsi_eq, hpsi'_eq, ← tsum_add]
    refine tsum_le_tsum fun x ↦ ?_; rw [← mul_add]; gcongr
    rw [← tsum_add]; refine tsum_le_tsum fun m₁' ↦ ?_; rw [← mul_add]; gcongr
    rw [← tsum_add]; refine tsum_le_tsum fun m₂' ↦ ?_; rw [← mul_add]; gcongr
    set c₁ := stepCost x.1.cache p m₁'.cache
    set c₂ := stepCost x.2.1.cache p m₂'.cache
    set pOld := hedgeProb η x.2.2.1 x.2.2.2
    set pNew := hedgeProb η (x.2.2.1 + c₁) (x.2.2.2 + c₂)
    have hc₁ := stepCost_le_one x.1.cache p m₁'.cache
    have hc₂ := stepCost_le_one x.2.1.cache p m₂'.cache
    have hp0 : 0 ≤ pOld := (hedgeProb_pos η _ _).le
    have hp1 : 0 ≤ 1 - pOld := by linarith [hedgeProb_lt_one η x.2.2.1 x.2.2.2]
    have habs := abs_hedgeProb_step_le hη x.2.2.1 x.2.2.2 hc₁ hc₂
    have hpsi_st := hedgePsi_step η x.2.2.1 x.2.2.2 hc₁ hc₂
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hA_pos.le (hedgePsi_nonneg hη.le _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : pOld * (c₁ : ℝ) + (1 - pOld) * (c₂ : ℝ) + (k : ℝ) * |pNew - pOld| ≤
        (1 + η * (k : ℝ)) * (pOld * (c₁ : ℝ) + (1 - pOld) * (c₂ : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (1 + η * (k : ℝ)) * (pOld * (c₁ : ℝ) + (1 - pOld) * (c₂ : ℝ)) =
        A * ((1 - Real.exp (-η)) * (pOld * (c₁ : ℝ) + (1 - pOld) * (c₂ : ℝ))) := by
      dsimp only [A]; field_simp [h1e_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hpsi_st hA_pos.le]
  calc (∑' m, μ m * (combineStochastic B₁ B₂ η).stepExpectedCost m p) +
        expPhi μ' + ENNReal.ofReal A * expPsi η μ
      ≤ (expPhi μ + ∑' m, μ m * chargeOf (stripCache m)) + ENNReal.ofReal A * expPsi η μ := by
        gcongr
    _ = expPhi μ + ((∑' m, μ m * chargeOf (stripCache m)) + ENNReal.ofReal A * expPsi η μ) :=
        add_assoc _ _ _
    _ ≤ expPhi μ + ENNReal.ofReal A * expPsi η μ' := by gcongr

/-- Multi-step telescoping potential inequality for `combineStochastic`. -/
private theorem combineStochastic_multi_potential {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) {η : ℝ} (hη : 0 < η) (rs : List α) :
    ∀ (μ : PMF (combineStochastic B₁ B₂ η).Mem) (N : ℕ),
      (∀ m ∈ μ.support, (combineStochastic B₁ B₂ η).ValidMem m) →
      IsHedgeBalanced η μ →
      (∀ m ∈ μ.support, m.cost₁ ≤ N ∧ m.cost₂ ≤ N) →
      let μEnd := (combineStochastic B₁ B₂ η).runMemDist μ rs
      let A := (1 + η * (k : ℝ)) / (1 - Real.exp (-η))
      (combineStochastic B₁ B₂ η).expectedCostDist μ rs +
        expPhi μEnd + ENNReal.ofReal A * expPsi η μ ≤
        expPhi μ + ENNReal.ofReal A * expPsi η μEnd := by
  induction rs with
  | nil =>
    intro μ _ _ _ _
    have hnil : (combineStochastic B₁ B₂ η).expectedCostDist μ [] = 0 :=
      BehavioralStrategy.expectedCostDist_nil _ μ
    have hrun : (combineStochastic B₁ B₂ η).runMemDist μ [] = μ := rfl
    dsimp only
    rw [hnil, hrun, zero_add]
  | cons p rs ih =>
    intro μ N hvalid hbal hbnd
    set μ' := μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p
    set A := (1 + η * (k : ℝ)) / (1 - Real.exp (-η))
    have hvalid' : ∀ m' ∈ μ'.support, (combineStochastic B₁ B₂ η).ValidMem m' := by
      intro m' hm'
      obtain ⟨m, hm, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
      exact ((combineStochastic B₁ B₂ η).valid_step p (hvalid m hm) m' hm').1
    have hbal' : IsHedgeBalanced η μ' := isHedgeBalanced_step B₁ B₂ η hbal p
    have hbnd' : ∀ m' ∈ μ'.support, m'.cost₁ ≤ N + 1 ∧ m'.cost₂ ≤ N + 1 := by
      intro m' hm'
      obtain ⟨m, hm, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isHedgeBalanced_mode_isSome hbal m hm)
      rw [combineStochastic_step_some B₁ B₂ η hb p] at hm'
      unfold combineStochStepWithMode at hm'
      obtain ⟨m₁', _, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
      obtain ⟨m₂', _, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
      have ⟨h1, h2⟩ := hbnd m hm
      have hc₁ := stepCost_le_one m.mem₁.cache p m₁'.cache
      have hc₂ := stepCost_le_one m.mem₂.cache p m₂'.cache
      dsimp only
      exact ⟨by omega, by omega⟩
    have hstep := combineStochastic_step_potential B₁ B₂ hη hvalid hbal p
    have htail := ih μ' (N + 1) hvalid' hbal' hbnd'
    have hfin : expPhi μ' + ENNReal.ofReal A * expPsi η μ' ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨expPhi_ne_top hvalid',
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (expPsi_ne_top hη hbnd')⟩
    rw [BehavioralStrategy.expectedCostDist_cons, BehavioralStrategy.runMemDist_cons]
    have hsum :
        ((∑' m, μ m * (combineStochastic B₁ B₂ η).stepExpectedCost m p) +
          (combineStochastic B₁ B₂ η).expectedCostDist μ' rs +
          expPhi ((combineStochastic B₁ B₂ η).runMemDist μ' rs) +
          ENNReal.ofReal A * expPsi η μ) +
        (expPhi μ' + ENNReal.ofReal A * expPsi η μ') ≤
        (expPhi μ + ENNReal.ofReal A * expPsi η ((combineStochastic B₁ B₂ η).runMemDist μ' rs)) +
        (expPhi μ' + ENNReal.ofReal A * expPsi η μ') := by
      calc _ = ((∑' m, μ m * (combineStochastic B₁ B₂ η).stepExpectedCost m p) +
              expPhi μ' + ENNReal.ofReal A * expPsi η μ) +
            ((combineStochastic B₁ B₂ η).expectedCostDist μ' rs +
              expPhi ((combineStochastic B₁ B₂ η).runMemDist μ' rs) +
              ENNReal.ofReal A * expPsi η μ') := by ring
        _ ≤ (expPhi μ + ENNReal.ofReal A * expPsi η μ') +
            (expPhi μ' + ENNReal.ofReal A * expPsi η
              ((combineStochastic B₁ B₂ η).runMemDist μ' rs)) := add_le_add hstep htail
        _ = _ := by ring
    exact (ENNReal.add_le_add_iff_right hfin).mp hsum

private theorem combineStochastic_support_isSome {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) (η : ℝ)
    {μ : PMF (combineStochastic B₁ B₂ η).Mem} (hsome : ∀ m ∈ μ.support, m.mode.isSome) (p : α) :
    ∀ m' ∈ (μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p).support, m'.mode.isSome := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome m hm)
  rw [combineStochastic_step_some B₁ B₂ η hb p] at hm'
  unfold combineStochStepWithMode at hm'
  obtain ⟨_, _, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
  obtain ⟨_, _, hm'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
  simp

private theorem pmf_map_const {γ δ : Type} (p : PMF γ) (y : δ) :
    p.map (fun _ ↦ y) = PMF.pure y := by
  refine PMF.ext fun z ↦ ?_
  simp only [PMF.map_apply, PMF.pure_apply]
  by_cases hz : z = y
  · subst hz; simp [PMF.tsum_coe]
  · simp [hz]

/-- Marginal cumulative cost tracking for the first simulated strategy `lazyOfBehavioral B₁`. -/
private theorem combineStochastic_exp_cost₁ {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) (η : ℝ) (rs : List α) :
    ∀ (μ : PMF (combineStochastic B₁ B₂ η).Mem),
      (∀ m ∈ μ.support, m.mode.isSome) →
      (∑' m, (combineStochastic B₁ B₂ η).runMemDist μ rs m * (m.cost₁ : ℝ≥0∞)) =
        (∑' m, μ m * (m.cost₁ : ℝ≥0∞)) +
          (lazyOfBehavioral B₁).expectedCostDist (μ.map (·.mem₁)) rs := by
  induction rs with
  | nil =>
    intro μ _
    have hnil : (lazyOfBehavioral B₁).expectedCostDist (μ.map (·.mem₁)) [] = 0 :=
      BehavioralStrategy.expectedCostDist_nil _ _
    have hrun : (combineStochastic B₁ B₂ η).runMemDist μ [] = μ := rfl
    rw [hnil, hrun, add_zero]
  | cons p rs ih =>
    intro μ hsome
    set μ' := μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p
    have hmap₁ : μ'.map (·.mem₁) =
        (μ.map (·.mem₁)).bind fun m₁ ↦ (lazyOfBehavioral B₁).step m₁ p := by
      rw [PMF.map_bind, PMF.bind_map]
      refine PMF.ext fun z ↦ ?_; rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ μ.support
      · congr 1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome m hm)
        rw [combineStochastic_step_some B₁ B₂ η hb p]
        unfold combineStochStepWithMode
        change (PMF.map (fun x : CombineStochMem B₁ B₂ ↦ x.mem₁) _) z = _
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const]
        have h2 : ∀ m₁' : (lazyOfBehavioral B₁).Mem,
            ((lazyOfBehavioral B₂).step m.mem₂ p).bind (fun _ ↦ PMF.pure m₁') = PMF.pure m₁' := by
          intro m₁'; refine PMF.ext fun y ↦ ?_
          simp only [PMF.bind_apply, PMF.pure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        simp_rw [h2, PMF.bind_pure]
      · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
    have hcost_step : (∑' m', μ' m' * (m'.cost₁ : ℝ≥0∞)) =
        (∑' m, μ m * (m.cost₁ : ℝ≥0∞)) +
          ∑' m₁, (μ.map (·.mem₁)) m₁ * (lazyOfBehavioral B₁).stepExpectedCost m₁ p := by
      rw [tsum_bind_mul, tsum_map_mul, ← tsum_add]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ μ.support
      · rw [← mul_add]; congr 1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome m hm)
        rw [tsum_combineStochStep_some_mul B₁ B₂ η hb p]
        have h1 : ∀ (m₁' : (lazyOfBehavioral B₁).Mem),
            (∑' m₂', (lazyOfBehavioral B₂).step m.mem₂ p m₂' *
              ∑' b', switchKernel (hedgeProb η m.cost₁ m.cost₂)
                (hedgeProb η (m.cost₁ + stepCost m.mem₁.cache p m₁'.cache)
                  (m.cost₂ + stepCost m.mem₂.cache p m₂'.cache))
                (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
                (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b b' *
                ((m.cost₁ + stepCost m.mem₁.cache p m₁'.cache : ℕ) : ℝ≥0∞)) =
            (m.cost₁ : ℝ≥0∞) + (stepCost m.mem₁.cache p m₁'.cache : ℝ≥0∞) := by
          intro m₁'
          simp_rw [Nat.cast_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        simp_rw [h1, mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rfl
      · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
    rw [BehavioralStrategy.runMemDist_cons,
      ih μ' (combineStochastic_support_isSome B₁ B₂ η hsome p),
      hcost_step, hmap₁, BehavioralStrategy.expectedCostDist_cons, add_assoc]

/-- Marginal cumulative cost tracking for the second simulated strategy `lazyOfBehavioral B₂`. -/
private theorem combineStochastic_exp_cost₂ {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) (η : ℝ) (rs : List α) :
    ∀ (μ : PMF (combineStochastic B₁ B₂ η).Mem),
      (∀ m ∈ μ.support, m.mode.isSome) →
      (∑' m, (combineStochastic B₁ B₂ η).runMemDist μ rs m * (m.cost₂ : ℝ≥0∞)) =
        (∑' m, μ m * (m.cost₂ : ℝ≥0∞)) +
          (lazyOfBehavioral B₂).expectedCostDist (μ.map (·.mem₂)) rs := by
  induction rs with
  | nil =>
    intro μ _
    have hnil : (lazyOfBehavioral B₂).expectedCostDist (μ.map (·.mem₂)) [] = 0 :=
      BehavioralStrategy.expectedCostDist_nil _ _
    have hrun : (combineStochastic B₁ B₂ η).runMemDist μ [] = μ := rfl
    rw [hnil, hrun, add_zero]
  | cons p rs ih =>
    intro μ hsome
    set μ' := μ.bind fun m ↦ (combineStochastic B₁ B₂ η).step m p
    have hmap₂ : μ'.map (·.mem₂) =
        (μ.map (·.mem₂)).bind fun m₂ ↦ (lazyOfBehavioral B₂).step m₂ p := by
      rw [PMF.map_bind, PMF.bind_map]
      refine PMF.ext fun z ↦ ?_; rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ μ.support
      · congr 1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome m hm)
        rw [combineStochastic_step_some B₁ B₂ η hb p]
        unfold combineStochStepWithMode
        change (PMF.map (fun x : CombineStochMem B₁ B₂ ↦ x.mem₂) _) z = _
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, PMF.bind_pure]
        rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
    have hcost_step : (∑' m', μ' m' * (m'.cost₂ : ℝ≥0∞)) =
        (∑' m, μ m * (m.cost₂ : ℝ≥0∞)) +
          ∑' m₂, (μ.map (·.mem₂)) m₂ * (lazyOfBehavioral B₂).stepExpectedCost m₂ p := by
      rw [tsum_bind_mul, tsum_map_mul, ← tsum_add]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ μ.support
      · rw [← mul_add]; congr 1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome m hm)
        rw [tsum_combineStochStep_some_mul B₁ B₂ η hb p]
        have h1 : ∀ (m₁' : (lazyOfBehavioral B₁).Mem),
            (∑' m₂', (lazyOfBehavioral B₂).step m.mem₂ p m₂' *
              ∑' b', switchKernel (hedgeProb η m.cost₁ m.cost₂)
                (hedgeProb η (m.cost₁ + stepCost m.mem₁.cache p m₁'.cache)
                  (m.cost₂ + stepCost m.mem₂.cache p m₂'.cache))
                (hedgeProb_pos η _ _) (hedgeProb_lt_one η _ _)
                (hedgeProb_pos η _ _).le (hedgeProb_lt_one η _ _).le b b' *
                ((m.cost₂ + stepCost m.mem₂.cache p m₂'.cache : ℕ) : ℝ≥0∞)) =
            (m.cost₂ : ℝ≥0∞) + (lazyOfBehavioral B₂).stepExpectedCost m.mem₂ p := by
          intro m₁'
          simp_rw [Nat.cast_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rfl
        simp_rw [h1, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
    rw [BehavioralStrategy.runMemDist_cons,
      ih μ' (combineStochastic_support_isSome B₁ B₂ η hsome p),
      hcost_step, hmap₂, BehavioralStrategy.expectedCostDist_cons, add_assoc]

/-- Quantitative expected-cost bound for `combineStochastic B₁ B₂ η` for any `η > 0`. -/
theorem combineStochastic_expectedCost_le {k : ℕ}
    (B₁ B₂ : BehavioralStrategy (problem α k)) {η : ℝ} (hη : 0 < η)
    {s₀ : Finset α} (hs₀ : ValidCache k s₀) (reqs : List α) :
    let A := (1 + η * (k : ℝ)) / (1 - Real.exp (-η))
    (combineStochastic B₁ B₂ η).expectedCost s₀ reqs ≤
      ENNReal.ofReal (A * η) * min (B₁.expectedCost s₀ reqs) (B₂.expectedCost s₀ reqs) +
        ENNReal.ofReal (A * Real.log 2) := by
  intro A
  cases reqs with
  | nil =>
    change (0 : ℝ≥0∞) ≤ _
    exact zero_le
  | cons p rs =>
    let initFn : Bool → (combineStochastic B₁ B₂ η).Mem := fun b ↦
      ⟨(lazyOfBehavioral B₁).init s₀, (lazyOfBehavioral B₂).init s₀, 0, 0, some b, s₀⟩
    let initDist : PMF (combineStochastic B₁ B₂ η).Mem :=
      (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map initFn
    have hstart : (combineStochastic B₁ B₂ η).expectedCost s₀ (p :: rs) =
        (combineStochastic B₁ B₂ η).expectedCostDist initDist (p :: rs) := by
      rw [BehavioralStrategy.expectedCost, BehavioralStrategy.expectedCostFrom_cons,
        BehavioralStrategy.expectedCostDist, tsum_map_mul]
      let m0 : CombineStochMem B₁ B₂ := (combineStochastic B₁ B₂ η).init s₀
      let f0 : CombineStochMem B₁ B₂ → ℝ≥0∞ := fun x ↦
        (stepCost s₀ p x.cache : ℝ≥0∞) + (combineStochastic B₁ B₂ η).expectedCostFrom x rs
      change (∑' x : CombineStochMem B₁ B₂,
        ((bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).bind fun b ↦
          combineStochStepWithMode B₁ B₂ η m0 b p) x * f0 x) = _
      rw [tsum_bind_mul]
      rfl
    have hvalid0 : ∀ m ∈ initDist.support, (combineStochastic B₁ B₂ η).ValidMem m := by
      intro m hm; obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      exact ((combineStochastic B₁ B₂ η).valid_init hs₀).1
    have hbal0 : IsHedgeBalanced η initDist := by
      refine ⟨PMF.pure ((lazyOfBehavioral B₁).init s₀, (lazyOfBehavioral B₂).init s₀, 0, 0), ?_⟩
      dsimp only [initDist]; rw [PMF.map_comp, PMF.pure_bind]; congr 1
      exact ext_bool (by simp [hedgeProb_zero_zero])
    have hbnd0 : ∀ m ∈ initDist.support, m.cost₁ ≤ 0 ∧ m.cost₂ ≤ 0 := by
      intro m hm; obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      exact ⟨le_rfl, le_rfl⟩
    have hphi0 : expPhi initDist = 0 := by
      unfold expPhi initDist; rw [tsum_map_mul]; simp [initFn, cachePhi, lazyOfBehavioral]
    have hpsi0 : expPsi η initDist = 0 := by
      unfold expPsi initDist; rw [tsum_map_mul]; simp [initFn, hedgePsi_zero_zero]
    have hmulti : (combineStochastic B₁ B₂ η).expectedCostDist initDist (p :: rs) +
        expPhi ((combineStochastic B₁ B₂ η).runMemDist initDist (p :: rs)) +
        ENNReal.ofReal A * expPsi η initDist ≤
        expPhi initDist +
          ENNReal.ofReal A * expPsi η ((combineStochastic B₁ B₂ η).runMemDist initDist (p :: rs)) :=
      combineStochastic_multi_potential B₁ B₂ hη (p :: rs) initDist 0 hvalid0 hbal0 hbnd0
    rw [hphi0, hpsi0, mul_zero, zero_add, add_zero] at hmulti
    set μEnd := (combineStochastic B₁ B₂ η).runMemDist initDist (p :: rs)
    have hcost_le_psi : (combineStochastic B₁ B₂ η).expectedCost s₀ (p :: rs) ≤
        ENNReal.ofReal A * expPsi η μEnd := by
      rw [hstart]; exact (le_add_right le_rfl).trans hmulti
    have h1e_pos : 0 < 1 - Real.exp (-η) := by
      have : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
    have hA_pos : 0 < A := div_pos (by positivity) h1e_pos
    have hsome0 := isHedgeBalanced_mode_isSome hbal0
    have hcost₁_eq : (∑' m, μEnd m * (m.cost₁ : ℝ≥0∞)) =
        (lazyOfBehavioral B₁).expectedCost s₀ (p :: rs) := by
      rw [combineStochastic_exp_cost₁ B₁ B₂ η (p :: rs) initDist hsome0]
      have hmap₁0 : initDist.map (·.mem₁) = PMF.pure ((lazyOfBehavioral B₁).init s₀) := by
        dsimp only [initDist]; rw [PMF.map_comp]; exact pmf_map_const _ _
      have hz : (∑' m, initDist m * (m.cost₁ : ℝ≥0∞)) = 0 := by
        dsimp only [initDist]; rw [tsum_map_mul]; simp [initFn]
      rw [hmap₁0, BehavioralStrategy.expectedCostDist_pure, hz, zero_add]; rfl
    have hcost₂_eq : (∑' m, μEnd m * (m.cost₂ : ℝ≥0∞)) =
        (lazyOfBehavioral B₂).expectedCost s₀ (p :: rs) := by
      rw [combineStochastic_exp_cost₂ B₁ B₂ η (p :: rs) initDist hsome0]
      have hmap₂0 : initDist.map (·.mem₂) = PMF.pure ((lazyOfBehavioral B₂).init s₀) := by
        dsimp only [initDist]; rw [PMF.map_comp]; exact pmf_map_const _ _
      have hz : (∑' m, initDist m * (m.cost₂ : ℝ≥0∞)) = 0 := by
        dsimp only [initDist]; rw [tsum_map_mul]; simp [initFn]
      rw [hmap₂0, BehavioralStrategy.expectedCostDist_pure, hz, zero_add]; rfl
    have hle_of : ∀ (f : (combineStochastic B₁ B₂ η).Mem → ℕ)
        (B : BehavioralStrategy (problem α k)),
        (∀ m, hedgePsi η m.cost₁ m.cost₂ ≤ Real.log 2 + η * (f m : ℝ)) →
        (∑' m, μEnd m * (f m : ℝ≥0∞)) = (lazyOfBehavioral B).expectedCost s₀ (p :: rs) →
        (combineStochastic B₁ B₂ η).expectedCost s₀ (p :: rs) ≤
          ENNReal.ofReal (A * η) * B.expectedCost s₀ (p :: rs) +
            ENNReal.ofReal (A * Real.log 2) := by
      intro f B hf hfeq
      refine hcost_le_psi.trans ?_
      calc ENNReal.ofReal A * expPsi η μEnd
          ≤ ENNReal.ofReal A *
              ∑' m, μEnd m * (ENNReal.ofReal (Real.log 2) + ENNReal.ofReal η * (f m : ℝ≥0∞)) := by
            unfold expPsi
            gcongr with m
            calc ENNReal.ofReal (hedgePsi η m.cost₁ m.cost₂)
                ≤ ENNReal.ofReal (Real.log 2 + η * (f m : ℝ)) := ENNReal.ofReal_le_ofReal (hf m)
              _ = ENNReal.ofReal (Real.log 2) + ENNReal.ofReal η * (f m : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_add (Real.log_nonneg (by norm_num)) (by positivity),
                    ENNReal.ofReal_mul hη.le, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal A *
              (ENNReal.ofReal (Real.log 2) + ENNReal.ofReal η * (∑' m, μEnd m * (f m : ℝ≥0∞))) := by
            congr 1
            simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, μEnd.tsum_coe, one_mul,
              mul_left_comm (μEnd _), ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (A * η) * (lazyOfBehavioral B).expectedCost s₀ (p :: rs) +
              ENNReal.ofReal (A * Real.log 2) := by
            rw [hfeq, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hA_pos.le,
              ← ENNReal.ofReal_mul hA_pos.le, add_comm]
        _ ≤ ENNReal.ofReal (A * η) * B.expectedCost s₀ (p :: rs) +
              ENNReal.ofReal (A * Real.log 2) := by
            gcongr; exact lazyOfBehavioral_expectedCost_le B hs₀ (p :: rs)
    have hle₁ := hle_of (·.cost₁) B₁ (fun m ↦ hedgePsi_le_left η m.cost₁ m.cost₂) hcost₁_eq
    have hle₂ := hle_of (·.cost₂) B₂ (fun m ↦ hedgePsi_le_right η m.cost₁ m.cost₂) hcost₂_eq
    rcases le_total (B₁.expectedCost s₀ (p :: rs)) (B₂.expectedCost s₀ (p :: rs)) with h | h
    · rw [min_eq_left h]; exact hle₁
    · rw [min_eq_right h]; exact hle₂

/-- **Theorem 2.2 (`theorem_combining_stohastic`)**: For any two behavioral randomized paging
strategies `B₁, B₂` and any `γ ∈ (0, 1/4)`, there exists a behavioral randomized paging strategy
`B` such that on every admissible initial cache `s₀` and request sequence `reqs`,
`E[OBJ_B] ≤ (1 + γ) · min(E[OBJ_{B₁}], E[OBJ_{B₂}]) + 4 γ⁻¹ k`. -/
theorem theorem_combining_stohastic {k : ℕ} (B₁ B₂ : BehavioralStrategy (problem α k))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ < 1 / 4) :
    ∃ B : BehavioralStrategy (problem α k), ∀ (s₀ : Finset α), ValidCache k s₀ →
      ∀ (reqs : List α),
        B.expectedCost s₀ reqs ≤
          ENNReal.ofReal (1 + γ) * min (B₁.expectedCost s₀ reqs) (B₂.expectedCost s₀ reqs) +
            ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ)) := by
  let η : ℝ := γ / (2 * ((k : ℝ) + 1))
  have hη : 0 < η := by positivity
  refine ⟨combineStochastic B₁ B₂ η, fun s₀ hs₀ reqs ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases reqs with
    | nil =>
      change (0 : ℝ≥0∞) ≤ _
      exact zero_le
    | cons p _ =>
      exfalso
      obtain ⟨m', hm'⟩ := (B₁.step (B₁.init s₀) p).support_nonempty
      have hst := (B₁.valid_step p (B₁.valid_init hs₀).1 m' hm').2
      have hpos : 0 < (B₁.project m').card := Finset.card_pos.mpr ⟨p, hst.2.2.1⟩
      have hle0 : (B₁.project m').card ≤ 0 := hst.2.1
      omega
  · have hbound : (combineStochastic B₁ B₂ η).expectedCost s₀ reqs ≤
        ENNReal.ofReal (((1 + η * (k : ℝ)) / (1 - Real.exp (-η))) * η) *
          min (B₁.expectedCost s₀ reqs) (B₂.expectedCost s₀ reqs) +
        ENNReal.ofReal (((1 + η * (k : ℝ)) / (1 - Real.exp (-η))) * Real.log 2) :=
      combineStochastic_expectedCost_le B₁ B₂ hη hs₀ reqs
    set A := (1 + η * (k : ℝ)) / (1 - Real.exp (-η))
    have h1e_pos : 0 < 1 - Real.exp (-η) := by
      have : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
    have hfrac : η / (1 - Real.exp (-η)) ≤ 1 + η := by
      have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
      have h2 : Real.exp (-η) * (1 + η) ≤ 1 := by
        rw [Real.exp_neg]
        calc (Real.exp η)⁻¹ * (1 + η) ≤ (Real.exp η)⁻¹ * Real.exp η := by gcongr
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos η).ne'
      exact (div_le_iff₀ h1e_pos).mpr (by nlinarith)
    have hAη : A * η ≤ 1 + γ := by
      have hAη_eq : A * η = (1 + η * (k : ℝ)) * (η / (1 - Real.exp (-η))) := by
        dsimp only [A]; ring
      rw [hAη_eq]
      have h1 : (1 + η * (k : ℝ)) * (η / (1 - Real.exp (-η))) ≤ (1 + η * (k : ℝ)) * (1 + η) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hηk1 : η * ((k : ℝ) + 1) = γ / 2 := by dsimp only [η]; field_simp [hk1.ne']
      have hη_le : η ≤ γ / 2 := by
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc η ≤ η * ((k : ℝ) + 1) := le_mul_of_one_le_right hη.le hk_ge
          _ = γ / 2 := hηk1
      have hη2k : η * η * (k : ℝ) ≤ γ / 2 := by
        calc η * η * (k : ℝ) ≤ η * (η * ((k : ℝ) + 1)) := by nlinarith
          _ = η * (γ / 2) := by rw [hηk1]
          _ ≤ (γ / 2) * (γ / 2) := by gcongr
          _ ≤ γ / 2 := by nlinarith
      nlinarith
    have hAlog : A * Real.log 2 ≤ 4 * γ⁻¹ * (k : ℝ) := by
      have hlog2 : Real.log 2 ≤ 4 / 5 := by
        have hstep : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
          linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
        have hpow : (2 : ℝ) ≤ Real.exp (4 / 5) := by
          calc (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp (1 / 5)) ^ 4 := by gcongr
            _ = Real.exp (4 / 5) := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_log (by norm_num) hpow).trans_eq (Real.log_exp (4 / 5))
      have hAη_div : A = (A * η) / η := by field_simp [hη.ne']
      have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hA_le : A ≤ 5 * γ⁻¹ * (k : ℝ) := by
        rw [hAη_div]
        have h1 : (A * η) / η ≤ (1 + γ) / η := div_le_div_of_nonneg_right hAη hη.le
        have h2 : (1 + γ) / η = (1 + γ) * (2 * ((k : ℝ) + 1)) * γ⁻¹ := by
          dsimp only [η]; field_simp [hγ0.ne']
        rw [h2] at h1
        have hinv : 0 < γ⁻¹ := inv_pos.mpr hγ0
        have h3 : (1 + γ) * (2 * ((k : ℝ) + 1)) * γ⁻¹ ≤ (5 / 4) * (4 * (k : ℝ)) * γ⁻¹ := by
          have h1g : 1 + γ ≤ 5 / 4 := by linarith
          have h2k : 2 * ((k : ℝ) + 1) ≤ 4 * (k : ℝ) := by linarith
          have hnn1 : 0 ≤ 1 + γ := by linarith
          have hnn2 : 0 ≤ 2 * ((k : ℝ) + 1) := by positivity
          have hmul : (1 + γ) * (2 * ((k : ℝ) + 1)) ≤ (5 / 4) * (4 * (k : ℝ)) :=
            mul_le_mul h1g h2k hnn2 (by norm_num)
          exact mul_le_mul_of_nonneg_right hmul hinv.le
        linarith
      have hA_nn : 0 ≤ A := div_nonneg (by positivity) h1e_pos.le
      calc A * Real.log 2 ≤ A * (4 / 5) := mul_le_mul_of_nonneg_left hlog2 hA_nn
        _ ≤ (5 * γ⁻¹ * (k : ℝ)) * (4 / 5) := by gcongr
        _ = 4 * γ⁻¹ * (k : ℝ) := by ring
    refine hbound.trans ?_
    gcongr

/-- **Theorem 2.2 (`theorem_combining_stohastic`, deterministic input case)**: Specialization of
`theorem_combining_stohastic` to two deterministic paging strategies `S₁, S₂`. -/
theorem theorem_combining_stohastic_det {k : ℕ} (S₁ S₂ : DetStrategy (problem α k))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ < 1 / 4) :
    ∃ B : BehavioralStrategy (problem α k), ∀ (s₀ : Finset α), ValidCache k s₀ →
      ∀ (reqs : List α),
        B.expectedCost s₀ reqs ≤
          ENNReal.ofReal (1 + γ) * (min (S₁.cost s₀ reqs) (S₂.cost s₀ reqs) : ℝ≥0∞) +
            ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ)) := by
  obtain ⟨B, hB⟩ := theorem_combining_stohastic
    (BehavioralStrategy.ofDetStrategy S₁) (BehavioralStrategy.ofDetStrategy S₂) hγ0 hγ4
  refine ⟨B, fun s₀ hs₀ reqs ↦ ?_⟩
  have h := hB s₀ hs₀ reqs
  rw [BehavioralStrategy.expectedCost_ofDetStrategy S₁ hs₀,
    BehavioralStrategy.expectedCost_ofDetStrategy S₂ hs₀] at h
  rcases le_total (S₁.cost s₀ reqs) (S₂.cost s₀ reqs) with hle | hle
  · have hcast : (S₁.cost s₀ reqs : ℝ≥0∞) ≤ (S₂.cost s₀ reqs : ℝ≥0∞) := Nat.cast_le.mpr hle
    simpa [min_eq_left hle, min_eq_left hcast] using h
  · have hcast : (S₂.cost s₀ reqs : ℝ≥0∞) ≤ (S₁.cost s₀ reqs : ℝ≥0∞) := Nat.cast_le.mpr hle
    simpa [min_eq_right hle, min_eq_right hcast] using h

end StochasticCombining

end Papers.arxiv_2410_01760
