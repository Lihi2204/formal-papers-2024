module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Pehrson, "Computing Your Ideal
   Haircut Routine", arXiv:2412.14066, https://arxiv.org/abs/2412.14066. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14066.Defs
public import Papers.arxiv_2412_14066.HaircutModel
public import Papers.arxiv_2412_14066.Markov
public import Papers.arxiv_2412_14066.RattinessAndGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Count

/-!
# Haircut Process Rattiness, Ideal Haircut Routine, and Joint Non-Vacuity

This module completes the formalization of `arXiv:2412.14066` (*Computing Your Ideal Haircut
Routine* by Blake Pehrson) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), covering:

* **Bounded inter-renewal time behavior**: a timing process cannot reach any essential upper bound
  on its inter-renewal times.
* **Rattiness of a regular haircut process**: piecewise closed-form formula for `R(H_t)` on
  `[0, s)` and `[s + n * i, s + (n + 1) * i)`, together with the non-zero expectation and finite
  second-moment domain guards from the definition of rattiness and explicit boundary zero-mean
  lemmas at `t = 0` and at `t = s + n * i` when `ℓ = 0`.
* **Ideal haircut routine**: existence, uniqueness, explicit formulas, proportionality and scaling
  properties, comfort-interval invariance, and frugal period-maximality of `(ℓ*, i*)` solving
  `g(λ ℓ / r) = a` and `g(λ (ℓ / r + i)) = b` for `0 ≤ a < b < 1`, plus the `b = 1` boundary.
* **Joint non-vacuity**: simultaneous realization of all Markov, distributional, rattiness, and
  optimal-routine theorems on the canonical infinite-product exponential renewal space
  `(ℕ → ℝ≥0, expRenewalMeasure lam)` and on the empirical adult scalp hair growth parameters.

## Main declarations

* `Papers.«arxiv-2412.14066».timingProcess_lt_of_forall_le`,
  `Papers.«arxiv-2412.14066».ae_timingProcess_lt_of_ae_le`.
* `Papers.«arxiv-2412.14066».haircutIntervalIndex`,
  `Papers.«arxiv-2412.14066».existsUnique_mem_Ico_regularHaircut`.
* `Papers.«arxiv-2412.14066».memLp_haircutProcess_of_expMeasure`,
  `Papers.«arxiv-2412.14066».integral_haircutProcess_pos_of_lt`,
  `Papers.«arxiv-2412.14066».integral_haircutProcess_pos_of_mem_Ico`,
  `Papers.«arxiv-2412.14066».integral_haircutProcess_zero`,
  `Papers.«arxiv-2412.14066».integral_haircutProcess_at_haircut_of_cutoff_zero`,
  `Papers.«arxiv-2412.14066».rattiness_haircutProcess_of_lt`,
  `Papers.«arxiv-2412.14066».rattiness_haircutProcess_of_mem_Ico`,
  `Papers.«arxiv-2412.14066».rattiness_haircutProcess_of_expMeasure`.
* `Papers.«arxiv-2412.14066».idealCutoff`, `Papers.«arxiv-2412.14066».idealInterval`,
  `Papers.«arxiv-2412.14066».idealCutoffNN`, `Papers.«arxiv-2412.14066».idealIntervalNN`,
  `Papers.«arxiv-2412.14066».existsUnique_idealHaircut`,
  `Papers.«arxiv-2412.14066».idealInterval_ge_of_rattinessScale_bounds`,
  `Papers.«arxiv-2412.14066».rattiness_idealHaircutProcess_mem_Ico`,
  `Papers.«arxiv-2412.14066».tendsto_rattiness_idealHaircutProcess_left`,
  `Papers.«arxiv-2412.14066».idealInterval_ge_of_haircutProcess_rattiness`.
* `Papers.«arxiv-2412.14066».haircutModel_joint_nonvacuity`,
  `Papers.«arxiv-2412.14066».haircutModel_empirical_witness`.

## Source correspondence

* `main.tex`:
  * `\label{rem:natural behavior}` (`main.tex:252-254`):
    `timingProcess_lt_of_forall_le`, `ae_timingProcess_lt_of_ae_le`.
  * `\label{the:rattiness of haircut process}` (`main.tex:584-594`):
    `rattiness_haircutProcess_of_lt`, `rattiness_haircutProcess_of_mem_Ico`,
    `rattiness_haircutProcess_of_expMeasure`, plus boundary zero-mean lemmas
    `integral_haircutProcess_zero` and `integral_haircutProcess_at_haircut_of_cutoff_zero`.
  * Section 4.2 (`main.tex:596-613`): `idealCutoff`, `idealInterval`, `existsUnique_idealHaircut`,
    `idealInterval_ge_of_rattinessScale_bounds`, `rattiness_idealHaircutProcess_mem_Ico`,
    `idealInterval_ge_of_haircutProcess_rattiness`, `not_exists_rattinessScale_eq_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_14066

open TauCeti.Probability

section BoundedInterRenewals

/-- Pathwise version of boundedness below the inter-renewal upper bound: if `Y_n → ∞` along `ω`
and every inter-renewal time `X n ω ≤ L`, then `Z_t(ω) < L` for all `t ≥ 0`. -/
theorem timingProcess_lt_of_forall_le {Ω : Type*} {X : ℕ → Ω → ℝ≥0} {ω : Ω} {L : ℝ≥0}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) (hle : ∀ n, X n ω ≤ L) (t : ℝ≥0) :
    timingProcess X t ω < L := by
  set m := renewalCountNat X t ω
  have hle_m : arrival X m ω ≤ t := arrival_renewalCountNat_le hω t
  have hlt_m : t < arrival X m ω + X m ω := by
    simpa [arrival_succ] using lt_arrival_renewalCountNat_succ hω t
  have hsub : t - arrival X m ω < X m ω :=
    (tsub_lt_iff_left hle_m).2 (by simpa [add_comm] using hlt_m)
  rw [timingProcess_eq_sub_arrival hω t]
  exact hsub.trans_le (hle m)

/-- Almost sure version of boundedness below the inter-renewal upper bound: if i.i.d.
inter-renewal times satisfy `P {X_0 = 0} < 1` and `X_0 ≤ L` almost surely, then almost surely
`Z_t < L` for every `t ≥ 0`, so `Z_t` never hits `L`. -/
theorem ae_timingProcess_lt_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ≥0} (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} < 1) {L : ℝ≥0} (hae : ∀ᵐ ω ∂P, X 0 ω ≤ L) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, timingProcess X t ω < L := by
  have hae_n : ∀ n : ℕ, ∀ᵐ ω ∂P, X n ω ≤ L := fun n ↦ by
    rw [ae_iff]
    have h0 : P {ω | ¬ X 0 ω ≤ L} = 0 := ae_iff.1 hae
    have hset : ∀ k, {ω | ¬ X k ω ≤ L} = X k ⁻¹' Ioi L := fun k ↦ by ext ω; simp
    rw [hset n, (hid n).measure_mem_eq measurableSet_Ioi, ← hset 0, h0]
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, X n ω ≤ L := ae_all_iff.2 hae_n
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hpos, hae_all] with ω hω hle t
  exact timingProcess_lt_of_forall_le hω hle t

end BoundedInterRenewals

section HaircutRattiness

/-- Interval index `n = ⌊(t - s) / i⌋` locating `t ≥ s` in `[s + n * i, s + (n + 1) * i)` for
regular haircuts of period `i > 0`. -/
def haircutIntervalIndex (s i t : ℝ≥0) : ℕ :=
  Nat.floor (((t : ℝ) - s) / i)

lemma haircutIntervalIndex_def (s i t : ℝ≥0) :
    haircutIntervalIndex s i t = Nat.floor (((t : ℝ) - s) / i) :=
  (rfl)

/-- For `i > 0` and `s ≤ t`, `t` belongs to `[s + n * i, s + (n + 1) * i)` where
`n = haircutIntervalIndex s i t`. -/
lemma mem_Ico_haircutIntervalIndex {s i t : ℝ≥0} (hi : 0 < i) (ht : s ≤ t) :
    t ∈ Set.Ico (s + haircutIntervalIndex s i t * i)
      (s + (haircutIntervalIndex s i t + 1) * i) := by
  set n := haircutIntervalIndex s i t
  have hi_pos : (0 : ℝ) < i := NNReal.coe_pos.mpr hi
  have hnonneg : 0 ≤ ((t : ℝ) - s) / i :=
    div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht)) hi_pos.le
  have hlo : (n : ℝ) ≤ ((t : ℝ) - s) / i := Nat.floor_le hnonneg
  have hhi : ((t : ℝ) - s) / i < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo' : (s : ℝ) + (n : ℝ) * i ≤ t := by
    have := (le_div_iff₀ hi_pos).1 hlo
    linarith
  have hhi' : (t : ℝ) < s + ((n : ℝ) + 1) * i := by
    have := (div_lt_iff₀ hi_pos).1 hhi
    linarith
  refine ⟨?_, ?_⟩
  · exact_mod_cast hlo'
  · exact_mod_cast hhi'

/-- Uniqueness of the regular haircut interval index `n` with `t ∈ [s + n * i, s + (n + 1) * i)`. -/
lemma eq_haircutIntervalIndex_of_mem_Ico {s i t : ℝ≥0} (hi : 0 < i) {n : ℕ}
    (ht : t ∈ Set.Ico (s + n * i) (s + (n + 1) * i)) :
    n = haircutIntervalIndex s i t := by
  have hi_pos : (0 : ℝ) < i := NNReal.coe_pos.mpr hi
  have hlo : (n : ℝ) ≤ ((t : ℝ) - s) / i := by
    rw [le_div_iff₀ hi_pos]
    have ht1 : (s : ℝ) + (n : ℝ) * i ≤ t := by exact_mod_cast ht.1
    linarith
  have hhi : ((t : ℝ) - s) / i < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hi_pos]
    have ht2 : (t : ℝ) < s + ((n : ℝ) + 1) * i := by exact_mod_cast ht.2
    linarith
  rw [haircutIntervalIndex_def]
  exact ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hlo)).2 ⟨hlo, hhi⟩).symm

/-- Every `t ≥ s` lies in a unique regular haircut interval `[s + n * i, s + (n + 1) * i)` when
`i > 0`. -/
theorem existsUnique_mem_Ico_regularHaircut {s i t : ℝ≥0} (hi : 0 < i) (ht : s ≤ t) :
    ∃! n : ℕ, t ∈ Set.Ico (s + n * i) (s + (n + 1) * i) :=
  ⟨haircutIntervalIndex s i t, mem_Ico_haircutIntervalIndex hi ht,
    fun _ hn ↦ eq_haircutIntervalIndex_of_mem_Ico hi hn⟩

section HaircutMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- `H_t` is square-integrable (`MemLp · 2 P`) for all `t ≥ 0` under regular haircuts. -/
theorem memLp_haircutProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (t : ℝ≥0) :
    MemLp (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) 2 P := by
  by_cases hts : t < s
  · have hid := identDistrib_haircutProcess_of_lt (P := P) hX (r := r) (ℓ := ℓ) (i := i) hts
    exact (hid.memLp_iff).2 (memLp_growingProcess_of_expMeasure r hX hindep hlaw t)
  · have hst : s ≤ t := not_lt.mp hts
    set n := haircutIntervalIndex s i t
    have hmem := mem_Ico_haircutIntervalIndex hi hst
    have hid := identDistrib_haircutProcess_of_expMeasure hX hindep hlaw hr hi hle n hmem
    exact (hid.memLp_iff).2
      (memLp_growingProcess_of_expMeasure r hX hindep hlaw (ℓ / r + (t - (s + n * i))))

/-- Before the first haircut (`t < s`), `𝔼[H_t] = 𝔼[G_t]`. -/
theorem integral_haircutProcess_of_lt
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i t : ℝ≥0} (ht : t < s) :
    ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P =
      ((r : ℝ) / lam) * (1 - Real.exp (-(lam * t))) := by
  have hid := identDistrib_haircutProcess_of_lt (P := P) hX (r := r) (ℓ := ℓ) (i := i) ht
  rw [hid.integral_eq, integral_growingProcess_of_expMeasure r hX hindep hlaw t]

/-- For `0 < r` and `0 < t < s`, `𝔼[H_t] > 0` (the nonzero-mean domain condition for
`rattiness`). -/
theorem integral_haircutProcess_pos_of_lt
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i t : ℝ≥0} (hr : 0 < r) (ht0 : 0 < t) (hts : t < s) :
    0 < ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P := by
  have hid := identDistrib_haircutProcess_of_lt (P := P) hX (r := r) (ℓ := ℓ) (i := i) hts
  rw [hid.integral_eq]
  exact integral_growingProcess_pos_of_expMeasure hr hX hindep hlaw ht0

/-- On `[s + n * i, s + (n + 1) * i)`, `𝔼[H_t] = 𝔼[G_{ℓ/r + (t - (s + n i))}]`. -/
theorem integral_haircutProcess_of_mem_Ico
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (n : ℕ)
    {t : ℝ≥0} (ht : t ∈ Set.Ico (s + n * i) (s + (n + 1) * i)) :
    ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P =
      ((r : ℝ) / lam) *
        (1 - Real.exp (-(lam * ((ℓ / r + (t - (s + n * i)) : ℝ≥0) : ℝ)))) := by
  have hid := identDistrib_haircutProcess_of_expMeasure hX hindep hlaw hr hi hle n ht
  rw [hid.integral_eq,
    integral_growingProcess_of_expMeasure r hX hindep hlaw (ℓ / r + (t - (s + n * i)))]

/-- For `t ∈ [s + n * i, s + (n + 1) * i)`, `𝔼[H_t] > 0` whenever `0 < ℓ` or `s + n * i < t`
(the nonzero-mean domain condition for `rattiness`). -/
theorem integral_haircutProcess_pos_of_mem_Ico
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (n : ℕ)
    {t : ℝ≥0} (ht : t ∈ Set.Ico (s + n * i) (s + (n + 1) * i))
    (hguard : 0 < ℓ ∨ s + n * i < t) :
    0 < ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P := by
  have hid := identDistrib_haircutProcess_of_expMeasure hX hindep hlaw hr hi hle n ht
  have hpos_arg : 0 < ℓ / r + (t - (s + n * i)) := by
    rcases hguard with hℓ | hlt
    · exact add_pos_of_pos_of_nonneg (div_pos hℓ hr) zero_le
    · exact add_pos_of_nonneg_of_pos zero_le (tsub_pos_of_lt hlt)
  rw [hid.integral_eq]
  exact integral_growingProcess_pos_of_expMeasure hr hX hindep hlaw hpos_arg

omit [MeasurableSpace Ω] in
/-- Boundary value: at `t = 0`, any regular haircut process with `ℓ ≤ r * s` vanishes pathwise,
so `𝔼[H_0] = 0` and `Var[H_0] = 0`. -/
lemma haircutProcess_zero_eq_zero {r ℓ s i : ℝ≥0} (hle : ℓ ≤ r * s) (ω : Ω) :
    haircutProcess r X (regularHaircut ℓ s i) 0 ω = 0 := by
  by_cases hs : 0 < s
  · rw [haircutProcess_eq_growing_of_lt hs ω, growingProcess_apply, timingProcess_zero, mul_zero]
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) zero_le
    subst hs0
    have hℓ0 : ℓ = 0 := le_antisymm (by simpa using hle) zero_le
    subst hℓ0
    by_cases hi : 0 < i
    · have hmem : (0 : ℝ≥0) ∈ Set.Ico (0 + (0 : ℕ) * i) (0 + ((0 : ℕ) + 1) * i) := by
        simpa using hi
      rw [haircutProcess_eq_of_regular hi 0 hmem ω, haircutSeq_succ, regularHaircut_apply,
        Nat.cast_zero, zero_mul, zero_add, applyHaircut_at_time, min_zero]
    · have hi0 : i = 0 := le_antisymm (not_lt.mp hi) zero_le
      subst hi0
      rw [haircutProcess_def]
      split_ifs with hex
      · exfalso
        obtain ⟨k, hk⟩ := hex
        simp [regularHaircut_apply] at hk
      · rfl

omit [IsProbabilityMeasure P] in
/-- Boundary zero-mean lemma at `t = 0`: `𝔼[H_0] = 0`, explaining why the nonzero-expectation
domain condition for `rattiness` requires `0 < t` when `t < s` (and `0 < ℓ` when `s = 0`). -/
theorem integral_haircutProcess_zero {r ℓ s i : ℝ≥0} (hle : ℓ ≤ r * s) :
    ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) 0 ω : ℝ) ∂P = 0 := by
  simp [haircutProcess_zero_eq_zero hle]

/-- Boundary zero-mean lemma at haircut times when cutoff `ℓ = 0`: for every `n : ℕ`,
`𝔼[H_{s + n i}] = 0`. -/
theorem integral_haircutProcess_at_haircut_of_cutoff_zero
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (n : ℕ) :
    ∫ ω, (haircutProcess r X (regularHaircut 0 s i) (s + n * i) ω : ℝ) ∂P = 0 := by
  have hmem : s + n * i ∈ Set.Ico (s + n * i) (s + (n + 1) * i) := by
    refine ⟨le_rfl, ?_⟩
    rw [add_mul, one_mul, ← add_assoc]
    exact lt_add_of_pos_right _ hi
  rw [integral_haircutProcess_of_mem_Ico hX hindep hlaw hr hi zero_le n hmem]
  simp

/-- Pre-haircut rattiness: for `0 < r` and `0 < t < s`, `0 < 𝔼[H_t]`, `H_t ∈ L²(P)`, and
`R(H_t) = g(λ t)`. -/
theorem rattiness_haircutProcess_of_lt
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i t : ℝ≥0} (hr : 0 < r) (ht0 : 0 < t) (hts : t < s) :
    0 < ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P ∧
      MemLp (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) 2 P ∧
      rattiness (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) P =
        rattinessScale (lam * t) := by
  have hid := identDistrib_haircutProcess_of_lt (P := P) hX (r := r) (ℓ := ℓ) (i := i) hts
  refine ⟨integral_haircutProcess_pos_of_lt hX hindep hlaw hr ht0 hts,
    (hid.memLp_iff).2 (memLp_growingProcess_of_expMeasure r hX hindep hlaw t), ?_⟩
  rw [rattiness_eq_of_identDistrib hid,
    rattiness_growingProcess_eq_of_expMeasure hr hX hindep hlaw ht0]

/-- Post-haircut rattiness: for `0 < r`, `0 < i`, `ℓ ≤ r * s`, and `t ∈ [s + n i, s + (n + 1) i)`
satisfying the nonzero-mean guard (`0 < ℓ ∨ s + n * i < t`), `0 < 𝔼[H_t]`, `H_t ∈ L²(P)`, and
`R(H_t) = g(λ (ℓ / r + (t - (s + n i))))`. -/
theorem rattiness_haircutProcess_of_mem_Ico
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (n : ℕ)
    {t : ℝ≥0} (ht : t ∈ Set.Ico (s + n * i) (s + (n + 1) * i))
    (hguard : 0 < ℓ ∨ s + n * i < t) :
    0 < ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P ∧
      MemLp (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) 2 P ∧
      rattiness (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) P =
        rattinessScale (lam * ((ℓ / r + (t - (s + n * i)) : ℝ≥0) : ℝ)) := by
  have hid := identDistrib_haircutProcess_of_expMeasure hX hindep hlaw hr hi hle n ht
  have hpos_arg : 0 < ℓ / r + (t - (s + n * i)) := by
    rcases hguard with hℓ | hlt
    · exact add_pos_of_pos_of_nonneg (div_pos hℓ hr) zero_le
    · exact add_pos_of_nonneg_of_pos zero_le (tsub_pos_of_lt hlt)
  refine ⟨integral_haircutProcess_pos_of_mem_Ico hX hindep hlaw hr hi hle n ht hguard,
    (hid.memLp_iff).2
      (memLp_growingProcess_of_expMeasure r hX hindep hlaw (ℓ / r + (t - (s + n * i)))), ?_⟩
  rw [rattiness_eq_of_identDistrib hid,
    rattiness_growingProcess_eq_of_expMeasure hr hX hindep hlaw hpos_arg]

/-- Combined piecewise rattiness formula: for `0 < r`, `0 < i`, `ℓ ≤ r * s`, and any `t : ℝ≥0`
satisfying the nonzero-mean condition (`0 < t` if `t < s`, and `0 < ℓ ∨ s + n * i < t` on the
unique interval `[s + n i, s + (n+1) i)` containing `t` if `s ≤ t`), `0 < 𝔼[H_t]`, `H_t ∈ L²(P)`,
and `R(H_t)` equals the piecewise `rattinessScale` expression. -/
theorem rattiness_haircutProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (t : ℝ≥0)
    (ht_pos : t < s → 0 < t)
    (hℓ_guard : ∀ n : ℕ, t ∈ Set.Ico (s + n * i) (s + (n + 1) * i) → 0 < ℓ ∨ s + n * i < t) :
    0 < ∫ ω, (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) ∂P ∧
      MemLp (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) 2 P ∧
      rattiness (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) P =
        if t < s then rattinessScale (lam * t)
        else rattinessScale
          (lam * ((ℓ / r + (t - (s + haircutIntervalIndex s i t * i)) : ℝ≥0) : ℝ)) := by
  by_cases hts : t < s
  · obtain ⟨hpos, hmem, hratt⟩ :=
      rattiness_haircutProcess_of_lt hX hindep hlaw hr (ht_pos hts) hts
    refine ⟨hpos, hmem, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hts h), hratt]
  · have hst : s ≤ t := not_lt.mp hts
    set n := haircutIntervalIndex s i t
    have hmem_Ico := mem_Ico_haircutIntervalIndex hi hst
    obtain ⟨hpos, hmem, hratt⟩ :=
      rattiness_haircutProcess_of_mem_Ico hX hindep hlaw hr hi hle n hmem_Ico (hℓ_guard n hmem_Ico)
    refine ⟨hpos, hmem, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hts), hratt]

end HaircutMoments

end HaircutRattiness

section IdealHaircutRoutine

/-- Optimal haircut cutoff length `ℓ = (r / λ) g⁻¹(a)` for growth rate `r`, renewal rate `λ`,
and comfort lower bound `a ∈ [0, 1)`. -/
def idealCutoff (r lam a : ℝ) : ℝ :=
  (r / lam) * rattinessScaleInv a

lemma idealCutoff_def (r lam a : ℝ) :
    idealCutoff r lam a = (r / lam) * rattinessScaleInv a :=
  (rfl)

/-- Optimal haircut interval `i = (1 / λ) (g⁻¹(b) - g⁻¹(a))` for renewal rate `λ` and comfort
bounds `0 ≤ a < b < 1`, independent of the growth rate `r`. -/
def idealInterval (lam a b : ℝ) : ℝ :=
  (1 / lam) * (rattinessScaleInv b - rattinessScaleInv a)

lemma idealInterval_def (lam a b : ℝ) :
    idealInterval lam a b = (1 / lam) * (rattinessScaleInv b - rattinessScaleInv a) :=
  (rfl)

/-- Nonnegative-real version of the optimal cutoff length `ℓ*`. -/
def idealCutoffNN (r : ℝ≥0) (lam a : ℝ) : ℝ≥0 :=
  (idealCutoff r lam a).toNNReal

lemma idealCutoffNN_def (r : ℝ≥0) (lam a : ℝ) :
    idealCutoffNN r lam a = (idealCutoff r lam a).toNNReal :=
  (rfl)

/-- Nonnegative-real version of the optimal interval `i*`. -/
def idealIntervalNN (lam a b : ℝ) : ℝ≥0 :=
  (idealInterval lam a b).toNNReal

lemma idealIntervalNN_def (lam a b : ℝ) :
    idealIntervalNN lam a b = (idealInterval lam a b).toNNReal :=
  (rfl)

lemma idealCutoff_nonneg {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) (a : ℝ) :
    0 ≤ idealCutoff r lam a :=
  mul_nonneg (div_nonneg hr hlam) (nonneg_rattinessScaleInv a)

lemma idealCutoff_pos {r lam a : ℝ} (hr : 0 < r) (hlam : 0 < lam) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < idealCutoff r lam a :=
  mul_pos (div_pos hr hlam) (pos_rattinessScaleInv ha0 ha1)

@[simp]
lemma idealCutoff_zero (r lam : ℝ) : idealCutoff r lam 0 = 0 := by
  simp [idealCutoff_def]

lemma idealCutoffNN_coe {r : ℝ≥0} {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    (idealCutoffNN r lam a : ℝ) = idealCutoff r lam a :=
  Real.coe_toNNReal _ (idealCutoff_nonneg r.coe_nonneg hlam a)

lemma idealCutoff_mul_rate (c r lam a : ℝ) :
    idealCutoff (c * r) lam a = c * idealCutoff r lam a := by
  simp only [idealCutoff_def]
  ring

lemma idealInterval_pos {lam a b : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) :
    0 < idealInterval lam a b := by
  have hlt : rattinessScaleInv a < rattinessScaleInv b :=
    strictMonoOn_rattinessScaleInv ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab.le, hb1⟩ hab
  exact mul_pos (one_div_pos.mpr hlam) (sub_pos.mpr hlt)

lemma idealIntervalNN_pos {lam a b : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) :
    0 < idealIntervalNN lam a b := by
  rw [← NNReal.coe_pos, idealIntervalNN_def,
    Real.coe_toNNReal _ (idealInterval_pos hlam ha0 hab hb1).le]
  exact idealInterval_pos hlam ha0 hab hb1

lemma idealIntervalNN_coe {lam a b : ℝ} (hlam : 0 < lam) (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) :
    (idealIntervalNN lam a b : ℝ) = idealInterval lam a b :=
  Real.coe_toNNReal _ (idealInterval_pos hlam ha0 hab hb1).le

/-- Inverse proportionality of the ideal interval in the loss rate `λ`: scaling `λ` by `c` scales
`idealInterval` by `c⁻¹` (in particular, `idealInterval` is strictly decreasing in `λ > 0`). -/
lemma idealInterval_mul_renewalRate {c lam : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    idealInterval (c * lam) a b = c⁻¹ * idealInterval lam a b := by
  simp only [idealInterval_def]
  field_simp [hc]

lemma strictAntiOn_idealInterval_renewalRate {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) :
    StrictAntiOn (fun lam ↦ idealInterval lam a b) (Set.Ioi 0) := by
  intro lam₁ h1 lam₂ h2 hlt
  have hdiff : 0 < rattinessScaleInv b - rattinessScaleInv a :=
    sub_pos.mpr (strictMonoOn_rattinessScaleInv ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab.le, hb1⟩ hab)
  simp only [idealInterval_def]
  exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt h1 hlt) hdiff

/-- Evaluating `rattinessScale` at `lam * (idealCutoff r lam a / r)` recovers `a`. -/
theorem rattinessScale_idealCutoff {r lam a : ℝ} (hr : r ≠ 0) (hlam : lam ≠ 0)
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    rattinessScale (lam * (idealCutoff r lam a / r)) = a := by
  rw [idealCutoff_def]
  have heq : lam * ((r / lam) * rattinessScaleInv a / r) = rattinessScaleInv a := by
    field_simp [hr, hlam]
  rw [heq, rattinessScale_rattinessScaleInv ha0 ha1]

/-- Evaluating `rattinessScale` after one full ideal haircut interval `idealInterval lam a b`
recovers the upper comfort bound `b`. -/
theorem rattinessScale_idealCutoff_add_idealInterval {r lam a b : ℝ} (hr : r ≠ 0) (hlam : lam ≠ 0)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    rattinessScale (lam * (idealCutoff r lam a / r + idealInterval lam a b)) = b := by
  rw [idealCutoff_def, idealInterval_def]
  have heq : lam * ((r / lam) * rattinessScaleInv a / r +
      (1 / lam) * (rattinessScaleInv b - rattinessScaleInv a)) = rattinessScaleInv b := by
    field_simp [hr, hlam]
    ring
  rw [heq, rattinessScale_rattinessScaleInv hb0 hb1]

/-- Equivalence characterizing solutions `(ℓ, i)` to `g(λ ℓ / r) = a` and `g(λ (ℓ / r + i)) = b`
for `r > 0`, `λ > 0`, and `0 ≤ a < b < 1`. -/
theorem idealHaircut_eq_iff {r lam a b ℓ i : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) (hℓ : 0 ≤ ℓ) (hi : 0 < i) :
    (rattinessScale (lam * (ℓ / r)) = a ∧ rattinessScale (lam * (ℓ / r + i)) = b) ↔
      (ℓ = idealCutoff r lam a ∧ i = idealInterval lam a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx1 : 0 ≤ lam * (ℓ / r) := mul_nonneg hlam.le (div_nonneg hℓ hr.le)
    have hx2 : 0 ≤ lam * (ℓ / r + i) :=
      mul_nonneg hlam.le (add_nonneg (div_nonneg hℓ hr.le) hi.le)
    have hinv1 : lam * (ℓ / r) = rattinessScaleInv a := by
      rw [← h1, rattinessScaleInv_rattinessScale hx1]
    have hinv2 : lam * (ℓ / r + i) = rattinessScaleInv b := by
      rw [← h2, rattinessScaleInv_rattinessScale hx2]
    have hℓ_eq : ℓ = idealCutoff r lam a := by
      rw [idealCutoff_def, ← hinv1]
      field_simp [hr.ne', hlam.ne']
    have hi_eq : i = idealInterval lam a b := by
      rw [idealInterval_def, ← hinv1, ← hinv2]
      field_simp [hlam.ne']
      ring
    exact ⟨hℓ_eq, hi_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rattinessScale_idealCutoff hr.ne' hlam.ne' ha0 (hab.trans hb1),
      rattinessScale_idealCutoff_add_idealInterval hr.ne' hlam.ne' (ha0.trans hab.le) hb1⟩

/-- Existence and uniqueness of the optimal `(ℓ, i)` pair for `[a, b] ⊆ [0, 1)`. -/
theorem existsUnique_idealHaircut {r lam a b : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧
      rattinessScale (lam * (p.1 / r)) = a ∧ rattinessScale (lam * (p.1 / r + p.2)) = b := by
  refine ⟨(idealCutoff r lam a, idealInterval lam a b), ?_, ?_⟩
  · exact ⟨idealCutoff_nonneg hr.le hlam.le a, idealInterval_pos hlam ha0 hab hb1,
      rattinessScale_idealCutoff hr.ne' hlam.ne' ha0 (hab.trans hb1),
      rattinessScale_idealCutoff_add_idealInterval hr.ne' hlam.ne' (ha0.trans hab.le) hb1⟩
  · rintro ⟨ℓ, i⟩ ⟨hℓ, hi, h1, h2⟩
    have h := (idealHaircut_eq_iff hr hlam ha0 hab hb1 hℓ hi).1 ⟨h1, h2⟩
    exact Prod.ext h.1 h.2

/-- Frugal period-maximality at the scale-function level: any `(ℓ, i)` with `ℓ ≥ 0`, `i > 0`,
`a ≤ g(λ ℓ / r)`, and `g(λ (ℓ / r + i)) ≤ b` satisfies `i ≤ idealInterval lam a b`, with equality
if and only if `ℓ = idealCutoff r lam a` and `g(λ (ℓ / r + i)) = b`. -/
theorem idealInterval_ge_of_rattinessScale_bounds {r lam a b ℓ i : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (hℓ : 0 ≤ ℓ) (hi : 0 < i)
    (hlo : a ≤ rattinessScale (lam * (ℓ / r)))
    (hhi : rattinessScale (lam * (ℓ / r + i)) ≤ b) :
    i ≤ idealInterval lam a b ∧
      (i = idealInterval lam a b ↔
        ℓ = idealCutoff r lam a ∧ rattinessScale (lam * (ℓ / r + i)) = b) := by
  have hx1 : 0 ≤ lam * (ℓ / r) := mul_nonneg hlam.le (div_nonneg hℓ hr.le)
  have hx2 : 0 ≤ lam * (ℓ / r + i) :=
    mul_nonneg hlam.le (add_nonneg (div_nonneg hℓ hr.le) hi.le)
  have ha1 : a < 1 := hab.trans hb1
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hinv_lo : rattinessScaleInv a ≤ lam * (ℓ / r) :=
    (rattinessScaleInv_le_iff hx1 ha0 ha1).2 hlo
  have hinv_hi : lam * (ℓ / r + i) ≤ rattinessScaleInv b :=
    (le_rattinessScaleInv_iff hx2 hb0 hb1).2 hhi
  have hsub : lam * i ≤ rattinessScaleInv b - rattinessScaleInv a := by linarith
  have hi_le : i ≤ idealInterval lam a b := by
    rw [idealInterval_def, one_div, inv_mul_eq_div, le_div_iff₀ hlam]
    linarith
  refine ⟨hi_le, ?_⟩
  constructor
  · intro hieq
    have hlam_i : lam * i = rattinessScaleInv b - rattinessScaleInv a := by
      rw [hieq, idealInterval_def]
      field_simp [hlam.ne']
    have h1_eq : lam * (ℓ / r) = rattinessScaleInv a := by linarith
    have h2_eq : lam * (ℓ / r + i) = rattinessScaleInv b := by linarith
    have hℓ_eq : ℓ = idealCutoff r lam a := by
      rw [idealCutoff_def, ← h1_eq]
      field_simp [hr.ne', hlam.ne']
    have hhi_eq : rattinessScale (lam * (ℓ / r + i)) = b := by
      rw [h2_eq, rattinessScale_rattinessScaleInv hb0 hb1]
    exact ⟨hℓ_eq, hhi_eq⟩
  · rintro ⟨rfl, hbi⟩
    exact ((idealHaircut_eq_iff hr hlam ha0 hab hb1 hℓ hi).1
      ⟨rattinessScale_idealCutoff hr.ne' hlam.ne' ha0 ha1, hbi⟩).2

/-- Why `b < 1` is necessary for a finite ideal interval: `rattinessScale x` never attains `1`
on `[0, ∞)`, though `g(λ (ℓ* / r + i)) → 1` as `i → ∞`. -/
theorem not_exists_rattinessScale_eq_one {x : ℝ} (hx : 0 ≤ x) : rattinessScale x ≠ 1 :=
  (rattinessScale_lt_one hx).ne

/-- As the haircut interval `i → ∞`, `rattinessScale (lam * (idealCutoff r lam a / r + i)) → 1`
for `lam > 0`. -/
theorem tendsto_rattinessScale_idealCutoff_add {r lam a : ℝ} (hlam : 0 < lam) :
    Tendsto (fun i : ℝ ↦ rattinessScale (lam * (idealCutoff r lam a / r + i)))
      atTop (𝓝 1) := by
  refine tendsto_rattinessScale_atTop.comp ?_
  have hadd : Tendsto (fun i : ℝ ↦ idealCutoff r lam a / r + i) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ tendsto_id
  exact (tendsto_id.const_mul_atTop hlam).comp hadd

section OptimalStochasticProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- Comfort-interval invariance of the ideal haircut process:
for `ℓ* = idealCutoffNN r lam a`, `i* = idealIntervalNN lam a b`, and any `s` with `ℓ* ≤ r * s`
(e.g. `s = ℓ* / r`), the rattiness of `H_t` stays inside `[a, b)` on `[s + n i*, s + (n + 1) i*)`
(with `t ≠ s + n i*` when `a = 0`), equals `a` at every haircut time `s + n i*` when `0 < a`, and
converges to `b` from the left at `s + (n + 1) i*`. -/
theorem rattiness_idealHaircutProcess_mem_Ico
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r : ℝ≥0} (hr : 0 < r) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    {s : ℝ≥0} (hle : idealCutoffNN r lam a ≤ r * s) (n : ℕ)
    {t : ℝ≥0} (ht : t ∈ Set.Ico
      (s + n * idealIntervalNN lam a b) (s + (n + 1) * idealIntervalNN lam a b))
    (hguard : 0 < a ∨ s + n * idealIntervalNN lam a b < t) :
    0 < ∫ ω, (haircutProcess r X
        (regularHaircut (idealCutoffNN r lam a) s (idealIntervalNN lam a b)) t ω : ℝ) ∂P ∧
      MemLp (fun ω ↦ (haircutProcess r X
        (regularHaircut (idealCutoffNN r lam a) s (idealIntervalNN lam a b)) t ω : ℝ)) 2 P ∧
      rattiness (fun ω ↦ (haircutProcess r X
        (regularHaircut (idealCutoffNN r lam a) s (idealIntervalNN lam a b)) t ω : ℝ)) P ∈
          Set.Ico a b := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  set ℓ := idealCutoffNN r lam a
  set i := idealIntervalNN lam a b
  have hi : 0 < i := idealIntervalNN_pos hlam ha0 hab hb1
  have hguard' : 0 < ℓ ∨ s + n * i < t := by
    rcases hguard with ha | hlt
    · left
      rw [← NNReal.coe_pos, idealCutoffNN_coe hlam.le]
      exact idealCutoff_pos (NNReal.coe_pos.2 hr) hlam ha (hab.trans hb1)
    · exact Or.inr hlt
  obtain ⟨hpos, hmem, hratt⟩ :=
    rattiness_haircutProcess_of_mem_Ico hX hindep hlaw hr hi hle n ht hguard'
  refine ⟨hpos, hmem, ?_⟩
  rw [hratt]
  have hx_lo : lam * (idealCutoff (r : ℝ) lam a / r) ≤
      lam * ((ℓ / r + (t - (s + n * i)) : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_div, idealCutoffNN_coe hlam.le]
    have ht1 : (0 : ℝ) ≤ (t - (s + n * i) : ℝ≥0) := NNReal.coe_nonneg _
    nlinarith [hlam]
  have hx_hi : lam * ((ℓ / r + (t - (s + n * i)) : ℝ≥0) : ℝ) <
      lam * (idealCutoff (r : ℝ) lam a / r + idealInterval lam a b) := by
    rw [NNReal.coe_add, NNReal.coe_div, idealCutoffNN_coe hlam.le,
      ← idealIntervalNN_coe hlam ha0 hab hb1]
    have hsub : t - (s + n * i) < i := by
      refine (tsub_lt_iff_left ht.1).2 ?_
      have ht2 := ht.2
      rw [add_mul, one_mul, ← add_assoc] at ht2
      simpa [add_comm (i : ℝ≥0) _] using ht2
    have hsub_real : ((t - (s + n * i) : ℝ≥0) : ℝ) < (i : ℝ) := NNReal.coe_lt_coe.2 hsub
    nlinarith [hlam]
  have hx_nn : 0 ≤ lam * (idealCutoff (r : ℝ) lam a / r) :=
    mul_nonneg hlam.le (div_nonneg (idealCutoff_nonneg (NNReal.coe_nonneg r) hlam.le a)
      (NNReal.coe_nonneg r))
  have ha_eq := rattinessScale_idealCutoff (NNReal.coe_pos.2 hr).ne' hlam.ne' ha0 (hab.trans hb1)
  have hb_eq := rattinessScale_idealCutoff_add_idealInterval (a := a)
    (NNReal.coe_pos.2 hr).ne' hlam.ne' (ha0.trans hab.le) hb1
  refine ⟨?_, ?_⟩
  · rw [← ha_eq]
    exact strictMonoOn_rattinessScale.monotoneOn hx_nn (hx_nn.trans hx_lo) hx_lo
  · rw [← hb_eq]
    exact strictMonoOn_rattinessScale (hx_nn.trans hx_lo) (hx_nn.trans hx_lo |>.trans hx_hi.le)
      hx_hi

/-- At each haircut time `t = s + n * i*` (when `a > 0`), the ideal haircut process attains
exact rattiness `a`. -/
theorem rattiness_idealHaircutProcess_at_haircut
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r : ℝ≥0} (hr : 0 < r) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    {s : ℝ≥0} (hle : idealCutoffNN r lam a ≤ r * s) (n : ℕ) :
    rattiness (fun ω ↦ (haircutProcess r X
      (regularHaircut (idealCutoffNN r lam a) s (idealIntervalNN lam a b))
      (s + n * idealIntervalNN lam a b) ω : ℝ)) P = a := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  set ℓ := idealCutoffNN r lam a
  set i := idealIntervalNN lam a b
  have hi : 0 < i := idealIntervalNN_pos hlam ha0.le hab hb1
  have hℓ : 0 < ℓ := by
    rw [← NNReal.coe_pos, idealCutoffNN_coe hlam.le]
    exact idealCutoff_pos (NNReal.coe_pos.2 hr) hlam ha0 (hab.trans hb1)
  have hmem : s + n * i ∈ Set.Ico (s + n * i) (s + (n + 1) * i) := by
    refine ⟨le_rfl, ?_⟩
    rw [add_mul, one_mul, ← add_assoc]
    exact lt_add_of_pos_right _ hi
  obtain ⟨_, _, hratt⟩ :=
    rattiness_haircutProcess_of_mem_Ico hX hindep hlaw hr hi hle n hmem (Or.inl hℓ)
  rw [hratt]
  simp only [tsub_self, add_zero, NNReal.coe_div]
  rw [idealCutoffNN_coe hlam.le]
  exact rattinessScale_idealCutoff (NNReal.coe_pos.2 hr).ne' hlam.ne' ha0.le (hab.trans hb1)

/-- Immediately before the next haircut `s + (n + 1) * i*`, the rattiness of the ideal haircut
process approaches `b`. -/
theorem tendsto_rattiness_idealHaircutProcess_left
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r : ℝ≥0} (hr : 0 < r) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    {s : ℝ≥0} (hle : idealCutoffNN r lam a ≤ r * s) (n : ℕ) :
    Tendsto (fun t : ℝ≥0 ↦ rattiness (fun ω ↦ (haircutProcess r X
        (regularHaircut (idealCutoffNN r lam a) s (idealIntervalNN lam a b)) t ω : ℝ)) P)
      (𝓝[<] (s + (n + 1) * idealIntervalNN lam a b)) (𝓝 b) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  set ℓ := idealCutoffNN r lam a
  set i := idealIntervalNN lam a b
  have hi : 0 < i := idealIntervalNN_pos hlam ha0 hab hb1
  have hs_lt : s + n * i < s + (n + 1) * i := by
    rw [add_mul, one_mul, ← add_assoc]
    exact lt_add_of_pos_right _ hi
  have h_arg_cont : Continuous (fun t : ℝ≥0 ↦
      lam * ((ℓ : ℝ) / r + ((t : ℝ) - (s + n * i)))) := by fun_prop
  have h_arg_lim : Tendsto (fun t : ℝ≥0 ↦ lam * ((ℓ : ℝ) / r + ((t : ℝ) - (s + n * i))))
      (𝓝[<] (s + (n + 1) * i))
      (𝓝 (lam * (idealCutoff (r : ℝ) lam a / r + idealInterval lam a b))) := by
    have hval := (h_arg_cont.continuousWithinAt (s := Set.Iio (s + (n + 1) * i))
      (x := s + (n + 1) * i)).tendsto
    have hlim_pt :
        lam * ((ℓ : ℝ) / r + (((s + (n + 1) * i : ℝ≥0) : ℝ) - (s + n * i : ℝ))) =
          lam * (idealCutoff (r : ℝ) lam a / r + idealInterval lam a b) := by
      push_cast
      rw [idealCutoffNN_coe hlam.le, idealIntervalNN_coe hlam ha0 hab hb1]
      ring
    rwa [hlim_pt] at hval
  have hx_nonneg : 0 ≤ lam * (idealCutoff (r : ℝ) lam a / r + idealInterval lam a b) :=
    mul_nonneg hlam.le (add_nonneg (div_nonneg (idealCutoff_nonneg r.coe_nonneg hlam.le a)
      r.coe_nonneg) (idealInterval_pos hlam ha0 hab hb1).le)
  have hg_cont : ContinuousWithinAt rattinessScale (Set.Ici 0)
      (lam * (idealCutoff (r : ℝ) lam a / r + idealInterval lam a b)) :=
    continuousOn_rattinessScale _ hx_nonneg
  have hev_nonneg : ∀ᶠ t : ℝ≥0 in 𝓝[<] (s + (n + 1) * i),
      lam * ((ℓ : ℝ) / r + ((t : ℝ) - (s + n * i))) ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hs_lt] with t ht
    exact mul_nonneg hlam.le (add_nonneg (div_nonneg (NNReal.coe_nonneg _) r.coe_nonneg)
      (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1.le)))
  have hscale_lim : Tendsto (fun t : ℝ≥0 ↦
      rattinessScale (lam * ((ℓ : ℝ) / r + ((t : ℝ) - (s + n * i)))))
      (𝓝[<] (s + (n + 1) * i)) (𝓝 b) := by
    have hb_eq := rattinessScale_idealCutoff_add_idealInterval (a := a)
      (NNReal.coe_pos.2 hr).ne' hlam.ne' (ha0.trans hab.le) hb1
    rw [← hb_eq]
    exact hg_cont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h_arg_lim, hev_nonneg⟩)
  refine hscale_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs_lt] with t ht
  have hmem : t ∈ Set.Ico (s + n * i) (s + (n + 1) * i) := ⟨ht.1.le, ht.2⟩
  obtain ⟨_, _, hratt⟩ :=
    rattiness_haircutProcess_of_mem_Ico hX hindep hlaw hr hi hle n hmem (Or.inr ht.1)
  rw [hratt, NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub ht.1.le, NNReal.coe_add,
    NNReal.coe_mul, NNReal.coe_natCast]

/-- Frugal period-maximality directly for stochastic haircut processes: if a regular haircut
routine `(ℓ', s', i')` with `ℓ' ≤ r * s'` and `i' > 0` keeps the haircut process rattiness
within `[a, b]` on the open cycle `(s', s' + i')`, then `i' ≤ idealInterval lam a b`, with
equality if and only if `(ℓ' : ℝ) = idealCutoff r lam a` and `g(λ (ℓ' / r + i')) = b`. -/
theorem idealInterval_ge_of_haircutProcess_rattiness
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ' s' i' : ℝ≥0} (hr : 0 < r) (hi' : 0 < i') (hle' : ℓ' ≤ r * s')
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (hcomfort : ∀ t ∈ Set.Ioo s' (s' + i'),
      rattiness (fun ω ↦ (haircutProcess r X (regularHaircut ℓ' s' i') t ω : ℝ)) P ∈
        Set.Icc a b) :
    (i' : ℝ) ≤ idealInterval lam a b ∧
      ((i' : ℝ) = idealInterval lam a b ↔
        (ℓ' : ℝ) = idealCutoff r lam a ∧
          rattinessScale (lam * ((ℓ' : ℝ) / r + i')) = b) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have hmem_Ioo : ∀ {t : ℝ≥0}, t ∈ Set.Ioo s' (s' + i') →
      rattinessScale (lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s'))) ∈ Set.Icc a b := by
    intro t ht
    have hratt := (rattiness_haircutProcess_of_mem_Ico hX hindep hlaw hr hi' hle' 0
      (by simpa using ⟨ht.1.le, ht.2⟩) (Or.inr (by simpa using ht.1))).2.2
    have heq : ((ℓ' / r + (t - (s' + (0 : ℕ) * i')) : ℝ≥0) : ℝ) =
        (ℓ' : ℝ) / r + ((t : ℝ) - s') := by
      rw [Nat.cast_zero, zero_mul, add_zero, NNReal.coe_add, NNReal.coe_div,
        NNReal.coe_sub ht.1.le]
    rw [heq] at hratt
    rw [← hratt]
    exact hcomfort t ht
  have h_arg_cont : Continuous (fun t : ℝ≥0 ↦ lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s'))) := by
    fun_prop
  have hlo : a ≤ rattinessScale (lam * ((ℓ' : ℝ) / r)) := by
    have hx0 : 0 ≤ lam * ((ℓ' : ℝ) / r) :=
      mul_nonneg hlam.le (div_nonneg ℓ'.coe_nonneg r.coe_nonneg)
    have hlim_arg : Tendsto (fun t : ℝ≥0 ↦ lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s')))
        (𝓝[>] s') (𝓝 (lam * ((ℓ' : ℝ) / r))) := by
      have hval := h_arg_cont.continuousWithinAt (s := Set.Ioi s') (x := s')
      simpa using hval.tendsto
    have hev_nonneg : ∀ᶠ t : ℝ≥0 in 𝓝[>] s',
        lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s')) ∈ Set.Ici (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s' hi')] with t ht
      exact mul_nonneg hlam.le (add_nonneg (div_nonneg ℓ'.coe_nonneg r.coe_nonneg)
        (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1.le)))
    have hlim : Tendsto (fun t : ℝ≥0 ↦ rattinessScale (lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s'))))
        (𝓝[>] s') (𝓝 (rattinessScale (lam * ((ℓ' : ℝ) / r)))) :=
      (continuousOn_rattinessScale _ hx0).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim_arg, hev_nonneg⟩)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s' hi')] with t ht
    exact (hmem_Ioo ht).1
  have hhi : rattinessScale (lam * ((ℓ' : ℝ) / r + i')) ≤ b := by
    have hne_bot : NeBot (𝓝[<] (s' + i')) :=
      nhdsLT_neBot_of_exists_lt ⟨s', lt_add_of_pos_right s' hi'⟩
    have hx1 : 0 ≤ lam * ((ℓ' : ℝ) / r + i') :=
      mul_nonneg hlam.le (add_nonneg (div_nonneg ℓ'.coe_nonneg r.coe_nonneg) i'.coe_nonneg)
    have hlim_arg : Tendsto (fun t : ℝ≥0 ↦ lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s')))
        (𝓝[<] (s' + i')) (𝓝 (lam * ((ℓ' : ℝ) / r + i'))) := by
      have hval := h_arg_cont.continuousWithinAt (s := Set.Iio (s' + i')) (x := s' + i')
      simpa using hval.tendsto
    have hev_nonneg : ∀ᶠ t : ℝ≥0 in 𝓝[<] (s' + i'),
        lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s')) ∈ Set.Ici (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT (lt_add_of_pos_right s' hi')] with t ht
      exact mul_nonneg hlam.le (add_nonneg (div_nonneg ℓ'.coe_nonneg r.coe_nonneg)
        (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1.le)))
    have hlim : Tendsto (fun t : ℝ≥0 ↦ rattinessScale (lam * ((ℓ' : ℝ) / r + ((t : ℝ) - s'))))
        (𝓝[<] (s' + i')) (𝓝 (rattinessScale (lam * ((ℓ' : ℝ) / r + i')))) :=
      (continuousOn_rattinessScale _ hx1).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim_arg, hev_nonneg⟩)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (lt_add_of_pos_right s' hi')] with t ht
    exact (hmem_Ioo ht).2
  exact idealInterval_ge_of_rattinessScale_bounds (NNReal.coe_pos.2 hr) hlam ha0 hab hb1
    ℓ'.coe_nonneg (NNReal.coe_pos.2 hi') hlo hhi

end OptimalStochasticProcess

end IdealHaircutRoutine

section JointNonVacuity

/-- Canonical joint non-vacuity theorem on `(ℕ → ℝ≥0, expRenewalMeasure lam)` with coordinate
inter-renewal process `expCoord`: for any `r > 0`, `λ > 0`, `0 < a < b < 1`, and start
time `s` with `idealCutoffNN r lam a ≤ r * s`, the infinite-product space simultaneously
realizes `IsProbabilityMeasure`, the Markov property of `Z_t` and `G_t`, the piecewise law of
`H_t`, the closed-form rattiness inside `[a, b)`, exact boundary attainment `R(H_{s + n i*}) = a`,
and frugal period-maximality. -/
theorem haircutModel_joint_nonvacuity
    {r : ℝ≥0} (hr : 0 < r) {lam a b : ℝ} (hlam : 0 < lam)
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    {s : ℝ≥0} (hle : idealCutoffNN r lam a ≤ r * s) :
    let P := expRenewalMeasure lam
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_expRenewalMeasure hlam
    let ℓ := idealCutoffNN r lam a
    let i := idealIntervalNN lam a b
    let H := haircutProcess r expCoord (regularHaircut ℓ s i)
    IsProbabilityMeasure P ∧
    (∀ u : ℝ≥0, CondIndepFun (timingPresentSigma expCoord u)
      (timingPresentSigma_le measurable_expCoord u)
      (timingPastProcess expCoord u) (timingFutureProcess expCoord u) P) ∧
    (∀ u : ℝ≥0, CondIndepFun (growingPresentSigma r expCoord u)
      (growingPresentSigma_le r measurable_expCoord u)
      (growingPastProcess r expCoord u) (growingFutureProcess r expCoord u) P) ∧
    (∀ n : ℕ, ∀ t ∈ Set.Ico (s + n * i) (s + (n + 1) * i),
      IdentDistrib (fun ω ↦ (H t ω : ℝ))
        (fun ω ↦ (growingProcess r expCoord (ℓ / r + (t - (s + n * i))) ω : ℝ)) P P ∧
      0 < ∫ ω, (H t ω : ℝ) ∂P ∧
      MemLp (fun ω ↦ (H t ω : ℝ)) 2 P ∧
      rattiness (fun ω ↦ (H t ω : ℝ)) P ∈ Set.Ico a b) ∧
    (∀ n : ℕ, rattiness (fun ω ↦ (H (s + n * i) ω : ℝ)) P = a) ∧
    (∀ (ℓ' s' i' : ℝ≥0), 0 < i' → ℓ' ≤ r * s' →
      (∀ t ∈ Set.Ioo s' (s' + i'),
        rattiness (fun ω ↦ (haircutProcess r expCoord
          (regularHaircut ℓ' s' i') t ω : ℝ)) P ∈ Set.Icc a b) →
      (i' : ℝ) ≤ i) := by
  let _ : IsProbabilityMeasure (expRenewalMeasure lam) :=
    isProbabilityMeasure_expRenewalMeasure hlam
  have hi : 0 < idealIntervalNN lam a b := idealIntervalNN_pos hlam ha0.le hab hb1
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact condIndepFun_timingProcess measurable_expCoord (iIndepFun_expCoord hlam)
      (identDistrib_expCoord hlam)
      (by
        have hae := ae_pos_expCoord hlam 0
        have h0 : expRenewalMeasure lam {ω | expCoord 0 ω = 0} = 0 :=
          measure_mono_null (fun ω (hω : expCoord 0 ω = 0) ↦ by
            rw [expCoord_apply] at hω; simp [hω]) (ae_iff.1 hae)
        rw [h0]; exact zero_lt_one) u
  · intro u
    exact condIndepFun_growingProcess_of_expMeasure hr measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) u
  · intro n t ht
    have hid := identDistrib_haircutProcess_of_expMeasure measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) hr hi hle n ht
    obtain ⟨hpos, hmem, hratt⟩ := rattiness_idealHaircutProcess_mem_Ico measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) hr ha0.le hab hb1 hle n ht (Or.inl ha0)
    exact ⟨hid, hpos, hmem, hratt⟩
  · intro n
    exact rattiness_idealHaircutProcess_at_haircut measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) hr ha0 hab hb1 hle n
  · intro ℓ' s' i' hi' hle' hcomf
    have hopt := (idealInterval_ge_of_haircutProcess_rattiness measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) hr hi' hle' ha0.le hab hb1 hcomf).1
    rwa [idealIntervalNN_coe hlam ha0.le hab hb1]

/-- Concrete numerical witness on typical adult scalp-hair parameters
(`λ = 0.15 /month = 3/20`, `r = 9.5 mm/month = 19/2`, comfort interval `[1/4, 3/4]`, first
haircut at `s = ℓ* / r`). -/
theorem haircutModel_empirical_witness :
    let r : ℝ≥0 := 19 / 2
    let lam : ℝ := 3 / 20
    let a : ℝ := 1 / 4
    let b : ℝ := 3 / 4
    let ℓ := idealCutoffNN r lam a
    let i := idealIntervalNN lam a b
    let s := ℓ / r
    let P := expRenewalMeasure lam
    let H := haircutProcess r expCoord (regularHaircut ℓ s i)
    0 < ℓ ∧ 0 < i ∧
    (∀ n : ℕ, ∀ t ∈ Set.Ico (s + n * i) (s + (n + 1) * i),
      0 < ∫ ω, (H t ω : ℝ) ∂P ∧
      rattiness (fun ω ↦ (H t ω : ℝ)) P ∈ Set.Ico a b) ∧
    (∀ n : ℕ, rattiness (fun ω ↦ (H (s + n * i) ω : ℝ)) P = a) := by
  have hr : (0 : ℝ≥0) < 19 / 2 := by norm_num
  have hlam : (0 : ℝ) < 3 / 20 := by norm_num
  have ha0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hab : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hle : idealCutoffNN (19 / 2) (3 / 20) (1 / 4) ≤
      (19 / 2 : ℝ≥0) * (idealCutoffNN (19 / 2) (3 / 20) (1 / 4) / (19 / 2)) := by
    rw [mul_div_cancel₀ _ hr.ne']
  have hjoint := haircutModel_joint_nonvacuity hr hlam ha0 hab hb1 hle
  dsimp only at hjoint
  have hℓ : 0 < idealCutoffNN (19 / 2) (3 / 20) (1 / 4) := by
    rw [← NNReal.coe_pos, idealCutoffNN_coe hlam.le]
    exact idealCutoff_pos (NNReal.coe_pos.2 hr) hlam ha0 (hab.trans hb1)
  have hi : 0 < idealIntervalNN (3 / 20) (1 / 4) (3 / 4) :=
    idealIntervalNN_pos hlam ha0.le hab hb1
  exact ⟨hℓ, hi, fun n t ht ↦ ⟨(hjoint.2.2.2.1 n t ht).2.1, (hjoint.2.2.2.1 n t ht).2.2.2⟩,
    hjoint.2.2.2.2.1⟩

end JointNonVacuity

end Papers.arxiv_2412_14066
