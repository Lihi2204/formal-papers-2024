module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v2), https://arxiv.org/abs/2407.15504v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15504.PrimalDualLP

import Mathlib.Tactic

/-!
# Query-Aware Prompt Compression: Operational Rate-Distortion and Linear Programs

Formalization of query-aware prompt compression, conditional distributions given a query, average
and per-query conditional distortion-rate functions, their primal and dual linear program
characterizations, and the variable-rate inequality comparing average query-aware compression
against per-query fixed-rate compression (`sections/rate_dist.tex` Section 3.3, Equations (5)–(8),
`(avg-cond-LP)`, `(cond-LP)`, `(avg-cond-dual-LP)`, `(cond-dual-LP)`, Proposition 2, Remark 1, and
Theorem 2 of `arXiv:2407.15504v2`).

## Main declarations

* **Query-aware compressors and conditional distributions**: `IsQueryAwareCompressor`,
  `isQueryAwareCompressor_def`, `isQueryAwareCompressor_iff`,
  `isQueryAwareCompressor_iff_mem_activePrompts`, `liftAgnosticCompressor`,
  `isQueryAwareCompressor_liftAgnosticCompressor`, `jointAwarePMF`, `jointAwarePMF_apply`,
  `condXYGivenQ`, `condXYGivenQ_apply`, `toReal_condXYGivenQ_apply`, `condXGivenQ`,
  `condXGivenQ_apply`, `toReal_condXGivenQ_apply`.
* **Average and conditional query-aware rate-distortion**: `avgQueryAwareRate`,
  `avgQueryAwareRate_eq_sum`, `avgQueryAwareRate_liftAgnosticCompressor`,
  `avgQueryAwareDistortion`, `avgQueryAwareDistortion_eq_sum`,
  `avgQueryAwareDistortion_liftAgnosticCompressor`, `avgQueryAwareDistortionRate`,
  `avgQueryAwareDistortionRateEReal`, `condQueryAwareRate`, `condQueryAwareRate_eq_sum`,
  `condQueryAwareDistortion`, `condQueryAwareDistortion_eq_sum`, `condQueryAwareDistortionRate`,
  `condQueryAwareDistortionRate_eq_slice_sInf`, `condQueryAwareDistortionRateEReal`,
  `avgQueryAwareRate_eq_sum_condQueryAwareRate`,
  `avgQueryAwareDistortion_eq_sum_condQueryAwareDistortion`.
* **Query-aware primal and dual linear programs**: `avgDistVec`,
  `avgDistVec_eq_marginalXQ_mul_expected`, `avgRateVec`, `condDistVec`,
  `condDistVec_eq_condXGivenQ_mul_expected`, `condRateVec`, `avgQueryAwareMinRate`,
  `condQueryAwareMinRate`, `condQueryAwareMinRate_le_one`,
  `avgQueryAwareMinRate_eq_minAchievableRate`, `avgQueryAwareDistortionRate_eq_primalLP`,
  `avgQueryAwareDistortionRateEReal_eq_primalLPEReal`, `condQueryAwareDistortionRate_eq_primalLP`,
  `condQueryAwareDistortionRateEReal_eq_primalLPEReal`, `avgQueryAwareDistortionRate_eq_dualLP`,
  `avgQueryAwareDistortionRateEReal_eq_dualLPEReal`, `condQueryAwareDistortionRate_eq_dualLP`,
  `condQueryAwareDistortionRateEReal_eq_dualLPEReal`.
* **Query-aware vs. query-agnostic and variable-rate inequalities**:
  `avgQueryAwareDistortionRate_le_distortionRate`,
  `avgQueryAwareDistortionRateEReal_le_distortionRateEReal`,
  `avgQueryAwareDistortionRate_le_expected_condQueryAwareDistortionRate`.

## Source correspondence

* Section 3.3 Eqs. (5)–(6) (`sections/rate_dist.tex`): `IsQueryAwareCompressor`,
  `liftAgnosticCompressor`, `jointAwarePMF`, `condXYGivenQ`, `condXGivenQ`, `avgQueryAwareRate`,
  `avgQueryAwareDistortion`, `avgQueryAwareDistortionRate`, `condQueryAwareRate`,
  `condQueryAwareDistortion`, `condQueryAwareDistortionRate`,
  `condQueryAwareDistortionRate_eq_slice_sInf`,
  `avgQueryAwareRate_eq_sum_condQueryAwareRate`,
  `avgQueryAwareDistortion_eq_sum_condQueryAwareDistortion`.
* Section 3.3 Proposition 2, `(avg-cond-LP)`, `(cond-LP)`, Eqs. (7)–(8)
  (`sections/rate_dist.tex`): `avgDistVec`, `avgDistVec_eq_marginalXQ_mul_expected`,
  `avgRateVec`, `condDistVec`, `condDistVec_eq_condXGivenQ_mul_expected`, `condRateVec`,
  `avgQueryAwareMinRate`, `condQueryAwareMinRate`, `avgQueryAwareMinRate_eq_minAchievableRate`,
  `avgQueryAwareDistortionRate_eq_primalLP`, `condQueryAwareDistortionRate_eq_primalLP`.
* Section 3.3 Remark 1 (`sections/rate_dist.tex`):
  `avgQueryAwareDistortionRate_le_distortionRate`,
  `avgQueryAwareDistortionRate_le_expected_condQueryAwareDistortionRate`.
* Section 3.3 Theorem 2, `(avg-cond-dual-LP)`, `(cond-dual-LP)` (`sections/rate_dist.tex`):
  `avgQueryAwareDistortionRate_eq_dualLP`,
  `avgQueryAwareDistortionRateEReal_eq_dualLPEReal`, `condQueryAwareDistortionRate_eq_dualLP`,
  `condQueryAwareDistortionRateEReal_eq_dualLPEReal`.

## Formalization Notes

* Section 3.3 Proposition 2 (`sections/rate_dist.tex`) defines `\calM_x`
  as prompts of length at most `len x`, admitting equal-length prompts `m ≠ x` excluded by
  Eqs. (5)–(6). The query-aware primal and dual LPs here use the repaired active candidate set
  `activePrompts len x = {m | len m < len x ∨ m = x}`; a compiling counterexample to the literal
  statement appears in `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2407_15504

/-! ### Query-aware compressors and induced conditional distributions -/

section QueryAwareCompressors

/-- A randomized map `qcomp : X → Q → PMF X` is a valid query-aware prompt compressor if for
every prompt `x` and query `q` it assigns zero mass to prompts strictly longer than `x` and to
prompts of equal length distinct from `x`. -/
def IsQueryAwareCompressor {X Q : Type*} (len : X → ℕ) (qcomp : X → Q → PMF X) : Prop :=
  ∀ x q m, (len x < len m → qcomp x q m = 0) ∧ (len m = len x → m ≠ x → qcomp x q m = 0)

theorem isQueryAwareCompressor_def {X Q : Type*} (len : X → ℕ) (qcomp : X → Q → PMF X) :
    IsQueryAwareCompressor len qcomp ↔
      ∀ x q m, (len x < len m → qcomp x q m = 0) ∧
        (len m = len x → m ≠ x → qcomp x q m = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isQueryAwareCompressor_iff {X Q : Type*} (len : X → ℕ) (qcomp : X → Q → PMF X) :
    IsQueryAwareCompressor len qcomp ↔ ∀ x q m, qcomp x q m ≠ 0 → len m < len x ∨ m = x := by
  rw [isQueryAwareCompressor_def]
  refine forall₃_congr fun x q m ↦ ?_
  by_cases h0 : qcomp x q m = 0 <;> by_cases hmx : m = x <;> simp [h0, hmx]
  omega

/-- A randomized map is a valid query-aware compressor iff its support for each `(x, q)` lies in
`activePrompts len x`. -/
theorem isQueryAwareCompressor_iff_mem_activePrompts {X Q : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (qcomp : X → Q → PMF X) :
    IsQueryAwareCompressor len qcomp ↔ ∀ x q m, qcomp x q m ≠ 0 → m ∈ activePrompts len x := by
  simp only [isQueryAwareCompressor_iff, mem_activePrompts]

/-- Lift a query-agnostic compressor `comp : X → PMF X` to a query-aware compressor ignoring `Q`. -/
noncomputable def liftAgnosticCompressor {X : Type*} (Q : Type*) (comp : X → PMF X) :
    X → Q → PMF X :=
  fun x _ ↦ comp x

theorem liftAgnosticCompressor_def {X : Type*} (Q : Type*) (comp : X → PMF X) :
    liftAgnosticCompressor Q comp = fun x _ ↦ comp x :=
  (rfl)

@[simp]
theorem liftAgnosticCompressor_apply {X : Type*} (Q : Type*) (comp : X → PMF X)
    (x : X) (q : Q) :
    liftAgnosticCompressor Q comp x q = comp x :=
  (rfl)

/-- Lifting a valid query-agnostic compressor yields a valid query-aware compressor. -/
theorem isQueryAwareCompressor_liftAgnosticCompressor {X Q : Type*} {len : X → ℕ}
    {comp : X → PMF X} (hcomp : IsCompressor len comp) :
    IsQueryAwareCompressor len (liftAgnosticCompressor Q comp) := by
  rw [isQueryAwareCompressor_def]
  rw [isCompressor_def] at hcomp
  intro x _ m
  exact hcomp x m

/-- Joint distribution over `(M, X, Q, Y)` induced by a query-aware compressor `qcomp`. -/
noncomputable def jointAwarePMF {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (qcomp : X → Q → PMF X) : PMF (X × X × Q × Y) :=
  P_XQY.bind fun (x, q, y) ↦ (qcomp x q).map fun m ↦ (m, x, q, y)

theorem jointAwarePMF_def {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (qcomp : X → Q → PMF X) :
    jointAwarePMF P_XQY qcomp =
      P_XQY.bind fun (x, q, y) ↦ (qcomp x q).map fun m ↦ (m, x, q, y) :=
  (rfl)

@[simp]
theorem jointAwarePMF_apply {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (qcomp : X → Q → PMF X) (m x : X) (q : Q) (y : Y) :
    jointAwarePMF P_XQY qcomp (m, x, q, y) = P_XQY (x, q, y) * qcomp x q m := by
  classical
  rw [jointAwarePMF_def, PMF.bind_apply, tsum_eq_single (x, q, y)]
  · rw [PMF.map_apply, tsum_eq_single m]
    · simp
    · intro m' hm'
      simp [hm'.symm]
  · rintro ⟨x', q', y'⟩ hne
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun m' ↦ by
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact False.elim (hne rfl)
      · rfl, mul_zero]

@[simp]
theorem jointAwarePMF_liftAgnosticCompressor {X Q Y : Type*} (P_XQY : PMF (X × Q × Y))
    (comp : X → PMF X) :
    jointAwarePMF P_XQY (liftAgnosticCompressor Q comp) = jointAgnosticPMF P_XQY comp := by
  ext ⟨m, x, q, y⟩
  simp

/-- Conditional distribution of `(X, Y)` given a positive-probability query `q`. -/
noncomputable def condXYGivenQ {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) :
    PMF (X × Y) :=
  PMF.ofFintype (fun xy : X × Y ↦ P_XQY (xy.1, q, xy.2) / marginalQ P_XQY q) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Fintype.sum_prod_type, ← marginalQ_apply,
      ← div_eq_mul_inv]
    exact ENNReal.div_self hq.ne' (PMF.apply_ne_top _ _))

@[simp]
theorem condXYGivenQ_apply {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) (x : X) (y : Y) :
    condXYGivenQ P_XQY q hq (x, y) = P_XQY (x, q, y) / marginalQ P_XQY q :=
  PMF.ofFintype_apply _ (x, y)

/-- Real-valued probability mass of `(x, y)` under the conditional distribution given `q`. -/
theorem toReal_condXYGivenQ_apply {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (y : Y) :
    (condXYGivenQ P_XQY q hq (x, y)).toReal =
      (P_XQY (x, q, y)).toReal / (marginalQ P_XQY q).toReal := by
  rw [condXYGivenQ_apply, ENNReal.toReal_div]

private lemma marginalQ_mul_condXYGivenQ {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (y : Y) :
    (marginalQ P_XQY q).toReal * (condXYGivenQ P_XQY q hq (x, y)).toReal =
      (P_XQY (x, q, y)).toReal := by
  rw [toReal_condXYGivenQ_apply]
  have hne : (marginalQ P_XQY q).toReal ≠ 0 :=
    (ENNReal.toReal_pos hq.ne' (PMF.apply_ne_top _ _)).ne'
  exact mul_div_cancel₀ _ hne

private lemma eq_zero_of_marginalQ_eq_zero {X Q Y : Type*} (instX : Fintype X) (instY : Fintype Y)
    {P_XQY : PMF (X × Q × Y)} {q : Q} (hq : marginalQ P_XQY q = 0) (x : X) (y : Y) :
    P_XQY (x, q, y) = 0 := by
  rw [marginalQ_apply, Finset.sum_eq_zero_iff] at hq
  have hx := hq x (Finset.mem_univ x)
  rw [Finset.sum_eq_zero_iff] at hx
  exact hx y (Finset.mem_univ y)

/-- Conditional distribution of prompt `X` given a positive-probability query `q`. -/
noncomputable def condXGivenQ {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) :
    PMF X :=
  (condXYGivenQ P_XQY q hq).map Prod.fst

theorem condXGivenQ_def {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) :
    condXGivenQ P_XQY q hq = (condXYGivenQ P_XQY q hq).map Prod.fst :=
  (rfl)

@[simp]
theorem condXGivenQ_apply {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) (x : X) :
    condXGivenQ P_XQY q hq x = marginalXQ P_XQY (x, q) / marginalQ P_XQY q := by
  rw [condXGivenQ_def, PMF.map_fst_apply_fintype]
  simp_rw [condXYGivenQ_apply, div_eq_mul_inv, ← Finset.sum_mul, ← marginalXQ_apply]

/-- Real-valued probability mass of `x` under the conditional distribution given `q`. -/
theorem toReal_condXGivenQ_apply {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) :
    (condXGivenQ P_XQY q hq x).toReal =
      (marginalXQ P_XQY (x, q)).toReal / (marginalQ P_XQY q).toReal := by
  rw [condXGivenQ_apply, ENNReal.toReal_div]

private lemma marginalQ_mul_condXGivenQ {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) (x : X) :
    (marginalQ P_XQY q).toReal * (condXGivenQ P_XQY q hq x).toReal =
      (marginalXQ P_XQY (x, q)).toReal := by
  rw [toReal_condXGivenQ_apply]
  have hne : (marginalQ P_XQY q).toReal ≠ 0 :=
    (ENNReal.toReal_pos hq.ne' (PMF.apply_ne_top _ _)).ne'
  exact mul_div_cancel₀ _ hne

end QueryAwareCompressors

/-! ### Average and conditional query-aware rates, distortions, and distortion-rate functions -/

section QueryAwareRatesAndDistortions

/-- Average compression rate `\mathbb{E}[\mathrm{len}(M) / \mathrm{len}(X)]` of a query-aware
compressor `qcomp` under `P_XQY`. -/
noncomputable def avgQueryAwareRate {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (qcomp : X → Q → PMF X) : ℝ :=
  ∑ z : X × X × Q × Y,
    (jointAwarePMF P_XQY qcomp z).toReal * ((len z.1 : ℝ) / (len z.2.1 : ℝ))

theorem avgQueryAwareRate_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (qcomp : X → Q → PMF X) :
    avgQueryAwareRate len P_XQY qcomp =
      ∑ z : X × X × Q × Y,
        (jointAwarePMF P_XQY qcomp z).toReal * ((len z.1 : ℝ) / (len z.2.1 : ℝ)) :=
  (rfl)

/-- Factorization of `avgQueryAwareRate` by prompt-query pair `(x, q)` and compressed `m`. -/
theorem avgQueryAwareRate_eq_sum {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (qcomp : X → Q → PMF X) :
    avgQueryAwareRate len P_XQY qcomp =
      ∑ x : X, ∑ q : Q, (marginalXQ P_XQY (x, q)).toReal *
        ∑ m : X, (qcomp x q m).toReal * ((len m : ℝ) / (len x : ℝ)) := by
  rw [avgQueryAwareRate_def]
  simp only [Fintype.sum_prod_type, jointAwarePMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmarg : (marginalXQ P_XQY (x, q)).toReal = ∑ y : Y, (P_XQY (x, q, y)).toReal := by
    rw [marginalXQ_apply, ENNReal.toReal_sum fun y _ ↦ P_XQY.apply_ne_top _]
  rw [hmarg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

@[simp]
theorem avgQueryAwareRate_liftAgnosticCompressor {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (comp : X → PMF X) :
    avgQueryAwareRate len P_XQY (liftAgnosticCompressor Q comp) =
      compressorRate len P_XQY comp := by
  rw [avgQueryAwareRate_def, compressorRate_def, jointAwarePMF_liftAgnosticCompressor]

/-- Average distortion `\mathbb{E}[d(Y, \mathrm{llm}(M, Q))]` of a query-aware compressor
`qcomp` under `P_XQY`. -/
noncomputable def avgQueryAwareDistortion {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (qcomp : X → Q → PMF X) : ℝ :=
  ∑ z : X × X × Q × Y,
    (jointAwarePMF P_XQY qcomp z).toReal * d z.2.2.2 (llm z.1 z.2.2.1)

theorem avgQueryAwareDistortion_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (qcomp : X → Q → PMF X) :
    avgQueryAwareDistortion P_XQY llm d qcomp =
      ∑ z : X × X × Q × Y,
        (jointAwarePMF P_XQY qcomp z).toReal * d z.2.2.2 (llm z.1 z.2.2.1) :=
  (rfl)

/-- Factorization of `avgQueryAwareDistortion` by `(x, q)` and compressed prompt `m`. -/
theorem avgQueryAwareDistortion_eq_sum {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (qcomp : X → Q → PMF X) :
    avgQueryAwareDistortion P_XQY llm d qcomp =
      ∑ x : X, ∑ q : Q, ∑ m : X, (qcomp x q m).toReal *
        ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m q) := by
  rw [avgQueryAwareDistortion_def]
  simp only [Fintype.sum_prod_type, jointAwarePMF_apply, ENNReal.toReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

@[simp]
theorem avgQueryAwareDistortion_liftAgnosticCompressor {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (comp : X → PMF X) :
    avgQueryAwareDistortion P_XQY llm d (liftAgnosticCompressor Q comp) =
      compressorDistortion P_XQY llm d comp := by
  rw [avgQueryAwareDistortion_def, compressorDistortion_def,
    jointAwarePMF_liftAgnosticCompressor]

/-- Average query-aware operational distortion-rate function at rate budget `R`. -/
noncomputable def avgQueryAwareDistortionRate {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
    avgQueryAwareRate len P_XQY qcomp ≤ R ∧ avgQueryAwareDistortion P_XQY llm d qcomp = D}

theorem avgQueryAwareDistortionRate_def {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDistortionRate len P_XQY llm d R =
      sInf {D : ℝ | ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
        avgQueryAwareRate len P_XQY qcomp ≤ R ∧
        avgQueryAwareDistortion P_XQY llm d qcomp = D} :=
  (rfl)

/-- Extended real-valued average query-aware operational distortion-rate function. -/
noncomputable def avgQueryAwareDistortionRateEReal {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) : EReal :=
  ⨅ qcomp : {qcomp // IsQueryAwareCompressor len qcomp ∧
    avgQueryAwareRate len P_XQY qcomp ≤ R},
    (avgQueryAwareDistortion P_XQY llm d qcomp.1 : EReal)

theorem avgQueryAwareDistortionRateEReal_def {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDistortionRateEReal len P_XQY llm d R =
      ⨅ qcomp : {qcomp // IsQueryAwareCompressor len qcomp ∧
        avgQueryAwareRate len P_XQY qcomp ≤ R},
        (avgQueryAwareDistortion P_XQY llm d qcomp.1 : EReal) :=
  (rfl)

/-- Conditional compression rate for a specific query `q` with `0 < marginalQ P_XQY q`. -/
noncomputable def condQueryAwareRate {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (qcomp : X → Q → PMF X) : ℝ :=
  ∑ xy : X × Y, ((condXYGivenQ P_XQY q hq) xy).toReal *
    ∑ m : X, (qcomp xy.1 q m).toReal * ((len m : ℝ) / (len xy.1 : ℝ))

theorem condQueryAwareRate_def {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (qcomp : X → Q → PMF X) :
    condQueryAwareRate len P_XQY q hq qcomp =
      ∑ xy : X × Y, ((condXYGivenQ P_XQY q hq) xy).toReal *
        ∑ m : X, (qcomp xy.1 q m).toReal * ((len m : ℝ) / (len xy.1 : ℝ)) :=
  (rfl)

/-- Factorization of `condQueryAwareRate` via the conditional prompt distribution
`condXGivenQ`. -/
theorem condQueryAwareRate_eq_sum {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (qcomp : X → Q → PMF X) :
    condQueryAwareRate len P_XQY q hq qcomp =
      ∑ x : X, ((condXGivenQ P_XQY q hq) x).toReal *
        ∑ m : X, (qcomp x q m).toReal * ((len m : ℝ) / (len x : ℝ)) := by
  rw [condQueryAwareRate_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  rw [condXGivenQ_def, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _]

/-- Conditional distortion for a specific query `q` with `0 < marginalQ P_XQY q`. -/
noncomputable def condQueryAwareDistortion {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (qcomp : X → Q → PMF X) : ℝ :=
  ∑ xy : X × Y, ((condXYGivenQ P_XQY q hq) xy).toReal *
    ∑ m : X, (qcomp xy.1 q m).toReal * d xy.2 (llm m q)

theorem condQueryAwareDistortion_def {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (qcomp : X → Q → PMF X) :
    condQueryAwareDistortion P_XQY llm d q hq qcomp =
      ∑ xy : X × Y, ((condXYGivenQ P_XQY q hq) xy).toReal *
        ∑ m : X, (qcomp xy.1 q m).toReal * d xy.2 (llm m q) :=
  (rfl)

/-- Factorization of `condQueryAwareDistortion` by prompt `x` and compressed prompt `m`. -/
theorem condQueryAwareDistortion_eq_sum {X Q Y : Type*} [Fintype X] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (qcomp : X → Q → PMF X) :
    condQueryAwareDistortion P_XQY llm d q hq qcomp =
      ∑ x : X, ∑ m : X, (qcomp x q m).toReal *
        ∑ y : Y, ((condXYGivenQ P_XQY q hq) (x, y)).toReal * d y (llm m q) := by
  rw [condQueryAwareDistortion_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Conditional query-aware operational distortion-rate function for query `q` at rate `R`. -/
noncomputable def condQueryAwareDistortionRate {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
    condQueryAwareRate len P_XQY q hq qcomp ≤ R ∧
    condQueryAwareDistortion P_XQY llm d q hq qcomp = D}

theorem condQueryAwareDistortionRate_def {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDistortionRate len P_XQY llm d q hq R =
      sInf {D : ℝ | ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
        condQueryAwareRate len P_XQY q hq qcomp ≤ R ∧
        condQueryAwareDistortion P_XQY llm d q hq qcomp = D} :=
  (rfl)

/-- Single-query compressor characterization of `condQueryAwareDistortionRate`: optimizing over a
full query-aware family `qcomp : X → Q → PMF X` is equivalent to optimizing directly over the
query-`q` slice `comp : X → PMF X` satisfying `IsCompressor len comp`. -/
theorem condQueryAwareDistortionRate_eq_slice_sInf {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDistortionRate len P_XQY llm d q hq R =
      sInf {D : ℝ | ∃ comp : X → PMF X, IsCompressor len comp ∧
        (∑ xy : X × Y, ((condXYGivenQ P_XQY q hq) xy).toReal *
          ∑ m : X, (comp xy.1 m).toReal * ((len m : ℝ) / (len xy.1 : ℝ))) ≤ R ∧
        (∑ xy : X × Y, ((condXYGivenQ P_XQY q hq) xy).toReal *
          ∑ m : X, (comp xy.1 m).toReal * d xy.2 (llm m q)) = D} := by
  rw [condQueryAwareDistortionRate_def]
  congr 1
  ext D
  refine ⟨?_, ?_⟩
  · rintro ⟨qcomp, hqcomp, hrate, rfl⟩
    refine ⟨fun x ↦ qcomp x q, (isCompressor_def len _).mpr fun x m ↦
      (isQueryAwareCompressor_def len qcomp).mp hqcomp x q m, hrate, rfl⟩
  · rintro ⟨comp, hcomp, hrate, rfl⟩
    exact ⟨liftAgnosticCompressor Q comp, isQueryAwareCompressor_liftAgnosticCompressor hcomp,
      hrate, rfl⟩

/-- Extended real-valued conditional query-aware operational distortion-rate function for `q`. -/
noncomputable def condQueryAwareDistortionRateEReal {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) : EReal :=
  ⨅ qcomp : {qcomp // IsQueryAwareCompressor len qcomp ∧
    condQueryAwareRate len P_XQY q hq qcomp ≤ R},
    (condQueryAwareDistortion P_XQY llm d q hq qcomp.1 : EReal)

theorem condQueryAwareDistortionRateEReal_def {X Q Y : Type*} [Fintype X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDistortionRateEReal len P_XQY llm d q hq R =
      ⨅ qcomp : {qcomp // IsQueryAwareCompressor len qcomp ∧
        condQueryAwareRate len P_XQY q hq qcomp ≤ R},
        (condQueryAwareDistortion P_XQY llm d q hq qcomp.1 : EReal) :=
  (rfl)

/-- Law of total probability for `avgQueryAwareRate`: average rate equals the `marginalQ`-weighted
sum of conditional rates over active queries `q`. -/
theorem avgQueryAwareRate_eq_sum_condQueryAwareRate {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (qcomp : X → Q → PMF X) :
    avgQueryAwareRate len P_XQY qcomp =
      ∑ q : Q, if hq : 0 < marginalQ P_XQY q then
        (marginalQ P_XQY q).toReal * condQueryAwareRate len P_XQY q hq qcomp else 0 := by
  rw [avgQueryAwareRate_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hq
  · rw [condQueryAwareRate_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, marginalQ_mul_condXGivenQ]
  · have hq0 : marginalQ P_XQY q = 0 := le_zero_iff.mp (not_lt.mp hq)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hxq0 : marginalXQ P_XQY (x, q) = 0 := by
      rw [marginalXQ_apply]
      exact Finset.sum_eq_zero fun y _ ↦
        eq_zero_of_marginalQ_eq_zero ‹Fintype X› ‹Fintype Y› hq0 x y
    simp [hxq0]

/-- Law of total probability for `avgQueryAwareDistortion`: average distortion equals the
`marginalQ`-weighted sum of conditional distortions over active queries `q`. -/
theorem avgQueryAwareDistortion_eq_sum_condQueryAwareDistortion {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (qcomp : X → Q → PMF X) :
    avgQueryAwareDistortion P_XQY llm d qcomp =
      ∑ q : Q, if hq : 0 < marginalQ P_XQY q then
        (marginalQ P_XQY q).toReal * condQueryAwareDistortion P_XQY llm d q hq qcomp else 0 := by
  rw [avgQueryAwareDistortion_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hq
  · rw [condQueryAwareDistortion_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, marginalQ_mul_condXYGivenQ]
  · have hq0 : marginalQ P_XQY q = 0 := le_zero_iff.mp (not_lt.mp hq)
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    have hsum0 : ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m q) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [eq_zero_of_marginalQ_eq_zero ‹Fintype X› ‹Fintype Y› hq0 x y]
    rw [hsum0, mul_zero]

end QueryAwareRatesAndDistortions

/-! ### Query-aware primal and dual linear programs -/

section QueryAwareLPs

/-- Expected distortion vector `\bar{d}^q_{x, m}` for the average query-aware LP, indexed by
prompt-query pair `(x, q)` and active candidate `m`. -/
noncomputable def avgDistVec {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (xq : X × Q) (m : activePrompts len xq.1) : ℝ :=
  ∑ y : Y, (P_XQY (xq.1, xq.2, y)).toReal * d y (llm m.1 xq.2)

theorem avgDistVec_def {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (xq : X × Q) (m : activePrompts len xq.1) :
    avgDistVec len P_XQY llm d xq m =
      ∑ y : Y, (P_XQY (xq.1, xq.2, y)).toReal * d y (llm m.1 xq.2) :=
  (rfl)

/-- Whenever `0 < marginalXQ P_XQY (x, q)`, `avgDistVec` factors as `P_{XQ}(x, q)` times the
conditional expectation of `d(Y, llm(m, q))` under `condYGivenXQ P_XQY x q hxq`. -/
theorem avgDistVec_eq_marginalXQ_mul_expected {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) {x : X} {q : Q} (hxq : 0 < marginalXQ P_XQY (x, q))
    (m : activePrompts len x) :
    avgDistVec len P_XQY llm d (x, q) m =
      (marginalXQ P_XQY (x, q)).toReal *
        ∑ y : Y, (condYGivenXQ P_XQY x q hxq y).toReal * d y (llm m.1 q) := by
  rw [avgDistVec_def, Finset.mul_sum]
  have hne : (marginalXQ P_XQY (x, q)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hxq.ne' (PMF.apply_ne_top _ _)).ne'
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_condYGivenXQ_apply, ← mul_assoc, mul_div_cancel₀ _ hne]

/-- Every entry of `avgDistVec` is nonnegative whenever `d` is nonnegative. -/
theorem avgDistVec_nonneg {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (xq : X × Q) (m : activePrompts len xq.1) :
    0 ≤ avgDistVec len P_XQY llm d xq m := by
  rw [avgDistVec_def]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd y (llm m.1 xq.2))

/-- Expected compression rate vector `\bar{r}^q_{x, m}` for the average query-aware LP. -/
noncomputable def avgRateVec {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (xq : X × Q)
    (m : activePrompts len xq.1) : ℝ :=
  (marginalXQ P_XQY xq).toReal * ((len m.1 : ℝ) / (len xq.1 : ℝ))

theorem avgRateVec_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (xq : X × Q) (m : activePrompts len xq.1) :
    avgRateVec len P_XQY xq m =
      (marginalXQ P_XQY xq).toReal * ((len m.1 : ℝ) / (len xq.1 : ℝ)) :=
  (rfl)

/-- Every entry of `avgRateVec` is always nonnegative. -/
theorem avgRateVec_nonneg {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (xq : X × Q) (m : activePrompts len xq.1) :
    0 ≤ avgRateVec len P_XQY xq m := by
  rw [avgRateVec_def]
  exact mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Nat.cast_nonneg (len m.1)) (Nat.cast_nonneg (len xq.1)))

/-- Conditional expected distortion vector `d^q_{x, m}` for query `q`. -/
noncomputable def condDistVec {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (x : X) (m : activePrompts len x) : ℝ :=
  ∑ y : Y, ((condXYGivenQ P_XQY q hq) (x, y)).toReal * d y (llm m.1 q)

theorem condDistVec_def {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (x : X) (m : activePrompts len x) :
    condDistVec len P_XQY llm d q hq x m =
      ∑ y : Y, ((condXYGivenQ P_XQY q hq) (x, y)).toReal * d y (llm m.1 q) :=
  (rfl)

/-- Whenever `0 < marginalQ P_XQY q` and `0 < marginalXQ P_XQY (x, q)`, `condDistVec` factors as
`P_{X|Q}(x | q)` times the conditional expectation of `d(Y, llm(m, q))` under `condYGivenXQ`. -/
theorem condDistVec_eq_condXGivenQ_mul_expected {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) {q : Q} (hq : 0 < marginalQ P_XQY q) {x : X}
    (hxq : 0 < marginalXQ P_XQY (x, q)) (m : activePrompts len x) :
    condDistVec len P_XQY llm d q hq x m =
      ((condXGivenQ P_XQY q hq) x).toReal *
        ∑ y : Y, (condYGivenXQ P_XQY x q hxq y).toReal * d y (llm m.1 q) := by
  rw [condDistVec_def, Finset.mul_sum]
  have hne_xq : (marginalXQ P_XQY (x, q)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hxq.ne' (PMF.apply_ne_top _ _)).ne'
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hprob : ((condXGivenQ P_XQY q hq) x).toReal * (condYGivenXQ P_XQY x q hxq y).toReal =
      ((condXYGivenQ P_XQY q hq) (x, y)).toReal := by
    rw [toReal_condXGivenQ_apply, toReal_condYGivenXQ_apply, toReal_condXYGivenQ_apply,
      div_mul_div_comm, mul_comm (marginalXQ P_XQY (x, q)).toReal,
      mul_div_mul_right _ _ hne_xq]
  rw [← mul_assoc, hprob]

/-- Every entry of `condDistVec` is nonnegative whenever `d` is nonnegative. -/
theorem condDistVec_nonneg {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (q : Q) (hq : 0 < marginalQ P_XQY q) (x : X)
    (m : activePrompts len x) :
    0 ≤ condDistVec len P_XQY llm d q hq x m := by
  rw [condDistVec_def]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd y (llm m.1 q))

/-- Conditional expected compression rate vector `r^q_{x, m}` for query `q`. -/
noncomputable def condRateVec {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (m : activePrompts len x) : ℝ :=
  ((condXGivenQ P_XQY q hq) x).toReal * ((len m.1 : ℝ) / (len x : ℝ))

theorem condRateVec_def {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (m : activePrompts len x) :
    condRateVec len P_XQY q hq x m =
      ((condXGivenQ P_XQY q hq) x).toReal * ((len m.1 : ℝ) / (len x : ℝ)) :=
  (rfl)

/-- Every entry of `condRateVec` is always nonnegative. -/
theorem condRateVec_nonneg {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    (x : X) (m : activePrompts len x) :
    0 ≤ condRateVec len P_XQY q hq x m := by
  rw [condRateVec_def]
  exact mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Nat.cast_nonneg (len m.1)) (Nat.cast_nonneg (len x)))

/-- Minimum achievable rate for the average query-aware linear program. -/
noncomputable def avgQueryAwareMinRate {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) : ℝ :=
  separableMinRate (avgRateVec len P_XQY)

theorem avgQueryAwareMinRate_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) :
    avgQueryAwareMinRate len P_XQY = separableMinRate (avgRateVec len P_XQY) :=
  (rfl)

/-- Minimum achievable rate for the conditional query-aware linear program at query `q`. -/
noncomputable def condQueryAwareMinRate {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (q : Q) (hq : 0 < marginalQ P_XQY q) : ℝ :=
  separableMinRate (condRateVec len P_XQY q hq)

theorem condQueryAwareMinRate_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (q : Q) (hq : 0 < marginalQ P_XQY q) :
    condQueryAwareMinRate len P_XQY q hq = separableMinRate (condRateVec len P_XQY q hq) :=
  (rfl)

/-- The conditional minimum achievable rate for any active query `q` is at most `1`. -/
theorem condQueryAwareMinRate_le_one {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q) :
    condQueryAwareMinRate len P_XQY q hq ≤ 1 := by
  rw [condQueryAwareMinRate_def, separableMinRate_def]
  calc
    ∑ x : X, (Finset.univ.image fun m : activePrompts len x ↦
        condRateVec len P_XQY q hq x m).min' (Finset.univ_nonempty.image _)
        ≤ ∑ x : X, condRateVec len P_XQY q hq x ⟨x, self_mem_activePrompts len x⟩ := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.min'_le _ _ ?_
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    _ ≤ ∑ x : X, ((condXGivenQ P_XQY q hq) x).toReal := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [condRateVec_def]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (div_self_le_one (len x : ℝ))
    _ = 1 := PMF.sum_toReal_eq_one _

/-- The minimum average query-aware rate `avgQueryAwareMinRate` coincides with the query-agnostic
minimum achievable rate `minAchievableRate`. -/
theorem avgQueryAwareMinRate_eq_minAchievableRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Finite Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) :
    avgQueryAwareMinRate len P_XQY = minAchievableRate len P_XQY := by
  have := Fintype.ofFinite Y
  rw [avgQueryAwareMinRate_def, separableMinRate_def, minAchievableRate_def,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_div_assoc]
  let rMinNat : ℕ := ((activePrompts len x).image len).min'
    ((activePrompts_nonempty len x).image len)
  have hq_min : ∀ q : Q,
      (Finset.univ.image fun m : activePrompts len x ↦ avgRateVec len P_XQY (x, q) m).min'
          (Finset.univ_nonempty.image _) =
        (marginalXQ P_XQY (x, q)).toReal * ((rMinNat : ℝ) / (len x : ℝ)) := by
    intro q
    refine le_antisymm ?_ ?_
    · obtain ⟨mStar, hmStar, hmStar_eq⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((activePrompts len x).image len)
          ((activePrompts_nonempty len x).image len))
      have hmem : (marginalXQ P_XQY (x, q)).toReal * ((rMinNat : ℝ) / (len x : ℝ)) ∈
          Finset.univ.image (fun m : activePrompts len x ↦ avgRateVec len P_XQY (x, q) m) := by
        refine Finset.mem_image.mpr ⟨⟨mStar, hmStar⟩, Finset.mem_univ _, ?_⟩
        rw [avgRateVec_def, hmStar_eq]
      exact Finset.min'_le _ _ hmem
    · refine Finset.le_min' _ (Finset.univ_nonempty.image _) _ fun v hv ↦ ?_
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      rw [avgRateVec_def]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (len x))
      exact Nat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem len m.2))
  simp_rw [hq_min, ← Finset.sum_mul]
  congr 1
  rw [marginalX_apply, ENNReal.toReal_sum fun q _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦
    P_XQY.apply_ne_top _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [marginalXQ_apply, ENNReal.toReal_sum fun y _ ↦ P_XQY.apply_ne_top _]

private lemma sum_activePrompts_eq_sum_univ_aware {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (x : X) {p : PMF X} (hp : ∀ m, p m ≠ 0 → m ∈ activePrompts len x)
    (f : X → ℝ) :
    ∑ m : activePrompts len x, (p m.1).toReal * f m.1 = ∑ m : X, (p m).toReal * f m := by
  rw [Finset.sum_coe_sort (activePrompts len x) (fun m ↦ (p m).toReal * f m)]
  refine Finset.sum_subset (Finset.subset_univ (activePrompts len x)) fun m _ hm ↦ ?_
  have hzero : p m = 0 := by
    by_contra hne
    exact hm (hp m hne)
  simp [hzero]

private noncomputable def mkCompressorFromSimplex {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1) : X → PMF X :=
  fun x ↦ PMF.ofFintype
    (fun m ↦ if hm : m ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m, hm⟩) else 0)
    (by
      have hsub :
          ∑ m : X, (if hm : m ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m, hm⟩) else 0) =
            ∑ m ∈ activePrompts len x,
              (if hm : m ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m, hm⟩) else 0) := by
        refine (Finset.sum_subset (Finset.subset_univ (activePrompts len x)) fun m _ hm ↦ ?_).symm
        split_ifs
        rfl
      rw [hsub, ← Finset.sum_coe_sort (activePrompts len x)]
      have hcoe :
          ∑ m : activePrompts len x,
              (if hm : m.1 ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m.1, hm⟩) else 0) =
            ∑ m : activePrompts len x, ENNReal.ofReal (z x m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · rfl
        · exact False.elim (hm m.2)
      rw [hcoe, ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hz_nonneg x m, hz_sum x,
        ENNReal.ofReal_one])

private lemma mkCompressorFromSimplex_isCompressor {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1) :
    IsCompressor len (mkCompressorFromSimplex len z hz_nonneg hz_sum) := by
  rw [isCompressor_iff_mem_activePrompts]
  intro x m hm
  dsimp only [mkCompressorFromSimplex] at hm
  rw [PMF.ofFintype_apply] at hm
  split_ifs at hm with h
  · exact h
  · exact False.elim (hm rfl)

private lemma mkCompressorFromSimplex_toReal_eq {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1)
    (x : X) (m : activePrompts len x) :
    (mkCompressorFromSimplex len z hz_nonneg hz_sum x m.1).toReal = z x m := by
  dsimp only [mkCompressorFromSimplex]
  rw [PMF.ofFintype_apply]
  split_ifs with hm
  · exact ENNReal.toReal_ofReal (hz_nonneg x ⟨m.1, hm⟩)
  · exact False.elim (hm m.2)

private noncomputable def qcompToSimplex {X Q : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (qcomp : X → Q → PMF X) : ∀ xq : X × Q, activePrompts len xq.1 → ℝ :=
  fun xq m ↦ (qcomp xq.1 xq.2 m.1).toReal

private noncomputable def simplexToQcomp {X Q : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ xq : X × Q, activePrompts len xq.1 → ℝ)
    (hz_nonneg : ∀ xq m, 0 ≤ z xq m) (hz_sum : ∀ xq, ∑ m, z xq m = 1) :
    X → Q → PMF X :=
  fun x q ↦ mkCompressorFromSimplex len (fun x' ↦ z (x', q)) (fun x' ↦ hz_nonneg (x', q))
    (fun x' ↦ hz_sum (x', q)) x

private lemma simplexToQcomp_isQueryAwareCompressor {X Q : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ xq : X × Q, activePrompts len xq.1 → ℝ)
    (hz_nonneg : ∀ xq m, 0 ≤ z xq m) (hz_sum : ∀ xq, ∑ m, z xq m = 1) :
    IsQueryAwareCompressor len (simplexToQcomp len z hz_nonneg hz_sum) := by
  rw [isQueryAwareCompressor_def]
  intro x q m
  have hcomp := mkCompressorFromSimplex_isCompressor len (fun x' ↦ z (x', q))
    (fun x' ↦ hz_nonneg (x', q)) (fun x' ↦ hz_sum (x', q))
  rw [isCompressor_def] at hcomp
  exact hcomp x m

private lemma simplexToQcomp_toReal_eq {X Q : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ xq : X × Q, activePrompts len xq.1 → ℝ)
    (hz_nonneg : ∀ xq m, 0 ≤ z xq m) (hz_sum : ∀ xq, ∑ m, z xq m = 1)
    (xq : X × Q) (m : activePrompts len xq.1) :
    (simplexToQcomp len z hz_nonneg hz_sum xq.1 xq.2 m.1).toReal = z xq m :=
  mkCompressorFromSimplex_toReal_eq len (fun x' ↦ z (x', xq.2))
    (fun x' ↦ hz_nonneg (x', xq.2)) (fun x' ↦ hz_sum (x', xq.2)) xq.1 m

private lemma avgQueryAwareRate_eq_separableRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) {qcomp : X → Q → PMF X}
    (hqcomp : IsQueryAwareCompressor len qcomp) :
    avgQueryAwareRate len P_XQY qcomp =
      ∑ xq : X × Q, ∑ m : activePrompts len xq.1,
        avgRateVec len P_XQY xq m * qcompToSimplex len qcomp xq m := by
  rw [avgQueryAwareRate_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hp : ∀ m, qcomp x q m ≠ 0 → m ∈ activePrompts len x :=
    fun m hm ↦ (isQueryAwareCompressor_iff_mem_activePrompts len qcomp).mp hqcomp x q m hm
  rw [← sum_activePrompts_eq_sum_univ_aware len x hp (fun m ↦ (len m : ℝ) / (len x : ℝ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [avgRateVec_def, qcompToSimplex]
  ring

private lemma avgQueryAwareDistortion_eq_separableLPObj {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    {qcomp : X → Q → PMF X} (hqcomp : IsQueryAwareCompressor len qcomp) :
    avgQueryAwareDistortion P_XQY llm d qcomp =
      separableLPObj (avgDistVec len P_XQY llm d) (qcompToSimplex len qcomp) := by
  rw [avgQueryAwareDistortion_eq_sum, separableLPObj_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hp : ∀ m, qcomp x q m ≠ 0 → m ∈ activePrompts len x :=
    fun m hm ↦ (isQueryAwareCompressor_iff_mem_activePrompts len qcomp).mp hqcomp x q m hm
  rw [← sum_activePrompts_eq_sum_univ_aware len x hp
    (fun m ↦ ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m q))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [avgDistVec_def, qcompToSimplex, mul_comm]

private lemma qcompToSimplex_feasible {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) {qcomp : X → Q → PMF X}
    (hqcomp : IsQueryAwareCompressor len qcomp) {R : ℝ}
    (hrate : avgQueryAwareRate len P_XQY qcomp ≤ R) :
    IsSeparableLPFeasible (avgRateVec len P_XQY) R (qcompToSimplex len qcomp) := by
  rw [isSeparableLPFeasible_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun xq ↦ ?_, ?_⟩
  · have hp : ∀ m, qcomp xq.1 xq.2 m ≠ 0 → m ∈ activePrompts len xq.1 :=
      fun m hm ↦ (isQueryAwareCompressor_iff_mem_activePrompts len qcomp).mp hqcomp xq.1 xq.2 m hm
    have h1 := sum_activePrompts_eq_sum_univ_aware len xq.1 hp (fun _ ↦ 1)
    simp only [mul_one, PMF.sum_toReal_eq_one] at h1
    exact h1
  · rwa [← avgQueryAwareRate_eq_separableRate len P_XQY hqcomp]

private lemma simplexToQcomp_feasible {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    {R : ℝ} {z : ∀ xq : X × Q, activePrompts len xq.1 → ℝ}
    (hz : IsSeparableLPFeasible (avgRateVec len P_XQY) R z) :
    ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
      avgQueryAwareRate len P_XQY qcomp ≤ R ∧
      avgQueryAwareDistortion P_XQY llm d qcomp =
        separableLPObj (avgDistVec len P_XQY llm d) z := by
  rw [isSeparableLPFeasible_iff] at hz
  let qcomp := simplexToQcomp len z hz.1 hz.2.1
  have hqcomp : IsQueryAwareCompressor len qcomp :=
    simplexToQcomp_isQueryAwareCompressor len z hz.1 hz.2.1
  have hqs : qcompToSimplex len qcomp = z := by
    ext xq m
    exact simplexToQcomp_toReal_eq len z hz.1 hz.2.1 xq m
  refine ⟨qcomp, hqcomp, ?_, ?_⟩
  · rw [avgQueryAwareRate_eq_separableRate len P_XQY hqcomp, hqs]
    exact hz.2.2
  · rw [avgQueryAwareDistortion_eq_separableLPObj len P_XQY llm d hqcomp, hqs]

/-- Equivalence between the average query-aware operational distortion-rate function and the
average query-aware primal linear program value. -/
theorem avgQueryAwareDistortionRate_eq_primalLP {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDistortionRate len P_XQY llm d R =
      separableLPVal (avgDistVec len P_XQY llm d) (avgRateVec len P_XQY) R := by
  rw [avgQueryAwareDistortionRate_def, separableLPVal_def]
  congr 1
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨qcomp, hqcomp, hrate, rfl⟩
    refine ⟨qcompToSimplex len qcomp, qcompToSimplex_feasible len P_XQY hqcomp hrate, ?_⟩
    exact (avgQueryAwareDistortion_eq_separableLPObj len P_XQY llm d hqcomp).symm
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨qcomp, hqcomp, hrate, hdist⟩ := simplexToQcomp_feasible len P_XQY llm d hz
    exact ⟨qcomp, hqcomp, hrate, hdist⟩

/-- Extended real-valued equivalence between the average query-aware distortion-rate function and
the average query-aware primal linear program value. -/
theorem avgQueryAwareDistortionRateEReal_eq_primalLPEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDistortionRateEReal len P_XQY llm d R =
      separableLPValEReal (avgDistVec len P_XQY llm d) (avgRateVec len P_XQY) R := by
  rw [avgQueryAwareDistortionRateEReal_def, separableLPValEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    obtain ⟨qcomp, hqcomp, hrate, hdist⟩ := simplexToQcomp_feasible len P_XQY llm d z.2
    refine iInf_le_of_le ⟨qcomp, hqcomp, hrate⟩ ?_
    rw [hdist]
  · refine le_iInf fun qcomp ↦ ?_
    refine iInf_le_of_le
      ⟨qcompToSimplex len qcomp.1, qcompToSimplex_feasible len P_XQY qcomp.2.1 qcomp.2.2⟩ ?_
    rw [avgQueryAwareDistortion_eq_separableLPObj len P_XQY llm d qcomp.2.1]

private noncomputable def condQcompToSimplex {X Q : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (q : Q) (qcomp : X → Q → PMF X) : ∀ x : X, activePrompts len x → ℝ :=
  fun x m ↦ (qcomp x q m.1).toReal

private noncomputable def condSimplexToQcomp {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Type*) (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1) : X → Q → PMF X :=
  liftAgnosticCompressor Q (mkCompressorFromSimplex len z hz_nonneg hz_sum)

private lemma condQueryAwareRate_eq_separableRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    {qcomp : X → Q → PMF X} (hqcomp : IsQueryAwareCompressor len qcomp) :
    condQueryAwareRate len P_XQY q hq qcomp =
      ∑ x : X, ∑ m : activePrompts len x,
        condRateVec len P_XQY q hq x m * condQcompToSimplex len q qcomp x m := by
  rw [condQueryAwareRate_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp : ∀ m, qcomp x q m ≠ 0 → m ∈ activePrompts len x :=
    fun m hm ↦ (isQueryAwareCompressor_iff_mem_activePrompts len qcomp).mp hqcomp x q m hm
  rw [← sum_activePrompts_eq_sum_univ_aware len x hp (fun m ↦ (len m : ℝ) / (len x : ℝ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [condRateVec_def, condQcompToSimplex]
  ring

private lemma condQueryAwareDistortion_eq_separableLPObj {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) {qcomp : X → Q → PMF X}
    (hqcomp : IsQueryAwareCompressor len qcomp) :
    condQueryAwareDistortion P_XQY llm d q hq qcomp =
      separableLPObj (condDistVec len P_XQY llm d q hq) (condQcompToSimplex len q qcomp) := by
  rw [condQueryAwareDistortion_eq_sum, separableLPObj_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp : ∀ m, qcomp x q m ≠ 0 → m ∈ activePrompts len x :=
    fun m hm ↦ (isQueryAwareCompressor_iff_mem_activePrompts len qcomp).mp hqcomp x q m hm
  rw [← sum_activePrompts_eq_sum_univ_aware len x hp
    (fun m ↦ ∑ y : Y, ((condXYGivenQ P_XQY q hq) (x, y)).toReal * d y (llm m q))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [condDistVec_def, condQcompToSimplex, mul_comm]

private lemma condQcompToSimplex_feasible {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (q : Q) (hq : 0 < marginalQ P_XQY q)
    {qcomp : X → Q → PMF X} (hqcomp : IsQueryAwareCompressor len qcomp) {R : ℝ}
    (hrate : condQueryAwareRate len P_XQY q hq qcomp ≤ R) :
    IsSeparableLPFeasible (condRateVec len P_XQY q hq) R (condQcompToSimplex len q qcomp) := by
  rw [isSeparableLPFeasible_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_, ?_⟩
  · have hp : ∀ m, qcomp x q m ≠ 0 → m ∈ activePrompts len x :=
      fun m hm ↦ (isQueryAwareCompressor_iff_mem_activePrompts len qcomp).mp hqcomp x q m hm
    have h1 := sum_activePrompts_eq_sum_univ_aware len x hp (fun _ ↦ 1)
    simp only [mul_one, PMF.sum_toReal_eq_one] at h1
    exact h1
  · rwa [← condQueryAwareRate_eq_separableRate len P_XQY q hq hqcomp]

private lemma condSimplexToQcomp_feasible {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) {R : ℝ}
    {z : ∀ x : X, activePrompts len x → ℝ}
    (hz : IsSeparableLPFeasible (condRateVec len P_XQY q hq) R z) :
    ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
      condQueryAwareRate len P_XQY q hq qcomp ≤ R ∧
      condQueryAwareDistortion P_XQY llm d q hq qcomp =
        separableLPObj (condDistVec len P_XQY llm d q hq) z := by
  rw [isSeparableLPFeasible_iff] at hz
  let qcomp := condSimplexToQcomp Q len z hz.1 hz.2.1
  have hqcomp : IsQueryAwareCompressor len qcomp :=
    isQueryAwareCompressor_liftAgnosticCompressor
      (mkCompressorFromSimplex_isCompressor len z hz.1 hz.2.1)
  have hqs : condQcompToSimplex len q qcomp = z := by
    ext x m
    exact mkCompressorFromSimplex_toReal_eq len z hz.1 hz.2.1 x m
  refine ⟨qcomp, hqcomp, ?_, ?_⟩
  · rw [condQueryAwareRate_eq_separableRate len P_XQY q hq hqcomp, hqs]
    exact hz.2.2
  · rw [condQueryAwareDistortion_eq_separableLPObj len P_XQY llm d q hq hqcomp, hqs]

/-- Equivalence between the conditional query-aware operational distortion-rate function for `q`
and the conditional query-aware primal linear program value. -/
theorem condQueryAwareDistortionRate_eq_primalLP {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDistortionRate len P_XQY llm d q hq R =
      separableLPVal (condDistVec len P_XQY llm d q hq) (condRateVec len P_XQY q hq) R := by
  rw [condQueryAwareDistortionRate_def, separableLPVal_def]
  congr 1
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨qcomp, hqcomp, hrate, rfl⟩
    refine ⟨condQcompToSimplex len q qcomp, condQcompToSimplex_feasible len P_XQY q hq hqcomp hrate,
      ?_⟩
    exact (condQueryAwareDistortion_eq_separableLPObj len P_XQY llm d q hq hqcomp).symm
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨qcomp, hqcomp, hrate, hdist⟩ := condSimplexToQcomp_feasible len P_XQY llm d q hq hz
    exact ⟨qcomp, hqcomp, hrate, hdist⟩

/-- Extended real-valued equivalence between the conditional query-aware distortion-rate function
for `q` and the conditional query-aware primal linear program value. -/
theorem condQueryAwareDistortionRateEReal_eq_primalLPEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDistortionRateEReal len P_XQY llm d q hq R =
      separableLPValEReal (condDistVec len P_XQY llm d q hq) (condRateVec len P_XQY q hq) R := by
  rw [condQueryAwareDistortionRateEReal_def, separableLPValEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    obtain ⟨qcomp, hqcomp, hrate, hdist⟩ := condSimplexToQcomp_feasible len P_XQY llm d q hq z.2
    refine iInf_le_of_le ⟨qcomp, hqcomp, hrate⟩ ?_
    rw [hdist]
  · refine le_iInf fun qcomp ↦ ?_
    refine iInf_le_of_le
      ⟨condQcompToSimplex len q qcomp.1,
        condQcompToSimplex_feasible len P_XQY q hq qcomp.2.1 qcomp.2.2⟩ ?_
    rw [condQueryAwareDistortion_eq_separableLPObj len P_XQY llm d q hq qcomp.2.1]

/-- Strong LP duality for the average query-aware distortion-rate function whenever `d` is
nonnegative and `minAchievableRate len P_XQY ≤ R`. -/
theorem avgQueryAwareDistortionRate_eq_dualLP {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    avgQueryAwareDistortionRate len P_XQY llm d R =
      separableDualVal (avgDistVec len P_XQY llm d) (avgRateVec len P_XQY) R := by
  rw [avgQueryAwareDistortionRate_eq_primalLP]
  have hR' : separableMinRate (avgRateVec len P_XQY) ≤ R := by
    rwa [← avgQueryAwareMinRate_def, avgQueryAwareMinRate_eq_minAchievableRate]
  exact separableLPVal_eq_separableDualVal
    (avgDistVec len P_XQY llm d) (avgRateVec len P_XQY) (avgDistVec_nonneg len P_XQY llm hd) hR'

/-- Extended real-valued strong LP duality for the average query-aware distortion-rate function
for all `R : ℝ`. -/
theorem avgQueryAwareDistortionRateEReal_eq_dualLPEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDistortionRateEReal len P_XQY llm d R =
      separableDualValEReal (avgDistVec len P_XQY llm d) (avgRateVec len P_XQY) R := by
  rw [avgQueryAwareDistortionRateEReal_eq_primalLPEReal]
  exact separableLPValEReal_eq_separableDualValEReal
    (avgDistVec len P_XQY llm d) (avgRateVec len P_XQY) R

/-- Strong LP duality for the conditional query-aware distortion-rate function at query `q`
whenever `d` is nonnegative and `condQueryAwareMinRate len P_XQY q hq ≤ R`. -/
theorem condQueryAwareDistortionRate_eq_dualLP {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (q : Q) (hq : 0 < marginalQ P_XQY q) {R : ℝ}
    (hR : condQueryAwareMinRate len P_XQY q hq ≤ R) :
    condQueryAwareDistortionRate len P_XQY llm d q hq R =
      separableDualVal (condDistVec len P_XQY llm d q hq) (condRateVec len P_XQY q hq) R := by
  rw [condQueryAwareDistortionRate_eq_primalLP]
  exact separableLPVal_eq_separableDualVal
    (condDistVec len P_XQY llm d q hq) (condRateVec len P_XQY q hq)
    (condDistVec_nonneg len P_XQY llm hd q hq) hR

/-- Extended real-valued strong LP duality for the conditional query-aware distortion-rate
function at query `q` for all `R : ℝ`. -/
theorem condQueryAwareDistortionRateEReal_eq_dualLPEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDistortionRateEReal len P_XQY llm d q hq R =
      separableDualValEReal (condDistVec len P_XQY llm d q hq) (condRateVec len P_XQY q hq) R := by
  rw [condQueryAwareDistortionRateEReal_eq_primalLPEReal]
  exact separableLPValEReal_eq_separableDualValEReal
    (condDistVec len P_XQY llm d q hq) (condRateVec len P_XQY q hq) R

end QueryAwareLPs

/-! ### Query-aware vs. query-agnostic and variable-rate inequalities -/

section VariableRateInequalities

private lemma avgQueryAwareDistortion_nonneg {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (qcomp : X → Q → PMF X) :
    0 ≤ avgQueryAwareDistortion P_XQY llm d qcomp := by
  rw [avgQueryAwareDistortion_def]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hd z.2.2.2 (llm z.1 z.2.2.1))

/-- Query-aware prompt compression achieves distortion at most that of query-agnostic prompt
compression at the same rate budget `R`. -/
theorem avgQueryAwareDistortionRate_le_distortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    avgQueryAwareDistortionRate len P_XQY llm d R ≤ distortionRate len P_XQY llm d R := by
  rw [avgQueryAwareDistortionRate_def, distortionRate_def]
  set S_aware : Set ℝ := {D : ℝ | ∃ qcomp, IsQueryAwareCompressor len qcomp ∧
    avgQueryAwareRate len P_XQY qcomp ≤ R ∧ avgQueryAwareDistortion P_XQY llm d qcomp = D}
  set S_agn : Set ℝ := {D : ℝ | ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}
  have hsub : S_agn ⊆ S_aware := by
    rintro D ⟨comp, hcomp, hrate, rfl⟩
    refine ⟨liftAgnosticCompressor Q comp, isQueryAwareCompressor_liftAgnosticCompressor hcomp,
      ?_, ?_⟩
    · simpa using hrate
    · exact avgQueryAwareDistortion_liftAgnosticCompressor P_XQY llm d comp
  obtain ⟨comp₀, hcomp₀, hrate₀⟩ := exists_isCompressor_rate_eq_minAchievableRate len P_XQY
  have hne_agn : S_agn.Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hcomp₀, hrate₀.le.trans hR, rfl⟩
  have hbdd_aware : BddBelow S_aware :=
    ⟨0, by rintro D ⟨qcomp, _, _, rfl⟩; exact avgQueryAwareDistortion_nonneg P_XQY llm hd qcomp⟩
  exact csInf_le_csInf hbdd_aware hne_agn hsub

/-- Extended real-valued inequality showing average query-aware distortion-rate is at most
query-agnostic distortion-rate for all `R : ℝ`. -/
theorem avgQueryAwareDistortionRateEReal_le_distortionRateEReal {X Q Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDistortionRateEReal len P_XQY llm d R ≤ distortionRateEReal len P_XQY llm d R := by
  rw [avgQueryAwareDistortionRateEReal_def, distortionRateEReal_def]
  refine le_iInf fun ⟨comp, hcomp, hrate⟩ ↦ ?_
  have hrate' : avgQueryAwareRate len P_XQY (liftAgnosticCompressor Q comp) ≤ R := by
    simpa using hrate
  refine iInf_le_of_le
    ⟨liftAgnosticCompressor Q comp, isQueryAwareCompressor_liftAgnosticCompressor hcomp, hrate'⟩ ?_
  rw [avgQueryAwareDistortion_liftAgnosticCompressor]

private lemma exists_separableLP_optimal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) {R : ℝ}
    (hd : ∀ i m, 0 ≤ d i m) (hR : separableMinRate r ≤ R) :
    ∃ z : ∀ i, M i → ℝ,
      IsSeparableLPFeasible r R z ∧ separableLPObj d z = separableLPVal d r R := by
  obtain ⟨z, lam, hz, hlam, hEq⟩ := exists_separableLP_and_dual_optimal d r hd hR
  have hP : IsLeast {v : ℝ | ∃ z', IsSeparableLPFeasible r R z' ∧ separableLPObj d z' = v}
      (separableLPObj d z) := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    exact hEq.trans_le (separable_weak_duality hz' hlam)
  rw [separableLPVal_def, hP.csInf_eq]
  exact ⟨z, hz, rfl⟩

/-- Variable-rate advantage of average query-aware compression over per-query fixed-rate
compression: allowing the rate to vary across queries while maintaining average rate at most `R`
yields average distortion at most the `marginalQ`-expected conditional distortion-rate
`\mathbb{E}_{Q}[D^*_Q(R)]`. -/
theorem avgQueryAwareDistortionRate_le_expected_condQueryAwareDistortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ}
    (hR : ∀ (q : Q) (hq : 0 < marginalQ P_XQY q),
      condQueryAwareMinRate len P_XQY q hq ≤ R) :
    avgQueryAwareDistortionRate len P_XQY llm d R ≤
      ∑ q : Q, if hq : 0 < marginalQ P_XQY q then
        (marginalQ P_XQY q).toReal *
          condQueryAwareDistortionRate len P_XQY llm d q hq R else 0 := by
  classical
  have hopt : ∀ (q : Q) (hq : 0 < marginalQ P_XQY q),
      ∃ z_q : ∀ x : X, activePrompts len x → ℝ,
        IsSeparableLPFeasible (condRateVec len P_XQY q hq) R z_q ∧
          separableLPObj (condDistVec len P_XQY llm d q hq) z_q =
            condQueryAwareDistortionRate len P_XQY llm d q hq R := by
    intro q hq
    rw [condQueryAwareDistortionRate_eq_primalLP]
    exact exists_separableLP_optimal (condDistVec len P_XQY llm d q hq)
      (condRateVec len P_XQY q hq) (condDistVec_nonneg len P_XQY llm hd q hq) (hR q hq)
  let z : ∀ xq : X × Q, activePrompts len xq.1 → ℝ := fun xq m ↦
    if hq : 0 < marginalQ P_XQY xq.2 then (hopt xq.2 hq).choose xq.1 m
    else if m.1 = xq.1 then 1 else 0
  have hz_nonneg : ∀ (xq : X × Q) (m : activePrompts len xq.1), 0 ≤ z xq m := by
    intro xq m
    dsimp only [z]
    split_ifs with hq hm
    · exact (hopt xq.2 hq).choose_spec.1.nonneg xq.1 m
    · norm_num
    · norm_num
  have hz_sum : ∀ xq : X × Q, ∑ m : activePrompts len xq.1, z xq m = 1 := by
    intro xq
    dsimp only [z]
    split_ifs with hq
    · exact (hopt xq.2 hq).choose_spec.1.sum_eq_one xq.1
    · rw [Finset.sum_eq_single ⟨xq.1, self_mem_activePrompts len xq.1⟩]
      · simp
      · intro m _ hm
        have hne : m.1 ≠ xq.1 := fun h ↦ hm (Subtype.ext h)
        simp [hne]
      · simp
  have havgRate_eq : ∀ (q : Q) (hq : 0 < marginalQ P_XQY q)
      (x : X) (m : activePrompts len x),
      avgRateVec len P_XQY (x, q) m =
        (marginalQ P_XQY q).toReal * condRateVec len P_XQY q hq x m := by
    intro q hq x m
    rw [avgRateVec_def, condRateVec_def, ← mul_assoc, marginalQ_mul_condXGivenQ]
  have havgDist_eq : ∀ (q : Q) (hq : 0 < marginalQ P_XQY q)
      (x : X) (m : activePrompts len x),
      avgDistVec len P_XQY llm d (x, q) m =
        (marginalQ P_XQY q).toReal * condDistVec len P_XQY llm d q hq x m := by
    intro q hq x m
    rw [avgDistVec_def, condDistVec_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, marginalQ_mul_condXYGivenQ]
  have hz_rate_q : ∀ q : Q,
      (∑ x : X, ∑ m : activePrompts len x, avgRateVec len P_XQY (x, q) m * z (x, q) m) ≤
        (marginalQ P_XQY q).toReal * R := by
    intro q
    by_cases hq : 0 < marginalQ P_XQY q
    · have hz_spec : ∀ x m, z (x, q) m = (hopt q hq).choose x m := by
        intro x m
        dsimp only [z]
        rw [dite_eq_left_of_eq_true (eq_true hq)]
      simp_rw [hz_spec, havgRate_eq q hq, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hopt q hq).choose_spec.1.rate_le ENNReal.toReal_nonneg
    · have hq0 : marginalQ P_XQY q = 0 := le_zero_iff.mp (not_lt.mp hq)
      have hsum0 :
          ∑ x : X, ∑ m : activePrompts len x, avgRateVec len P_XQY (x, q) m * z (x, q) m = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        have hxq0 : marginalXQ P_XQY (x, q) = 0 := by
          rw [marginalXQ_apply]
          exact Finset.sum_eq_zero fun y _ ↦
            eq_zero_of_marginalQ_eq_zero ‹Fintype X› ‹Fintype Y› hq0 x y
        rw [avgRateVec_def, hxq0, ENNReal.toReal_zero, zero_mul, zero_mul]
      rw [hsum0, hq0, ENNReal.toReal_zero, zero_mul]
  have hz_rate : ∑ xq : X × Q, ∑ m : activePrompts len xq.1,
      avgRateVec len P_XQY xq m * z xq m ≤ R := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ q : Q, ∑ x : X, ∑ m : activePrompts len x, avgRateVec len P_XQY (x, q) m * z (x, q) m
          ≤ ∑ q : Q, (marginalQ P_XQY q).toReal * R := Finset.sum_le_sum fun q _ ↦ hz_rate_q q
      _ = (∑ q : Q, (marginalQ P_XQY q).toReal) * R := (Finset.sum_mul _ _ _).symm
      _ = R := by rw [PMF.sum_toReal_eq_one, one_mul]
  have hz_feas : IsSeparableLPFeasible (avgRateVec len P_XQY) R z :=
    (isSeparableLPFeasible_iff (avgRateVec len P_XQY) R z).mpr ⟨hz_nonneg, hz_sum, hz_rate⟩
  have hz_obj : separableLPObj (avgDistVec len P_XQY llm d) z =
      ∑ q : Q, if hq : 0 < marginalQ P_XQY q then
        (marginalQ P_XQY q).toReal *
          condQueryAwareDistortionRate len P_XQY llm d q hq R else 0 := by
    rw [separableLPObj_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq
    · have hz_spec : ∀ x m, z (x, q) m = (hopt q hq).choose x m := by
        intro x m
        dsimp only [z]
        rw [dite_eq_left_of_eq_true (eq_true hq)]
      simp_rw [hz_spec, havgDist_eq q hq, mul_assoc, ← Finset.mul_sum]
      rw [← separableLPObj_def, (hopt q hq).choose_spec.2]
    · have hq0 : marginalQ P_XQY q = 0 := le_zero_iff.mp (not_lt.mp hq)
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hd0 : avgDistVec len P_XQY llm d (x, q) m = 0 := by
        rw [avgDistVec_def]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [eq_zero_of_marginalQ_eq_zero ‹Fintype X› ‹Fintype Y› hq0 x y]
      rw [hd0, zero_mul]
  rw [avgQueryAwareDistortionRate_eq_primalLP, separableLPVal_def, ← hz_obj]
  have hbdd : BddBelow {v : ℝ | ∃ z', IsSeparableLPFeasible (avgRateVec len P_XQY) R z' ∧
      separableLPObj (avgDistVec len P_XQY llm d) z' = v} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    rw [separableLPObj_def]
    exact Finset.sum_nonneg fun xq _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (avgDistVec_nonneg len P_XQY llm hd xq m) (hz'.nonneg xq m)
  exact csInf_le hbdd ⟨z, hz_feas, rfl⟩

end VariableRateInequalities

end Papers.arxiv_2407_15504
