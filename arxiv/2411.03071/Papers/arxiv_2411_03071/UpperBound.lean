module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Multi-dimensional Approximate
   Counting", arXiv:2411.03071, https://arxiv.org/abs/2411.03071. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03071.Defs
public import Papers.arxiv_2411_03071.Encoding

import Cslib.Probability.PMF
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound: Variable-Length Approximate Counter

This module formalizes Section 2 (`sec:upper`) of Dingyu Wang, *Multi-dimensional Approximate
Counting* (`arXiv:2411.03071`): the variable-length approximate counting algorithm, its
unbiasedness and variance analysis (Lemma 2 `lem:var_decomp`, the scale-lower-bound lemma, and
Theorem 2 `thm:mean_var`), and the finite-state truncated counter achieving the optimal space upper
bound (Corollary 1 `cor:upper_bound`).

## Main definitions

* `Papers.arxiv_2411_03071.AlgoState`: state `(U, V)` of the variable-length counter.
* `Papers.arxiv_2411_03071.algoStep`, `algoRun`: single-step and stream-level transition kernels.
* `Papers.arxiv_2411_03071.pmfExpect`: finite-support expectation of a real function against a
  `PMF`.
* `Papers.arxiv_2411_03071.detCounter`: exact deterministic counter for small stream lengths.
* `Papers.arxiv_2411_03071.truncCounter`: finite-state truncated counter with fail state.

## Main results

* `Papers.arxiv_2411_03071.variance_decomposition`: Lemma 2 (`lem:var_decomp`).
* `Papers.arxiv_2411_03071.scale_pos_sum_ge`: unnamed lemma (L316–318),
  `U ≥ 1 → ‖V‖² ≥ ∑ V_j ≥ a d`.
* `Papers.arxiv_2411_03071.theorem_mean_var`: Theorem 2 (`thm:mean_var`), exact unbiasedness,
  MSE bound `≤ 5 / (6a - 2) * ‖x‖²`, and exponential tail bound on `U`.
* `Papers.arxiv_2411_03071.corollary_upper_bound`: Corollary 1 (`cor:upper_bound`), existence
  of an `(n, d, σ)`-counter with `log₂ |Ω| ≤ log₂ log₂ n + 20 d log₂(σ⁻¹)`.
-/

public section

namespace Papers.arxiv_2411_03071

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Expectation helpers for finitely supported `PMF`s -/

/-- Expectation `∑' a, (μ a).toReal * f a` of a real-valued function under a `PMF`. -/
noncomputable def pmfExpect {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a, (μ a).toReal * f a

private noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ℝ≥0∞) else (1 - (p : ℝ≥0∞)), by
    have hsum : HasSum (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞))
        (∑ b : Bool, if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) := hasSum_fintype _
    have heq : (∑ b : Bool, if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_tsub_cancel_of_le (by exact_mod_cast hp)
    rwa [heq] at hsum⟩

private theorem pmfExpect_eq_sum {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (f : α → ℝ) :
    pmfExpect μ f = ∑ a ∈ hμ.toFinset, (μ a).toReal * f a := by
  rw [pmfExpect]
  refine (hasSum_sum_of_ne_finset_zero (s := hμ.toFinset) fun a ha ↦ ?_).tsum_eq
  have hzero : μ a = 0 := by
    by_contra hne
    exact ha (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ a).mpr hne))
  simp [hzero]

private theorem pmf_sum_toReal {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) :
    ∑ a ∈ hμ.toFinset, (μ a).toReal = 1 := by
  have htsum : ∑ a ∈ hμ.toFinset, μ a = 1 := by
    have h1 : (∑' a, μ a) = ∑ a ∈ hμ.toFinset, μ a := by
      refine (hasSum_sum_of_ne_finset_zero (s := hμ.toFinset) fun a ha ↦ ?_).tsum_eq
      by_contra hne
      exact ha (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ a).mpr hne))
    rw [← h1, μ.tsum_coe]
  have hfin : ∀ a ∈ hμ.toFinset, μ a ≠ ⊤ := fun a _ ↦ μ.apply_ne_top a
  rw [← ENNReal.toReal_sum hfin, htsum, ENNReal.toReal_one]

private theorem pmfExpect_const {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  rw [pmfExpect_eq_sum hμ, ← Finset.sum_mul, pmf_sum_toReal hμ, one_mul]

private theorem pmfExpect_add {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (f g : α → ℝ) :
    pmfExpect μ (fun a ↦ f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  simp only [pmfExpect_eq_sum hμ, mul_add, Finset.sum_add_distrib]

private theorem pmfExpect_sub {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (f g : α → ℝ) :
    pmfExpect μ (fun a ↦ f a - g a) = pmfExpect μ f - pmfExpect μ g := by
  simp only [pmfExpect_eq_sum hμ, mul_sub, Finset.sum_sub_distrib]

private theorem pmfExpect_const_mul {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a ↦ c * f a) = c * pmfExpect μ f := by
  rw [pmfExpect_eq_sum hμ, pmfExpect_eq_sum hμ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private theorem pmfExpect_finset_sum {α ι : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (s : Finset ι) (f : ι → α → ℝ) :
    pmfExpect μ (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect μ (f i) := by
  simp only [pmfExpect_eq_sum hμ, Finset.mul_sum]
  exact Finset.sum_comm

private theorem pmfExpect_congr {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    {f g : α → ℝ} (h : ∀ a ∈ μ.support, f a = g a) :
    pmfExpect μ f = pmfExpect μ g := by
  rw [pmfExpect_eq_sum hμ, pmfExpect_eq_sum hμ]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [h a (hμ.mem_toFinset.mp ha)]

private theorem pmfExpect_mono {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    {f g : α → ℝ} (h : ∀ a ∈ μ.support, f a ≤ g a) :
    pmfExpect μ f ≤ pmfExpect μ g := by
  rw [pmfExpect_eq_sum hμ, pmfExpect_eq_sum hμ]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  exact mul_le_mul_of_nonneg_left (h a (hμ.mem_toFinset.mp ha)) ENNReal.toReal_nonneg

private theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  have hfin : (PMF.pure a).support.Finite := by simp
  rw [pmfExpect_eq_sum hfin]
  have hset : hfin.toFinset = {a} := by ext x; simp
  rw [hset]
  simp

private theorem pmf_bind_support_finite {α β : Type*} {μ : PMF α} {κ : α → PMF β}
    (hμ : μ.support.Finite) (hκ : ∀ a ∈ μ.support, (κ a).support.Finite) :
    (μ.bind κ).support.Finite := by
  rw [PMF.support_bind]
  exact hμ.biUnion hκ

private theorem pmfExpect_bind {α β : Type*} {μ : PMF α} {κ : α → PMF β}
    (hμ : μ.support.Finite) (hκ : ∀ a ∈ μ.support, (κ a).support.Finite) (f : β → ℝ) :
    pmfExpect (μ.bind κ) f = pmfExpect μ (fun a ↦ pmfExpect (κ a) f) := by
  classical
  have hbind : (μ.bind κ).support.Finite := pmf_bind_support_finite hμ hκ
  rw [pmfExpect_eq_sum hbind, pmfExpect_eq_sum hμ]
  have hval : ∀ b ∈ hbind.toFinset,
      ((μ.bind κ) b).toReal = ∑ a ∈ hμ.toFinset, (μ a).toReal * (κ a b).toReal := by
    intro b _
    rw [PMF.bind_apply, tsum_eq_sum (s := hμ.toFinset)]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
      · intro a _
        exact ENNReal.mul_ne_top (μ.apply_ne_top a) ((κ a).apply_ne_top b)
    · intro a ha
      have hzero : μ a = 0 := by
        by_contra hne
        exact ha (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ a).mpr hne))
      simp [hzero]
  calc
    ∑ b ∈ hbind.toFinset, ((μ.bind κ) b).toReal * f b
      = ∑ b ∈ hbind.toFinset, (∑ a ∈ hμ.toFinset, (μ a).toReal * (κ a b).toReal) * f b := by
        refine Finset.sum_congr rfl fun b hb ↦ by rw [hval b hb]
    _ = ∑ b ∈ hbind.toFinset, ∑ a ∈ hμ.toFinset, (μ a).toReal * ((κ a b).toReal * f b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a ∈ hμ.toFinset, (μ a).toReal * ∑ b ∈ hbind.toFinset, (κ a b).toReal * f b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ a ∈ hμ.toFinset, (μ a).toReal * pmfExpect (κ a) f := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        congr 1
        have ha' : a ∈ μ.support := hμ.mem_toFinset.mp ha
        have hsub : (hκ a ha').toFinset ⊆ hbind.toFinset := by
          intro b hb
          rw [Set.Finite.mem_toFinset, PMF.support_bind]
          exact Set.mem_biUnion ha' ((hκ a ha').mem_toFinset.mp hb)
        rw [pmfExpect_eq_sum (hκ a ha')]
        symm
        refine Finset.sum_subset hsub fun b _ hbn ↦ ?_
        have hzero : κ a b = 0 := by
          by_contra hne
          exact hbn ((hκ a ha').mem_toFinset.mpr ((PMF.mem_support_iff (κ a) b).mpr hne))
        simp [hzero]

private theorem pmfExpect_map {α β : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (fun a ↦ f (g a)) := by
  rw [PMF.map, pmfExpect_bind hμ (fun a _ ↦ by simp)]
  have hcongr : ∀ a ∈ μ.support, pmfExpect (PMF.pure (g a)) f = f (g a) :=
    fun a _ ↦ pmfExpect_pure (g a) f
  exact pmfExpect_congr hμ hcongr

private theorem pmfExpect_coinPMF (p : ℝ≥0) (hp : p ≤ 1) (f : Bool → ℝ) :
    pmfExpect (coinPMF p hp) f = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  rw [pmfExpect, tsum_fintype, Fintype.sum_bool]
  change ((p : ℝ≥0∞).toReal * f true) + ((1 - (p : ℝ≥0∞)).toReal * f false) = _
  rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top, ENNReal.toReal_one]
  simp

private theorem pmfExpect_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype α) f =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
  rw [pmfExpect, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

private theorem pmf_toOuterMeasure_toReal_eq_expect {α : Type*} {μ : PMF α}
    (hμ : μ.support.Finite) (P : α → Prop) [DecidablePred P] :
    (μ.toOuterMeasure {a | P a}).toReal = pmfExpect μ (fun a ↦ if P a then 1 else 0) := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := hμ.toFinset)]
  · rw [ENNReal.toReal_sum]
    · rw [pmfExpect_eq_sum hμ]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hP : P a
      · simp [Set.indicator_of_mem, hP]
      · simp [Set.indicator_of_notMem, hP]
    · intro a _
      by_cases hP : P a
      · simp [Set.indicator_of_mem, hP, μ.apply_ne_top]
      · simp [Set.indicator_of_notMem, hP]
  · intro a ha
    have hzero : μ a = 0 := by
      by_contra hne
      exact ha (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ a).mpr hne))
    by_cases hP : P a
    · simp [Set.indicator_of_mem, hP, hzero]
    · simp [Set.indicator_of_notMem, hP]

private theorem pmf_markov {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    {f : α → ℝ} (hf : ∀ a ∈ μ.support, 0 ≤ f a) {z : ℝ} (hz : 0 < z) :
    (μ.toOuterMeasure {a | z ≤ f a}).toReal ≤ pmfExpect μ f / z := by
  classical
  rw [pmf_toOuterMeasure_toReal_eq_expect hμ, le_div_iff₀ hz, mul_comm,
    ← pmfExpect_const_mul hμ]
  refine pmfExpect_mono hμ fun a ha ↦ ?_
  by_cases hza : z ≤ f a
  · simp [hza]
  · simp [hza, hf a ha]

/-! ### The Variable-Length Approximate Counter Algorithm -/

/-- State `(U, V)` of the variable-length approximate counter (Section 2, `sec:upper`). -/
@[ext]
structure AlgoState (d : ℕ) where
  /-- Common scale counter `U ∈ ℕ`. -/
  scale : ℕ
  /-- Relative count vector `V ∈ ℕ^d`. -/
  rel : Fin d → ℕ

namespace AlgoState

/-- Initial state `(0, 0)` of the algorithm. -/
def init (d : ℕ) : AlgoState d := ⟨0, fun _ ↦ 0⟩

/-- Query estimate `2^U V ∈ ℝ^d` produced by state `(U, V)`. -/
noncomputable def estimate {d : ℕ} (s : AlgoState d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (2 : ℝ) ^ s.scale * (s.rel j : ℝ)

/-- Coordinate `j` of `s.estimate` equals `2^U * V_j`. -/
@[simp]
theorem estimate_apply {d : ℕ} (s : AlgoState d) (j : Fin d) :
    s.estimate j = (2 : ℝ) ^ s.scale * (s.rel j : ℝ) := by
  rw [show s.estimate = WithLp.toLp 2 fun k ↦ (2 : ℝ) ^ s.scale * (s.rel k : ℝ) from rfl]

/-- Estimate of the initial state is `0`. -/
@[simp]
theorem estimate_init (d : ℕ) : (AlgoState.init d).estimate = 0 := by
  ext j
  simp [init]

/-- Squared Euclidean norm of `s.estimate`. -/
theorem norm_sq_estimate {d : ℕ} (s : AlgoState d) :
    ‖s.estimate‖ ^ 2 = (2 : ℝ) ^ (2 * s.scale) * ∑ j : Fin d, (s.rel j : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, estimate_apply, mul_pow, ← pow_mul, mul_comm s.scale 2]

end AlgoState

/-- Probabilistic rounding of a natural number `k` on halving: exact `k / 2` if `k` is even,
and `(k + 1) / 2` or `(k - 1) / 2` according to `b : Bool` if `k` is odd. -/
def roundHalf (k : ℕ) (b : Bool) : ℕ :=
  if Even k then k / 2 else if b then (k + 1) / 2 else (k - 1) / 2

private theorem div_two_le_roundHalf (k : ℕ) (b : Bool) : k / 2 ≤ roundHalf k b := by
  unfold roundHalf
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp [hev]
  · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨t, ht⟩; omega
    simp only [hnot, ↓reduceIte]
    cases b <;> simp <;> omega

private theorem roundHalf_le_ceil_half (k : ℕ) (b : Bool) : roundHalf k b ≤ (k + 1) / 2 := by
  unfold roundHalf
  split_ifs with h1 h2 <;> omega

private theorem roundHalf_add_avg (k : ℕ) :
    ((roundHalf k true : ℝ) + (roundHalf k false : ℝ)) / 2 = (k : ℝ) / 2 := by
  unfold roundHalf
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    simp only [hev, ↓reduceIte, hdiv]
    push_cast
    ring
  · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨t, ht⟩; omega
    have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1 - 1) / 2 = m := by omega
    simp only [hnot, ↓reduceIte, Bool.false_eq_true, h1, h2]
    push_cast
    ring

private theorem roundHalf_sq_avg (k : ℕ) :
    ((roundHalf k true : ℝ) ^ 2 + (roundHalf k false : ℝ) ^ 2) / 2 =
      ((k : ℝ) ^ 2 + if Even k then 0 else 1) / 4 := by
  unfold roundHalf
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    simp only [hev, ↓reduceIte, hdiv]
    push_cast
    ring
  · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨t, ht⟩; omega
    have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1 - 1) / 2 = m := by omega
    simp only [hnot, ↓reduceIte, Bool.false_eq_true, h1, h2]
    push_cast
    ring

/-- `Increment(j)` phase (before `Scale-up`): increment `V_j` with probability `2 ^ (-U)`. -/
noncomputable def incrementPMF {d : ℕ} (s : AlgoState d) (j : Fin d) : PMF (AlgoState d) :=
  (coinPMF (((2 : ℝ≥0) ^ s.scale)⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).map fun b ↦
      if b then ⟨s.scale, Function.update s.rel j (s.rel j + 1)⟩ else s

/-- Deterministic `Scale-up` realization given Rademacher signs `ξ : Fin d → Bool`. -/
def scaleUpWithBits {d : ℕ} (s : AlgoState d) (ξ : Fin d → Bool) : AlgoState d :=
  ⟨s.scale + 1, fun k ↦ roundHalf (s.rel k) (ξ k)⟩

/-- `Scale-up` phase: increase `U ↦ U + 1` and halve each coordinate with fresh i.i.d. Rademacher
rounding for odd entries. -/
noncomputable def scaleUpPMF {d : ℕ} (s : AlgoState d) : PMF (AlgoState d) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)).map (scaleUpWithBits s)

/-- One full step of the variable-length approximate counter with memory budget `M` upon receiving
coordinate `j`. -/
noncomputable def algoStep {d : ℕ} (M : ℝ) (s : AlgoState d) (j : Fin d) : PMF (AlgoState d) :=
  (incrementPMF s j).bind fun y ↦
    if M < (psiVec y.rel : ℝ) then scaleUpPMF y else PMF.pure y

/-- State distribution of the variable-length counter after processing stream `w : List (Fin d)`.
-/
noncomputable def algoRun {d : ℕ} (M : ℝ) (w : List (Fin d)) : PMF (AlgoState d) :=
  w.foldl (fun μ j ↦ μ.bind fun s ↦ algoStep M s j) (PMF.pure (AlgoState.init d))

/-- Processing the empty stream leaves `algoRun` in the initial state. -/
@[simp]
theorem algoRun_nil {d : ℕ} (M : ℝ) : algoRun M ([] : List (Fin d)) = PMF.pure (AlgoState.init d) :=
  by simp [algoRun]

/-- Processing `w ++ [j]` applies `algoStep M` to `algoRun M w`. -/
theorem algoRun_append_singleton {d : ℕ} (M : ℝ) (w : List (Fin d)) (j : Fin d) :
    algoRun M (w ++ [j]) = (algoRun M w).bind fun s ↦ algoStep M s j := by
  simp [algoRun]

/-! ### Support finiteness and structural invariants -/

private theorem incrementPMF_support_finite {d : ℕ} (s : AlgoState d) (j : Fin d) :
    (incrementPMF s j).support.Finite := by
  rw [incrementPMF, PMF.support_map]
  exact (Set.toFinite _).image _

private theorem scaleUpPMF_support_finite {d : ℕ} (s : AlgoState d) :
    (scaleUpPMF s).support.Finite := by
  rw [scaleUpPMF, PMF.support_map]
  exact (Set.toFinite _).image _

private theorem algoStep_support_finite {d : ℕ} (M : ℝ) (s : AlgoState d) (j : Fin d) :
    (algoStep M s j).support.Finite := by
  apply pmf_bind_support_finite (incrementPMF_support_finite s j)
  intro y _
  split_ifs
  · exact scaleUpPMF_support_finite y
  · simp

/-- `algoRun M w` always has finite support. -/
theorem algoRun_support_finite {d : ℕ} (M : ℝ) (w : List (Fin d)) :
    (algoRun M w).support.Finite := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [algoRun_append_singleton]
    exact pmf_bind_support_finite ih fun s _ ↦ algoStep_support_finite M s j

/-- `U` is non-decreasing across every single step of `algoStep`. -/
theorem algoStep_scale_ge {d : ℕ} (M : ℝ) (s : AlgoState d) (j : Fin d)
    {s' : AlgoState d} (hs' : s' ∈ (algoStep M s j).support) :
    s.scale ≤ s'.scale := by
  rw [algoStep, PMF.support_bind] at hs'
  rcases Set.mem_iUnion₂.mp hs' with ⟨y, hy, hs'y⟩
  rw [incrementPMF, PMF.support_map] at hy
  rcases hy with ⟨b, _, rfl⟩
  have hyscale :
      (if b then AlgoState.mk s.scale (Function.update s.rel j (s.rel j + 1)) else s).scale =
        s.scale := by cases b <;> rfl
  split_ifs at hs'y
  · rw [scaleUpPMF, PMF.support_map] at hs'y
    rcases hs'y with ⟨ξ, _, rfl⟩
    simp [scaleUpWithBits, hyscale]
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'y
    rw [hs'y, hyscale]

/-- Structural invariant of `algoStep` for budget `M ≥ 2d`: code length stays `≤ M`, and once
`U ≥ 1`, code length stays strictly above `M - 2d`. -/
theorem algoStep_invariants {d : ℕ} {M : ℝ} (hM : 2 * (d : ℝ) ≤ M) (s : AlgoState d) (j : Fin d)
    (hle : (psiVec s.rel : ℝ) ≤ M)
    (hgt : 1 ≤ s.scale → M - 2 * (d : ℝ) < (psiVec s.rel : ℝ))
    {s' : AlgoState d} (hs' : s' ∈ (algoStep M s j).support) :
    (psiVec s'.rel : ℝ) ≤ M ∧ (1 ≤ s'.scale → M - 2 * (d : ℝ) < (psiVec s'.rel : ℝ)) := by
  rw [algoStep, PMF.support_bind] at hs'
  rcases Set.mem_iUnion₂.mp hs' with ⟨y, hy, hs'y⟩
  rw [incrementPMF, PMF.support_map] at hy
  rcases hy with ⟨b, _, rfl⟩
  let y : AlgoState d :=
    if b then ⟨s.scale, Function.update s.rel j (s.rel j + 1)⟩ else s
  have hy_scale : y.scale = s.scale := by cases b <;> rfl
  have hy_ge : psiVec s.rel ≤ psiVec y.rel := by
    cases b with
    | false => exact le_rfl
    | true =>
      refine psiVec_mono fun k ↦ ?_
      by_cases hk : k = j
      · subst hk; simp [y]
      · simp [y, Function.update_of_ne hk]
  have hy_le : psiVec y.rel ≤ psiVec s.rel + 1 := by
    cases b with
    | false => exact Nat.le_succ _
    | true => exact psiVec_update_succ_le s.rel j
  by_cases htrig : M < (psiVec y.rel : ℝ)
  · have hs'y' : s' ∈ (scaleUpPMF y).support := by
      simpa [y, htrig] using hs'y
    rw [scaleUpPMF, PMF.support_map] at hs'y'
    rcases hs'y' with ⟨ξ, _, rfl⟩
    have h2d : 2 * d < psiVec y.rel := by
      have : (2 * d : ℝ) < (psiVec y.rel : ℝ) := by linarith
      exact_mod_cast this
    have hex3 := exists_ge_three_of_two_mul_dim_lt_psiVec h2d
    have hceil := psiVec_ceil_half_le y.rel hex3
    have hs'_le_ceil : psiVec (scaleUpWithBits y ξ).rel ≤ psiVec (fun k ↦ (y.rel k + 1) / 2) :=
      psiVec_mono fun k ↦ roundHalf_le_ceil_half (y.rel k) (ξ k)
    have hfloor := psiVec_le_floor_half_add y.rel
    have hfloor_le_s' : psiVec (fun k ↦ y.rel k / 2) ≤ psiVec (scaleUpWithBits y ξ).rel :=
      psiVec_mono fun k ↦ div_two_le_roundHalf (y.rel k) (ξ k)
    constructor
    · have hnat : psiVec (scaleUpWithBits y ξ).rel ≤ psiVec s.rel := by omega
      exact (Nat.cast_le.mpr hnat).trans hle
    · intro _
      have hnat : psiVec y.rel ≤ psiVec (scaleUpWithBits y ξ).rel + 2 * d := by omega
      have hreal : (psiVec y.rel : ℝ) ≤ (psiVec (scaleUpWithBits y ξ).rel : ℝ) + 2 * (d : ℝ) := by
        exact_mod_cast hnat
      linarith
  · have hs'y' : s' ∈ (PMF.pure y).support := by
      simpa [y, htrig] using hs'y
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'y'
    subst hs'y'
    refine ⟨not_lt.mp htrig, fun hpos ↦ ?_⟩
    rw [hy_scale] at hpos
    have hreal : (psiVec s.rel : ℝ) ≤ (psiVec y.rel : ℝ) := by exact_mod_cast hy_ge
    linarith [hgt hpos]

/-- Structural invariant on all reachable states of `algoRun M w` for `M ≥ 2d`. -/
theorem algoRun_invariants {d : ℕ} {M : ℝ} (hM : 2 * (d : ℝ) ≤ M) (w : List (Fin d))
    {s : AlgoState d} (hs : s ∈ (algoRun M w).support) :
    (psiVec s.rel : ℝ) ≤ M ∧ (1 ≤ s.scale → M - 2 * (d : ℝ) < (psiVec s.rel : ℝ)) := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    simp only [algoRun_nil, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨?_, by simp [AlgoState.init]⟩
    have hd : (psiVec (AlgoState.init d).rel : ℝ) = (d : ℝ) := by
      simp [AlgoState.init]
    rw [hd]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  | append_singleton w j ih =>
    rw [algoRun_append_singleton, PMF.support_bind] at hs
    rcases Set.mem_iUnion₂.mp hs with ⟨s₀, hs₀, hstep⟩
    have ⟨hle₀, hgt₀⟩ := ih hs₀
    exact algoStep_invariants hM s₀ j hle₀ hgt₀ hstep

/-! ### Unnamed Lemma (L316–318): Lower bound on `∑ V_j` when `U ≥ 1` -/

/-- **Unnamed Lemma (L316–318)**: if `d ≥ 1`, `a ≥ 1`, `M ≥ 4d + d log₂(1 + a)`, and `(U, V)` is a
reachable state with `U ≥ 1`, then `∑ V_j² ≥ ∑ V_j ≥ a d`. -/
theorem scale_pos_sum_ge {d : ℕ} (hd : 1 ≤ d) {a M : ℝ} (ha : 1 ≤ a)
    (hM : 4 * (d : ℝ) + (d : ℝ) * Real.logb 2 (1 + a) ≤ M)
    (w : List (Fin d)) {s : AlgoState d} (hs : s ∈ (algoRun M w).support)
    (hU : 1 ≤ s.scale) :
    a * (d : ℝ) ≤ ∑ j : Fin d, (s.rel j : ℝ) ∧
      ∑ j : Fin d, (s.rel j : ℝ) ≤ ∑ j : Fin d, (s.rel j : ℝ) ^ 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hM2d : 2 * (d : ℝ) ≤ M := by
    have hlognn : 0 ≤ Real.logb 2 (1 + a) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    nlinarith
  have hgt := (algoRun_invariants hM2d w hs).2 hU
  have hbound := psiVec_le_log_bound s.rel
  have hsum_logb : (d : ℝ) * Real.logb 2 (1 + a) ≤
      ∑ j : Fin d, Real.logb 2 (1 + (s.rel j : ℝ)) := by linarith
  have hsum_log : (d : ℝ) * Real.log (1 + a) ≤
      ∑ j : Fin d, Real.log (1 + (s.rel j : ℝ)) := by
    simp only [Real.logb] at hsum_logb
    rw [← Finset.sum_div, ← mul_div_assoc] at hsum_logb
    exact (div_le_div_iff_of_pos_right hlog2pos).mp hsum_logb
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Fin d)))
    (w := fun _ : Fin d ↦ (d : ℝ)⁻¹)
    (p := fun j : Fin d ↦ 1 + (s.rel j : ℝ))
    (fun _ _ ↦ by positivity)
    (by simp [hdpos.ne'])
    (fun j _ ↦ Set.mem_Ioi.mpr (by positivity))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hjensen' : ∑ j : Fin d, Real.log (1 + (s.rel j : ℝ)) ≤
      (d : ℝ) * Real.log ((d : ℝ)⁻¹ * ∑ j : Fin d, (1 + (s.rel j : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hdpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul] at h1
    exact h1
  have hlog_le : Real.log (1 + a) ≤
      Real.log ((d : ℝ)⁻¹ * ∑ j : Fin d, (1 + (s.rel j : ℝ))) := by
    have := hsum_log.trans hjensen'
    exact le_of_mul_le_mul_left this hdpos
  have hinner_pos : 0 < (d : ℝ)⁻¹ * ∑ j : Fin d, (1 + (s.rel j : ℝ)) := by
    have hsum_pos : (0 : ℝ) < ∑ j : Fin d, (1 + (s.rel j : ℝ)) := by
      calc
        (0 : ℝ) < ∑ _j : Fin d, (1 : ℝ) := by simp [hdpos]
        _ ≤ ∑ j : Fin d, (1 + (s.rel j : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) (s.rel j)]
    positivity
  have harg : 1 + a ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, (1 + (s.rel j : ℝ)) :=
    (Real.log_le_log_iff (by linarith) hinner_pos).mp hlog_le
  have hsum_split : ∑ j : Fin d, (1 + (s.rel j : ℝ)) = (d : ℝ) + ∑ j : Fin d, (s.rel j : ℝ) := by
    simp [Finset.sum_add_distrib]
  rw [hsum_split] at harg
  constructor
  · have hmul := mul_le_mul_of_nonneg_left harg hdpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul] at hmul
    linarith
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sq]
    exact_mod_cast Nat.le_mul_self (s.rel j)

/-! ### One-step expectation identities for `incrementPMF` and `scaleUpPMF` -/

private theorem uniform_bool_coord_expect {d : ℕ} (j : Fin d) (g : Bool → ℝ) :
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)) (fun ξ ↦ g (ξ j)) =
      (g true + g false) / 2 := by
  classical
  rw [pmfExpect_uniformOfFintype]
  let flipFun : (Fin d → Bool) → (Fin d → Bool) := fun ξ i ↦ if i = j then !(ξ i) else ξ i
  have hinv : Function.Involutive flipFun := by
    intro ξ; funext i; dsimp [flipFun]; split_ifs <;> simp
  let flip : Equiv.Perm (Fin d → Bool) := hinv.toPerm flipFun
  have hflip : ∑ ξ : Fin d → Bool, g (ξ j) = ∑ ξ : Fin d → Bool, g (!(ξ j)) := by
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp [flip, flipFun]
  have hdouble : 2 * ∑ ξ : Fin d → Bool, g (ξ j) =
      (Fintype.card (Fin d → Bool) : ℝ) * (g true + g false) := by
    calc
      2 * ∑ ξ : Fin d → Bool, g (ξ j)
        = ∑ ξ : Fin d → Bool, g (ξ j) + ∑ ξ : Fin d → Bool, g (!(ξ j)) := by linarith
      _ = ∑ ξ : Fin d → Bool, (g (ξ j) + g (!(ξ j))) := (Finset.sum_add_distrib).symm
      _ = ∑ _ξ : Fin d → Bool, (g true + g false) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          cases ξ j <;> simp [add_comm]
      _ = (Fintype.card (Fin d → Bool) : ℝ) * (g true + g false) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Fin d → Bool)).ne'
  field_simp [hcard]
  linarith

private theorem scaleUpPMF_expect_coord {d : ℕ} (s : AlgoState d) (k : Fin d) :
    pmfExpect (scaleUpPMF s) (fun s' ↦ s'.estimate k) = s.estimate k := by
  rw [scaleUpPMF, pmfExpect_map (Set.toFinite _)]
  simp only [scaleUpWithBits, AlgoState.estimate_apply]
  have hpull : (fun ξ : Fin d → Bool ↦ (2 : ℝ) ^ (s.scale + 1) * (roundHalf (s.rel k) (ξ k) : ℝ)) =
      fun ξ ↦ (2 : ℝ) ^ (s.scale + 1) * (fun b ↦ (roundHalf (s.rel k) b : ℝ)) (ξ k) := rfl
  rw [hpull, pmfExpect_const_mul (Set.toFinite _),
    uniform_bool_coord_expect k (fun b ↦ (roundHalf (s.rel k) b : ℝ)), roundHalf_add_avg]
  ring

private theorem incrementPMF_expect_coord {d : ℕ} (s : AlgoState d) (j k : Fin d) :
    pmfExpect (incrementPMF s j) (fun y ↦ y.estimate k) =
      s.estimate k + if k = j then 1 else 0 := by
  rw [incrementPMF, pmfExpect_map (Set.toFinite _), pmfExpect_coinPMF]
  simp only [↓reduceIte, Bool.false_eq_true, AlgoState.estimate_apply]
  have hpow : ((2 : ℝ) ^ s.scale) ≠ 0 := by positivity
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self, Nat.cast_add, Nat.cast_one, ↓reduceIte, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat]
    field_simp [hpow]
    ring
  · simp only [Function.update_of_ne hkj, hkj, ↓reduceIte, NNReal.coe_inv, NNReal.coe_pow,
      NNReal.coe_ofNat]
    ring

/-- One-step unbiasedness of `algoStep M`. -/
theorem algoStep_expect_coord {d : ℕ} (M : ℝ) (s : AlgoState d) (j k : Fin d) :
    pmfExpect (algoStep M s j) (fun s' ↦ s'.estimate k) =
      s.estimate k + if k = j then 1 else 0 := by
  rw [algoStep, pmfExpect_bind (incrementPMF_support_finite s j)]
  · have hinner : ∀ y ∈ (incrementPMF s j).support,
        pmfExpect (if M < (psiVec y.rel : ℝ) then scaleUpPMF y else PMF.pure y)
          (fun s' ↦ s'.estimate k) = y.estimate k := by
      intro y _
      split_ifs
      · exact scaleUpPMF_expect_coord y k
      · exact pmfExpect_pure y _
    rw [pmfExpect_congr (incrementPMF_support_finite s j) hinner]
    exact incrementPMF_expect_coord s j k
  · intro y _
    split_ifs
    · exact scaleUpPMF_support_finite y
    · simp

/-- Exact unbiasedness of the variable-length counter: `E[2^U V_k] = x_k` for every stream `w`. -/
theorem algoRun_expect_coord {d : ℕ} (M : ℝ) (w : List (Fin d)) (k : Fin d) :
    pmfExpect (algoRun M w) (fun s ↦ s.estimate k) = countVec w k := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [algoRun_nil, pmfExpect_pure]
    simp
  | append_singleton w j ih =>
    rw [algoRun_append_singleton,
      pmfExpect_bind (algoRun_support_finite M w) (fun s _ ↦ algoStep_support_finite M s j)]
    simp_rw [algoStep_expect_coord]
    rw [pmfExpect_add (algoRun_support_finite M w), ih,
      pmfExpect_const (algoRun_support_finite M w)]
    simp [EuclideanSpace.single, PiLp.single_apply]

/-! ### One-step second-moment analysis and Lemma 2 (`lem:var_decomp`) -/

private theorem incrementPMF_expect_norm_sq {d : ℕ} (s : AlgoState d) (j : Fin d) :
    pmfExpect (incrementPMF s j) (fun y ↦ ‖y.estimate‖ ^ 2) - ‖s.estimate‖ ^ 2 =
      2 * s.estimate j + (2 : ℝ) ^ s.scale := by
  rw [incrementPMF, pmfExpect_map (Set.toFinite _), pmfExpect_coinPMF]
  simp only [↓reduceIte, Bool.false_eq_true, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  have hdiff : ‖(AlgoState.mk s.scale (Function.update s.rel j (s.rel j + 1))).estimate‖ ^ 2 -
      ‖s.estimate‖ ^ 2 = (2 : ℝ) ^ (2 * s.scale) * (2 * (s.rel j : ℝ) + 1) := by
    rw [AlgoState.norm_sq_estimate, AlgoState.norm_sq_estimate, ← mul_sub]
    congr 1
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i ↦ (s.rel i : ℝ) ^ 2) (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, ((Function.update s.rel j (s.rel j + 1) i : ℕ) : ℝ) ^ 2
        = ∑ i ∈ Finset.univ.erase j, (s.rel i : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, hrest, Nat.cast_add, Nat.cast_one]
    ring
  have hpow : ((2 : ℝ) ^ s.scale) ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * s.scale) = (2 : ℝ) ^ s.scale * (2 : ℝ) ^ s.scale := by
    rw [two_mul, pow_add]
  have hstep :
      ((2 : ℝ) ^ s.scale)⁻¹ *
          ‖(AlgoState.mk s.scale (Function.update s.rel j (s.rel j + 1))).estimate‖ ^ 2 +
        (1 - ((2 : ℝ) ^ s.scale)⁻¹) * ‖s.estimate‖ ^ 2 - ‖s.estimate‖ ^ 2 =
      ((2 : ℝ) ^ s.scale)⁻¹ *
        (‖(AlgoState.mk s.scale (Function.update s.rel j (s.rel j + 1))).estimate‖ ^ 2 -
          ‖s.estimate‖ ^ 2) := by ring
  rw [hstep, hdiff, hpow2, AlgoState.estimate_apply]
  field_simp [hpow]

private theorem scaleUpPMF_expect_norm_sq_le {d : ℕ} (y : AlgoState d) :
    pmfExpect (scaleUpPMF y) (fun s' ↦ ‖s'.estimate‖ ^ 2) - ‖y.estimate‖ ^ 2 ≤
      (d : ℝ) * (2 : ℝ) ^ (2 * y.scale) := by
  rw [scaleUpPMF, pmfExpect_map (Set.toFinite _)]
  have hexpand : pmfExpect (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool))
      (fun ξ ↦ ‖(scaleUpWithBits y ξ).estimate‖ ^ 2) =
      (2 : ℝ) ^ (2 * (y.scale + 1)) *
        ∑ k : Fin d, ((roundHalf (y.rel k) true : ℝ) ^ 2 +
          (roundHalf (y.rel k) false : ℝ) ^ 2) / 2 := by
    simp only [AlgoState.norm_sq_estimate, scaleUpWithBits]
    rw [pmfExpect_const_mul (Set.toFinite _), pmfExpect_finset_sum (Set.toFinite _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact uniform_bool_coord_expect k (fun b ↦ (roundHalf (y.rel k) b : ℝ) ^ 2)
  rw [hexpand, AlgoState.norm_sq_estimate]
  have hpow : (2 : ℝ) ^ (2 * (y.scale + 1)) = 4 * (2 : ℝ) ^ (2 * y.scale) := by
    rw [mul_add, mul_one, pow_add]; ring
  rw [hpow]
  have hsum : ∑ k : Fin d, ((roundHalf (y.rel k) true : ℝ) ^ 2 +
        (roundHalf (y.rel k) false : ℝ) ^ 2) / 2 =
      ∑ k : Fin d, ((y.rel k : ℝ) ^ 2 + if Even (y.rel k) then 0 else 1) / 4 := by
    refine Finset.sum_congr rfl fun k _ ↦ roundHalf_sq_avg (y.rel k)
  rw [hsum, ← Finset.sum_div, Finset.sum_add_distrib]
  have hle : ∑ k : Fin d, (if Even (y.rel k) then (0 : ℝ) else 1) ≤ (d : ℝ) := by
    calc
      ∑ k : Fin d, (if Even (y.rel k) then (0 : ℝ) else 1) ≤ ∑ _k : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs <;> norm_num
      _ = (d : ℝ) := by simp
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * y.scale) := by positivity
  nlinarith

private theorem algoStep_potential_step {d : ℕ} (M : ℝ) (s : AlgoState d) (j : Fin d) :
    pmfExpect (algoStep M s j)
        (fun s' ↦ ‖s'.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s'.scale) - 1)) -
      (‖s.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s.scale) - 1)) ≤
    2 * s.estimate j + (2 : ℝ) ^ s.scale := by
  have hinc := incrementPMF_support_finite s j
  rw [algoStep, pmfExpect_bind hinc]
  · have hinner : ∀ y ∈ (incrementPMF s j).support,
        pmfExpect (if M < (psiVec y.rel : ℝ) then scaleUpPMF y else PMF.pure y)
          (fun s' ↦ ‖s'.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s'.scale) - 1)) ≤
        ‖y.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * y.scale) - 1) := by
      intro y _
      split_ifs with htrig
      · rw [pmfExpect_sub (scaleUpPMF_support_finite y)]
        have hscale_const : pmfExpect (scaleUpPMF y)
            (fun s' ↦ ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s'.scale) - 1)) =
            ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * (y.scale + 1)) - 1) := by
          have hfinU : (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)).support.Finite :=
            Set.toFinite _
          rw [scaleUpPMF, pmfExpect_map hfinU]
          simp only [scaleUpWithBits]
          exact pmfExpect_const hfinU _
        rw [hscale_const]
        have hstep := scaleUpPMF_expect_norm_sq_le y
        have hpow : (2 : ℝ) ^ (2 * (y.scale + 1)) = 4 * (2 : ℝ) ^ (2 * y.scale) := by
          rw [mul_add, mul_one, pow_add]; ring
        rw [hpow]
        linarith
      · rw [pmfExpect_pure]
    have hmon := pmfExpect_mono hinc hinner
    have hyscale : ∀ y ∈ (incrementPMF s j).support, y.scale = s.scale := by
      intro y hy
      rw [incrementPMF, PMF.support_map] at hy
      rcases hy with ⟨b, _, rfl⟩
      cases b <;> rfl
    have hscale_eq : pmfExpect (incrementPMF s j)
        (fun y ↦ ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * y.scale) - 1)) =
        ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s.scale) - 1) := by
      rw [pmfExpect_congr hinc (fun y hy ↦ by rw [hyscale y hy]), pmfExpect_const hinc]
    rw [pmfExpect_sub hinc, hscale_eq] at hmon
    have hinc_eq := incrementPMF_expect_norm_sq s j
    linarith
  · intro y _
    split_ifs
    · exact scaleUpPMF_support_finite y
    · simp

/-- **Lemma 2 (`lem:var_decomp`, variance decomposition)**: for any stream `w` of length `n` and
any budget `M`,
`E ‖x̂^(n)‖² - ‖x^(n)‖² ≤ ∑_{k=0}^{n-1} E(2^{U^(k)} - 1) + (d / 3) E(2^{2 U^(n)} - 1)`. -/
theorem variance_decomposition {d : ℕ} (M : ℝ) (w : List (Fin d)) :
    pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2) - ‖countVec w‖ ^ 2 ≤
      (∑ k ∈ Finset.range w.length,
        pmfExpect (algoRun M (w.take k)) (fun s ↦ (2 : ℝ) ^ s.scale - 1)) +
      ((d : ℝ) / 3) * pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ (2 * s.scale) - 1) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [algoRun_nil, pmfExpect_pure, pmfExpect_pure, AlgoState.estimate_init]
    simp [AlgoState.init]
  | append_singleton w j ih =>
    have hfin := algoRun_support_finite M w
    have hstep_exp :
        pmfExpect (algoRun M (w ++ [j]))
          (fun s ↦ ‖s.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s.scale) - 1)) -
        pmfExpect (algoRun M w)
          (fun s ↦ ‖s.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s.scale) - 1)) ≤
        2 * countVec w j + 1 + pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ s.scale - 1) := by
      rw [algoRun_append_singleton,
        pmfExpect_bind hfin (fun s _ ↦ algoStep_support_finite M s j),
        ← pmfExpect_sub hfin]
      calc
        pmfExpect (algoRun M w) (fun s ↦
            pmfExpect (algoStep M s j)
              (fun s' ↦ ‖s'.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s'.scale) - 1)) -
            (‖s.estimate‖ ^ 2 - ((d : ℝ) / 3) * ((2 : ℝ) ^ (2 * s.scale) - 1)))
          ≤ pmfExpect (algoRun M w) (fun s ↦ 2 * s.estimate j + (2 : ℝ) ^ s.scale) :=
            pmfExpect_mono hfin fun s _ ↦ algoStep_potential_step M s j
        _ = pmfExpect (algoRun M w)
              (fun s ↦ 2 * s.estimate j + (1 + ((2 : ℝ) ^ s.scale - 1))) := by
            congr 1; funext s; ring
        _ = 2 * countVec w j + 1 + pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ s.scale - 1) := by
            rw [pmfExpect_add hfin, pmfExpect_const_mul hfin, algoRun_expect_coord,
              pmfExpect_add hfin, pmfExpect_const hfin]
            ring
    have hnorm_step : ‖countVec (w ++ [j])‖ ^ 2 - ‖countVec w‖ ^ 2 = 2 * countVec w j + 1 := by
      rw [norm_sq_countVec, norm_sq_countVec]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun i ↦ (countVec w i) ^ 2) (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (countVec (w ++ [j]) i) ^ 2 =
          ∑ i ∈ Finset.univ.erase j, (countVec w i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp [EuclideanSpace.single, hne]
      have hj : countVec (w ++ [j]) j = countVec w j + 1 := by
        simp [EuclideanSpace.single]
      rw [hrest, hj]
      ring
    have hsum_range :
        ∑ k ∈ Finset.range (w ++ [j]).length,
          pmfExpect (algoRun M ((w ++ [j]).take k)) (fun s ↦ (2 : ℝ) ^ s.scale - 1) =
        (∑ k ∈ Finset.range w.length,
          pmfExpect (algoRun M (w.take k)) (fun s ↦ (2 : ℝ) ^ s.scale - 1)) +
        pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ s.scale - 1) := by
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k ≤ w.length := (Finset.mem_range.mp hk).le
        rw [List.take_append_of_le_length hlt]
      · simp
    rw [pmfExpect_sub (algoRun_support_finite M (w ++ [j])),
      pmfExpect_const_mul (algoRun_support_finite M (w ++ [j])),
      pmfExpect_sub hfin, pmfExpect_const_mul hfin] at hstep_exp
    rw [hsum_range]
    linarith

/-! ### Theorem 2 (`thm:mean_var`): Mean, variance, and scale tail bound -/

private theorem expect_two_pow_scale_sub_one_le {d : ℕ} (hd : 1 ≤ d) {a M : ℝ} (ha : 1 ≤ a)
    (hM : 4 * (d : ℝ) + (d : ℝ) * Real.logb 2 (1 + a) ≤ M) (w : List (Fin d)) :
    pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ s.scale - 1) ≤
      (w.length : ℝ) / (a * (d : ℝ)) := by
  have hfin := algoRun_support_finite M w
  have had : 0 < a * (d : ℝ) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  rw [le_div_iff₀ had, mul_comm, ← pmfExpect_const_mul hfin]
  have h1 : pmfExpect (algoRun M w) (fun s ↦ (a * (d : ℝ)) * ((2 : ℝ) ^ s.scale - 1)) ≤
      pmfExpect (algoRun M w) (fun s ↦ ∑ j : Fin d, s.estimate j) := by
    refine pmfExpect_mono hfin fun s hs ↦ ?_
    by_cases hU : 1 ≤ s.scale
    · have hsum := (scale_pos_sum_ge hd ha hM w hs hU).1
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ s.scale - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ s.scale := one_le_pow₀ (by norm_num)
        linarith
      calc
        a * (d : ℝ) * ((2 : ℝ) ^ s.scale - 1)
          ≤ (∑ j : Fin d, (s.rel j : ℝ)) * ((2 : ℝ) ^ s.scale - 1) :=
            mul_le_mul_of_nonneg_right hsum hpos
        _ ≤ (∑ j : Fin d, (s.rel j : ℝ)) * (2 : ℝ) ^ s.scale := by
            have hnn : 0 ≤ ∑ j : Fin d, (s.rel j : ℝ) :=
              Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
            nlinarith
        _ = ∑ j : Fin d, s.estimate j := by
            simp only [AlgoState.estimate_apply, ← Finset.mul_sum]; ring
    · have h0 : s.scale = 0 := by omega
      simp only [h0, pow_zero, sub_self, mul_zero, AlgoState.estimate_apply, one_mul]
      exact Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
  calc
    pmfExpect (algoRun M w) (fun s ↦ a * (d : ℝ) * ((2 : ℝ) ^ s.scale - 1))
      ≤ pmfExpect (algoRun M w) (fun s ↦ ∑ j : Fin d, s.estimate j) := h1
    _ = ∑ j : Fin d, pmfExpect (algoRun M w) (fun s ↦ s.estimate j) :=
      pmfExpect_finset_sum hfin _ _
    _ = ∑ j : Fin d, countVec w j := Finset.sum_congr rfl fun j _ ↦ algoRun_expect_coord M w j
    _ = (w.length : ℝ) := sum_countVec w

private theorem expect_four_pow_scale_sub_one_le {d : ℕ} (hd : 1 ≤ d) {a M : ℝ} (ha : 1 ≤ a)
    (hM : 4 * (d : ℝ) + (d : ℝ) * Real.logb 2 (1 + a) ≤ M) (w : List (Fin d)) :
    pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ (2 * s.scale) - 1) ≤
      pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2) / (a * (d : ℝ)) := by
  have hfin := algoRun_support_finite M w
  have had : 0 < a * (d : ℝ) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  rw [le_div_iff₀ had, mul_comm, ← pmfExpect_const_mul hfin]
  refine pmfExpect_mono hfin fun s hs ↦ ?_
  by_cases hU : 1 ≤ s.scale
  · have ⟨h1, h2⟩ := scale_pos_sum_ge hd ha hM w hs hU
    have hsq : a * (d : ℝ) ≤ ∑ j : Fin d, (s.rel j : ℝ) ^ 2 := h1.trans h2
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * s.scale) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s.scale) := one_le_pow₀ (by norm_num)
      linarith
    rw [AlgoState.norm_sq_estimate]
    have hnn : 0 ≤ ∑ j : Fin d, (s.rel j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    nlinarith
  · have h0 : s.scale = 0 := by omega
    simp only [h0, mul_zero, pow_zero, sub_self, mul_zero]
    positivity

private theorem expect_sq_sub_eq_expect_sq_sub_norm_sq {d : ℕ} (M : ℝ) (w : List (Fin d)) :
    pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate - countVec w‖ ^ 2) =
      pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2) - ‖countVec w‖ ^ 2 := by
  have hfin := algoRun_support_finite M w
  have hexp : ∀ s : AlgoState d, ‖s.estimate - countVec w‖ ^ 2 =
      ‖s.estimate‖ ^ 2 - 2 * (∑ j : Fin d, s.estimate j * countVec w j) + ‖countVec w‖ ^ 2 := by
    intro s
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ j : Fin d, ‖(s.estimate - countVec w) j‖ ^ 2 =
        ‖s.estimate j‖ ^ 2 - 2 * (s.estimate j * countVec w j) + ‖countVec w j‖ ^ 2 := by
      intro j
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [hexp]
  rw [pmfExpect_add hfin, pmfExpect_sub hfin, pmfExpect_const hfin, pmfExpect_const_mul hfin,
    pmfExpect_finset_sum hfin]
  have hcross : ∑ j : Fin d, pmfExpect (algoRun M w) (fun s ↦ s.estimate j * countVec w j) =
      ‖countVec w‖ ^ 2 := by
    rw [norm_sq_countVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (fun s : AlgoState d ↦ s.estimate j * countVec w j) =
        fun s ↦ countVec w j * s.estimate j := by funext s; ring
    rw [hmul, pmfExpect_const_mul hfin, algoRun_expect_coord, sq]
  rw [hcross]
  ring

/-- General form of **Theorem 2 (`thm:mean_var`)** valid for any memory budget
`M ≥ 4d + d log₂(1 + a)` (covering both `M = 4d + 2d log₂(1 + a)` from the theorem statement and
`M = 4d + d log₂(1 + a)` used in the proof of Corollary 1). -/
theorem theorem_mean_var_general {d : ℕ} (hd : 1 ≤ d) {a M : ℝ} (ha : 1 ≤ a)
    (hM : 4 * (d : ℝ) + (d : ℝ) * Real.logb 2 (1 + a) ≤ M) (w : List (Fin d)) :
    (∀ j : Fin d, pmfExpect (algoRun M w) (fun s ↦ s.estimate j) = countVec w j) ∧
    pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate - countVec w‖ ^ 2) ≤
      (5 / (6 * a - 2)) * ‖countVec w‖ ^ 2 ∧
    ∀ r : ℝ, 1 ≤ r →
      ((algoRun M w).toOuterMeasure
        {s | r + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤ (s.scale : ℝ)}).toReal ≤
        (2 : ℝ) ^ (-r) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have had : 0 < a * (d : ℝ) := by positivity
  refine ⟨fun j ↦ algoRun_expect_coord M w j, ?_, ?_⟩
  · have hvd := variance_decomposition M w
    have hsum_k :
        ∑ k ∈ Finset.range w.length,
          pmfExpect (algoRun M (w.take k)) (fun s ↦ (2 : ℝ) ^ s.scale - 1) ≤
        (1 / (2 * a)) * ‖countVec w‖ ^ 2 := by
      have h1 :
          ∑ k ∈ Finset.range w.length,
            pmfExpect (algoRun M (w.take k)) (fun s ↦ (2 : ℝ) ^ s.scale - 1) ≤
          ∑ k ∈ Finset.range w.length, (k : ℝ) / (a * (d : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlen : (w.take k).length = k := List.length_take_of_le (Finset.mem_range.mp hk).le
        simpa [hlen] using expect_two_pow_scale_sub_one_le hd ha hM (w.take k)
      have hsum_nat : (∑ k ∈ Finset.range w.length, (k : ℝ)) ≤ (w.length : ℝ) ^ 2 / 2 := by
        have h2 : 2 * ∑ k ∈ Finset.range w.length, k = w.length * (w.length - 1) := by
          induction w.length with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, mul_add, ihm]
            cases m with
            | zero => simp
            | succ p => simp only [Nat.add_sub_cancel]; ring
        have hle_nat : 2 * ∑ k ∈ Finset.range w.length, k ≤ w.length * w.length := by
          rw [h2]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hle_real : (2 : ℝ) * ∑ k ∈ Finset.range w.length, (k : ℝ) ≤ (w.length : ℝ) ^ 2 := by
          have hcast : ((2 * ∑ k ∈ Finset.range w.length, k : ℕ) : ℝ) ≤
              ((w.length * w.length : ℕ) : ℝ) := by exact_mod_cast hle_nat
          simpa [sq, Nat.cast_mul, Nat.cast_sum] using hcast
        linarith
      have hcs := length_sq_le_dim_mul_norm_sq_countVec w
      calc
        ∑ k ∈ Finset.range w.length,
            pmfExpect (algoRun M (w.take k)) (fun s ↦ (2 : ℝ) ^ s.scale - 1)
          ≤ ∑ k ∈ Finset.range w.length, (k : ℝ) / (a * (d : ℝ)) := h1
        _ = (∑ k ∈ Finset.range w.length, (k : ℝ)) / (a * (d : ℝ)) := (Finset.sum_div ..).symm
        _ ≤ ((w.length : ℝ) ^ 2 / 2) / (a * (d : ℝ)) :=
          div_le_div_of_nonneg_right hsum_nat had.le
        _ ≤ ((d : ℝ) * ‖countVec w‖ ^ 2 / 2) / (a * (d : ℝ)) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcs (by norm_num)) had.le
        _ = (1 / (2 * a)) * ‖countVec w‖ ^ 2 := by field_simp [hdpos.ne']
    have h4 := expect_four_pow_scale_sub_one_le hd ha hM w
    have h4' : ((d : ℝ) / 3) * pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ (2 * s.scale) - 1) ≤
        (1 / (3 * a)) * pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2) := by
      calc
        ((d : ℝ) / 3) * pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ (2 * s.scale) - 1)
          ≤ ((d : ℝ) / 3) * (pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2) / (a * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (1 / (3 * a)) * pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2) := by
            field_simp [hdpos.ne']
    rw [expect_sq_sub_eq_expect_sq_sub_norm_sq]
    set E2 := pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate‖ ^ 2)
    set X2 := ‖countVec w‖ ^ 2
    have hcomb : E2 - X2 ≤ (1 / (2 * a)) * X2 + (1 / (3 * a)) * E2 := by linarith
    have h6a : 0 < 6 * a - 2 := by linarith
    have hmul : (6 * a - 2) * (E2 - X2) ≤ 5 * X2 := by
      have := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 6 * a by linarith)
      have h1 : 6 * a * ((1 / (2 * a)) * X2 + (1 / (3 * a)) * E2) = 3 * X2 + 2 * E2 := by
        field_simp; ring
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h6a]
    linarith
  · intro r _
    have hfin := algoRun_support_finite M w
    have hbase : 0 < (w.length : ℝ) / (a * (d : ℝ)) + 1 := by positivity
    let z : ℝ := (2 : ℝ) ^ r * ((w.length : ℝ) / (a * (d : ℝ)) + 1)
    have hz : 0 < z := by positivity
    have hset : {s : AlgoState d |
        r + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤ (s.scale : ℝ)} =
        {s : AlgoState d | z ≤ (2 : ℝ) ^ s.scale} := by
      ext s
      simp only [Set.mem_ofPred_eq, z]
      have hlog : Real.logb 2 z = r + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) := by
        rw [Real.logb_mul (by positivity) hbase.ne', Real.logb_rpow (by norm_num) (by norm_num)]
      rw [← hlog, Real.logb_le_iff_le_rpow (by norm_num) hz, Real.rpow_natCast]
    rw [hset]
    have hmarkov := pmf_markov hfin (f := fun s ↦ (2 : ℝ) ^ s.scale) (fun _ _ ↦ by positivity) hz
    have hexp_le : pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ s.scale) ≤
        (w.length : ℝ) / (a * (d : ℝ)) + 1 := by
      have h1 := expect_two_pow_scale_sub_one_le hd ha hM w
      rw [pmfExpect_sub hfin, pmfExpect_const hfin] at h1
      linarith
    calc
      ((algoRun M w).toOuterMeasure {s | z ≤ (2 : ℝ) ^ s.scale}).toReal
        ≤ pmfExpect (algoRun M w) (fun s ↦ (2 : ℝ) ^ s.scale) / z := hmarkov
      _ ≤ ((w.length : ℝ) / (a * (d : ℝ)) + 1) / z :=
          div_le_div_of_nonneg_right hexp_le hz.le
      _ = (2 : ℝ) ^ (-r) := by
          simp only [z]
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div]
          field_simp [hbase.ne']

/-- **Theorem 2 (`thm:mean_var`)**: exact statement from `main.tex` with memory budget
`M_* = 4d + 2d log₂(1 + a)` and `a ≥ 1`. -/
theorem theorem_mean_var {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 1 ≤ a) (w : List (Fin d)) :
    let M : ℝ := 4 * (d : ℝ) + 2 * (d : ℝ) * Real.logb 2 (1 + a)
    (∀ j : Fin d, pmfExpect (algoRun M w) (fun s ↦ s.estimate j) = countVec w j) ∧
    pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate - countVec w‖ ^ 2) ≤
      (5 / (6 * a - 2)) * ‖countVec w‖ ^ 2 ∧
    ∀ r : ℝ, 1 ≤ r →
      ((algoRun M w).toOuterMeasure
        {s | r + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤ (s.scale : ℝ)}).toReal ≤
        (2 : ℝ) ^ (-r) := by
  have hlog : 0 ≤ Real.logb 2 (1 + a) := Real.logb_nonneg (by norm_num) (by linarith)
  have hM : 4 * (d : ℝ) + (d : ℝ) * Real.logb 2 (1 + a) ≤
      4 * (d : ℝ) + 2 * (d : ℝ) * Real.logb 2 (1 + a) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  exact theorem_mean_var_general hd ha hM w

/-! ### Finite-State Counters and Corollary 1 (`cor:upper_bound`) -/

/-- Exact deterministic `d`-dimensional counter tracking each coordinate in `{0, ..., n}`, with
state space `Fin d → Fin (n + 1)` of size `(n + 1)^d`. -/
noncomputable def detCounter (n d : ℕ) : EuclideanCounter d (Fin d → Fin (n + 1)) where
  init := PMF.pure (fun _ ↦ ⟨0, Nat.succ_pos n⟩)
  step := fun s j ↦
    PMF.pure (Function.update s j ⟨min (s j + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  query := fun s ↦ Measure.dirac (WithLp.toLp 2 fun j ↦ ((s j).val : ℝ))
  query_isProbabilityMeasure := fun _ ↦ Measure.dirac.isProbabilityMeasure

private theorem detCounter_runState (n d : ℕ) (w : List (Fin d)) (hw : w.length ≤ n) :
    (detCounter n d).runState w =
      PMF.pure (fun j ↦ ⟨w.count j, Nat.lt_succ_of_le ((List.count_le_length).trans hw)⟩) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [detCounter]
  | append_singleton w j ih =>
    have hw' : w.length ≤ n := by simp at hw; omega
    rw [EuclideanCounter.runState_append_singleton, ih hw', PMF.pure_bind]
    simp only [detCounter]
    congr 1
    funext k
    by_cases hkj : k = j
    · subst hkj
      ext
      simp only [Function.update_self, List.count_append, List.count_singleton_self]
      have hcnt : w.count k + 1 ≤ n := by
        have := List.count_le_length (a := k) (l := w)
        simp at hw
        omega
      exact Nat.min_eq_left hcnt
    · ext
      have hne : (j == k) = false := beq_false_of_ne (Ne.symm hkj)
      simp [Function.update_of_ne hkj, List.count_append, List.count_singleton, hne]

/-- The deterministic counter `detCounter n d` is an `(n, d, σ)`-counter for every `σ > 0`. -/
theorem detCounter_isCounter (n d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (detCounter n d).IsCounter n σ := by
  intro w hw1 hwn
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖y - countVec w‖ ^ 2)) := by
    fun_prop
  rw [EuclideanCounter.lintegral_outputMeasure_dirac (detCounter n d)
    (fun s ↦ WithLp.toLp 2 fun j ↦ ((s j).val : ℝ)) (fun _ ↦ rfl) w hmeas]
  rw [detCounter_runState n d w hwn]
  let s₀ : Fin d → Fin (n + 1) :=
    fun j ↦ ⟨w.count j, Nat.lt_succ_of_le ((List.count_le_length).trans hwn)⟩
  have heq : (WithLp.toLp 2 fun j ↦ ((s₀ j).val : ℝ)) = countVec w := by
    ext j
    simp [s₀, countVec_apply]
  have hzero : ∑ s : Fin d → Fin (n + 1),
      (PMF.pure s₀) s * ENNReal.ofReal (‖(WithLp.toLp 2 fun j ↦ ((s j).val : ℝ)) - countVec w‖ ^ 2)
      = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s = s₀
    · subst hs; simp [heq]
    · simp [PMF.pure_apply, hs]
  rw [hzero]
  exact ENNReal.ofReal_pos.mpr (mul_pos (sq_pos_of_pos hσ) (norm_sq_countVec_pos hw1))

/-- Active (non-fail) state of the truncated variable-length counter. -/
@[ext]
structure TruncActive (d Umax Mnat : ℕ) where
  /-- Bounded scale counter `U < Umax`. -/
  scale : Fin Umax
  /-- Bounded-code-length relative vector `V` with `ψ(V) ≤ Mnat`. -/
  rel : ValidRel d Mnat

/-- Explicit `Fintype` instance on `TruncActive d Umax Mnat`. -/
noncomputable instance instFintypeTruncActive (d Umax Mnat : ℕ) :
    Fintype (TruncActive d Umax Mnat) :=
  Fintype.ofEquiv (Fin Umax × ValidRel d Mnat)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun s ↦ (s.scale, s.rel)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of `Option (TruncActive d Umax Mnat)`. -/
theorem card_option_truncActive (d Umax Mnat : ℕ) :
    Fintype.card (Option (TruncActive d Umax Mnat)) =
      1 + Umax * Fintype.card (ValidRel d Mnat) := by
  have heq : Fintype.card (TruncActive d Umax Mnat) = Umax * Fintype.card (ValidRel d Mnat) := by
    rw [Fintype.card_congr
      { toFun := fun s : TruncActive d Umax Mnat ↦ (s.scale, s.rel)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }]
    simp [Fintype.card_prod]
  rw [Fintype.card_option, heq, add_comm]

/-- Projection from an unbounded algorithm state `(U, V)` into `Option (TruncActive d Umax ⌊M⌋)`,
sending states with `U ≥ Umax` or `ψ(V) > ⌊M⌋` to `none` (the fail state). -/
noncomputable def truncProj {d : ℕ} (M : ℝ) (Umax : ℕ) (s : AlgoState d) :
    Option (TruncActive d Umax (Nat.floor M)) :=
  if hU : s.scale < Umax then
    if hV : psiVec s.rel ≤ Nat.floor M then
      some ⟨⟨s.scale, hU⟩, ⟨s.rel, hV⟩⟩
    else none
  else none

/-- Truncated finite-state variable-length counter with scale cap `Umax` and fail state `none`. -/
noncomputable def truncCounter {d : ℕ} (M : ℝ) (Umax : ℕ) :
    EuclideanCounter d (Option (TruncActive d Umax (Nat.floor M))) where
  init := PMF.pure (truncProj M Umax (AlgoState.init d))
  step := fun os j ↦
    match os with
    | none => PMF.pure none
    | some s => (algoStep M ⟨s.scale.val, s.rel.vec⟩ j).map (truncProj M Umax)
  query := fun os ↦
    match os with
    | none => Measure.dirac 0
    | some s => Measure.dirac (AlgoState.mk s.scale.val s.rel.vec).estimate
  query_isProbabilityMeasure := fun os ↦ by
    cases os <;> exact Measure.dirac.isProbabilityMeasure

private theorem pmf_bind_congr_on_support {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have h0 : μ a = 0 := by
      by_contra hne
      exact ha ((PMF.mem_support_iff μ a).mpr hne)
    simp [h0]

private theorem pmf_map_eq_pure {α β : Type*} (μ : PMF α) (f : α → β) (b : β)
    (h : ∀ a ∈ μ.support, f a = b) : μ.map f = PMF.pure b := by
  have h1 : μ.map f = μ.bind (fun _ ↦ PMF.pure b) := by
    rw [PMF.map]
    refine pmf_bind_congr_on_support μ _ _ fun a ha ↦ ?_
    simp [h a ha]
  rw [h1]
  ext x
  simp only [PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
  by_cases hx : x = b
  · subst hx; simp [μ.tsum_coe]
  · simp [hx]

private theorem truncCounter_runState_eq_map {d : ℕ} {M : ℝ} (hM : 2 * (d : ℝ) ≤ M)
    (Umax : ℕ) (w : List (Fin d)) :
    (truncCounter M Umax).runState w = (algoRun M w).map (truncProj M Umax) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [EuclideanCounter.runState_nil, algoRun_nil, truncCounter, PMF.map, PMF.pure_bind]
    rfl
  | append_singleton w j ih =>
    rw [EuclideanCounter.runState_append_singleton, ih, algoRun_append_singleton,
      PMF.bind_map, PMF.map_bind]
    refine pmf_bind_congr_on_support (algoRun M w) _ _ fun s hs ↦ ?_
    have hpsi : psiVec s.rel ≤ Nat.floor M := by
      have hle := (algoRun_invariants hM w hs).1
      have hM0 : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) d]
      exact (Nat.le_floor_iff hM0).mpr hle
    by_cases hU : s.scale < Umax
    · simp [truncProj, hU, hpsi, truncCounter]
    · have hproj : truncProj M Umax s = none := by
        simp [truncProj, hU]
      simp only [Function.comp_apply, hproj, truncCounter]
      symm
      refine pmf_map_eq_pure _ _ none fun s' hs' ↦ ?_
      have hge := algoStep_scale_ge M s j hs'
      have hnot : ¬ s'.scale < Umax := by omega
      simp [truncProj, hnot]

/-- Estimate returned by the truncated counter on `truncProj M Umax s`. -/
private noncomputable def truncEst {d : ℕ} {Umax Mnat : ℕ} :
    Option (TruncActive d Umax Mnat) → EuclideanSpace ℝ (Fin d)
  | none => 0
  | some s => (AlgoState.mk s.scale.val s.rel.vec).estimate

/-- **Corollary 1 (`cor:upper_bound`)**: for every `n ≥ 2`, `d ≥ 1`, and `σ ∈ (0, 1/3)`, there
exists an `(n, d, σ)`-counter with finite state space `Ω` satisfying
`log₂ |Ω| ≤ log₂(log₂ n) + 20 * d * log₂(σ⁻¹)`. -/
theorem corollary_upper_bound {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ3 : σ < 1 / 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (C : EuclideanCounter d Ω),
      C.IsCounter n σ ∧
      Real.logb 2 (Fintype.card Ω : ℝ) ≤
        Real.logb 2 (Real.logb 2 (n : ℝ)) + 20 * (d : ℝ) * Real.logb 2 σ⁻¹ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hσinv3 : (3 : ℝ) < σ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hσ0]; linarith
  have hlogσ1 : (1 : ℝ) < Real.logb 2 σ⁻¹ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have hlog2n_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hn
  have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) hlog2n_ge1
  by_cases hsmall : (n : ℝ) ≤ σ⁻¹
  · refine ⟨Fin d → Fin (n + 1), inferInstance, inferInstance, detCounter n d,
      detCounter_isCounter n d hσ0, ?_⟩
    have hcard : (Fintype.card (Fin d → Fin (n + 1)) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ d := by
      simp [Fintype.card_pi]
    rw [hcard, Real.logb_pow]
    have hnp1 : ((n + 1 : ℕ) : ℝ) ≤ (σ⁻¹) ^ 2 := by
      push_cast
      nlinarith
    have hlog_np1 : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 σ⁻¹ := by
      calc
        Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((σ⁻¹) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hnp1
        _ = 2 * Real.logb 2 σ⁻¹ := by rw [Real.logb_pow]; norm_num
    nlinarith
  · push Not at hsmall
    have hn4 : 4 ≤ n := by
      have : (3 : ℝ) < (n : ℝ) := hσinv3.trans hsmall
      have : 3 < n := by exact_mod_cast this
      omega
    have hlog2n_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hn4
    let a : ℝ := 2 * σ⁻¹ ^ 2
    let τ : ℝ := σ ^ 2 / 2
    let M : ℝ := 4 * (d : ℝ) + (d : ℝ) * Real.logb 2 (1 + a)
    let Ureal : ℝ := Real.logb 2 τ⁻¹ + Real.logb 2 ((n : ℝ) / (a * (d : ℝ)) + 1)
    let Umax : ℕ := Nat.ceil Ureal
    have ha : 1 ≤ a := by dsimp [a]; nlinarith
    have hτpos : 0 < τ := by dsimp [τ]; positivity
    have hM2d : 2 * (d : ℝ) ≤ M := by
      have hlognn : 0 ≤ Real.logb 2 (1 + a) := Real.logb_nonneg (by norm_num) (by linarith)
      dsimp [M]; nlinarith
    have hτinv_gt2 : 2 < τ⁻¹ := by
      dsimp [τ]
      rw [inv_div]
      have hσ2 : σ ^ 2 < 1 / 9 := by nlinarith
      rw [lt_div_iff₀ (sq_pos_of_pos hσ0)]
      nlinarith
    have hlogτinv_gt1 : 1 < Real.logb 2 τ⁻¹ := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]
      exact hτinv_gt2
    have hUmax_ge : Ureal ≤ (Umax : ℝ) := Nat.le_ceil Ureal
    refine ⟨Option (TruncActive d Umax (Nat.floor M)), inferInstance, inferInstance,
      truncCounter M Umax, ?_, ?_⟩
    · intro w hw1 hwn
      have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖y - countVec w‖ ^ 2)) := by fun_prop
      rw [EuclideanCounter.lintegral_outputMeasure_dirac (truncCounter M Umax) truncEst
        (fun os ↦ by cases os <;> rfl) w hmeas]
      rw [truncCounter_runState_eq_map hM2d Umax w]
      have hfin := algoRun_support_finite M w
      have hsum_eq :
          ∑ os : Option (TruncActive d Umax (Nat.floor M)),
            ((algoRun M w).map (truncProj M Umax)) os *
              ENNReal.ofReal (‖truncEst os - countVec w‖ ^ 2) =
          ENNReal.ofReal (pmfExpect ((algoRun M w).map (truncProj M Umax))
            (fun os ↦ ‖truncEst os - countVec w‖ ^ 2)) := by
        rw [pmfExpect, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun os _ ↦ ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ os)]
        · intro os _
          exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      rw [hsum_eq]
      apply (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (sq_pos_of_pos hσ0) (norm_sq_countVec_pos hw1))).mpr
      rw [pmfExpect_map hfin]
      have hpt : ∀ s ∈ (algoRun M w).support,
          ‖truncEst (truncProj M Umax s) - countVec w‖ ^ 2 ≤
            ‖s.estimate - countVec w‖ ^ 2 +
              (if (Umax : ℝ) ≤ (s.scale : ℝ) then 1 else 0) * ‖countVec w‖ ^ 2 := by
        intro s hs
        have hpsi : psiVec s.rel ≤ Nat.floor M := by
          have hle := (algoRun_invariants hM2d w hs).1
          exact (Nat.le_floor_iff (by linarith)).mpr hle
        by_cases hU : s.scale < Umax
        · have hnot : ¬ (Umax : ℝ) ≤ (s.scale : ℝ) := by
            have : (s.scale : ℝ) < (Umax : ℝ) := by exact_mod_cast hU
            linarith
          simp [truncProj, hU, hpsi, truncEst, hnot]
        · have hge : (Umax : ℝ) ≤ (s.scale : ℝ) := by
            have : Umax ≤ s.scale := by omega
            exact_mod_cast this
          simp only [truncProj, hU, ↓reduceDIte, truncEst, zero_sub, norm_neg, hge, ↓reduceIte,
            one_mul]
          linarith [sq_nonneg ‖s.estimate - countVec w‖]
      have hmse := (theorem_mean_var_general hd ha (le_refl M) w).2.1
      have htail := (theorem_mean_var_general hd ha (le_refl M) w).2.2
        (Real.logb 2 τ⁻¹) hlogτinv_gt1.le
      have hprob_le : pmfExpect (algoRun M w)
          (fun s ↦ if (Umax : ℝ) ≤ (s.scale : ℝ) then (1 : ℝ) else 0) ≤ τ := by
        rw [← pmf_toOuterMeasure_toReal_eq_expect hfin]
        have hsub : {s : AlgoState d | (Umax : ℝ) ≤ (s.scale : ℝ)} ⊆
            {s : AlgoState d |
              Real.logb 2 τ⁻¹ + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤
                (s.scale : ℝ)} := by
          intro s hs
          simp only [Set.mem_ofPred_eq] at hs ⊢
          have hlen_le : (w.length : ℝ) / (a * (d : ℝ)) + 1 ≤ (n : ℝ) / (a * (d : ℝ)) + 1 := by
            gcongr
          have hlog_le : Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤
              Real.logb 2 ((n : ℝ) / (a * (d : ℝ)) + 1) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hlen_le
          linarith
        have hmono : ((algoRun M w).toOuterMeasure {s | (Umax : ℝ) ≤ (s.scale : ℝ)}).toReal ≤
            ((algoRun M w).toOuterMeasure
              {s | Real.logb 2 τ⁻¹ + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤
                (s.scale : ℝ)}).toReal := by
          apply ENNReal.toReal_mono
          · have hle1 : (algoRun M w).toOuterMeasure
                {s | Real.logb 2 τ⁻¹ + Real.logb 2 ((w.length : ℝ) / (a * (d : ℝ)) + 1) ≤
                  (s.scale : ℝ)} ≤ 1 := by
              calc
                _ ≤ (algoRun M w).toOuterMeasure Set.univ :=
                  (algoRun M w).toOuterMeasure.mono (Set.subset_univ _)
                _ = 1 := by simp [PMF.toOuterMeasure_apply, (algoRun M w).tsum_coe]
            exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
          · exact (algoRun M w).toOuterMeasure.mono hsub
        have h2tau : (2 : ℝ) ^ (-Real.logb 2 τ⁻¹) = τ := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity), inv_inv]
        exact (hmono.trans htail).trans h2tau.le
      have htotal :
          pmfExpect (algoRun M w) (fun s ↦ ‖truncEst (truncProj M Umax s) - countVec w‖ ^ 2) ≤
            (5 / (6 * a - 2) + τ) * ‖countVec w‖ ^ 2 := by
        calc
          pmfExpect (algoRun M w) (fun s ↦ ‖truncEst (truncProj M Umax s) - countVec w‖ ^ 2)
            ≤ pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate - countVec w‖ ^ 2 +
                (if (Umax : ℝ) ≤ (s.scale : ℝ) then (1 : ℝ) else 0) * ‖countVec w‖ ^ 2) :=
              pmfExpect_mono hfin hpt
          _ = pmfExpect (algoRun M w) (fun s ↦ ‖s.estimate - countVec w‖ ^ 2) +
                ‖countVec w‖ ^ 2 * pmfExpect (algoRun M w)
                  (fun s ↦ if (Umax : ℝ) ≤ (s.scale : ℝ) then (1 : ℝ) else 0) := by
              rw [pmfExpect_add hfin]
              congr 1
              have hcomm : (fun s : AlgoState d ↦
                  (if (Umax : ℝ) ≤ (s.scale : ℝ) then (1 : ℝ) else 0) * ‖countVec w‖ ^ 2) =
                fun s ↦ ‖countVec w‖ ^ 2 *
                  (if (Umax : ℝ) ≤ (s.scale : ℝ) then (1 : ℝ) else 0) := by
                funext s; ring
              rw [hcomm, pmfExpect_const_mul hfin]
          _ ≤ (5 / (6 * a - 2)) * ‖countVec w‖ ^ 2 + ‖countVec w‖ ^ 2 * τ := by
              gcongr
          _ = (5 / (6 * a - 2) + τ) * ‖countVec w‖ ^ 2 := by ring
      have hcoeff : 5 / (6 * a - 2) + τ < σ ^ 2 := by
        dsimp [a, τ]
        have hden : 10 * σ⁻¹ ^ 2 < 6 * (2 * σ⁻¹ ^ 2) - 2 := by nlinarith
        have hpos10 : 0 < 10 * σ⁻¹ ^ 2 := by positivity
        have hlt : 5 / (6 * (2 * σ⁻¹ ^ 2) - 2) < 5 / (10 * σ⁻¹ ^ 2) :=
          div_lt_div_of_pos_left (by norm_num) hpos10 hden
        have heq : 5 / (10 * σ⁻¹ ^ 2) = σ ^ 2 / 2 := by
          field_simp [hσ0.ne']; ring
        linarith
      exact htotal.trans_lt (mul_lt_mul_of_pos_right hcoeff (norm_sq_countVec_pos hw1))
    · have hcard_le : (Fintype.card (Option (TruncActive d Umax (Nat.floor M))) : ℝ) ≤
          ((Umax : ℝ) + 1) * (3 : ℝ) ^ (Nat.floor M + 1) := by
        rw [card_option_truncActive]
        have hvr := card_validRel_le d (Nat.floor M)
        have hvr' : (Fintype.card (ValidRel d (Nat.floor M)) : ℝ) ≤
            (3 : ℝ) ^ (Nat.floor M + 1) := by
          exact_mod_cast hvr
        have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (Nat.floor M + 1) := one_le_pow₀ (by norm_num)
        push_cast
        nlinarith
      have hcard_pos :
          (0 : ℝ) < (Fintype.card (Option (TruncActive d Umax (Nat.floor M))) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Option (TruncActive d Umax (Nat.floor M)))
      have hU_bound : (Umax : ℝ) + 1 ≤ 8 * Real.logb 2 (n : ℝ) := by
        have hceil : (Umax : ℝ) < Ureal + 1 := Nat.ceil_lt_add_one (by
          dsimp [Ureal]
          have h1 : 0 ≤ Real.logb 2 ((n : ℝ) / (a * (d : ℝ)) + 1) :=
            Real.logb_nonneg (by norm_num)
              (by linarith [show 0 ≤ (n : ℝ) / (a * (d : ℝ)) by positivity])
          linarith)
        have hτ_log : Real.logb 2 τ⁻¹ ≤ 1 + 2 * Real.logb 2 (n : ℝ) := by
          have hτeq : τ⁻¹ = 2 * (σ⁻¹) ^ 2 := by dsimp [τ]; field_simp [hσ0.ne']
          rw [hτeq, Real.logb_mul (by norm_num) (by positivity),
            Real.logb_self_eq_one (by norm_num), Real.logb_pow]
          have hσn : Real.logb 2 σ⁻¹ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hsmall.le
          push_cast; linarith
        have hn_log : Real.logb 2 ((n : ℝ) / (a * (d : ℝ)) + 1) ≤ 1 + Real.logb 2 (n : ℝ) := by
          have had1 : 1 ≤ a * (d : ℝ) := by nlinarith
          have hle : (n : ℝ) / (a * (d : ℝ)) + 1 ≤ 2 * (n : ℝ) := by
            have h1 : (n : ℝ) / (a * (d : ℝ)) ≤ (n : ℝ) :=
              div_le_self (Nat.cast_nonneg n) had1
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
            linarith
          calc
            Real.logb 2 ((n : ℝ) / (a * (d : ℝ)) + 1) ≤ Real.logb 2 (2 * (n : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
            _ = 1 + Real.logb 2 (n : ℝ) := by
              rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
        dsimp [Ureal] at hceil
        linarith
      have hM_bound : ((Nat.floor M : ℝ) + 1) ≤ 9 * (d : ℝ) * Real.logb 2 σ⁻¹ := by
        have hfl : (Nat.floor M : ℝ) ≤ M := Nat.floor_le (by linarith)
        have h1a : 1 + a ≤ (σ⁻¹) ^ 3 := by dsimp [a]; nlinarith
        have hlog1a : Real.logb 2 (1 + a) ≤ 3 * Real.logb 2 σ⁻¹ := by
          calc
            Real.logb 2 (1 + a) ≤ Real.logb 2 ((σ⁻¹) ^ 3) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) h1a
            _ = 3 * Real.logb 2 σ⁻¹ := by rw [Real.logb_pow]; norm_num
        have h1le : (1 : ℝ) ≤ (d : ℝ) * Real.logb 2 σ⁻¹ := by nlinarith
        dsimp [M] at hfl
        nlinarith
      have hlog3_lt2 : Real.logb 2 3 < 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        norm_num
      calc
        Real.logb 2 (Fintype.card (Option (TruncActive d Umax (Nat.floor M))) : ℝ)
          ≤ Real.logb 2 (((Umax : ℝ) + 1) * (3 : ℝ) ^ (Nat.floor M + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) hcard_pos hcard_le
        _ = Real.logb 2 ((Umax : ℝ) + 1) + ((Nat.floor M : ℝ) + 1) * Real.logb 2 3 := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
            push_cast; ring
        _ ≤ Real.logb 2 (8 * Real.logb 2 (n : ℝ)) + (9 * (d : ℝ) * Real.logb 2 σ⁻¹) * 2 := by
            have h1 : Real.logb 2 ((Umax : ℝ) + 1) ≤ Real.logb 2 (8 * Real.logb 2 (n : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hU_bound
            have h2 : ((Nat.floor M : ℝ) + 1) * Real.logb 2 3 ≤
                (9 * (d : ℝ) * Real.logb 2 σ⁻¹) * 2 := by
              have hnn : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
              nlinarith
            linarith
        _ = 3 + Real.logb 2 (Real.logb 2 (n : ℝ)) + 18 * (d : ℝ) * Real.logb 2 σ⁻¹ := by
            rw [Real.logb_mul (by norm_num) (by positivity)]
            have h8 : Real.logb 2 8 = 3 := by
              have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
              rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
            rw [h8]; ring
        _ ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) + 20 * (d : ℝ) * Real.logb 2 σ⁻¹ := by
            have h3le : (3 : ℝ) ≤ 2 * (d : ℝ) * Real.logb 2 σ⁻¹ := by
              have hlog3 : (3 / 2 : ℝ) < Real.logb 2 σ⁻¹ := by
                rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
                have h23 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  norm_num
                nlinarith [sq_nonneg ((2 : ℝ) ^ (3 / 2 : ℝ)), sq_nonneg σ⁻¹]
              nlinarith
            linarith

end Papers.arxiv_2411_03071
