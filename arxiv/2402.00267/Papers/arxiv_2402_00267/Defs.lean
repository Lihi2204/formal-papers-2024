module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Not All Learnable Distribution Classes are Privately Learnable"

This module defines the probability, total-variation, expectation, and differential-privacy
infrastructure for formalizing Bun, Kamath, Mouzakis, and Singhal, *Not All Learnable Distribution
Classes are Privately Learnable* (`arXiv:2402.00267`, Section 2 and Section 3).

## Main definitions

* `Papers.arxiv_2402_00267.tvDistPMF`: total variation distance between arbitrary discrete
  distributions (`PMF α`), matching both `sup_{A} |D₁(A) - D₂(A)|` and `(1/2) ∑ |D₁(x) - D₂(x)|`.
* `Papers.arxiv_2402_00267.pmfExpect`: real-valued expectation of a function under a `PMF`.
* `Papers.arxiv_2402_00267.IsDifferentiallyPrivate`, `IsHammingDP`: `(ε, δ)`-differential
  privacy (Definition 2.1), recalling `Cslib.Privacy.DifferentiallyPrivate` and
  `Cslib.Privacy.HammingAdjacent`.
* `Papers.arxiv_2402_00267.Sample`, `AmbientSample`, `embedSample`: the fixed-dimension sample
  space `{0, 1}^d ∪ {±1, ..., ±d}` and the union ambient space
  `⋃_{d ≥ 2} ({0, 1}^d ∪ {±1, ..., ±d})`.
* `Papers.arxiv_2402_00267.bernoulliProduct`, `trapdoorDist`, `trapdoorDistAmbient`,
  `trapdoorClass`, `trapdoorClassUnion`: the trapdoor mixture distributions `D_{w, d, p}` and
  classes `H_{w, d}` and `H_w`.
* `Papers.arxiv_2402_00267.l1Dist`, `l2DistSq`, `clampToThirdTwoThirds`, `extractMean`: norms,
  projection to `[1/3, 2/3]^d`, and parameter extraction from `D_{w, d, p}`.

## Main results

* `Papers.arxiv_2402_00267.post_processing`, `post_processing_det`: closure of differential
  privacy under post-processing (Lemma 2.2).
* `Papers.arxiv_2402_00267.preprocess_rowwise_dp`: independent row-wise randomized
  pre-processing preserves Hamming differential privacy.
* `Papers.arxiv_2402_00267.tvDistPMF_trapdoorDist`: Equation (1),
  decomposing `d_TV(D_{w, d, p₁}, D_{w, d, p₂})` into the product and `ℓ₁` components.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF
open Cslib.Privacy Cslib.Probability

/-! ### Total Variation Distance on Discrete Distributions -/

/-- Total variation distance `d_TV(μ, ν) = sup_{A} |μ(A) - ν(A)| = (1/2) ∑' x, |μ(x) - ν(x)|`
between two discrete distributions on an arbitrary type `α`. -/
noncomputable def tvDistPMF {α : Type*} (μ ν : PMF α) : ℝ :=
  (∑' a, (μ a - ν a)).toReal

/-- Characterization of `tvDistPMF` as the real positive-part mass sum. -/
theorem tvDistPMF_eq_tsum_tsub {α : Type*} (μ ν : PMF α) :
    tvDistPMF μ ν = (∑' a, (μ a - ν a)).toReal := by rfl

/-- The positive-part mass sum of two PMFs is at most `1` (hence finite). -/
theorem tsum_tsub_le_one {α : Type*} (μ ν : PMF α) : ∑' a, (μ a - ν a) ≤ 1 := by
  calc
    ∑' a, (μ a - ν a) ≤ ∑' a, μ a := tsum_le_tsum fun _ => tsub_le_self
    _ = 1 := μ.tsum_coe

/-- The positive-part mass sum of two PMFs is finite. -/
theorem tsum_tsub_ne_top {α : Type*} (μ ν : PMF α) : ∑' a, (μ a - ν a) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_tsub_le_one μ ν)

/-- Total variation distance is nonnegative. -/
theorem tvDistPMF_nonneg {α : Type*} (μ ν : PMF α) : 0 ≤ tvDistPMF μ ν :=
  ENNReal.toReal_nonneg

/-- Total variation distance is at most `1`. -/
theorem tvDistPMF_le_one {α : Type*} (μ ν : PMF α) : tvDistPMF μ ν ≤ 1 := by
  unfold tvDistPMF
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (tsum_tsub_le_one μ ν)

/-- Total variation distance of a distribution to itself is `0`. -/
@[simp] theorem tvDistPMF_self {α : Type*} (μ : PMF α) : tvDistPMF μ μ = 0 := by
  simp [tvDistPMF]

/-- Total variation distance is symmetric. -/
theorem tvDistPMF_comm {α : Type*} (μ ν : PMF α) : tvDistPMF μ ν = tvDistPMF ν μ := by
  unfold tvDistPMF
  rw [Cslib.Probability.PMF.tsum_tsub_comm]

/-- `ENNReal.ofReal (tvDistPMF μ ν)` recovers the extended positive-part sum. -/
theorem ofReal_tvDistPMF {α : Type*} (μ ν : PMF α) :
    ENNReal.ofReal (tvDistPMF μ ν) = ∑' a, (μ a - ν a) :=
  ENNReal.ofReal_toReal (tsum_tsub_ne_top μ ν)

/-- `CloseTo μ ν ε` with a nonnegative real bound is equivalent to `tvDistPMF μ ν ≤ ε`. -/
theorem closeTo_ofReal_iff_tvDistPMF_le {α : Type*} {μ ν : PMF α} {ε : ℝ} (hε : 0 ≤ ε) :
    CloseTo μ ν (ENNReal.ofReal ε) ↔ tvDistPMF μ ν ≤ ε := by
  rw [closeTo_iff_tsum_tsub_le, ← ofReal_tvDistPMF, ENNReal.ofReal_le_ofReal_iff hε]

/-- Every pair of PMFs is `tvDistPMF`-close. -/
theorem closeTo_tvDistPMF {α : Type*} (μ ν : PMF α) :
    CloseTo μ ν (ENNReal.ofReal (tvDistPMF μ ν)) :=
  (closeTo_ofReal_iff_tvDistPMF_le (tvDistPMF_nonneg μ ν)).mpr le_rfl

/-- Total variation distance satisfies the triangle inequality. -/
theorem tvDistPMF_triangle {α : Type*} (μ ν ρ : PMF α) :
    tvDistPMF μ ρ ≤ tvDistPMF μ ν + tvDistPMF ν ρ := by
  have h1 := closeTo_tvDistPMF μ ν
  have h2 := closeTo_tvDistPMF ν ρ
  have h12 := h1.trans h2
  rw [← ENNReal.ofReal_add (tvDistPMF_nonneg μ ν) (tvDistPMF_nonneg ν ρ)] at h12
  exact (closeTo_ofReal_iff_tvDistPMF_le
    (add_nonneg (tvDistPMF_nonneg μ ν) (tvDistPMF_nonneg ν ρ))).mp h12

/-- For every event `A`, `|μ(A) - ν(A)| ≤ tvDistPMF μ ν`. -/
theorem abs_toOuterMeasure_sub_le_tvDistPMF {α : Type*} (μ ν : PMF α) (A : Set α) :
    |(μ.toOuterMeasure A).toReal - (ν.toOuterMeasure A).toReal| ≤ tvDistPMF μ ν :=
  (closeTo_tvDistPMF μ ν).abs_toReal_sub_le (tvDistPMF_nonneg μ ν) A

/-- Event-supremum characterization: `tvDistPMF μ ν = ⨆ A, |μ(A) - ν(A)|`. -/
theorem tvDistPMF_eq_iSup_abs {α : Type*} (μ ν : PMF α) :
    tvDistPMF μ ν = ⨆ A : Set α, |(μ.toOuterMeasure A).toReal - (ν.toOuterMeasure A).toReal| := by
  apply le_antisymm
  · let s : Set α := {a | ν a < μ a}
    have hEq := Cslib.Probability.PMF.toOuterMeasure_eq_add_tsum_tsub μ ν (s := s)
      (fun _ ha => le_of_lt ha) (fun _ ha => not_lt.mp ha)
    have hreal : (μ.toOuterMeasure s).toReal =
        (ν.toOuterMeasure s).toReal + tvDistPMF μ ν := by
      have h := congrArg ENNReal.toReal hEq
      rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top ν s)
        (tsum_tsub_ne_top μ ν)] at h
    have habs : tvDistPMF μ ν = |(μ.toOuterMeasure s).toReal - (ν.toOuterMeasure s).toReal| := by
      rw [hreal, add_sub_cancel_left, abs_of_nonneg (tvDistPMF_nonneg μ ν)]
    rw [habs]
    exact le_ciSup (f := fun A : Set α =>
      |(μ.toOuterMeasure A).toReal - (ν.toOuterMeasure A).toReal|)
      ⟨tvDistPMF μ ν, by rintro _ ⟨A, rfl⟩; exact abs_toOuterMeasure_sub_le_tvDistPMF μ ν A⟩ s
  · exact ciSup_le fun A => abs_toOuterMeasure_sub_le_tvDistPMF μ ν A

/-- On a finite type, `tvDistPMF` equals `Cslib.Probability.PMF.dist`, i.e., half the `ℓ₁` sum. -/
theorem tvDistPMF_eq_dist {α : Type*} [Fintype α] (μ ν : PMF α) :
    tvDistPMF μ ν = dist μ ν := by
  unfold tvDistPMF
  rw [← Cslib.Probability.PMF.ofReal_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- On any type, `tvDistPMF μ ν = (1 / 2) * ∑' a, |(μ a).toReal - (ν a).toReal|`. -/
theorem tvDistPMF_eq_half_tsum_abs {α : Type*} (μ ν : PMF α) :
    tvDistPMF μ ν = (1 / 2 : ℝ) * ∑' a, |(μ a).toReal - (ν a).toReal| := by
  have hpt (a : α) : |(μ a).toReal - (ν a).toReal| =
      (μ a - ν a).toReal + (ν a - μ a).toReal := by
    rcases le_total (μ a) (ν a) with h | h
    · rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (ν.apply_ne_top a) h)),
        tsub_eq_zero_of_le h, ENNReal.toReal_zero, zero_add,
        ENNReal.toReal_sub_of_le h (ν.apply_ne_top a)]
    · rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (μ.apply_ne_top a) h)),
        tsub_eq_zero_of_le h, ENNReal.toReal_zero, add_zero,
        ENNReal.toReal_sub_of_le h (μ.apply_ne_top a)]
  have hsum1 : Summable fun a => (μ a - ν a).toReal :=
    ENNReal.summable_toReal (tsum_tsub_ne_top μ ν)
  have hsum2 : Summable fun a => (ν a - μ a).toReal :=
    ENNReal.summable_toReal (tsum_tsub_ne_top ν μ)
  have h1 : ∑' a, (μ a - ν a).toReal = tvDistPMF μ ν := by
    rw [tvDistPMF, ENNReal.tsum_toReal_eq fun a =>
      ne_top_of_le_ne_top (μ.apply_ne_top a) tsub_le_self]
  have h2 : ∑' a, (ν a - μ a).toReal = tvDistPMF μ ν := by
    rw [tvDistPMF_comm, tvDistPMF,
      ENNReal.tsum_toReal_eq fun a => ne_top_of_le_ne_top (ν.apply_ne_top a) tsub_le_self]
  simp_rw [hpt]
  rw [hsum1.tsum_add hsum2, h1, h2]
  ring

/-- Deterministic post-processing does not increase total variation distance. -/
theorem tvDistPMF_map_le {α β : Type*} (μ ν : PMF α) (f : α → β) :
    tvDistPMF (μ.map f) (ν.map f) ≤ tvDistPMF μ ν := by
  exact (closeTo_ofReal_iff_tvDistPMF_le (tvDistPMF_nonneg μ ν)).mp
    ((closeTo_tvDistPMF μ ν).map f)

/-- Pushing forward along an injective map preserves total variation distance identically. -/
theorem tvDistPMF_map_injective {α β : Type*} (μ ν : PMF α) {f : α → β}
    (hf : Function.Injective f) :
    tvDistPMF (μ.map f) (ν.map f) = tvDistPMF μ ν := by
  classical
  apply le_antisymm (tvDistPMF_map_le μ ν f)
  unfold tvDistPMF
  refine ENNReal.toReal_mono (tsum_tsub_ne_top (μ.map f) (ν.map f)) ?_
  have happly (ρ : PMF α) (a : α) : (ρ.map f) (f a) = ρ a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro x hx
      rw [ite_eq_right (hf.ne hx.symm)]
  calc
    ∑' a, (μ a - ν a) = ∑' a, ((μ.map f) (f a) - (ν.map f) (f a)) := by
      simp_rw [happly]
    _ ≤ ∑' b, ((μ.map f) b - (ν.map f) b) :=
      tsum_comp_le_tsum_of_injective hf (fun b => (μ.map f) b - (ν.map f) b)

/-! ### Real-Valued Expectations under PMFs -/

/-- Expectation of a real-valued function `f` under a discrete distribution `μ : PMF α`. -/
noncomputable def pmfExpect {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a, (μ a).toReal * f a

/-- Series formula for `pmfExpect`. -/
theorem pmfExpect_eq_tsum {α : Type*} (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑' a, (μ a).toReal * f a := by rfl

/-- Any bounded function has a summable weighted series against a PMF. -/
theorem summable_pmf_mul_of_bdd {α : Type*} (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) : Summable fun a => (μ a).toReal * f a := by
  have hnorm : Summable fun a => ‖(μ a).toReal * f a‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      ((Cslib.Probability.PMF.summable_toReal μ).mul_right B)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
  exact hnorm.of_norm

/-- Expectation of a constant function is that constant. -/
@[simp] theorem pmfExpect_const {α : Type*} (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ => c) = c := by
  unfold pmfExpect
  rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]

/-- Expectation of a point mass evaluates the function at that point. -/
@[simp] theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  unfold pmfExpect
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [PMF.pure_apply, hx]

/-- On a finite type, `pmfExpect` is a finite sum. -/
theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ a, (μ a).toReal * f a := by
  unfold pmfExpect
  exact tsum_fintype _

/-- Expectation of a nonnegative function is nonnegative. -/
theorem pmfExpect_nonneg {α : Type*} (μ : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExpect μ f :=
  tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hf a)

/-- Expectation is monotone for bounded functions. -/
theorem pmfExpect_mono {α : Type*} (μ : PMF α) {f g : α → ℝ} {Bf Bg : ℝ}
    (hf : ∀ a, |f a| ≤ Bf) (hg : ∀ a, |g a| ≤ Bg) (hfg : ∀ a, f a ≤ g a) :
    pmfExpect μ f ≤ pmfExpect μ g :=
  (summable_pmf_mul_of_bdd μ hf).tsum_le_tsum
    (fun a => mul_le_mul_of_nonneg_left (hfg a) ENNReal.toReal_nonneg)
    (summable_pmf_mul_of_bdd μ hg)

/-- Expectation depends only on values on `μ.support`. -/
theorem pmfExpect_congr_support {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ μ.support, f a = g a) : pmfExpect μ f = pmfExpect μ g := by
  unfold pmfExpect
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Linearity of `pmfExpect` under addition of bounded functions. -/
theorem pmfExpect_add {α : Type*} (μ : PMF α) {f g : α → ℝ} {Bf Bg : ℝ}
    (hf : ∀ a, |f a| ≤ Bf) (hg : ∀ a, |g a| ≤ Bg) :
    pmfExpect μ (fun a => f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  unfold pmfExpect
  simp_rw [mul_add]
  exact (summable_pmf_mul_of_bdd μ hf).tsum_add (summable_pmf_mul_of_bdd μ hg)

/-- Linearity of `pmfExpect` under subtraction of bounded functions. -/
theorem pmfExpect_sub {α : Type*} (μ : PMF α) {f g : α → ℝ} {Bf Bg : ℝ}
    (hf : ∀ a, |f a| ≤ Bf) (hg : ∀ a, |g a| ≤ Bg) :
    pmfExpect μ (fun a => f a - g a) = pmfExpect μ f - pmfExpect μ g := by
  unfold pmfExpect
  simp_rw [mul_sub]
  exact (summable_pmf_mul_of_bdd μ hf).tsum_sub (summable_pmf_mul_of_bdd μ hg)

/-- Scaling law for `pmfExpect`. -/
theorem pmfExpect_const_mul {α : Type*} (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a => c * f a) = c * pmfExpect μ f := by
  unfold pmfExpect
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  ring

/-- Expectation commutes with finite sums of bounded functions. -/
theorem pmfExpect_finset_sum {α ι : Type*} (μ : PMF α) (s : Finset ι) (f : ι → α → ℝ)
    {B : ℝ} (hf : ∀ i ∈ s, ∀ a, |f i a| ≤ B) :
    pmfExpect μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect μ (f i) := by
  unfold pmfExpect
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i hi => summable_pmf_mul_of_bdd μ (hf i hi)

/-- Uniform upper bound on a bounded function bounds its expectation. -/
theorem pmfExpect_le_const {α : Type*} (μ : PMF α) {f : α → ℝ} {B C : ℝ}
    (hf : ∀ a, |f a| ≤ B) (hC : ∀ a, f a ≤ C) : pmfExpect μ f ≤ C := by
  simpa using pmfExpect_mono μ hf (fun _ => le_refl |C|) hC

/-- Triangle inequality for `pmfExpect` of a bounded function. -/
theorem abs_pmfExpect_le {α : Type*} (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) : |pmfExpect μ f| ≤ pmfExpect μ (fun a => |f a|) := by
  rw [abs_le]
  have habs : ∀ a, |(|f a|)| ≤ B := fun a => by simpa [abs_abs] using hf a
  have hneg : ∀ a, |-f a| ≤ B := fun a => by simpa [abs_neg] using hf a
  constructor
  · have h1 := pmfExpect_mono μ hneg habs (fun a => neg_le_abs (f a))
    have h2 : pmfExpect μ (fun a => -f a) = -pmfExpect μ f := by
      simpa using pmfExpect_const_mul μ (-1) f
    linarith
  · exact pmfExpect_mono μ hf habs (fun a => le_abs_self (f a))

/-- Expectation under `PMF.bind` decomposes as an iterated expectation for bounded functions. -/
theorem pmfExpect_bind {α β : Type*} (p : PMF α) (K : α → PMF β) {f : β → ℝ} {B : ℝ}
    (hf : ∀ b, |f b| ≤ B) :
    pmfExpect (p.bind K) f = pmfExpect p (fun a => pmfExpect (K a) f) := by
  have hB : 0 ≤ B := (abs_nonneg (f ((p.bind K).support_nonempty.some))).trans (hf _)
  have hnonneg (g : β → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hgB : ∀ b, g b ≤ B) :
      pmfExpect (p.bind K) g = pmfExpect p (fun a => pmfExpect (K a) g) := by
    have htsum := Cslib.Probability.PMF.tsum_bind_mul p K (fun b => ENNReal.ofReal (g b))
    have hL : (∑' b, (p.bind K) b * ENNReal.ofReal (g b)).toReal = pmfExpect (p.bind K) g := by
      rw [ENNReal.tsum_toReal_eq fun b => ENNReal.mul_ne_top (PMF.apply_ne_top _ b)
        ENNReal.ofReal_ne_top]
      unfold pmfExpect
      refine tsum_congr fun b => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 b)]
    have hR : (∑' a, p a * ∑' b, K a b * ENNReal.ofReal (g b)).toReal =
        pmfExpect p (fun a => pmfExpect (K a) g) := by
      have hinner_ne_top (a : α) : ∑' b, K a b * ENNReal.ofReal (g b) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top ?_
        calc
          ∑' b, K a b * ENNReal.ofReal (g b) ≤ ∑' b, K a b * ENNReal.ofReal B :=
            tsum_le_tsum fun b => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hgB b)) _
          _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, (K a).tsum_coe, one_mul]
      rw [ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (p.apply_ne_top a) (hinner_ne_top a)]
      unfold pmfExpect
      refine tsum_congr fun a => ?_
      rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq fun b =>
        ENNReal.mul_ne_top ((K a).apply_ne_top b) ENNReal.ofReal_ne_top]
      congr 1
      refine tsum_congr fun b => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 b)]
    rw [← hL, ← hR, htsum]
  have hf_pos (b : β) : |max (f b) 0| ≤ B := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hf b)) hB
  have hf_neg (b : β) : |max (-f b) 0| ≤ B := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hf b)) hB
  have hdecomp : f = fun b => max (f b) 0 - max (-f b) 0 := by
    funext b
    rcases le_total 0 (f b) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hKpos (a : α) : |pmfExpect (K a) (fun b => max (f b) 0)| ≤ B := by
    rw [abs_of_nonneg (pmfExpect_nonneg _ fun _ => le_max_right _ _)]
    exact pmfExpect_le_const (K a) hf_pos fun b => (le_abs_self _).trans (hf_pos b)
  have hKneg (a : α) : |pmfExpect (K a) (fun b => max (-f b) 0)| ≤ B := by
    rw [abs_of_nonneg (pmfExpect_nonneg _ fun _ => le_max_right _ _)]
    exact pmfExpect_le_const (K a) hf_neg fun b => (le_abs_self _).trans (hf_neg b)
  conv_lhs => rw [hdecomp]
  rw [pmfExpect_sub (p.bind K) hf_pos hf_neg,
    hnonneg _ (fun _ => le_max_right _ _) (fun b => (le_abs_self _).trans (hf_pos b)),
    hnonneg _ (fun _ => le_max_right _ _) (fun b => (le_abs_self _).trans (hf_neg b)),
    ← pmfExpect_sub p hKpos hKneg]
  congr 1 with a
  conv_rhs => rw [hdecomp]
  rw [pmfExpect_sub (K a) hf_pos hf_neg]

/-- Expectation under `PMF.map` pulls back bounded functions along the map. -/
theorem pmfExpect_map {α β : Type*} (p : PMF α) (g : α → β) {f : β → ℝ} {B : ℝ}
    (hf : ∀ b, |f b| ≤ B) :
    pmfExpect (p.map g) f = pmfExpect p (fun a => f (g a)) := by
  rw [← PMF.bind_pure_comp, pmfExpect_bind p (PMF.pure ∘ g) hf]
  simp

/-- Jensen / Cauchy–Schwarz inequality for `pmfExpect` of a bounded function:
`(E[f])^2 ≤ E[f^2]`. -/
theorem sq_pmfExpect_le_pmfExpect_sq {α : Type*} (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) :
    (pmfExpect μ f) ^ 2 ≤ pmfExpect μ (fun a => (f a) ^ 2) := by
  have hf2 : ∀ a, |(f a) ^ 2| ≤ B ^ 2 := fun a => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf a) 2
  set e := pmfExpect μ f
  have h0 : 0 ≤ pmfExpect μ (fun a => (f a - e) ^ 2) :=
    pmfExpect_nonneg μ fun _ => sq_nonneg _
  have hexp : pmfExpect μ (fun a => (f a - e) ^ 2) =
      pmfExpect μ (fun a => (f a) ^ 2) - e ^ 2 := by
    have hsplit : (fun a => (f a - e) ^ 2) =
        fun a => ((f a) ^ 2 - (2 * e) * f a) + e ^ 2 := by
      funext a; ring
    have h2ef : ∀ a, |(2 * e) * f a| ≤ |2 * e| * B := fun a => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
    have hdiff : ∀ a, |(f a) ^ 2 - (2 * e) * f a| ≤ B ^ 2 + |2 * e| * B := fun a =>
      (abs_sub _ _).trans (add_le_add (hf2 a) (h2ef a))
    rw [hsplit, pmfExpect_add μ hdiff (fun _ => le_refl |e ^ 2|),
      pmfExpect_sub μ hf2 h2ef, pmfExpect_const_mul, pmfExpect_const]
    ring
  linarith

/-- Event probability equals the expectation of its `0`/`1` indicator. -/
theorem toOuterMeasure_toReal_eq_pmfExpect_indicator {α : Type*} (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure E).toReal =
      pmfExpect μ (fun a => by classical exact if a ∈ E then 1 else 0) := by
  classical
  rw [PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun a => ne_top_of_le_ne_top (μ.apply_ne_top a)
      (Set.indicator_apply_le fun _ => le_rfl)]
  unfold pmfExpect
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ E <;> simp [ha]

/-! ### Differential Privacy (Definition 2.1 and Lemma 2.2) -/

/-- Definition 2.1: `(ε, δ)`-differential privacy relative to an adjacency
relation `Adj`, directly recalling `Cslib.Privacy.DifferentiallyPrivate`. -/
public abbrev IsDifferentiallyPrivate {D R : Type*} (Adj : D → D → Prop)
    (M : D → PMF R) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  Cslib.Privacy.DifferentiallyPrivate Adj M ε δ

/-- `(ε, δ)`-differential privacy for `n`-row datasets under Hamming adjacency (differing in at
most one entry). -/
public abbrev IsHammingDP {ι X R : Type*} (M : (ι → X) → PMF R) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M ε δ

/-- For `0 ≤ ε`, Hamming adjacency (differing in at most one entry) is equivalent to the strict
"differing in exactly one entry" (`hammingDist x y = 1`) condition of Definition 2.1. -/
theorem isHammingDP_iff_hammingDist_eq_one {ι X R : Type*} [Fintype ι] [DecidableEq X]
    {M : (ι → X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε) :
    IsHammingDP M ε δ ↔
      ∀ ⦃x y : ι → X⦄, hammingDist x y = 1 → ∀ S : Set R,
        (M x).toOuterMeasure S ≤ ENNReal.ofReal (Real.exp ε) * (M y).toOuterMeasure S + δ := by
  constructor
  · intro h x y hxy S
    exact h (hammingAdjacent_iff_hammingDist_le_one.mpr (le_of_eq hxy)) S
  · intro h x y hxy S
    have hle : hammingDist x y ≤ 1 := hammingAdjacent_iff_hammingDist_le_one.mp hxy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · obtain rfl := hammingDist_eq_zero.mp h0
      have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
        ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
      calc
        (M x).toOuterMeasure S = 1 * (M x).toOuterMeasure S + 0 := by simp
        _ ≤ ENNReal.ofReal (Real.exp ε) * (M x).toOuterMeasure S + δ :=
          add_le_add (mul_le_mul_left hexp _) zero_le
    · exact h h1 S

/-- Lemma 2.2: randomized post-processing preserves `(ε, δ)`-DP. -/
theorem post_processing {D R R' : Type*} {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hM : IsDifferentiallyPrivate Adj M ε δ) (P : R → PMF R') :
    IsDifferentiallyPrivate Adj (fun x => (M x).bind P) ε δ :=
  hM.bind P

/-- Deterministic post-processing preserves `(ε, δ)`-DP. -/
theorem post_processing_det {D R R' : Type*} {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hM : IsDifferentiallyPrivate Adj M ε δ) (f : R → R') :
    IsDifferentiallyPrivate Adj (fun x => (M x).map f) ε δ :=
  hM.map f

private theorem tsum_pmf_mul_affine {α : Type*} (q : PMF α) (c δ : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (∑' a, q a * (c * f a + δ)) = c * (∑' a, q a * f a) + δ := by
  simp_rw [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, q.tsum_coe, one_mul, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun a => by ring

/-- Applying an independent row-wise randomized pre-processing kernel `K : X → PMF Y` before an
`(ε, δ)`-Hamming-DP mechanism `M` preserves `(ε, δ)`-Hamming-DP. -/
theorem preprocess_rowwise_dp {ι X Y R : Type*} [Fintype ι] [Finite Y]
    {M : (ι → Y) → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : IsHammingDP M ε δ) (K : X → PMF Y) :
    IsHammingDP (fun x : ι → X => (Cslib.Probability.PMF.pi (fun i => K (x i))).bind M) ε δ := by
  classical
  intro x x' hxx' S
  dsimp only
  by_cases heq : x = x'
  · subst heq
    rw [PMF.toOuterMeasure_bind_apply]
    calc
      ∑' y, Cslib.Probability.PMF.pi (fun i => K (x i)) y * (M y).toOuterMeasure S
          ≤ ∑' y, Cslib.Probability.PMF.pi (fun i => K (x i)) y *
              (ENNReal.ofReal (Real.exp ε) * (M y).toOuterMeasure S + δ) :=
            tsum_le_tsum fun y =>
              mul_le_mul_right (hM (HammingAdjacent.refl y) S) _
      _ = ENNReal.ofReal (Real.exp ε) *
              (∑' y, Cslib.Probability.PMF.pi (fun i => K (x i)) y * (M y).toOuterMeasure S) +
            δ :=
            tsum_pmf_mul_affine _ _ _ _
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heq
    have hother : ∀ j ≠ i₀, x j = x' j := fun j hj =>
      Classical.not_not.mp fun hne => hj (hxx' hne hi₀)
    let pRest (v : Y) : PMF (ι → Y) :=
      Cslib.Probability.PMF.pi (Function.update (fun j => K (x j)) i₀ (PMF.pure v))
    have hpRest_eq (v : Y) :
        Cslib.Probability.PMF.pi (Function.update (fun j => K (x' j)) i₀ (PMF.pure v)) =
          pRest v := by
      congr 1
      funext j
      rcases eq_or_ne j i₀ with rfl | hj
      · simp
      · simp [Function.update_of_ne hj, hother j hj]
    have hpi_x : Cslib.Probability.PMF.pi (fun j => K (x j)) =
        (K (x i₀)).bind pRest :=
      (Cslib.Probability.PMF.pi_bind_update (fun j => K (x j)) i₀).symm
    have hpi_x' : Cslib.Probability.PMF.pi (fun j => K (x' j)) =
        (K (x' i₀)).bind pRest := by
      rw [← Cslib.Probability.PMF.pi_bind_update (fun j => K (x' j)) i₀]
      congr 1
      funext v
      exact hpRest_eq v
    have hstep (v v' : Y) :
        ((pRest v).bind M).toOuterMeasure S ≤
          ENNReal.ofReal (Real.exp ε) * ((pRest v').bind M).toOuterMeasure S + δ := by
      have hmap : pRest v' = (pRest v).map (fun y => Function.update y i₀ v') := by
        have hcoord : Function.update (fun j => K (x j)) i₀ (PMF.pure v') =
            fun j => (Function.update (fun j => K (x j)) i₀ (PMF.pure v) j).map
              (fun a => if j = i₀ then v' else a) := by
          funext j
          rcases eq_or_ne j i₀ with rfl | hj
          · simp [Function.update_self]
          · simp only [Function.update_of_ne hj, hj, ↓reduceIte]
            exact (PMF.map_id _).symm
        have hfun : (fun (y : ι → Y) (j : ι) => if j = i₀ then v' else y j) =
            fun y => Function.update y i₀ v' := by
          funext y j
          rcases eq_or_ne j i₀ with rfl | hj
          · simp
          · simp [hj]
        unfold pRest
        rw [hcoord, Cslib.Probability.PMF.pi_map, hfun]
      rw [hmap, PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      calc
        ∑' y, pRest v y * (M y).toOuterMeasure S
            ≤ ∑' y, pRest v y *
                (ENNReal.ofReal (Real.exp ε) *
                  (M (Function.update y i₀ v')).toOuterMeasure S + δ) :=
              tsum_le_tsum fun y =>
                mul_le_mul_right (hM (hammingAdjacent_update y i₀ v') S) _
        _ = ENNReal.ofReal (Real.exp ε) *
                (∑' y, pRest v y * (M (Function.update y i₀ v')).toOuterMeasure S) + δ :=
              tsum_pmf_mul_affine _ _ _ _
    rw [hpi_x, hpi_x', PMF.bind_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply]
    calc
      ∑' v, K (x i₀) v * ((pRest v).bind M).toOuterMeasure S
          = ∑' v, K (x i₀) v *
              (∑' v', K (x' i₀) v' * ((pRest v).bind M).toOuterMeasure S) := by
            refine tsum_congr fun v => ?_
            rw [ENNReal.tsum_mul_right, (K (x' i₀)).tsum_coe, one_mul]
      _ ≤ ∑' v, K (x i₀) v *
              (∑' v', K (x' i₀) v' *
                (ENNReal.ofReal (Real.exp ε) * ((pRest v').bind M).toOuterMeasure S + δ)) :=
            tsum_le_tsum fun v => mul_le_mul_right
              (tsum_le_tsum fun v' => mul_le_mul_right (hstep v v') _) _
      _ = ENNReal.ofReal (Real.exp ε) *
              (∑' v', K (x' i₀) v' * ((pRest v').bind M).toOuterMeasure S) + δ := by
            simp_rw [tsum_pmf_mul_affine (K (x' i₀))]
            rw [ENNReal.tsum_mul_right, (K (x i₀)).tsum_coe, one_mul]

/-! ### Norms and Projection on `[0, 1]^d` and `[1/3, 2/3]^d` -/

/-- Membership of a vector `p : Fin d → ℝ` in the unit cube `[0, 1]^d`. -/
@[expose] def InUnitCube (d : ℕ) (p : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, p j ∈ Set.Icc (0 : ℝ) 1

/-- Membership of a vector `p : Fin d → ℝ` in the middle cube `[1/3, 2/3]^d`. -/
@[expose] def InMiddleCube (d : ℕ) (p : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, p j ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3)

/-- Every vector in `[1/3, 2/3]^d` lies in `[0, 1]^d`. -/
theorem InMiddleCube.inUnitCube {d : ℕ} {p : Fin d → ℝ} (hp : InMiddleCube d p) :
    InUnitCube d p := fun j =>
  ⟨by linarith [(hp j).1], by linarith [(hp j).2]⟩

/-- The `ℓ₁` distance `‖p - q‖₁ = ∑ j, |p j - q j|` on `ℝ^d`. -/
def l1Dist {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |p j - q j|

/-- Sum formula for `l1Dist`. -/
theorem l1Dist_eq_sum {d : ℕ} (p q : Fin d → ℝ) :
    l1Dist p q = ∑ j : Fin d, |p j - q j| := by rfl

/-- The squared `ℓ₂` distance `‖p - q‖₂² = ∑ j, (p j - q j)²` on `ℝ^d`. -/
def l2DistSq {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (p j - q j) ^ 2

/-- Sum formula for `l2DistSq`. -/
theorem l2DistSq_eq_sum {d : ℕ} (p q : Fin d → ℝ) :
    l2DistSq p q = ∑ j : Fin d, (p j - q j) ^ 2 := by rfl

/-- Any two points in `[0, 1]^d` have `ℓ₁` distance at most `d`. -/
theorem l1Dist_le_card_of_inUnitCube {d : ℕ} {p q : Fin d → ℝ}
    (hp : InUnitCube d p) (hq : InUnitCube d q) : l1Dist p q ≤ (d : ℝ) := by
  unfold l1Dist
  calc
    ∑ j : Fin d, |p j - q j| ≤ ∑ _j : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => abs_le.mpr
        ⟨by linarith [(hp j).1, (hq j).2], by linarith [(hp j).2, (hq j).1]⟩
    _ = (d : ℝ) := by simp

/-- Any two points in `[1/3, 2/3]^d` have coordinatewise gap at most `1/3`. -/
theorem abs_sub_le_third_of_inMiddleCube {d : ℕ} {p q : Fin d → ℝ}
    (hp : InMiddleCube d p) (hq : InMiddleCube d q) (j : Fin d) :
    |p j - q j| ≤ (1 : ℝ) / 3 :=
  abs_le.mpr ⟨by linarith [(hp j).1, (hq j).2], by linarith [(hp j).2, (hq j).1]⟩

/-- Any two points in `[1/3, 2/3]^d` have squared `ℓ₂` distance at most `d / 9`. -/
theorem l2DistSq_le_div_nine_of_inMiddleCube {d : ℕ} {p q : Fin d → ℝ}
    (hp : InMiddleCube d p) (hq : InMiddleCube d q) : l2DistSq p q ≤ (d : ℝ) / 9 := by
  unfold l2DistSq
  calc
    ∑ j : Fin d, (p j - q j) ^ 2 ≤ ∑ _j : Fin d, ((1 : ℝ) / 9) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      have h := abs_sub_le_third_of_inMiddleCube hp hq j
      nlinarith [abs_nonneg (p j - q j)]
    _ = (d : ℝ) / 9 := by simp [div_eq_mul_inv]

theorem l1Dist_nonneg {d : ℕ} (p q : Fin d → ℝ) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_comm {d : ℕ} (p q : Fin d → ℝ) : l1Dist p q = l1Dist q p :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem l1Dist_triangle {d : ℕ} (p q r : Fin d → ℝ) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_sub_le (p j) (q j) (r j)

theorem l2DistSq_nonneg {d : ℕ} (p q : Fin d → ℝ) : 0 ≤ l2DistSq p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l2DistSq_comm {d : ℕ} (p q : Fin d → ℝ) : l2DistSq p q = l2DistSq q p :=
  Finset.sum_congr rfl fun j _ => by ring

/-- Elementary Hölder inequality: if `|p j - q j| ≤ M` for all `j`, then
`‖p - q‖₂² ≤ M * ‖p - q‖₁`. -/
theorem l2DistSq_le_mul_l1Dist {d : ℕ} {p q : Fin d → ℝ} {M : ℝ}
    (hM : ∀ j : Fin d, |p j - q j| ≤ M) :
    l2DistSq p q ≤ M * l1Dist p q := by
  unfold l2DistSq l1Dist
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    (p j - q j) ^ 2 = |p j - q j| * |p j - q j| := by rw [← sq_abs, sq]
    _ ≤ M * |p j - q j| := mul_le_mul_of_nonneg_right (hM j) (abs_nonneg _)

/-- Cauchy–Schwarz inequality: `‖p - q‖₁² ≤ d * ‖p - q‖₂²`. -/
theorem l1Dist_sq_le_mul_l2DistSq {d : ℕ} (p q : Fin d → ℝ) :
    (l1Dist p q) ^ 2 ≤ (d : ℝ) * l2DistSq p q := by
  unfold l1Dist l2DistSq
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun j => |p j - q j|)
  simpa [sq_abs] using h

/-- Cauchy–Schwarz inequality in square-root form: `‖p - q‖₁ ≤ √d * √(‖p - q‖₂²)`. -/
theorem l1Dist_le_sqrt_mul_sqrt_l2DistSq {d : ℕ} (p q : Fin d → ℝ) :
    l1Dist p q ≤ Real.sqrt (d : ℝ) * Real.sqrt (l2DistSq p q) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.le_sqrt_of_sq_le (l1Dist_sq_le_mul_l2DistSq p q)

/-- Coordinatewise clamping to `[1/3, 2/3]^d`. -/
noncomputable def clampToThirdTwoThirds {d : ℕ} (p : Fin d → ℝ) : Fin d → ℝ :=
  fun j => max ((1 : ℝ) / 3) (min (2 / 3) (p j))

/-- Coordinate formula for `clampToThirdTwoThirds`. -/
theorem clampToThirdTwoThirds_apply {d : ℕ} (p : Fin d → ℝ) (j : Fin d) :
    clampToThirdTwoThirds p j = max ((1 : ℝ) / 3) (min (2 / 3) (p j)) := by rfl

/-- `clampToThirdTwoThirds` is the identity on `[1/3, 2/3]^d`. -/
theorem clampToThirdTwoThirds_eq_of_mem {d : ℕ} {p : Fin d → ℝ} (hp : InMiddleCube d p) :
    clampToThirdTwoThirds p = p := by
  funext j
  rw [clampToThirdTwoThirds_apply, min_eq_right (hp j).2, max_eq_right (hp j).1]

/-- Clamping lands in `[1/3, 2/3]^d`. -/
theorem clampToThirdTwoThirds_inMiddleCube {d : ℕ} (p : Fin d → ℝ) :
    InMiddleCube d (clampToThirdTwoThirds p) := fun j => by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- Clamping to `[1/3, 2/3]` does not increase coordinatewise distance to any point in
`[1/3, 2/3]`. -/
theorem abs_clampToThirdTwoThirds_sub_le {d : ℕ} (q p : Fin d → ℝ) (hp : InMiddleCube d p)
    (j : Fin d) :
    |clampToThirdTwoThirds q j - p j| ≤ |q j - p j| := by
  have hp1 := (hp j).1
  have hp2 := (hp j).2
  unfold clampToThirdTwoThirds
  rw [abs_le]
  rcases le_total (q j) (1 / 3) with h1 | h1
  · have hmin : min ((2 : ℝ) / 3) (q j) = q j := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1]
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · rcases le_total (q j) (2 / 3) with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
      exact abs_le.mp le_rfl
    · rw [min_eq_left h2, max_eq_right (by norm_num)]
      rw [abs_of_nonneg (by linarith)]
      constructor <;> linarith

/-- Clamping to `[1/3, 2/3]^d` contracts `ℓ₁` distance to any point in `[1/3, 2/3]^d`. -/
theorem l1Dist_clampToThirdTwoThirds_le {d : ℕ} (q p : Fin d → ℝ) (hp : InMiddleCube d p) :
    l1Dist (clampToThirdTwoThirds q) p ≤ l1Dist q p :=
  Finset.sum_le_sum fun j _ => abs_clampToThirdTwoThirds_sub_le q p hp j

/-- Clamping to `[1/3, 2/3]^d` contracts squared `ℓ₂` distance to any point in `[1/3, 2/3]^d`. -/
theorem l2DistSq_clampToThirdTwoThirds_le {d : ℕ} (q p : Fin d → ℝ) (hp : InMiddleCube d p) :
    l2DistSq (clampToThirdTwoThirds q) p ≤ l2DistSq q p :=
  Finset.sum_le_sum fun j _ => by
    rw [← sq_abs (clampToThirdTwoThirds q j - p j), ← sq_abs (q j - p j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampToThirdTwoThirds_sub_le q p hp j) 2

/-! ### Binary Product Distributions and Trapdoor Construction -/

/-- Bernoulli distribution on `Bool` with success (`true`) probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
    simp)

@[simp] theorem bernoulliPMF_apply_true (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliPMF p hp true = ENNReal.ofReal p := by
  simp [bernoulliPMF]

@[simp] theorem bernoulliPMF_apply_false (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliPMF p hp false = ENNReal.ofReal (1 - p) := by
  simp [bernoulliPMF]

theorem bernoulliPMF_toReal_true (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p hp true).toReal = p := by
  rw [bernoulliPMF_apply_true, ENNReal.toReal_ofReal hp.1]

theorem bernoulliPMF_toReal_false (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p hp false).toReal = 1 - p := by
  rw [bernoulliPMF_apply_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Binary product distribution `⨂_{j ∈ [d]} Bern(p_j)` over `{0, 1}^d`. -/
noncomputable def bernoulliProduct {d : ℕ} (p : Fin d → ℝ) (hp : InUnitCube d p) :
    PMF (Fin d → Bool) :=
  Cslib.Probability.PMF.pi (fun j => bernoulliPMF (p j) (hp j))

/-- Product formula for `bernoulliProduct`. -/
theorem bernoulliProduct_eq_pi {d : ℕ} (p : Fin d → ℝ) (hp : InUnitCube d p) :
    bernoulliProduct p hp = Cslib.Probability.PMF.pi (fun j => bernoulliPMF (p j) (hp j)) := by rfl

/-- The `j`-th marginal of `bernoulliProduct p hp` is `bernoulliPMF (p j) (hp j)`. -/
theorem bernoulliProduct_map_eval {d : ℕ} (p : Fin d → ℝ) (hp : InUnitCube d p) (j : Fin d) :
    (bernoulliProduct p hp).map (fun x => x j) = bernoulliPMF (p j) (hp j) :=
  Cslib.Probability.PMF.pi_map_eval (fun k => bernoulliPMF (p k) (hp k)) j

/-- Pointwise real probability mass of a binary product distribution. -/
theorem bernoulliProduct_toReal {d : ℕ} (p : Fin d → ℝ) (hp : InUnitCube d p)
    (x : Fin d → Bool) :
    (bernoulliProduct p hp x).toReal = ∏ j : Fin d, if x j then p j else 1 - p j := by
  unfold bernoulliProduct
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hx : x j
  · simpa [hx] using bernoulliPMF_toReal_false (p j) (hp j)
  · simpa [hx] using bernoulliPMF_toReal_true (p j) (hp j)

/-- The fixed-dimension sample space `{0, 1}^d ∪ {±1, ..., ±d}`, where `Sum.inl v` represents a
binary vector `v ∈ {0, 1}^d` and `Sum.inr (j, b)` represents `+(j+1)` if `b = true` and `-(j+1)`
if `b = false`. -/
public abbrev Sample (d : ℕ) : Type :=
  (Fin d → Bool) ⊕ (Fin d × Bool)

/-- The ambient sample space `⋃_{d ≥ 2} ({0, 1}^d ∪ {±1, ..., ±d})`, represented as the disjoint
union of binary vectors of length `d ≥ 2` and non-zero integers `ℤ*`. -/
public inductive AmbientSample : Type where
  /-- A binary vector `v ∈ {0, 1}^d` of length `d ≥ 2`. -/
  | bits (d : ℕ) (hd : 2 ≤ d) (v : Fin d → Bool) : AmbientSample
  /-- A non-zero integer `k ∈ ℤ*`. -/
  | signed (k : ℤ) (hk : k ≠ 0) : AmbientSample

/-- Canonical embedding of the `d`-dimensional sample space `{0, 1}^d ∪ {±1, ..., ±d}` into
`AmbientSample` for `d ≥ 2`. -/
def embedSample (d : ℕ) (hd : 2 ≤ d) : Sample d → AmbientSample
  | Sum.inl v => AmbientSample.bits d hd v
  | Sum.inr (j, true) => AmbientSample.signed ((j.1 : ℤ) + 1) (by omega)
  | Sum.inr (j, false) => AmbientSample.signed (-((j.1 : ℤ) + 1)) (by omega)

/-- Equation lemma for `embedSample` on a binary vector `Sum.inl v`. -/
theorem embedSample_inl (d : ℕ) (hd : 2 ≤ d) (v : Fin d → Bool) :
    embedSample d hd (Sum.inl v) = AmbientSample.bits d hd v := by rfl

/-- Equation lemma for `embedSample` on a positive signed coordinate `Sum.inr (j, true)`. -/
theorem embedSample_inr_true (d : ℕ) (hd : 2 ≤ d) (j : Fin d) :
    embedSample d hd (Sum.inr (j, true)) = AmbientSample.signed ((j.1 : ℤ) + 1) (by omega) := by
  rfl

/-- Equation lemma for `embedSample` on a negative signed coordinate `Sum.inr (j, false)`. -/
theorem embedSample_inr_false (d : ℕ) (hd : 2 ≤ d) (j : Fin d) :
    embedSample d hd (Sum.inr (j, false)) =
      AmbientSample.signed (-((j.1 : ℤ) + 1)) (by omega) := by
  rfl

/-- The embedding `embedSample d hd` is injective. -/
theorem embedSample_injective (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (embedSample d hd) := by
  rintro (v₁ | ⟨j₁, b₁⟩) (v₂ | ⟨j₂, b₂⟩) h
  · cases h
    rfl
  · cases b₂ <;> simp [embedSample] at h
  · cases b₁ <;> simp [embedSample] at h
  · cases b₁ <;> cases b₂ <;> simp only [embedSample, AmbientSample.signed.injEq] at h
    · have : j₁.1 = j₂.1 := by omega
      exact congrArg Sum.inr (Prod.ext (Fin.ext this) rfl)
    · omega
    · omega
    · have : j₁.1 = j₂.1 := by omega
      exact congrArg Sum.inr (Prod.ext (Fin.ext this) rfl)

/-- The second mixture component over `{±1, ..., ±d}`: draw `j` uniformly from `Fin d` and then
draw `b ~ Bern(p_j)`. -/
noncomputable def signedComponentPMF {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp : InUnitCube d p) : PMF (Fin d × Bool) :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  (PMF.uniformOfFintype (Fin d)).bind fun j => (bernoulliPMF (p j) (hp j)).map (j, ·)

/-- Pointwise mass of `signedComponentPMF`. -/
theorem signedComponentPMF_apply {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp : InUnitCube d p) (j : Fin d) (b : Bool) :
    signedComponentPMF hd p hp (j, b) = (d : ℝ≥0∞)⁻¹ * bernoulliPMF (p j) (hp j) b := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold signedComponentPMF
  rw [Cslib.Probability.PMF.bind_map_prodMk_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- Pointwise real mass of `signedComponentPMF` on `+(j+1)`. -/
theorem signedComponentPMF_toReal_true {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp : InUnitCube d p) (j : Fin d) :
    (signedComponentPMF hd p hp (j, true)).toReal = p j / d := by
  rw [signedComponentPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    bernoulliPMF_toReal_true, div_eq_inv_mul]

/-- Pointwise real mass of `signedComponentPMF` on `-(j+1)`. -/
theorem signedComponentPMF_toReal_false {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp : InUnitCube d p) (j : Fin d) :
    (signedComponentPMF hd p hp (j, false)).toReal = (1 - p j) / d := by
  rw [signedComponentPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    bernoulliPMF_toReal_false, div_eq_inv_mul]

/-- The trapdoor mixture distribution `D_{w, d, p}` on `Sample d`: with probability `w` draw from
`bernoulliProduct p hp` (`Sum.inl`), and with probability `1 - w` draw from `signedComponentPMF`
(`Sum.inr`). -/
noncomputable def trapdoorDist {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) : PMF (Sample d) :=
  (bernoulliPMF w hw).bind fun c =>
    if c then (bernoulliProduct p hp).map Sum.inl
    else (signedComponentPMF hd p hp).map Sum.inr

/-- Mixture `bind` decomposition of `trapdoorDist`. -/
theorem trapdoorDist_eq_bind {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) :
    trapdoorDist w hw hd p hp =
      (bernoulliPMF w hw).bind (fun c =>
        if c then (bernoulliProduct p hp).map Sum.inl
        else (signedComponentPMF hd p hp).map Sum.inr) := by rfl

/-- Pointwise mass of `trapdoorDist` on the first component `{0, 1}^d`. -/
theorem trapdoorDist_apply_inl {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) (v : Fin d → Bool) :
    trapdoorDist w hw hd p hp (Sum.inl v) =
      ENNReal.ofReal w * bernoulliProduct p hp v := by
  unfold trapdoorDist
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have h1 : ((bernoulliProduct p hp).map (Sum.inl : (Fin d → Bool) → Sample d)) (Sum.inl v) =
      bernoulliProduct p hp v := by
    rw [PMF.map_apply, tsum_eq_single v]
    · simp
    · intro x hx; simp [Ne.symm hx]
  have h2 : ((signedComponentPMF hd p hp).map (Sum.inr : (Fin d × Bool) → Sample d)) (Sum.inl v) =
      0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro x; simp
  simp [h1, h2]

/-- Pointwise mass of `trapdoorDist` on the second component `{±1, ..., ±d}`. -/
theorem trapdoorDist_apply_inr {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) (j : Fin d) (b : Bool) :
    trapdoorDist w hw hd p hp (Sum.inr (j, b)) =
      ENNReal.ofReal (1 - w) * signedComponentPMF hd p hp (j, b) := by
  unfold trapdoorDist
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have h1 : ((bernoulliProduct p hp).map (Sum.inl : (Fin d → Bool) → Sample d)) (Sum.inr (j, b)) =
      0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro x; simp
  have h2 : ((signedComponentPMF hd p hp).map (Sum.inr : (Fin d × Bool) → Sample d))
      (Sum.inr (j, b)) = signedComponentPMF hd p hp (j, b) := by
    rw [PMF.map_apply, tsum_eq_single (j, b)]
    · simp
    · intro x hx; simp [Ne.symm hx]
  simp [h1, h2]

/-- Real mass of `trapdoorDist` on `Sum.inl v`. -/
theorem trapdoorDist_toReal_inl {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) (v : Fin d → Bool) :
    (trapdoorDist w hw hd p hp (Sum.inl v)).toReal = w * (bernoulliProduct p hp v).toReal := by
  rw [trapdoorDist_apply_inl, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.1]

/-- Real mass of `trapdoorDist` on `Sum.inr (j, true)`. -/
theorem trapdoorDist_toReal_inr_true {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) (j : Fin d) :
    (trapdoorDist w hw hd p hp (Sum.inr (j, true))).toReal = (1 - w) / d * p j := by
  rw [trapdoorDist_apply_inr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2),
    signedComponentPMF_toReal_true]
  ring

/-- Real mass of `trapdoorDist` on `Sum.inr (j, false)`. -/
theorem trapdoorDist_toReal_inr_false {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) (j : Fin d) :
    (trapdoorDist w hw hd p hp (Sum.inr (j, false))).toReal = (1 - w) / d * (1 - p j) := by
  rw [trapdoorDist_apply_inr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2),
    signedComponentPMF_toReal_false]
  ring

/-- The trapdoor distribution embedded into `PMF AmbientSample` for `d ≥ 2`. -/
noncomputable def trapdoorDistAmbient (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) : PMF AmbientSample :=
  (trapdoorDist w hw (by omega) p hp).map (embedSample d hd)

/-- Mass of `trapdoorDistAmbient` on an embedded sample equals the mass of `trapdoorDist`. -/
theorem trapdoorDistAmbient_apply_embed (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) (x : Sample d) :
    trapdoorDistAmbient w hw d hd p hp (embedSample d hd x) =
      trapdoorDist w hw (by omega) p hp x := by
  classical
  unfold trapdoorDistAmbient
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro x' hx'
    rw [ite_eq_right ((embedSample_injective d hd).ne hx'.symm)]

/-- `trapdoorDistAmbient` vanishes outside the image of `embedSample d hd`. -/
theorem trapdoorDistAmbient_apply_not_mem_range (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ)
    (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : InUnitCube d p) {y : AmbientSample}
    (hy : y ∉ Set.range (embedSample d hd)) :
    trapdoorDistAmbient w hw d hd p hp y = 0 := by
  classical
  unfold trapdoorDistAmbient
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro x
  rw [ite_eq_right (fun h => hy ⟨x, h.symm⟩)]

/-- `trapdoorDistAmbient` equals `(trapdoorDist ...).map (embedSample d hd)`. -/
theorem trapdoorDistAmbient_eq_map (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d)
    (p : Fin d → ℝ) (hp : InUnitCube d p) :
    trapdoorDistAmbient w hw d hd p hp =
      (trapdoorDist w hw (by omega) p hp).map (embedSample d hd) := by rfl

/-- The fixed-dimension trapdoor class `H_{w, d} = {D_{w, d, p} : p ∈ [0, 1]^d}` on `Sample d`. -/
def trapdoorClass (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d) :
    Set (PMF (Sample d)) :=
  {μ | ∃ (p : Fin d → ℝ) (hp : InUnitCube d p), μ = trapdoorDist w hw (by omega) p hp}

/-- Membership characterization for `trapdoorClass`. -/
theorem mem_trapdoorClass_iff {w : ℝ} {hw : w ∈ Set.Icc (0 : ℝ) 1} {d : ℕ} {hd : 2 ≤ d}
    {μ : PMF (Sample d)} :
    μ ∈ trapdoorClass w hw d hd ↔
      ∃ (p : Fin d → ℝ) (hp : InUnitCube d p), μ = trapdoorDist w hw (by omega) p hp := by
  rfl

/-- The fixed-dimension trapdoor class `H_{w, d}` embedded in `PMF AmbientSample`. -/
def trapdoorClassAmbient (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d) :
    Set (PMF AmbientSample) :=
  {μ | ∃ (p : Fin d → ℝ) (hp : InUnitCube d p), μ = trapdoorDistAmbient w hw d hd p hp}

/-- Membership characterization for `trapdoorClassAmbient`. -/
theorem mem_trapdoorClassAmbient_iff {w : ℝ} {hw : w ∈ Set.Icc (0 : ℝ) 1} {d : ℕ} {hd : 2 ≤ d}
    {μ : PMF AmbientSample} :
    μ ∈ trapdoorClassAmbient w hw d hd ↔
      ∃ (p : Fin d → ℝ) (hp : InUnitCube d p), μ = trapdoorDistAmbient w hw d hd p hp := by
  rfl

/-- The union trapdoor class `H_w = ⋃_{d ≥ 2} H_{w, d}` inside `PMF AmbientSample`. -/
def trapdoorClassUnion (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) : Set (PMF AmbientSample) :=
  ⋃ (d : ℕ) (hd : 2 ≤ d), trapdoorClassAmbient w hw d hd

/-- Membership characterization for `trapdoorClassUnion`. -/
theorem mem_trapdoorClassUnion_iff {w : ℝ} {hw : w ∈ Set.Icc (0 : ℝ) 1} {μ : PMF AmbientSample} :
    μ ∈ trapdoorClassUnion w hw ↔
      ∃ (d : ℕ) (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : InUnitCube d p),
        μ = trapdoorDistAmbient w hw d hd p hp := by
  simp [trapdoorClassUnion, trapdoorClassAmbient]

/-- Equation (1): exact TV-distance decomposition for two distributions
in `H_{w, d}` with the same mixing weight `w` and dimension `d`. -/
theorem tvDistPMF_trapdoorDist {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    {p₁ p₂ : Fin d → ℝ} (hp₁ : InUnitCube d p₁) (hp₂ : InUnitCube d p₂) :
    tvDistPMF (trapdoorDist w hw hd p₁ hp₁) (trapdoorDist w hw hd p₂ hp₂) =
      w * tvDistPMF (bernoulliProduct p₁ hp₁) (bernoulliProduct p₂ hp₂) +
        (1 - w) / (d : ℝ) * l1Dist p₁ p₂ := by
  rw [tvDistPMF_eq_dist, tvDistPMF_eq_dist, Cslib.Probability.PMF.dist_eq,
    Cslib.Probability.PMF.dist_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 :
      ∑ v : Fin d → Bool,
          |(trapdoorDist w hw hd p₁ hp₁ (Sum.inl v)).toReal -
            (trapdoorDist w hw hd p₂ hp₂ (Sum.inl v)).toReal| =
        w * ∑ v : Fin d → Bool,
          |(bernoulliProduct p₁ hp₁ v).toReal - (bernoulliProduct p₂ hp₂ v).toReal| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [trapdoorDist_toReal_inl, trapdoorDist_toReal_inl, ← mul_sub, abs_mul,
      abs_of_nonneg hw.1]
  have h2 :
      ∑ j : Fin d, ∑ b : Bool,
          |(trapdoorDist w hw hd p₁ hp₁ (Sum.inr (j, b))).toReal -
            (trapdoorDist w hw hd p₂ hp₂ (Sum.inr (j, b))).toReal| =
        2 * ((1 - w) / (d : ℝ) * l1Dist p₁ p₂) := by
    have hcoeff : 0 ≤ (1 - w) / (d : ℝ) := div_nonneg (sub_nonneg.mpr hw.2) (Nat.cast_nonneg d)
    unfold l1Dist
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, trapdoorDist_toReal_inr_true, trapdoorDist_toReal_inr_true,
      trapdoorDist_toReal_inr_false, trapdoorDist_toReal_inr_false]
    have ht : |(1 - w) / (d : ℝ) * p₁ j - (1 - w) / (d : ℝ) * p₂ j| =
        (1 - w) / (d : ℝ) * |p₁ j - p₂ j| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hcoeff]
    have hf : |(1 - w) / (d : ℝ) * (1 - p₁ j) - (1 - w) / (d : ℝ) * (1 - p₂ j)| =
        (1 - w) / (d : ℝ) * |p₁ j - p₂ j| := by
      rw [← mul_sub, show (1 - p₁ j) - (1 - p₂ j) = -(p₁ j - p₂ j) by ring,
        abs_mul, abs_neg, abs_of_nonneg hcoeff]
    rw [ht, hf]
    ring
  rw [h1, h2]
  ring

/-- Deterministic parameter extractor `μ ↦ (d / (1 - w)) * μ(Sum.inr (j, true))`, recovering `p`
from `trapdoorDist w hw hd p hp` whenever `w < 1`. -/
noncomputable def extractMean (w : ℝ) (d : ℕ) (μ : PMF (Sample d)) : Fin d → ℝ :=
  fun j => (d : ℝ) / (1 - w) * (μ (Sum.inr (j, true))).toReal

/-- Uniform bound on `extractMean w d μ` for any `μ : PMF (Sample d)` when `w < 1`. -/
theorem l1Dist_extractMean_le {d : ℕ} {w : ℝ} (hw1 : w < 1) {p : Fin d → ℝ} (hp : InUnitCube d p)
    (μ : PMF (Sample d)) :
    l1Dist (extractMean w d μ) p ≤ (d : ℝ) * ((d : ℝ) / (1 - w) + 1) := by
  unfold l1Dist
  calc
    ∑ j : Fin d, |extractMean w d μ j - p j|
        ≤ ∑ _j : Fin d, ((d : ℝ) / (1 - w) + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : 0 ≤ extractMean w d μ j := by
            unfold extractMean
            exact mul_nonneg (div_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hw1.le))
              ENNReal.toReal_nonneg
          have h2 : extractMean w d μ j ≤ (d : ℝ) / (1 - w) := by
            unfold extractMean
            have hle1 : (μ (Sum.inr (j, true))).toReal ≤ 1 := by
              rw [← ENNReal.toReal_one]
              exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ _)
            exact mul_le_of_le_one_right
              (div_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hw1.le)) hle1
          rw [abs_le]
          constructor <;> linarith [(hp j).1, (hp j).2]
    _ = (d : ℝ) * ((d : ℝ) / (1 - w) + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `extractMean` recovers `p` identically from `trapdoorDist w hw hd p hp` when `w < 1`. -/
theorem extractMean_trapdoorDist {d : ℕ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hw1 : w < 1)
    (hd : 0 < d) (p : Fin d → ℝ) (hp : InUnitCube d p) :
    extractMean w d (trapdoorDist w hw hd p hp) = p := by
  funext j
  unfold extractMean
  rw [trapdoorDist_toReal_inr_true]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hw0 : 1 - w ≠ 0 := sub_ne_zero.mpr (ne_of_gt hw1)
  field_simp

/-- Any distribution in `trapdoorClass w hw d hd` has extracted mean in `[0, 1]^d`. -/
theorem extractMean_inUnitCube_of_mem {d : ℕ} {w : ℝ} {hw : w ∈ Set.Icc (0 : ℝ) 1} (hw1 : w < 1)
    {hd : 2 ≤ d} {μ : PMF (Sample d)} (hμ : μ ∈ trapdoorClass w hw d hd) :
    InUnitCube d (extractMean w d μ) := by
  rcases hμ with ⟨p, hp, rfl⟩
  rwa [extractMean_trapdoorDist w hw hw1 (by omega) p hp]

/-- Lower bound on `tvDistPMF` between two trapdoor distributions by their `ℓ₁` parameter gap. -/
theorem l1Dist_le_of_tvDistPMF_trapdoorDist {d : ℕ} {w : ℝ} {hw : w ∈ Set.Icc (0 : ℝ) 1}
    {hd : 0 < d} {p₁ p₂ : Fin d → ℝ}
    (hp₁ : InUnitCube d p₁) (hp₂ : InUnitCube d p₂) :
    (1 - w) / (d : ℝ) * l1Dist p₁ p₂ ≤
      tvDistPMF (trapdoorDist w hw hd p₁ hp₁) (trapdoorDist w hw hd p₂ hp₂) := by
  rw [tvDistPMF_trapdoorDist]
  have h1 : 0 ≤ w * tvDistPMF (bernoulliProduct p₁ hp₁) (bernoulliProduct p₂ hp₂) :=
    mul_nonneg hw.1 (tvDistPMF_nonneg _ _)
  linarith

end Papers.arxiv_2402_00267
