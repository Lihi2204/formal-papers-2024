module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v2),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.CoinTesting
public import Papers.arxiv_2408_06166.Defs
public import Papers.arxiv_2408_06166.ThetaAsymptotics

import Mathlib.MeasureTheory.Function.Floor

/-!
# Consistent Gaussian Hypothesis Tests via Alternating Bin-Parity Reduction

This module formalizes the alternating bin-parity reduction from standard Gaussian samples to
biased `{-1, 1}` sign trials and proves the positive detectability halves of the sparse ternary
and hypercube adversarial testing phase transitions in Gleb Smirnov, *Detecting adversarial attacks
on random samples* (`arXiv:2408.06166v2`).

Partitioning `ℝ` into half-open bins `[k * a - a / 2, k * a + a / 2)` (`k ∈ ℤ`) via the integer
floor `⌊(x + a / 2) / a⌋` assigns to each coordinate `x` a parity sign `binParitySign a x ∈ {-1, 1}`
equal to `1` on even-indexed bins and `-1` on odd-indexed bins. Translating `x` by `±a` shifts the
bin index by `±1` and flips `binParitySign a x` pointwise on all of `ℝ` without boundary
exceptions. Under `N(0, 1)`, countable additivity across bins identifies the expectation of
`binParitySign a` with the alternating Gaussian bin series `thresholdG a`, so `binParitySign a` has
law `biasedSignMeasure ((1 + thresholdG a) / 2)`.

Applying `binParitySign a` coordinatewise on `EuclideanSpace ℝ (Fin n)` maps sparse ternary
perturbations in `sparsePerturbationSet n a s` to partial sign flips `IsPartialCoinFlip s` and maps
hypercube vertex perturbations in `hypercubePerturbationSet n a` to full sign negations. Pulling
back the consistent coin tests from `CoinTesting.lean` yields Borel acceptance regions achieving
asymptotically arbitrarily small Type I and worst-case adaptive Type II error rates whenever
`s = thresholdG a - ε > 0` (fixed `a > 0`) or `a = c / √(ln n)` with `c > π`.

## Main declarations

- `Papers.«arxiv-2408.06166».binParitySign`: alternating bin-parity sign
  `if Even ⌊(x + a / 2) / a⌋ then 1 else -1` (`binParitySign_def`, `measurable_binParitySign`,
  `binParitySign_mem_pair`, `binParitySign_ne_zero`).
- `Papers.«arxiv-2408.06166».binParitySign_add_self`,
  `Papers.«arxiv-2408.06166».binParitySign_sub_self`,
  `Papers.«arxiv-2408.06166».binParitySign_add_of_mem_ternary`: exact pointwise sign-flip laws under
  `±a` and ternary `{-a, 0, a}` shifts.
- `Papers.«arxiv-2408.06166».floor_add_half_div_eq_iff`,
  `Papers.«arxiv-2408.06166».integral_binParitySign_gaussianReal`,
  `Papers.«arxiv-2408.06166».measureReal_binParitySign_eq_one_sub_eq_neg_one`,
  `Papers.«arxiv-2408.06166».hasLaw_binParitySign_gaussianReal`: bin-partition characterization and
  identification of the `N(0, 1)` pushforward law with `biasedSignMeasure ((1 + thresholdG a) / 2)`.
- `Papers.«arxiv-2408.06166».binParityVec`: coordinatewise bin-parity map on
  `EuclideanSpace ℝ (Fin n)` (`binParityVec_def`, `binParityVec_apply`, `measurable_binParityVec`,
  `binParityVec_mem_pair`, `iIndepFun_binParityVec_stdGaussian`,
  `hasLaw_binParityVec_stdGaussian`, `isPartialCoinFlip_binParityVec_add`,
  `binParityVec_add_of_mem_hypercubePerturbationSet`).
- `Papers.«arxiv-2408.06166».exists_borel_test_sparsePerturbationSet`,
  `Papers.«arxiv-2408.06166».exists_test_sparse_of_lt_thresholdG_sub`,
  `Papers.«arxiv-2408.06166».exists_test_sparse_rv_of_lt_thresholdG_sub`: consistent Borel tests
  against sparse ternary attacks below the sparsity threshold `thresholdG a` in
  Minkowski-difference, adaptive Markov-kernel, and universal random-variable forms.
- `Papers.«arxiv-2408.06166».exists_borel_test_hypercubePerturbationSet`,
  `Papers.«arxiv-2408.06166».exists_test_hypercube_of_pi_lt`,
  `Papers.«arxiv-2408.06166».exists_test_hypercube_rv_of_pi_lt`: consistent Borel tests against
  hypercube vertex attacks at scale `c / √(ln n)` for `c > π` in Minkowski-sum, adaptive
  Markov-kernel, and universal random-variable forms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v2`):

- Section 4 (`\label{g_testing}`, lines 443–490) and Equation (`\label{Z_bern}`, lines 461–468):
  `Papers.«arxiv-2408.06166».binParitySign`, `Papers.«arxiv-2408.06166».binParitySign_add_self`,
  `Papers.«arxiv-2408.06166».binParitySign_sub_self`,
  `Papers.«arxiv-2408.06166».binParitySign_add_of_mem_ternary`,
  `Papers.«arxiv-2408.06166».measureReal_binParitySign_eq_one_sub_eq_neg_one`,
  `Papers.«arxiv-2408.06166».hasLaw_binParitySign_gaussianReal`,
  `Papers.«arxiv-2408.06166».binParityVec`,
  `Papers.«arxiv-2408.06166».hasLaw_binParityVec_stdGaussian`,
  `Papers.«arxiv-2408.06166».isPartialCoinFlip_binParityVec_add`,
  `Papers.«arxiv-2408.06166».binParityVec_add_of_mem_hypercubePerturbationSet`.
- Section 1, Proposition 1(1) (`\label{t_main}`, lines 213–223) and Section 4 proof (lines
  492–494): `Papers.«arxiv-2408.06166».exists_borel_test_sparsePerturbationSet`,
  `Papers.«arxiv-2408.06166».exists_test_sparse_of_lt_thresholdG_sub`,
  `Papers.«arxiv-2408.06166».exists_test_sparse_rv_of_lt_thresholdG_sub`.
- Section 1, Proposition 2(1) (`\label{t_cube}`, lines 256–262), Corollary 1(1) (lines 286–291),
  and Section 4 proof (lines 496–513):
  `Papers.«arxiv-2408.06166».exists_borel_test_hypercubePerturbationSet`,
  `Papers.«arxiv-2408.06166».exists_test_hypercube_of_pi_lt`,
  `Papers.«arxiv-2408.06166».exists_test_hypercube_rv_of_pi_lt`.
-/

public section

namespace Papers.arxiv_2408_06166

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory

/-! ### Alternating Bin-Parity Sign Map and `N(0, 1)` Pushforward Law -/

section BinParitySign

/-- Alternating bin-parity sign indicator on `ℝ`, equal to `1` when `⌊(x + a / 2) / a⌋` is even
and `-1` when `⌊(x + a / 2) / a⌋` is odd. -/
noncomputable def binParitySign (a x : ℝ) : ℝ :=
  if Even ⌊(x + a / 2) / a⌋ then 1 else -1

/-- Unfolding identity for `Papers.«arxiv-2408.06166».binParitySign`. -/
theorem binParitySign_def (a x : ℝ) :
    binParitySign a x = if Even ⌊(x + a / 2) / a⌋ then 1 else -1 := by
  rfl

/-- Borel measurability of `Papers.«arxiv-2408.06166».binParitySign a` on `ℝ`. -/
@[fun_prop]
theorem measurable_binParitySign (a : ℝ) : Measurable (binParitySign a) := by
  have hparity : Measurable (fun k : ℤ ↦ if Even k then (1 : ℝ) else -1) :=
    measurable_of_countable _
  have hfloor : Measurable (fun x : ℝ ↦ ⌊(x + a / 2) / a⌋) := by fun_prop
  exact hparity.comp hfloor

/-- Every value of `binParitySign a` belongs to `{-1, 1}`. -/
theorem binParitySign_mem_pair (a x : ℝ) : binParitySign a x ∈ ({-1, 1} : Set ℝ) := by
  rw [binParitySign_def]
  split_ifs <;> simp

/-- `binParitySign a x` is never zero. -/
theorem binParitySign_ne_zero (a x : ℝ) : binParitySign a x ≠ 0 := by
  rw [binParitySign_def]
  split_ifs <;> norm_num

/-- Translating `x` by `+a` (`a ≠ 0`) shifts the bin index by `+1` and negates
`binParitySign a x`. -/
theorem binParitySign_add_self {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    binParitySign a (x + a) = -binParitySign a x := by
  have hshift : (x + a + a / 2) / a = (x + a / 2) / a + 1 := by
    rw [show x + a + a / 2 = (x + a / 2) + a by ring, add_div, div_self ha]
  rw [binParitySign_def, binParitySign_def, hshift, Int.floor_add_one]
  simp only [Int.even_add_one]
  by_cases he : Even ⌊(x + a / 2) / a⌋ <;> simp [he]

/-- Translating `x` by `-a` (`a ≠ 0`) shifts the bin index by `-1` and negates
`binParitySign a x`. -/
theorem binParitySign_sub_self {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    binParitySign a (x - a) = -binParitySign a x := by
  have h := binParitySign_add_self ha (x - a)
  rw [sub_add_cancel] at h
  linarith

/-- For any ternary shift `t ∈ {-a, 0, a}`, `binParitySign a (x + t)` equals `binParitySign a x`
when `t = 0` and `-binParitySign a x` when `t ≠ 0`. -/
theorem binParitySign_add_of_mem_ternary {a t : ℝ} (x : ℝ) (ht : t ∈ ({-a, 0, a} : Set ℝ)) :
    binParitySign a (x + t) = if t = 0 then binParitySign a x else -binParitySign a x := by
  by_cases ht0 : t = 0
  · simp [ht0]
  · have ha : a ≠ 0 := by
      rintro rfl
      simp only [neg_zero, mem_insert_iff, mem_singleton_iff, or_self] at ht
      exact ht0 ht
    rw [ite_eq_right ht0]
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · simpa only [sub_eq_add_neg] using binParitySign_sub_self ha x
    · exact (ht0 rfl).elim
    · exact binParitySign_add_self ha x

/-- For `a > 0`, the shifted integer floor `⌊(x + a / 2) / a⌋` equals `k` if and only if `x` lies
in the half-open bin `[k * a - a / 2, k * a + a / 2)`. -/
theorem floor_add_half_div_eq_iff {a : ℝ} (ha : 0 < a) (x : ℝ) (k : ℤ) :
    ⌊(x + a / 2) / a⌋ = k ↔ x ∈ Set.Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2) := by
  rw [Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha, Set.mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma binParitySign_eq_neg_one_zpow_of_floor_eq {a x : ℝ} {k : ℤ}
    (hk : ⌊(x + a / 2) / a⌋ = k) :
    binParitySign a x = (-1 : ℝ) ^ k := by
  rw [binParitySign_def, hk]
  rcases Int.even_or_odd k with he | ho
  · rw [ite_eq_left he, he.neg_one_zpow]
  · rw [ite_eq_right (Int.not_even_iff_odd.mpr ho), ho.neg_one_zpow]

private lemma integrable_binParitySign (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (binParitySign a) μ := by
  refine Integrable.of_bound (measurable_binParitySign a).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  have hmem := binParitySign_mem_pair a x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hx | hx <;> simp [hx]

/-- Under `N(0, 1)`, the expectation of `binParitySign a` for `a > 0` equals `thresholdG a`. -/
theorem integral_binParitySign_gaussianReal {a : ℝ} (ha : 0 < a) :
    ∫ x, binParitySign a x ∂gaussianReal 0 1 = thresholdG a := by
  let U : ℤ → Set ℝ := fun k ↦ Set.Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2)
  have hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hij (((floor_add_half_div_eq_iff ha x i).mpr hxi).symm.trans
      ((floor_add_half_div_eq_iff ha x j).mpr hxj))
  have hunion : (⋃ k : ℤ, U k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⌊(x + a / 2) / a⌋, (floor_add_half_div_eq_iff ha x _).mp rfl⟩
  have hint := integrable_binParitySign a (gaussianReal 0 1)
  have hsum_int := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj
    (hunion.symm ▸ (integrableOn_univ.mpr hint))
  rw [hunion, Measure.restrict_univ] at hsum_int
  have hterm : ∀ k : ℤ,
      (∫ x in U k, binParitySign a x ∂gaussianReal 0 1) =
        (-1 : ℝ) ^ k * (gaussianReal 0 1).real (U k) := fun k ↦ by
    have hcongr :
        (∫ x in U k, binParitySign a x ∂gaussianReal 0 1) =
          ∫ _ in U k, (-1 : ℝ) ^ k ∂gaussianReal 0 1 :=
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦
        binParitySign_eq_neg_one_zpow_of_floor_eq ((floor_add_half_div_eq_iff ha x k).mpr hx)
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  exact (hsum_int.congr_fun fun k ↦ (hterm k).symm).unique (hasSum_bin_prob_thresholdG ha)

/-- Under `N(0, 1)` for `a > 0`, the difference between the probabilities that `binParitySign a`
equals `1` and `-1` is `thresholdG a`. -/
theorem measureReal_binParitySign_eq_one_sub_eq_neg_one {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).real {x | binParitySign a x = 1} -
      (gaussianReal 0 1).real {x | binParitySign a x = -1} = thresholdG a := by
  let S₁ : Set ℝ := {x | binParitySign a x = 1}
  let S₂ : Set ℝ := {x | binParitySign a x = -1}
  have hS₁ : MeasurableSet S₁ := (measurable_binParitySign a) (measurableSet_singleton 1)
  have hS₂ : MeasurableSet S₂ := (measurable_binParitySign a) (measurableSet_singleton (-1))
  have hdecomp :
      binParitySign a = fun x ↦ S₁.indicator (fun _ ↦ (1 : ℝ)) x -
        S₂.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    have hmem := binParitySign_mem_pair a x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hx | hx
    · have hx1 : x ∉ S₁ := by simp only [S₁, Set.mem_ofPred_eq, hx]; norm_num
      have hx2 : x ∈ S₂ := by simp only [S₂, Set.mem_ofPred_eq, hx]
      simp [hx, hx1, hx2]
    · have hx1 : x ∈ S₁ := by simp only [S₁, Set.mem_ofPred_eq, hx]
      have hx2 : x ∉ S₂ := by simp only [S₂, Set.mem_ofPred_eq, hx]; norm_num
      simp [hx, hx1, hx2]
  have hi₁ : Integrable (S₁.indicator fun _ ↦ (1 : ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator hS₁
  have hi₂ : Integrable (S₂.indicator fun _ ↦ (1 : ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator hS₂
  have hint_eq :
      ∫ x, binParitySign a x ∂gaussianReal 0 1 =
        (gaussianReal 0 1).real S₁ - (gaussianReal 0 1).real S₂ := by
    rw [hdecomp, integral_sub hi₁ hi₂, integral_indicator_const _ hS₁,
      integral_indicator_const _ hS₂, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  linarith [integral_binParitySign_gaussianReal ha]

/-- For `a > 0`, `binParitySign a` under `gaussianReal 0 1` has law
`biasedSignMeasure ((1 + thresholdG a) / 2)`. -/
theorem hasLaw_binParitySign_gaussianReal {a : ℝ} (ha : 0 < a) :
    HasLaw (binParitySign a) (biasedSignMeasure ((1 + thresholdG a) / 2)) (gaussianReal 0 1) := by
  refine hasLaw_biasedSignMeasure_of_measureReal_sub (measurable_binParitySign a).aemeasurable
    (ae_of_all _ (binParitySign_mem_pair a)) ?_
  rw [measureReal_binParitySign_eq_one_sub_eq_neg_one ha]
  ring

end BinParitySign

/-! ### Vectorized Bin-Parity Reduction on `EuclideanSpace ℝ (Fin n)` -/

section BinParityVec

/-- Coordinatewise bin-parity sign vector `(binParitySign a (x 0), …, binParitySign a (x (n - 1)))`
associated to `x ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def binParityVec {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ binParitySign a (x i)

/-- Unfolding identity for `Papers.«arxiv-2408.06166».binParityVec`. -/
theorem binParityVec_def {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    binParityVec a x = fun i ↦ binParitySign a (x i) := by
  rfl

@[simp, grind =]
theorem binParityVec_apply {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    binParityVec a x i = binParitySign a (x i) := by
  rfl

/-- Borel measurability of `Papers.«arxiv-2408.06166».binParityVec a` on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem measurable_binParityVec {n : ℕ} (a : ℝ) :
    Measurable (binParityVec (n := n) a) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_binParitySign a).comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))

/-- Every coordinate of `binParityVec a x` belongs to `{-1, 1}`. -/
theorem binParityVec_mem_pair {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    binParityVec a x i ∈ ({-1, 1} : Set ℝ) :=
  binParitySign_mem_pair a (x i)

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin n))`, the coordinates of `binParityVec a` are
mutually independent. -/
theorem iIndepFun_binParityVec_stdGaussian (a : ℝ) (n : ℕ) :
    iIndepFun (fun (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) ↦ binParityVec a x i)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (iIndepFun_eval_stdGaussian n).comp (fun _ ↦ binParitySign a)
    (fun _ ↦ measurable_binParitySign a)

/-- For `a > 0`, `binParityVec a` pushes `stdGaussian (EuclideanSpace ℝ (Fin n))` forward to the
product of `n` independent `biasedSignMeasure ((1 + thresholdG a) / 2)` distributions. -/
theorem hasLaw_binParityVec_stdGaussian {a : ℝ} (ha : 0 < a) (n : ℕ) :
    HasLaw (binParityVec (n := n) a)
      (Measure.pi fun _ : Fin n ↦ biasedSignMeasure ((1 + thresholdG a) / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (iIndepFun_binParityVec_stdGaussian a n).hasLaw_pi fun i ↦
    (hasLaw_binParitySign_gaussianReal ha).fun_comp (hasLaw_eval_stdGaussian i)

/-- Adding a sparse ternary perturbation `θ ∈ sparsePerturbationSet n a s` (`n > 0`) induces a
partial sign flip `IsPartialCoinFlip s` on `binParityVec a x`. -/
theorem isPartialCoinFlip_binParityVec_add {n : ℕ} (hn : 0 < n) {a s : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ sparsePerturbationSet n a s) :
    IsPartialCoinFlip s (binParityVec a x) (binParityVec a (x + θ)) := by
  obtain ⟨hmem, hsr⟩ := mem_sparsePerturbationSet_iff.mp hθ
  have hcoord : ∀ i : Fin n,
      binParityVec a (x + θ) i =
        if θ i = 0 then binParityVec a x i else -binParityVec a x i := fun i ↦ by
    simpa only [binParityVec_apply, PiLp.add_apply] using
      binParitySign_add_of_mem_ternary (x i) (hmem i)
  rw [isPartialCoinFlip_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hcoord i]
    by_cases hi : θ i = 0 <;> simp [hi]
  · have hfilter :
        (Finset.univ.filter fun i : Fin n ↦ binParityVec a (x + θ) i = binParityVec a x i) =
          Finset.univ.filter fun i : Fin n ↦ θ i = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcoord i]
      by_cases hi : θ i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, iff_false]
        intro heq
        exact binParitySign_ne_zero a (x i) (by rw [binParityVec_apply] at heq; linarith)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [sparsityRatio_def, div_lt_iff₀ hn_pos] at hsr
    rwa [hfilter]

/-- Adding a hypercube vertex perturbation `θ ∈ hypercubePerturbationSet n a` (`a ≠ 0`) negates
every coordinate of `binParityVec a x`. -/
theorem binParityVec_add_of_mem_hypercubePerturbationSet {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ hypercubePerturbationSet n a) :
    binParityVec a (x + θ) = -binParityVec a x := by
  ext i
  have hi := mem_hypercubePerturbationSet_iff.mp hθ i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  simp only [binParityVec_apply, PiLp.add_apply, Pi.neg_apply]
  rcases hi with hneg | hpos
  · rw [hneg, ← sub_eq_add_neg]
    exact binParitySign_sub_self ha (x i)
  · rw [hpos]
    exact binParitySign_add_self ha (x i)

end BinParityVec

/-! ### Consistent Hypothesis Tests for Sparse Ternary and Hypercube Attacks -/

section ConsistentGaussianTests

private lemma measureReal_le_of_subset_preimage
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    {f : X → Y} (hf : HasLaw f ν μ) {A : Set X} {B : Set Y} (hsub : A ⊆ f ⁻¹' B) :
    μ.real A ≤ ν.real B := by
  have hν : IsProbabilityMeasure ν := hf.isProbabilityMeasure_iff.mp inferInstance
  rw [Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top ν B) ?_
  rw [MeasureTheory.measure_eq_iInf (μ := ν) B]
  refine le_iInf₂ fun t hBt ↦ le_iInf fun ht ↦ ?_
  calc
    μ A ≤ μ (f ⁻¹' t) := measure_mono (hsub.trans (Set.preimage_mono hBt))
    _ = ν t := hf.measure_eq ht

/-- Minkowski-difference formulation of consistent sparse ternary Gaussian testing: for `a > 0`,
`ε > 0`, `0 < thresholdG a - ε`, and `α > 0`, there exist Borel acceptance regions
`Ω n ⊆ EuclideanSpace ℝ (Fin n)` such that for all sufficiently large `n`, both `(Ω n)ᶜ` and
`Ω n - sparsePerturbationSet n a (thresholdG a - ε)` have standard Gaussian measure at most
`α`. -/
theorem exists_borel_test_sparsePerturbationSet
    {a ε α : ℝ} (ha : 0 < a) (hε : 0 < ε) (hgap : 0 < thresholdG a - ε) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Ω n)ᶜ ≤ α ∧
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          (Ω n - sparsePerturbationSet n a (thresholdG a - ε)) ≤ α := by
  let p : ℝ := (1 + thresholdG a) / 2
  have hp1 : p ≤ 1 := by
    have hlt := thresholdG_lt_one ha
    dsimp only [p]
    linarith
  have h2p : 2 * p - 1 = thresholdG a := by
    dsimp only [p]
    ring
  obtain ⟨Ωc, hΩc_meas, hΩc_ev⟩ :=
    exists_coin_test_of_partial_flip hp1 hε (h2p.symm ▸ hgap) hα
  refine ⟨fun n ↦ binParityVec a ⁻¹' Ωc n,
    fun n ↦ (measurable_binParityVec a) (hΩc_meas n), ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0, hΩc_ev] with n hn ⟨hfa, hfn⟩
  have hlaw := hasLaw_binParityVec_stdGaussian ha n
  refine ⟨?_, ?_⟩
  · exact (measureReal_le_of_subset_preimage hlaw Set.preimage_compl.subset).trans hfa
  · refine (measureReal_le_of_subset_preimage hlaw fun x hx ↦ ?_).trans hfn
    obtain ⟨θ, hθ, hxθ⟩ := mem_sub_iff_exists_add_mem.mp hx
    refine ⟨binParityVec_mem_pair a x, binParityVec a (x + θ), ?_, hxθ⟩
    rw [h2p]
    exact isPartialCoinFlip_binParityVec_add hn x hθ

/-- Adaptive Markov-kernel formulation of consistent sparse ternary Gaussian testing: when `a > 0`,
`ε > 0`, and `0 < thresholdG a - ε`, for every `α > 0` there exist Borel acceptance regions `Ω n`
such that eventually in `n`, the false alarm rate is at most `α` and the false negative rate against
every Markov attack kernel supported on `sparsePerturbationSet n a (thresholdG a - ε)` is at most
`α`. -/
theorem exists_test_sparse_of_lt_thresholdG_sub
    {a ε α : ℝ} (ha : 0 < a) (hε : 0 < ε) (hgap : 0 < thresholdG a - ε) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Ω n) ≤ α ∧
        ∀ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          IsMarkovKernel κ →
          (∀ x, κ x {x' | x' - x ∈ sparsePerturbationSet n a (thresholdG a - ε)} = 1) →
          falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ (Ω n) ≤ α := by
  obtain ⟨Ω, hΩ_meas, hΩ_ev⟩ := exists_borel_test_sparsePerturbationSet ha hε hgap hα
  refine ⟨Ω, hΩ_meas, ?_⟩
  filter_upwards [hΩ_ev] with n ⟨hfa, hsub⟩
  refine ⟨by rwa [falseAlarmRate_def], fun κ hκ hsupp ↦ ?_⟩
  have : IsMarkovKernel κ := hκ
  exact (falseNegativeRate_le_measureReal_sub
    (measurableSet_sparsePerturbationSet n a (thresholdG a - ε)) (hΩ_meas n) hsupp).trans hsub

/-- Universal random-variable formulation of consistent sparse ternary Gaussian testing: for
`a > 0`, `ε > 0`, `0 < thresholdG a - ε`, and `α > 0`, there exist Borel acceptance regions `Ω n`
(uniform across all probability spaces and adaptive perturbations) achieving false alarm and false
negative probabilities at most `α` for all sufficiently large `n`. -/
theorem exists_test_sparse_rv_of_lt_thresholdG_sub.{u}
    {a ε α : ℝ} (ha : 0 < a) (hε : 0 < ε) (hgap : 0 < thresholdG a - ε) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ {W : Type u} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
          {X θ : W → EuclideanSpace ℝ (Fin n)},
          HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P →
          (∀ᵐ ω ∂P, θ ω ∈ sparsePerturbationSet n a (thresholdG a - ε)) →
          P.real {ω | X ω ∉ Ω n} ≤ α ∧ P.real {ω | X ω + θ ω ∈ Ω n} ≤ α := by
  obtain ⟨Ω, hΩ_meas, hΩ_ev⟩ := exists_borel_test_sparsePerturbationSet ha hε hgap hα
  refine ⟨Ω, hΩ_meas, ?_⟩
  filter_upwards [hΩ_ev] with n ⟨hfa, hsub⟩ W _ P _ X θ hX hθ
  refine ⟨?_, (measureReal_add_mem_le_measureReal_sub hX hθ).trans hsub⟩
  rw [hX.measureReal_eq (p := fun x ↦ x ∉ Ω n) (hΩ_meas n).compl]
  exact hfa

private lemma div_sqrt_log_pos_of_two_le {c : ℝ} (hc0 : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    0 < c / Real.sqrt (Real.log n) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  exact div_pos hc0 (Real.sqrt_pos.mpr (Real.log_pos (by linarith)))

/-- Geometric Minkowski-sum formulation of consistent hypercube Gaussian testing: for `c > π` and
`α > 0`, there exist Borel acceptance regions `Ω n ⊆ EuclideanSpace ℝ (Fin n)` such that for all
sufficiently large `n`, both `(Ω n)ᶜ` and
`Ω n + hypercubePerturbationSet n (c / √(ln n))` have standard Gaussian measure at most `α`. -/
theorem exists_borel_test_hypercubePerturbationSet
    {c α : ℝ} (hc : Real.pi < c) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Ω n)ᶜ ≤ α ∧
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          (Ω n + hypercubePerturbationSet n (c / Real.sqrt (Real.log n))) ≤ α := by
  have hc0 : 0 < c := Real.pi_pos.trans hc
  let aSeq : ℕ → ℝ := fun n ↦ c / Real.sqrt (Real.log n)
  let p : ℕ → ℝ := fun n ↦ if 2 ≤ n then (1 + thresholdG (aSeq n)) / 2 else 1 / 2
  have hp0 : ∀ n, 0 ≤ p n := fun n ↦ by
    dsimp only [p]
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn]
      linarith [thresholdG_pos (div_sqrt_log_pos_of_two_le hc0 hn)]
    · rw [ite_eq_right hn]
      norm_num
  have hp1 : ∀ n, p n ≤ 1 := fun n ↦ by
    dsimp only [p]
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn]
      linarith [thresholdG_lt_one (div_sqrt_log_pos_of_two_le hc0 hn)]
    · rw [ite_eq_right hn]
      norm_num
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * p n - 1)) Filter.atTop Filter.atTop := by
    refine (tendsto_sqrt_mul_thresholdG_div_sqrt_log_atTop hc).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp only [p, aSeq, ite_eq_left hn]
    ring
  obtain ⟨Ωc, hΩc_meas, hΩc_ev⟩ := exists_coin_test_of_full_flip hp0 hp1 htend hα
  refine ⟨fun n ↦ binParityVec (aSeq n) ⁻¹' Ωc n,
    fun n ↦ (measurable_binParityVec (aSeq n)) (hΩc_meas n), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hΩc_ev] with n hn ⟨hfa, hfn⟩
  have ha_pos : 0 < aSeq n := div_sqrt_log_pos_of_two_le hc0 hn
  have hlaw :
      HasLaw (binParityVec (n := n) (aSeq n))
        (Measure.pi fun _ : Fin n ↦ biasedSignMeasure (p n))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa only [p, ite_eq_left hn] using hasLaw_binParityVec_stdGaussian ha_pos n
  refine ⟨?_, ?_⟩
  · exact (measureReal_le_of_subset_preimage hlaw Set.preimage_compl.subset).trans hfa
  · rw [add_hypercubePerturbationSet_eq_sub]
    refine (measureReal_le_of_subset_preimage hlaw fun x hx ↦ ?_).trans hfn
    obtain ⟨θ, hθ, hxθ⟩ := mem_sub_iff_exists_add_mem.mp hx
    change binParityVec (aSeq n) (x + θ) ∈ Ωc n at hxθ
    rw [binParityVec_add_of_mem_hypercubePerturbationSet ha_pos.ne' x hθ] at hxθ
    exact hxθ

/-- Adaptive Markov-kernel formulation of consistent hypercube Gaussian testing: for `c > π` and
`α > 0`, there exist Borel acceptance regions `Ω n` such that eventually in `n`, the false alarm
rate is at most `α` and the false negative rate against every Markov attack kernel supported on
`hypercubePerturbationSet n (c / √(ln n))` is at most `α`. -/
theorem exists_test_hypercube_of_pi_lt
    {c α : ℝ} (hc : Real.pi < c) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Ω n) ≤ α ∧
        ∀ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          IsMarkovKernel κ →
          (∀ x,
            κ x {x' | x' - x ∈ hypercubePerturbationSet n (c / Real.sqrt (Real.log n))} = 1) →
          falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ (Ω n) ≤ α := by
  obtain ⟨Ω, hΩ_meas, hΩ_ev⟩ := exists_borel_test_hypercubePerturbationSet hc hα
  refine ⟨Ω, hΩ_meas, ?_⟩
  filter_upwards [hΩ_ev] with n ⟨hfa, hadd⟩
  rw [add_hypercubePerturbationSet_eq_sub] at hadd
  refine ⟨by rwa [falseAlarmRate_def], fun κ hκ hsupp ↦ ?_⟩
  have : IsMarkovKernel κ := hκ
  exact (falseNegativeRate_le_measureReal_sub
    (measurableSet_hypercubePerturbationSet n (c / Real.sqrt (Real.log n)))
    (hΩ_meas n) hsupp).trans hadd

/-- Universal random-variable formulation of consistent hypercube Gaussian testing: for `c > π`
and `α > 0`, there exist Borel acceptance regions `Ω n` (uniform across all probability spaces and
adaptive perturbations) achieving false alarm and false negative probabilities at most `α` against
`hypercubePerturbationSet n (c / √(ln n))` for all sufficiently large `n`. -/
theorem exists_test_hypercube_rv_of_pi_lt.{u}
    {c α : ℝ} (hc : Real.pi < c) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ {W : Type u} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
          {X θ : W → EuclideanSpace ℝ (Fin n)},
          HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P →
          (∀ᵐ ω ∂P, θ ω ∈ hypercubePerturbationSet n (c / Real.sqrt (Real.log n))) →
          P.real {ω | X ω ∉ Ω n} ≤ α ∧ P.real {ω | X ω + θ ω ∈ Ω n} ≤ α := by
  obtain ⟨Ω, hΩ_meas, hΩ_ev⟩ := exists_borel_test_hypercubePerturbationSet hc hα
  refine ⟨Ω, hΩ_meas, ?_⟩
  filter_upwards [hΩ_ev] with n ⟨hfa, hadd⟩ W _ P _ X θ hX hθ
  rw [add_hypercubePerturbationSet_eq_sub] at hadd
  refine ⟨?_, (measureReal_add_mem_le_measureReal_sub hX hθ).trans hadd⟩
  rw [hX.measureReal_eq (p := fun x ↦ x ∉ Ω n) (hΩ_meas n).compl]
  exact hfa

end ConsistentGaussianTests

end Papers.arxiv_2408_06166

end
