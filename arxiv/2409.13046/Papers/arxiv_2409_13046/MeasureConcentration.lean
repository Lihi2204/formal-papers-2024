module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Bar, Vladimir Pozdnyakov, "High
   Dimensional Space Oddity", arXiv:2409.13046 (v1), https://arxiv.org/abs/2409.13046. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2409_13046.Defs
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Concentration.TalagrandConvex
import PaperLib.Probability.Concentration.TalagrandDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Hypercube Latitudes, Talagrand Concentration, and Gaussian Shell Concentration

This module formalizes the discrete hypercube concentration results and the continuous standard
multivariate Gaussian shell concentration results of Bar and Pozdnyakov, *High Dimensional Space
Oddity* (`arXiv:2409.13046v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_13046.instIsProbabilityMeasureUniformCubeMeasure`,
  `Papers.arxiv_2409_13046.uniformCubeMeasure_real_singleton`,
  `Papers.arxiv_2409_13046.ncard_cubeLatitude`,
  `Papers.arxiv_2409_13046.mem_cubeLatitude_equator_iff_inner_eq_zero`: uniform $2^{-n}$
  hypercube measure, latitude geometry and $\binom{n}{k}$ counting, and even-$n$ equator.
* `Papers.arxiv_2409_13046.hasLaw_cubeDisagreementCount`,
  `Papers.arxiv_2409_13046.tendsto_uniformCubeMeasure_inner_slab`,
  `Papers.arxiv_2409_13046.tendsto_uniformCubeMeasure_outside_polar_caps`,
  `Papers.arxiv_2409_13046.tendstoInDistribution_cubeDisagreementCount`: binomial $(n, 1/2)$
  law, moments, Bernoulli's law of large numbers (slab and opposite-cap forms), and
  De Moivre–Laplace CLT.
* `Papers.arxiv_2409_13046.talagrand_hammingDist_tail_le`,
  `Papers.arxiv_2409_13046.talagrand_central_slab_tail_le`: Talagrand convex-distance
  concentration on $\{-1, 1\}^n$ and non-asymptotic central-slab tail bounds.
* `Papers.arxiv_2409_13046.hasLaw_norm_sq_stdGaussian`,
  `Papers.arxiv_2409_13046.tendstoInDistribution_stdGaussian_norm_sub_sqrt`,
  `Papers.arxiv_2409_13046.tendsto_stdGaussian_norm_div_sqrt_concentration`: $\chi^2_n$ law,
  asymptotic normality, and Gaussian concentration near $S^{n-1}(\sqrt{n})$.

## Source correspondence

* `SpaceOddity.tex` lines 420–471 (Section 6): uniform distribution on $\{-1, 1\}^n$, latitudes
  $L_k$, equator orthogonality, binomial $(n, 1/2)$ law, Bernoulli LLN, opposite polar caps,
  De Moivre–Laplace CLT, and Talagrand slab concentration.
* `SpaceOddity.tex` lines 512–520 (Section 7): Gaussian concentration near $S^{n-1}(\sqrt{n})$.

## Formalization Notes

* In `SpaceOddity.tex` lines 515–516 (`arXiv:2409.13046v1`), a parenthetical states that a
  univariate standard normal variable $x$ has "expected length $1$" while writing
  $|x_i|=\sqrt{x_i^2}$; in fact $\mathbb{E}[x_i^2] = 1$ whereas
  $\mathbb{E}[|x_i|] = \sqrt{2/\pi}$; see `Papers/arxiv_2409_13046/README.md`.
-/

public section

namespace Papers.arxiv_2409_13046

open Filter MeasureTheory ProbabilityTheory
open scoped Real InnerProductSpace ENNReal NNReal Topology unitInterval

/-! ### Uniform Measure on the Hypercube, Latitudes, and the Equator -/

/-- The uniform measure on $\{-1, 1\}^n$ is a probability measure on
`EuclideanSpace ℝ (Fin n)`. -/
instance instIsProbabilityMeasureUniformCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure n) := by
  refine ⟨?_⟩
  rw [uniformCubeMeasure_def,
    Measure.map_apply (measurable_euclideanOfCoords n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma measurableEmbedding_euclideanOfCoords (n : ℕ) :
    MeasurableEmbedding (euclideanOfCoords : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  rw [euclideanOfCoords_def]
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding

private lemma uniformCubeMeasure_apply (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    uniformCubeMeasure n S =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
        (euclideanOfCoords ⁻¹' S) := by
  rw [uniformCubeMeasure_def]
  exact (measurableEmbedding_euclideanOfCoords n).map_apply _ _

private lemma cubeVertices_eq_image_finset (n : ℕ) : cubeVertices n = euclideanOfCoords ''
    ((Fintype.piFinset fun _ : Fin n ↦ ({1, -1} : Finset ℝ)) : Set (Fin n → ℝ)) := by
  classical
  ext v
  refine ⟨fun hv ↦ ⟨fun i ↦ v i, by simp [mem_cubeVertices_iff.mp hv], ?_⟩, ?_⟩
  · ext i
    simp
  rintro ⟨x, hx, rfl⟩
  exact mem_cubeVertices_iff.mpr fun i ↦ by simpa using Fintype.mem_piFinset.mp hx i

/-- Every vertex $v \in \{-1, 1\}^n$ has mass $2^{-n}$ under `uniformCubeMeasure n`. -/
theorem uniformCubeMeasure_singleton {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : uniformCubeMeasure n {v} = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [uniformCubeMeasure_apply]
  have hpre : euclideanOfCoords ⁻¹' ({v} : Set (EuclideanSpace ℝ (Fin n))) =
      Set.univ.pi (fun i : Fin n ↦ {v i}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun hx i ↦ by rw [← hx, euclideanOfCoords_apply], fun hx ↦ ?_⟩
    ext i
    rw [euclideanOfCoords_apply, hx i]
  have hrad (i : Fin n) : TauCeti.Probability.rademacherMeasure {v i} = (1 / 2 : ℝ≥0∞) := by
    rw [TauCeti.Probability.rademacherMeasure_singleton]
    rcases mem_cubeVertices_iff.mp hv i with h | h
    · simp [h]
    · simp [h]
  rw [hpre, Measure.pi_pi]
  simp_rw [hrad, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, ENNReal.inv_pow]

/-- Real singleton mass $1 / 2^n$ for each vertex $v \in \{-1, 1\}^n$. -/
theorem uniformCubeMeasure_real_singleton {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : (uniformCubeMeasure n).real {v} = 1 / (2 : ℝ) ^ n := by
  rw [Measure.real, uniformCubeMeasure_singleton hv, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, one_div]

/-- Exponential $2^{-n}$ form of the singleton probability of a cube vertex. -/
theorem uniformCubeMeasure_real_singleton_zpow {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : (uniformCubeMeasure n).real {v} = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [uniformCubeMeasure_real_singleton hv, zpow_neg, zpow_natCast, one_div]

/-- The uniform hypercube measure puts full mass `1` on `cubeVertices n`. -/
theorem uniformCubeMeasure_cubeVertices (n : ℕ) : uniformCubeMeasure n (cubeVertices n) = 1 := by
  rw [uniformCubeMeasure_apply]
  have hpre : euclideanOfCoords ⁻¹' cubeVertices n =
      Set.univ.pi (fun _ : Fin n ↦ ({1, -1} : Set ℝ)) := by
    ext x
    simp [mem_cubeVertices_iff]
  have hpair : TauCeti.Probability.rademacherMeasure ({1, -1} : Set ℝ) = 1 := by
    rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (by simp), Measure.dirac_apply_of_mem (by simp)]
    simpa using ENNReal.add_halves 1
  rw [hpre, Measure.pi_pi]
  simp [hpair]

/-- The set `cubeVertices n` is finite. -/
theorem finite_cubeVertices (n : ℕ) : (cubeVertices n).Finite := by
  classical
  rw [cubeVertices_eq_image_finset]
  exact (Finset.finite_toSet _).image _

private lemma ae_mem_cubeVertices (n : ℕ) : ∀ᵐ x ∂(uniformCubeMeasure n), x ∈ cubeVertices n :=
  mem_ae_iff.mpr <| (prob_compl_eq_zero_iff (finite_cubeVertices n).measurableSet).mpr
    (uniformCubeMeasure_cubeVertices n)

/-- The cube $[-1, 1]^n$ has exactly $2^n$ vertices. -/
theorem ncard_cubeVertices (n : ℕ) : (cubeVertices n).ncard = 2 ^ n := by
  classical
  rw [cubeVertices_eq_image_finset,
    Set.ncard_image_of_injective _ (measurableEmbedding_euclideanOfCoords n).injective,
    Set.ncard_coe_finset, Fintype.card_piFinset_const,
    Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)]

/-- Every vertex of $\{-1, 1\}^n$ has squared Euclidean norm equal to $n$. -/
theorem norm_sq_of_mem_cubeVertices {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cubeVertices n) : ‖x‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have h1 (i : Fin n) : (x i) ^ 2 = (1 : ℝ) := by
    rcases mem_cubeVertices_iff.mp hx i with h | h
    · simp [h]
    · simp [h]
  simp_rw [Real.norm_eq_abs, sq_abs, h1]
  simp

/-- Every vertex of $\{-1, 1\}^n$ lies on the circumscribing hypersphere $S^{n-1}(\sqrt{n})$. -/
theorem mem_circumscribingSphere_of_mem_cubeVertices {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cubeVertices n) : x ∈ circumscribingSphere n := by
  rw [mem_circumscribingSphere_iff, ← Real.sqrt_sq (norm_nonneg x),
    norm_sq_of_mem_cubeVertices hx]

/-- The vertex set $\{-1, 1\}^n$ is contained in $S^{n-1}(\sqrt{n})$. -/
theorem cubeVertices_subset_circumscribingSphere (n : ℕ) :
    cubeVertices n ⊆ circumscribingSphere n :=
  fun _ hx ↦ mem_circumscribingSphere_of_mem_cubeVertices hx

private lemma cubeDisagreementCount_eq_card_filter {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) :
    cubeDisagreementCount p x = (Finset.univ.filter (fun i : Fin n ↦ x i ≠ p i)).card := by
  classical
  rw [cubeDisagreementCount_def]
  have hset : {i : Fin n | x i ≠ p i} =
      ((Finset.univ.filter (fun i : Fin n ↦ x i ≠ p i)) : Set (Fin n)) := by
    ext i
    simp
  rw [hset, Set.ncard_coe_finset]

private lemma cast_cubeDisagreementCount_eq_sum {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) :
    (cubeDisagreementCount p x : ℝ) = ∑ i : Fin n, (if x i ≠ p i then (1 : ℝ) else 0) := by
  classical
  rw [cubeDisagreementCount_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  simp

/-- For $p, x \in \{-1, 1\}^n$, $\langle p, x \rangle = n - 2 K(p, x)$. -/
theorem inner_eq_sub_two_mul_cubeDisagreementCount {n : ℕ}
    {p x : EuclideanSpace ℝ (Fin n)} (hp : p ∈ cubeVertices n) (hx : x ∈ cubeVertices n) :
    ⟪p, x⟫_ℝ = (n : ℝ) - 2 * (cubeDisagreementCount p x : ℝ) := by
  classical
  rw [PiLp.inner_apply, cast_cubeDisagreementCount_eq_sum, Finset.mul_sum]
  have hn : (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
  rw [hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases mem_cubeVertices_iff.mp hp i with hpi | hpi
  · rcases mem_cubeVertices_iff.mp hx i with hxi | hxi
    · simp [hpi, hxi]
    · simp only [hpi, hxi]
      norm_num
  · rcases mem_cubeVertices_iff.mp hx i with hxi | hxi
    · simp only [hpi, hxi]
      norm_num
    · simp [hpi, hxi]

/-- For $p, x \in \{-1, 1\}^n$, $\|x - p\|^2$ equals four times the disagreement count. -/
theorem norm_sub_sq_eq_four_mul_cubeDisagreementCount {n : ℕ}
    {p x : EuclideanSpace ℝ (Fin n)} (hp : p ∈ cubeVertices n) (hx : x ∈ cubeVertices n) :
    ‖x - p‖ ^ 2 = 4 * (cubeDisagreementCount p x : ℝ) := by
  rw [norm_sub_sq_real, norm_sq_of_mem_cubeVertices hx, norm_sq_of_mem_cubeVertices hp,
    real_inner_comm, inner_eq_sub_two_mul_cubeDisagreementCount hp hx]
  ring

/-- Relative to $p \in \{-1, 1\}^n$, $x \in L_k$ iff $x \in \{-1, 1\}^n$ and $K(p, x) = k$. -/
theorem mem_cubeLatitude_iff_disagreement {n : ℕ} {p x : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) {k : ℕ} :
    x ∈ cubeLatitude p k ↔ x ∈ cubeVertices n ∧ cubeDisagreementCount p x = k := by
  rw [mem_cubeLatitude_iff]
  refine ⟨fun ⟨hx, hnorm⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hk⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [norm_sub_sq_eq_four_mul_cubeDisagreementCount hp hx] at hnorm
    exact Nat.cast_injective (by linarith : (cubeDisagreementCount p x : ℝ) = (k : ℝ))
  · rw [norm_sub_sq_eq_four_mul_cubeDisagreementCount hp hx, hk]

private noncomputable def flipCoords {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  euclideanOfCoords (fun i ↦ if i ∈ S then -(p i) else p i)

private lemma flipCoords_disagreement_filter {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) (S : Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n ↦ flipCoords p S i ≠ p i) = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipCoords, euclideanOfCoords_apply]
  have hp_ne : -(p i) ≠ p i := by
    rcases mem_cubeVertices_iff.mp hp i with h | h
    · linarith
    · linarith
  by_cases hi : i ∈ S
  · simp [hi, hp_ne]
  · simp [hi]

/-- For any pole $p \in \{-1, 1\}^n$ and $k \in \mathbb{N}$, $|L_k| = \binom{n}{k}$. -/
theorem ncard_cubeLatitude {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) (k : ℕ) : (cubeLatitude p k).ncard = n.choose k := by
  classical
  have hinj : Function.Injective (flipCoords p) := fun S T hST ↦ by
    rw [← flipCoords_disagreement_filter hp S, ← flipCoords_disagreement_filter hp T, hST]
  have himg : cubeLatitude p k = flipCoords p ''
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext x
    rw [mem_cubeLatitude_iff_disagreement hp]
    refine ⟨fun ⟨hx, hk⟩ ↦ ⟨Finset.univ.filter (fun i : Fin n ↦ x i ≠ p i),
        by simp [← cubeDisagreementCount_eq_card_filter, hk], ?_⟩, ?_⟩
    · ext i
      simp only [flipCoords, euclideanOfCoords_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hne
      · rcases mem_cubeVertices_iff.mp hp i with hpi | hpi
        · rcases mem_cubeVertices_iff.mp hx i with hxi | hxi
          · exact absurd (hxi.trans hpi.symm) hne
          · rw [hpi, hxi]
        · rcases mem_cubeVertices_iff.mp hx i with hxi | hxi
          · rw [hpi, hxi]
            norm_num
          · exact absurd (hxi.trans hpi.symm) hne
      · push Not at hne
        exact hne.symm
    · rintro ⟨S, hS, rfl⟩
      refine ⟨mem_cubeVertices_iff.mpr fun i ↦ ?_, ?_⟩
      · simp only [flipCoords, euclideanOfCoords_apply]
        rcases mem_cubeVertices_iff.mp hp i with h | h
        · split_ifs
          · simp [h]
          · simp [h]
        · split_ifs
          · simp [h]
          · simp [h]
      · rw [cubeDisagreementCount_eq_card_filter, flipCoords_disagreement_filter hp S,
          (Finset.mem_powersetCard.mp hS).2]
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- For even $n = 2m$, a vertex $x$ lies on the equator $L_m$ iff $\langle p, x \rangle = 0$. -/
theorem mem_cubeLatitude_equator_iff_inner_eq_zero {m : ℕ}
    {p x : EuclideanSpace ℝ (Fin (2 * m))}
    (hp : p ∈ cubeVertices (2 * m)) (hx : x ∈ cubeVertices (2 * m)) :
    x ∈ cubeLatitude p m ↔ ⟪p, x⟫_ℝ = 0 := by
  rw [mem_cubeLatitude_iff_disagreement hp, inner_eq_sub_two_mul_cubeDisagreementCount hp hx]
  simp only [hx, true_and]
  push_cast
  refine ⟨fun hk ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hk]
    ring
  · exact Nat.cast_injective (by linarith : (cubeDisagreementCount p x : ℝ) = (m : ℝ))

/-- For even $n = 2m$, a vertex $x$ lies on the equator $L_m$ iff $\|x - p\| = \|x - (-p)\|$. -/
theorem mem_cubeLatitude_equator_iff_dist_eq {m : ℕ} {p x : EuclideanSpace ℝ (Fin (2 * m))}
    (hp : p ∈ cubeVertices (2 * m)) (hx : x ∈ cubeVertices (2 * m)) :
    x ∈ cubeLatitude p m ↔ ‖x - p‖ = ‖x - (-p)‖ := by
  rw [mem_cubeLatitude_equator_iff_inner_eq_zero hp hx, sub_neg_eq_add]
  have h1 := norm_sub_sq_real x p
  have h2 := norm_add_sq_real x p
  rw [real_inner_comm] at h1 h2
  refine ⟨fun h0 ↦ by nlinarith [norm_nonneg (x - p), norm_nonneg (x + p)], fun hd ↦ ?_⟩
  have hsq : ‖x - p‖ ^ 2 = ‖x + p‖ ^ 2 := by rw [hd]
  linarith

/-! ### Binomial Law, Moments, Bernoulli LLN, Opposite Caps, and De Moivre–Laplace CLT -/

private lemma uniformCubeMeasure_real_of_subset_cubeVertices {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ cubeVertices n) :
    (uniformCubeMeasure n).real S = (S.ncard : ℝ) / (2 : ℝ) ^ n := by
  classical
  have hfin : S.Finite := (finite_cubeVertices n).subset hS
  have hS_eq : S = ⋃ v ∈ hfin.toFinset, ({v} : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp
  conv_lhs => rw [hS_eq]
  rw [measureReal_biUnion_finset (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv)
    (fun v _ ↦ measurableSet_singleton v), Finset.sum_congr rfl fun v hv ↦
      uniformCubeMeasure_real_singleton (hS (hfin.mem_toFinset.mp hv)),
    Finset.sum_const, nsmul_eq_mul, (Set.ncard_eq_toFinset_card S hfin).symm]
  ring

/-- Under `uniformCubeMeasure n`, the probability of falling in $L_k$ is $\binom{n}{k}/2^n$. -/
theorem uniformCubeMeasure_real_cubeLatitude {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) (k : ℕ) :
    (uniformCubeMeasure n).real (cubeLatitude p k) = (n.choose k : ℝ) / (2 : ℝ) ^ n :=
  (uniformCubeMeasure_real_of_subset_cubeVertices fun _ hx ↦ (mem_cubeLatitude_iff.mp hx).1).trans
    (by rw [ncard_cubeLatitude hp k])

private lemma measurable_cubeDisagreementCount {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    Measurable (cubeDisagreementCount p) := by
  classical
  have heq : cubeDisagreementCount p =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (if x i ≠ p i then (1 : ℕ) else 0) := by
    ext x
    rw [cubeDisagreementCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    (isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).measurableSet
    measurable_const measurable_const

/-- Relative to $p \in \{-1, 1\}^n$, $K(p, \cdot)$ follows $\mathrm{Bin}(n, 1/2)$ under
`uniformCubeMeasure n`. -/
theorem hasLaw_cubeDisagreementCount {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) :
    HasLaw (cubeDisagreementCount p) (ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩)
      (uniformCubeMeasure n) where
  aemeasurable := (measurable_cubeDisagreementCount p).aemeasurable
  map_eq := by
    ext s hs
    rw [← Measure.tsum_indicator_apply_singleton _ _ hs,
      ← Measure.tsum_indicator_apply_singleton _ _ hs]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s
    · simp only [Set.indicator_of_mem hk]
      have hmap : ((uniformCubeMeasure n).map (cubeDisagreementCount p)) {k} =
          uniformCubeMeasure n (cubeLatitude p k) := by
        rw [Measure.map_apply (measurable_cubeDisagreementCount p) (measurableSet_singleton k)]
        refine measure_congr ?_
        filter_upwards [ae_mem_cubeVertices n] with x hx
        exact ⟨fun h ↦ (mem_cubeLatitude_iff_disagreement hp).mpr ⟨hx, h⟩,
          fun h ↦ ((mem_cubeLatitude_iff_disagreement hp).mp h).2⟩
      rw [hmap, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
        uniformCubeMeasure_real_cubeLatitude hp k, binomial_singleton]
      congr 1
      by_cases hkn : k ≤ n
      · change (n.choose k : ℝ) / (2 : ℝ) ^ n =
          (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k)
        have hp1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by ring
        rw [hp1, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn, one_div, inv_pow, div_eq_mul_inv]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    · simp [Set.indicator_of_notMem hk]

/-- Real-valued binomial law for the cast disagreement count under `uniformCubeMeasure n`. -/
theorem hasLaw_cast_cubeDisagreementCount {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) :
    HasLaw (fun x ↦ (cubeDisagreementCount p x : ℝ))
      ((ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩).map (Nat.cast : ℕ → ℝ))
      (uniformCubeMeasure n) := by
  refine ⟨(measurable_from_nat.comp (measurable_cubeDisagreementCount p)).aemeasurable, ?_⟩
  rw [← (hasLaw_cubeDisagreementCount hp).map_eq,
    Measure.map_map measurable_from_nat (measurable_cubeDisagreementCount p)]
  rfl

/-- The expected latitude $\mathbb{E}[K]$ relative to $p \in \{-1, 1\}^n$ equals $n / 2$. -/
theorem integral_cubeDisagreementCount {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) :
    ∫ x, (cubeDisagreementCount p x : ℝ) ∂(uniformCubeMeasure n) = (n : ℝ) / 2 := by
  simpa [div_eq_inv_mul] using
    ProbabilityTheory.integral_of_hasLaw_binomial (hasLaw_cast_cubeDisagreementCount hp)

/-- The variance $\mathrm{Var}(K)$ relative to $p \in \{-1, 1\}^n$ equals $n / 4$. -/
theorem variance_cubeDisagreementCount {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ cubeVertices n) :
    Var[fun x ↦ (cubeDisagreementCount p x : ℝ); uniformCubeMeasure n] = (n : ℝ) / 4 := by
  have h := TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_cast_cubeDisagreementCount hp)
  change Var[fun x ↦ (cubeDisagreementCount p x : ℝ); uniformCubeMeasure n] =
    (1 / 2 : ℝ) * (1 - 1 / 2) * (n : ℝ) at h
  linarith

/-- Bernoulli's law of large numbers for random hypercube latitudes around $n / 2$. -/
theorem tendsto_uniformCubeMeasure_disagreement_slab {ε : ℝ} (hε : 0 < ε)
    {p : (n : ℕ) → EuclideanSpace ℝ (Fin n)} (hp : ∀ n, p n ∈ cubeVertices n) :
    Tendsto (fun n : ℕ ↦ (uniformCubeMeasure n).real
      {x | |(cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) / 2| ≤ ε * (n : ℝ)}) atTop (𝓝 1) := by
  let S (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | |(cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) / 2| ≤ ε * (n : ℝ)}
  have hcompl : Tendsto (fun n : ℕ ↦ (uniformCubeMeasure n).real (S n)ᶜ) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ (4 * ε ^ 2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (cubeDisagreementCount (p n) x : ℝ)
    have hK_meas : Measurable K :=
      measurable_from_nat.comp (measurable_cubeDisagreementCount (p n))
    have hK_lp : MemLp K 2 (uniformCubeMeasure n) :=
      MemLp.of_bound hK_meas.aestronglyMeasurable (n : ℝ) <|
        Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (cubeDisagreementCount_eq_card_filter (p n) x ▸
            (Finset.card_filter_le _ _).trans (by simp))
    have hsub : (S n)ᶜ ⊆ {x | ε * (n : ℝ) ≤ |K x - (uniformCubeMeasure n)[K]|} := by
      intro x hx
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      rw [integral_cubeDisagreementCount (hp n)]
      exact hx.le
    calc (uniformCubeMeasure n).real (S n)ᶜ
        ≤ (uniformCubeMeasure n).real {x | ε * (n : ℝ) ≤ |K x - (uniformCubeMeasure n)[K]|} :=
          measureReal_mono hsub
      _ ≤ Var[K; uniformCubeMeasure n] / (ε * (n : ℝ)) ^ 2 := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (meas_ge_le_variance_div_sq hK_lp (mul_pos hε hn_pos))).trans
            (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).le
      _ = (4 * ε ^ 2 * (n : ℝ))⁻¹ := by
          rw [variance_cubeDisagreementCount (hp n)]
          field_simp [hn_pos.ne', hε.ne']
  have heq (n : ℕ) : (uniformCubeMeasure n).real (S n) =
      1 - (uniformCubeMeasure n).real (S n)ᶜ := by
    have hK : Measurable (fun x ↦ (cubeDisagreementCount (p n) x : ℝ)) :=
      measurable_from_nat.comp (measurable_cubeDisagreementCount (p n))
    have hm : MeasurableSet (S n) :=
      measurableSet_le (continuous_abs.measurable.comp (hK.sub measurable_const)) measurable_const
    rw [probReal_compl_eq_one_sub hm]
    ring
  change Tendsto (fun n ↦ (uniformCubeMeasure n).real (S n)) atTop (𝓝 1)
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hcompl

/-- Geometric central-slab concentration $|\langle p_n, x \rangle| \le 2 \varepsilon n$ from
Bernoulli's law of large numbers. -/
theorem tendsto_uniformCubeMeasure_inner_slab {ε : ℝ} (hε : 0 < ε)
    {p : (n : ℕ) → EuclideanSpace ℝ (Fin n)} (hp : ∀ n, p n ∈ cubeVertices n) :
    Tendsto (fun n : ℕ ↦ (uniformCubeMeasure n).real {x | |⟪p n, x⟫_ℝ| ≤ 2 * ε * (n : ℝ)})
      atTop (𝓝 1) := by
  have heq (n : ℕ) : (uniformCubeMeasure n).real {x | |⟪p n, x⟫_ℝ| ≤ 2 * ε * (n : ℝ)} =
      (uniformCubeMeasure n).real
        {x | |(cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) / 2| ≤ ε * (n : ℝ)} := by
    simp only [Measure.real]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_mem_cubeVertices n] with x hx
    rw [inner_eq_sub_two_mul_cubeDisagreementCount (hp n) hx]
    have hlin : (n : ℝ) - 2 * (cubeDisagreementCount (p n) x : ℝ) =
        -(2 * ((cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) / 2)) := by ring
    rw [hlin, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)
  simp_rw [heq]
  exact tendsto_uniformCubeMeasure_disagreement_slab hε hp

/-- Equivalent polar-cap formulation (`SpaceOddity.tex`, lines 455–456): almost all random cube
vertices lie outside the two large caps `sphereDotCap (√n) (2 ε √n) (p n)` and
`sphereDotCap (√n) (2 ε √n) (-p n)` centered at opposite poles $\mathbf{p}$ and $-\mathbf{p}$. -/
theorem tendsto_uniformCubeMeasure_outside_polar_caps {ε : ℝ} (hε : 0 < ε)
    {p : (n : ℕ) → EuclideanSpace ℝ (Fin n)} (hp : ∀ n, p n ∈ cubeVertices n) :
    Tendsto (fun n : ℕ ↦ (uniformCubeMeasure n).real
      {x | x ∉ sphereDotCap (Real.sqrt n) (2 * ε * Real.sqrt n) (p n) ∪
        sphereDotCap (Real.sqrt n) (2 * ε * Real.sqrt n) (-p n)}) atTop (𝓝 1) := by
  have hslab := tendsto_uniformCubeMeasure_inner_slab (half_pos hε) hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hslab tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hinter : (uniformCubeMeasure n).real {x | |⟪p n, x⟫_ℝ| ≤ 2 * (ε / 2) * (n : ℝ)} =
        (uniformCubeMeasure n).real
          ({x | |⟪p n, x⟫_ℝ| ≤ 2 * (ε / 2) * (n : ℝ)} ∩ cubeVertices n) := by
      simp only [Measure.real]
      congr 1
      refine measure_congr ?_
      filter_upwards [ae_mem_cubeVertices n] with x hx
      exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    rw [hinter]
    refine measureReal_mono fun x ⟨hx_le, hx_vert⟩ hmem ↦ ?_
    change |⟪p n, x⟫_ℝ| ≤ 2 * (ε / 2) * (n : ℝ) at hx_le
    have hmul : Real.sqrt n * (2 * ε * Real.sqrt n) = 2 * ε * (n : ℝ) := by
      calc Real.sqrt n * (2 * ε * Real.sqrt n)
          = 2 * ε * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 2 * ε * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    rcases hmem with hcap | hcap
    · have hdot := (mem_sphereDotCap_iff.mp hcap).2
      rw [inner_smul_right, le_inv_mul_iff₀ hsqrt_pos, real_inner_comm, hmul] at hdot
      linarith [(le_abs_self ⟪p n, x⟫_ℝ).trans hx_le, mul_pos hε hn_pos]
    · have hdot := (mem_sphereDotCap_iff.mp hcap).2
      rw [smul_neg, inner_neg_right, inner_smul_right, real_inner_comm] at hdot
      have hdot' : Real.sqrt n * (2 * ε * Real.sqrt n) ≤ -⟪p n, x⟫_ℝ := by
        have h1 : 2 * ε * Real.sqrt n ≤ (Real.sqrt n)⁻¹ * -⟪p n, x⟫_ℝ := by linarith
        exact (le_inv_mul_iff₀ hsqrt_pos).mp h1
      rw [hmul] at hdot'
      linarith [(neg_le_abs ⟪p n, x⟫_ℝ).trans hx_le, mul_pos hε hn_pos]
  · exact Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

private lemma tendstoInDistribution_of_map_eq_inv_sqrt_sum_pi
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Z : (n : ℕ) → Ω n → ℝ} (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {W : ℝ → ℝ} (hW : Measurable W)
    (hm1 : ∫ u, W u ∂μ = 0) (hm2 : ∫ u, (W ^ 2) u ∂μ = 1)
    {g : (n : ℕ) → Fin n → ℝ → ℝ} (hg : ∀ n i, Measurable (g n i))
    (hmap_coord : ∀ n i, μ.map (g n i) = μ.map W)
    (hmap_Z : ∀ n, (P n).map (Z n) = (Measure.pi fun _ : Fin n ↦ μ).map
      (fun y : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, g n i (y i))) :
    TendstoInDistribution Z atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_charFun hZ aemeasurable_id fun t ↦ ?_
  have hlim := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hW.aemeasurable hm1 hm2 t
  rw [Measure.map_id, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul, ← neg_div]
  convert hlim using 2 with n
  have hm (i : Fin n) : AEMeasurable (fun y : Fin n → ℝ ↦ g n i (y i)) (Measure.pi fun _ ↦ μ) :=
    (hg n i).comp_aemeasurable (measurable_pi_apply i).aemeasurable
  have hindep : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ g n i (y i))
      (Measure.pi fun _ ↦ μ) := iIndepFun_pi fun i ↦ (hg n i).aemeasurable
  rw [hmap_Z n, charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ ↦ hm i),
    hindep.charFun_map_fun_sum_eq_prod hm]
  simp only [Finset.prod_apply]
  have hterm (i : Fin n) : charFun ((Measure.pi fun _ : Fin n ↦ μ).map
      (fun y : Fin n → ℝ ↦ g n i (y i))) ((Real.sqrt n)⁻¹ * t) =
      charFun (μ.map W) ((Real.sqrt n)⁻¹ * t) := by
    have h1 : (fun y : Fin n → ℝ ↦ g n i (y i)) = g n i ∘ Function.eval i := rfl
    rw [h1, ← Measure.map_map (hg n i) (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq, hmap_coord n i]
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma map_signIndicator_rademacherMeasure {a : ℝ} (ha : a = 1 ∨ a = -1) :
    TauCeti.Probability.rademacherMeasure.map (fun r : ℝ ↦ if r ≠ a then (1 : ℝ) else -1) =
      TauCeti.Probability.rademacherMeasure := by
  classical
  have hm : Measurable (fun r : ℝ ↦ if r ≠ a then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_singleton a).compl measurable_const measurable_const
  rcases ha with rfl | rfl
  · rw [TauCeti.Probability.rademacherMeasure_eq, Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      Measure.map_dirac' hm, Measure.map_dirac' hm]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num,
      not_false_eq_true]
    exact add_comm _ _
  · rw [TauCeti.Probability.rademacherMeasure_eq, Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      Measure.map_dirac' hm, Measure.map_dirac' hm]
    simp [show (1 : ℝ) ≠ -1 by norm_num]

/-- De Moivre–Laplace central limit theorem for standardized hypercube latitudes. -/
theorem tendstoInDistribution_cubeDisagreementCount
    {p : (n : ℕ) → EuclideanSpace ℝ (Fin n)} (hp : ∀ n, p n ∈ cubeVertices n) :
    TendstoInDistribution
      (fun n x ↦ ((cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) / 2) / (Real.sqrt n / 2))
      atTop (id : ℝ → ℝ) uniformCubeMeasure (gaussianReal 0 1) := by
  classical
  have hm1 : ∫ r : ℝ, id r ∂TauCeti.Probability.rademacherMeasure = 0 :=
    TauCeti.Probability.integral_id_rademacherMeasure
  have hm2 : ∫ r : ℝ, ((id : ℝ → ℝ) ^ 2) r ∂TauCeti.Probability.rademacherMeasure = 1 := by
    simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  let g (n : ℕ) (i : Fin n) (r : ℝ) : ℝ := if r ≠ p n i then 1 else -1
  have hg (n : ℕ) (i : Fin n) : Measurable (g n i) :=
    Measurable.ite (measurableSet_singleton (p n i)).compl measurable_const measurable_const
  refine tendstoInDistribution_of_map_eq_inv_sqrt_sum_pi
    (fun n ↦ (((measurable_from_nat.comp
      (measurable_cubeDisagreementCount (p n))).sub measurable_const).div_const _).aemeasurable)
    measurable_id hm1 hm2 hg
    (fun n i ↦ (map_signIndicator_rademacherMeasure
      (mem_cubeVertices_iff.mp (hp n) i)).trans Measure.map_id.symm) fun n ↦ ?_
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) / 2) / (Real.sqrt n / 2)) =
      fun x ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, g n i (x i) := by
    ext x
    by_cases hn : n = 0
    · subst hn
      simp
    · have hsqrt : Real.sqrt (n : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hsum : ∑ i : Fin n, g n i (x i) =
          2 * (cubeDisagreementCount (p n) x : ℝ) - (n : ℝ) := by
        rw [cast_cubeDisagreementCount_eq_sum, Finset.mul_sum]
        have hn' : (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
        rw [hn', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : x i ≠ p n i
        · simp [g, hxi]
          norm_num
        · simp [g, hxi]
      rw [hsum]
      field_simp [hsqrt]
  have hmeas_sum : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, g n i (x i)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hg n i).comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable)
  rw [hfun, uniformCubeMeasure_def, Measure.map_map hmeas_sum (measurable_euclideanOfCoords n)]
  congr 1
  ext y
  simp

/-! ### Talagrand Concentration on the Hypercube and Hemisphere Slabs -/

/-- Talagrand's Hamming-distance tail bound on $\mathbb{R}^n$ under product Rademacher measure. -/
theorem talagrand_hammingDist_tail_le {n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A)
    (hA_half : 1 / 2 ≤ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real A)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
      {x : Fin n → ℝ | ∀ y ∈ A, t * Real.sqrt n < (hammingDist x y : ℝ)} ≤
      2 * Real.exp (-t ^ 2 / 4) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsub : {x : Fin n → ℝ | ∀ y ∈ A, t * Real.sqrt n < (hammingDist x y : ℝ)} ⊆
      (talagrandEnlargement A t)ᶜ := by
    intro x hx
    rw [Set.mem_compl_iff, mem_talagrandEnlargement_iff, not_le]
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · obtain ⟨y₀, hy₀A, hy₀_eq⟩ := Nat.sInf_mem (hAne.image fun y ↦ hammingDist x y)
      set k₀ := sInf ((fun y : Fin n → ℝ ↦ hammingDist x y) '' A)
      have ht_lt : t < (k₀ : ℝ) / Real.sqrt n := by
        rw [lt_div_iff₀ hsqrt_pos, ← hy₀_eq]
        exact hx y₀ hy₀A
      let w : Fin n → ℝ≥0 := fun _ ↦ ⟨(Real.sqrt n)⁻¹, by positivity⟩
      have hw : ∑ i : Fin n, w i ^ 2 ≤ 1 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (n : ℝ) * ((Real.sqrt n)⁻¹) ^ 2 ≤ 1
        rw [inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
      have hle_tal : ENNReal.ofReal ((k₀ : ℝ) / Real.sqrt n) ≤ talagrandConvexDist x A := by
        refine le_talagrandConvexDist w hw fun y hy ↦ ?_
        rw [weighted_disagreement_eq_ofReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 (i : Fin n) : (w i : ℝ) * talagrandDisagreementVec x y i =
            (Real.sqrt n)⁻¹ * talagrandDisagreementVec x y i ^ 2 := by
          by_cases hxy : x i = y i
          · simp [hxy]
          · simp only [talagrandDisagreementVec_apply_of_ne hxy, one_pow, mul_one]
            rfl
        simp_rw [h1, ← Finset.mul_sum, sum_talagrandDisagreementVec_sq, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le ⟨y, hy, rfl⟩)) hsqrt_pos.le
      exact ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt ht_lt)).mpr ht_lt).trans_le hle_tal
  have htal := talagrand_convexDist_measureReal_compl_le_two_mul
    (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) hA hA_half ht
  have hneg : -(t ^ 2) / 4 = -t ^ 2 / 4 := by ring
  exact (measureReal_mono hsub).trans (hneg ▸ htal)

/-- Hypercube version of Talagrand's distance concentration inequality on $\{-1, 1\}^n$. -/
theorem talagrand_cubeDisagreement_tail_le {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_sub : A ⊆ cubeVertices n)
    (hA_half : 1 / 2 ≤ (uniformCubeMeasure n).real A) {t : ℝ} (ht : 0 ≤ t) :
    (uniformCubeMeasure n).real
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ y ∈ A, t * Real.sqrt n < (cubeDisagreementCount y x : ℝ)} ≤
      2 * Real.exp (-t ^ 2 / 4) := by
  classical
  have hA_meas : MeasurableSet (euclideanOfCoords ⁻¹' A) :=
    (measurable_euclideanOfCoords n) ((finite_cubeVertices n).subset hA_sub).measurableSet
  have hpre_eq (S : Set (EuclideanSpace ℝ (Fin n))) : (uniformCubeMeasure n).real S =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
        (euclideanOfCoords ⁻¹' S) := by
    simp only [Measure.real, uniformCubeMeasure_apply]
  rw [hpre_eq]
  have hpre_sub : euclideanOfCoords ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ y ∈ A, t * Real.sqrt n < (cubeDisagreementCount y x : ℝ)} ⊆
      {z : Fin n → ℝ |
        ∀ w ∈ euclideanOfCoords ⁻¹' A, t * Real.sqrt n < (hammingDist z w : ℝ)} := by
    intro z hz w hw
    have hzw : cubeDisagreementCount (euclideanOfCoords w) (euclideanOfCoords z) =
        hammingDist z w := by
      rw [cubeDisagreementCount_eq_card_filter, hammingDist]
      congr 1
      ext i
      simp
    exact hzw ▸ hz (euclideanOfCoords w) hw
  exact (measureReal_mono hpre_sub).trans
    (talagrand_hammingDist_tail_le hn hA_meas (hpre_eq A ▸ hA_half) ht)

/-- The uniform measure on $\{-1, 1\}^n$ is invariant under central reflection $x \mapsto -x$. -/
theorem uniformCubeMeasure_map_neg (n : ℕ) :
    (uniformCubeMeasure n).map Neg.neg = uniformCubeMeasure n := by
  rw [uniformCubeMeasure_def, Measure.map_map measurable_neg (measurable_euclideanOfCoords n)]
  have hcomm : (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
      euclideanOfCoords = euclideanOfCoords ∘ (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) := by
    ext z i
    simp
  rw [hcomm, ← Measure.map_map (measurable_euclideanOfCoords n) measurable_neg]
  have hpi : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).map Neg.neg =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure := by
    change (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).map
      (fun z i ↦ Neg.neg (z i)) = _
    rw [Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable]
    simp_rw [show (TauCeti.Probability.rademacherMeasure).map (Neg.neg : ℝ → ℝ) =
      TauCeti.Probability.rademacherMeasure from TauCeti.Probability.rademacherMeasure_map_neg]
  rw [hpi]

/-- Every closed discrete hemisphere $\{x \in \{-1, 1\}^n : \langle p, x \rangle \ge 0\}$
(including the equator when $n$ is even) has probability at least $1 / 2$. -/
theorem one_half_le_uniformCubeMeasure_hemisphere {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    1 / 2 ≤ (uniformCubeMeasure n).real {x ∈ cubeVertices n | 0 ≤ ⟪p, x⟫_ℝ} := by
  set Hpos : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ cubeVertices n | 0 ≤ ⟪p, x⟫_ℝ}
  set Hneg : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ cubeVertices n | 0 ≤ ⟪-p, x⟫_ℝ}
  have hcov : cubeVertices n ⊆ Hpos ∪ Hneg := fun x hx ↦
    (le_total 0 ⟪p, x⟫_ℝ).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, by
      rw [inner_neg_left]
      linarith⟩)
  have hHneg_meas : MeasurableSet Hneg :=
    ((finite_cubeVertices n).subset fun _ (hx : _ ∈ Hneg) ↦ hx.1).measurableSet
  have hsymm : (uniformCubeMeasure n).real Hneg = (uniformCubeMeasure n).real Hpos := by
    have hpre : (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' Hneg =
        Hpos := by
      ext x
      change (-x ∈ cubeVertices n ∧ 0 ≤ ⟪-p, -x⟫_ℝ) ↔ x ∈ cubeVertices n ∧ 0 ≤ ⟪p, x⟫_ℝ
      rw [neg_mem_cubeVertices_iff, inner_neg_left, inner_neg_right, neg_neg]
    rw [← uniformCubeMeasure_map_neg n, map_measureReal_apply measurable_neg hHneg_meas, hpre,
      uniformCubeMeasure_map_neg]
  have h1 : 1 ≤ (uniformCubeMeasure n).real Hpos + (uniformCubeMeasure n).real Hneg := by
    have hcv : (uniformCubeMeasure n).real (cubeVertices n) = 1 := by
      simp [Measure.real, uniformCubeMeasure_cubeVertices]
    exact hcv.symm.le.trans ((measureReal_mono hcov).trans (measureReal_union_le Hpos Hneg))
  linarith

private lemma inner_sub_le_two_mul_cubeDisagreementCount {n : ℕ}
    {p x y : EuclideanSpace ℝ (Fin n)} (hp : p ∈ cubeVertices n)
    (hx : x ∈ cubeVertices n) (hy : y ∈ cubeVertices n) :
    ⟪p, y⟫_ℝ - ⟪p, x⟫_ℝ ≤ 2 * (cubeDisagreementCount y x : ℝ) := by
  classical
  rw [← inner_sub_right, PiLp.inner_apply, cast_cubeDisagreementCount_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply]
  rcases mem_cubeVertices_iff.mp hp i with hpi | hpi
  · rcases mem_cubeVertices_iff.mp hx i with hxi | hxi
    · rcases mem_cubeVertices_iff.mp hy i with hyi | hyi
      · simp [hpi, hxi, hyi]
      · simp only [hpi, hxi, hyi]
        norm_num
    · rcases mem_cubeVertices_iff.mp hy i with hyi | hyi
      · simp only [hpi, hxi, hyi]
        norm_num
      · simp [hpi, hxi, hyi]
  · rcases mem_cubeVertices_iff.mp hx i with hxi | hxi
    · rcases mem_cubeVertices_iff.mp hy i with hyi | hyi
      · simp [hpi, hxi, hyi]
      · simp only [hpi, hxi, hyi]
        norm_num
    · rcases mem_cubeVertices_iff.mp hy i with hyi | hyi
      · simp only [hpi, hxi, hyi]
        norm_num
      · simp [hpi, hxi, hyi]

/-- One-sided Talagrand hemisphere tail bound on $\{-1, 1\}^n$. -/
theorem talagrand_hemisphere_slab_le {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ cubeVertices n) {t : ℝ} (ht : 0 ≤ t) :
    (uniformCubeMeasure n).real {x | ⟪p, x⟫_ℝ < -2 * t * Real.sqrt n} ≤
      2 * Real.exp (-t ^ 2 / 4) := by
  set Hpos : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ cubeVertices n | 0 ≤ ⟪p, y⟫_ℝ}
  have hae_eq : (uniformCubeMeasure n).real {x | ⟪p, x⟫_ℝ < -2 * t * Real.sqrt n} =
      (uniformCubeMeasure n).real
        ({x | ⟪p, x⟫_ℝ < -2 * t * Real.sqrt n} ∩ cubeVertices n) := by
    simp only [Measure.real]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_mem_cubeVertices n] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  rw [hae_eq]
  have hsub : {x | ⟪p, x⟫_ℝ < -2 * t * Real.sqrt n} ∩ cubeVertices n ⊆
      {x | ∀ y ∈ Hpos, t * Real.sqrt n < (cubeDisagreementCount y x : ℝ)} := by
    rintro x ⟨hpx, hx⟩ y ⟨hy, hpy⟩
    change ⟪p, x⟫_ℝ < -2 * t * Real.sqrt n at hpx
    linarith [inner_sub_le_two_mul_cubeDisagreementCount hp hx hy]
  exact (measureReal_mono hsub).trans
    (talagrand_cubeDisagreement_tail_le hn (fun _ (hy : _ ∈ Hpos) ↦ hy.1)
      (one_half_le_uniformCubeMeasure_hemisphere p) ht)

/-- Two-sided Talagrand central-slab concentration bound on $\{-1, 1\}^n$. -/
theorem talagrand_central_slab_tail_le {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ cubeVertices n) {t : ℝ} (ht : 0 ≤ t) :
    (uniformCubeMeasure n).real {x | 2 * t * Real.sqrt n < |⟪p, x⟫_ℝ|} ≤
      4 * Real.exp (-t ^ 2 / 4) := by
  let T (q : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ⟪q, x⟫_ℝ < -2 * t * Real.sqrt n}
  have hunion : {x : EuclideanSpace ℝ (Fin n) | 2 * t * Real.sqrt n < |⟪p, x⟫_ℝ|} ⊆
      T p ∪ T (-p) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, lt_abs] at hx
    exact hx.elim
      (fun h ↦ Or.inr (by
        simp only [T, Set.mem_ofPred_eq, inner_neg_left]
        linarith))
      (fun h ↦ Or.inl (by
        simp only [T, Set.mem_ofPred_eq]
        linarith))
  have h1 := talagrand_hemisphere_slab_le hn hp ht
  have h2 := talagrand_hemisphere_slab_le hn (neg_mem_cubeVertices_iff.mpr hp) ht
  exact (measureReal_mono hunion).trans <| (measureReal_union_le (T p) (T (-p))).trans <| by
    linarith

/-! ### Multivariate Normal Concentration Near the $\sqrt{n}$-Sphere -/

/-- If $Y \sim N(0, I_n)$ on `EuclideanSpace ℝ (Fin n)`, then $\|Y\|$ has law `chiMeasure n 1`. -/
theorem hasLaw_norm_stdGaussian {n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₀ : Ω₀ → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y₀ (stdGaussian (EuclideanSpace ℝ (Fin n))) P₀) :
    HasLaw (fun ω ↦ ‖Y₀ ω‖) (TauCeti.Probability.chiMeasure n 1) P₀ := by
  simpa [finrank_euclideanSpace_fin] using hY.norm_stdGaussian

/-- If $Y \sim N(0, I_n)$ on `EuclideanSpace ℝ (Fin n)`, then $\|Y\|^2$ has law
`chiSquaredMeasure n`. -/
theorem hasLaw_norm_sq_stdGaussian {n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₀ : Ω₀ → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y₀ (stdGaussian (EuclideanSpace ℝ (Fin n))) P₀) :
    HasLaw (fun ω ↦ ‖Y₀ ω‖ ^ 2) (TauCeti.Probability.chiSquaredMeasure n) P₀ := by
  simpa [finrank_euclideanSpace_fin] using hY.norm_sq_stdGaussian

/-- For $Y \sim N(0, I_n)$ on `EuclideanSpace ℝ (Fin n)`, $\mathbb{E}[\|Y\|^2] = n$. -/
theorem integral_norm_sq_stdGaussian {n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₀ : Ω₀ → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y₀ (stdGaussian (EuclideanSpace ℝ (Fin n))) P₀) :
    ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P₀ = (n : ℝ) := by
  have hsq := hasLaw_norm_sq_stdGaussian hY
  have hid := integral_map hsq.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [hsq.map_eq, TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg n)] at hid
  exact hid.symm

/-- For $Y \sim N(0, I_n)$ on `EuclideanSpace ℝ (Fin n)`, $\mathrm{Var}(\|Y\|^2) = 2n$. -/
theorem variance_norm_sq_stdGaussian {n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₀ : Ω₀ → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y₀ (stdGaussian (EuclideanSpace ℝ (Fin n))) P₀) :
    Var[fun ω ↦ ‖Y₀ ω‖ ^ 2; P₀] = 2 * (n : ℝ) := by
  have hsq := hasLaw_norm_sq_stdGaussian hY
  rw [← variance_id_map hsq.aemeasurable, hsq.map_eq,
    TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg n)]

private lemma hasLaw_sq_gaussianReal_zero_one :
    HasLaw (fun u : ℝ ↦ u ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) (gaussianReal 0 1) := by
  refine ⟨(measurable_id.pow_const 2).aemeasurable, ?_⟩
  have hcomp : (fun u : ℝ ↦ u ^ 2) = (fun u : ℝ ↦ id u ^ 2) ∘ abs := by
    ext u
    simp
  rw [hcomp, ← Measure.map_map (measurable_id.pow_const 2) continuous_abs.measurable]
  have habs : (gaussianReal 0 1).map abs = TauCeti.Probability.chiMeasure 1 1 := by
    simp [TauCeti.Probability.gaussianReal_map_abs (v := 1) one_ne_zero]
  rw [habs]
  simp [TauCeti.Probability.chiMeasure_map_sq (k := 1) zero_lt_one]

/-- Central limit theorem for $(\|Y_n\|^2 - n)/\sqrt{2n}$ when $Y_n \sim N(0, I_n)$. -/
theorem tendstoInDistribution_stdGaussian_norm_sq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n, HasLaw (Y n) (stdGaussian (EuclideanSpace ℝ (Fin n))) (P n)) :
    TendstoInDistribution (fun n ω ↦ (‖Y n ω‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let W (u : ℝ) : ℝ := (u ^ 2 - 1) / Real.sqrt 2
  have hW_meas : Measurable W := ((measurable_id.pow_const 2).sub measurable_const).div_const _
  have hsq := hasLaw_sq_gaussianReal_zero_one
  have hm1 : ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hid := integral_map hsq.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [hsq.map_eq, TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hid
    exact hid.symm
  have hW_mean : ∫ u : ℝ, W u ∂gaussianReal 0 1 = 0 := by
    have h2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    simp only [W]
    rw [integral_div, integral_sub h2 (integrable_const 1), hm1]
    simp
  have hW_sq : (∫ u : ℝ, (W ^ 2) u ∂gaussianReal 0 1) = 1 := by
    have hvar : Var[fun u : ℝ ↦ u ^ 2; gaussianReal 0 1] = 2 := by
      rw [← variance_id_map hsq.aemeasurable, hsq.map_eq,
        TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one]
      ring
    rw [variance_eq_integral hsq.aemeasurable, hm1] at hvar
    simp only [Pi.pow_apply, W, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    rw [integral_div, hvar, div_self two_ne_zero]
  refine tendstoInDistribution_of_map_eq_inv_sqrt_sum_pi
    (fun n ↦ (((hY n).aemeasurable.norm.pow_const 2).sub_const _).div_const _)
    hW_meas hW_mean hW_sq (fun _ _ ↦ hW_meas) (fun _ _ ↦ rfl) fun n ↦ ?_
  let phi (v : EuclideanSpace ℝ (Fin n)) : ℝ := (‖v‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))
  have hphi_meas : Measurable phi :=
    ((continuous_norm.measurable.pow_const 2).sub measurable_const).div_const _
  change (P n).map (phi ∘ Y n) = _
  have hphi_ae : AEMeasurable phi ((P n).map (Y n)) := by
    rw [(hY n).map_eq]
    exact hphi_meas.aemeasurable
  rw [← AEMeasurable.map_map_of_aemeasurable hphi_ae
    (hY n).aemeasurable, (hY n).map_eq, ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map hphi_meas (PiLp.continuous_toLp 2 _).measurable]
  congr 1
  ext x
  simp only [Function.comp_apply, phi]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hsqrt_2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hsum : ∑ i : Fin n, W (x i) = ((∑ i : Fin n, ‖x i‖ ^ 2) - (n : ℝ)) / Real.sqrt 2 := by
      simp only [W, Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, Real.sqrt_mul two_pos.le]
    field_simp [hsqrt_n, hsqrt_2]

/-- Asymptotic normality $\|Y_n\| - \sqrt{n} \xrightarrow{d} N(0, 1/2)$ for
$Y_n \sim N(0, I_n)$. -/
theorem tendstoInDistribution_stdGaussian_norm_sub_sqrt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n, HasLaw (Y n) (stdGaussian (EuclideanSpace ℝ (Fin n))) (P n)) :
    TendstoInDistribution (fun n ω ↦ ‖Y n ω‖ - Real.sqrt n)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ‖Y n ω‖ ^ 2 / (n : ℝ)
  have hscaled : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (S n ω - 1))
      atTop (fun z : ℝ ↦ Real.sqrt 2 * z) P (gaussianReal 0 1) := by
    refine ((tendstoInDistribution_stdGaussian_norm_sq hY).continuous_comp
      (g := fun z : ℝ ↦ Real.sqrt 2 * z) (continuous_const.mul continuous_id)).congr
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, S, smul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      have hsqrt_2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      rw [Real.sqrt_mul two_pos.le]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', hsqrt_n, hsqrt_2]
      nlinarith [hsq]
  have hfderiv : HasFDerivAt Real.sqrt (ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 : ℝ)) 1 := by
    have hd := Real.hasDerivAt_sqrt one_ne_zero
    rw [Real.sqrt_one, mul_one] at hd
    exact hd.hasFDerivAt
  have hdelta := (hscaled.smul_sub_of_measurable_of_hasFDerivAt
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (fun n ↦ (((hY n).aemeasurable.norm.pow_const 2).div_const _))
    Real.continuous_sqrt.measurable hfderiv).congr
    (Y := fun n ω ↦ ‖Y n ω‖ - Real.sqrt n) (T := fun z : ℝ ↦ (Real.sqrt 2 / 2) * z)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [S, Real.sqrt_one, smul_eq_mul]
      by_cases hn : n = 0
      · subst hn
        simp [Subsingleton.elim (Y 0 ω) 0]
      · have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        field_simp [hsqrt_n])
    (Filter.Eventually.of_forall fun z ↦ by
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring)
  have hmap_law : (gaussianReal 0 1).map (fun z : ℝ ↦ (Real.sqrt 2 / 2) * z) =
      gaussianReal 0 (1 / 2 : ℝ≥0) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      change ((Real.sqrt 2 / 2) ^ 2) * 1 = 1 / 2
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
  refine TendstoInDistribution.of_tendsto_charFun hdelta.forall_aemeasurable aemeasurable_id
    fun t ↦ ?_
  rw [Measure.map_id, ← hmap_law]
  exact hdelta.tendsto_charFun t

/-- Concentration of standard multivariate Gaussian vectors near $S^{n-1}(\sqrt{n})$. -/
theorem tendsto_stdGaussian_norm_div_sqrt_concentration {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n, HasLaw (Y n) (stdGaussian (EuclideanSpace ℝ (Fin n))) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ε < |‖Y n ω‖ / Real.sqrt n - 1|}) atTop (𝓝 0) := by
  have hQ_dist : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (‖Y n ω‖ / Real.sqrt n - 1))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    refine (tendstoInDistribution_stdGaussian_norm_sub_sqrt hY).congr
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
    simp only [smul_eq_mul]
    by_cases hn : n = 0
    · subst hn
      simp [Subsingleton.elim (Y 0 ω) 0]
    · have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      field_simp [hsqrt_n]
  have hcons := MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hQ_dist (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcons
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  linarith

/-! ### Concrete Intended-Domain Instantiations -/

/-- Unconditional De Moivre–Laplace instantiation at the all-ones pole `onesVertex n`. -/
theorem onesVertex_cubeDisagreementCount_clt_instantiation :
    TendstoInDistribution
      (fun n x ↦ ((cubeDisagreementCount (onesVertex n) x : ℝ) - (n : ℝ) / 2) / (Real.sqrt n / 2))
      atTop (id : ℝ → ℝ) uniformCubeMeasure (gaussianReal 0 1) :=
  tendstoInDistribution_cubeDisagreementCount onesVertex_mem_cubeVertices

/-- Unconditional Talagrand central-slab bound at `onesVertex n` and `t = 2` ($n \ge 1$). -/
theorem onesVertex_talagrand_central_slab_instantiation {n : ℕ} (hn : 1 ≤ n) :
    (uniformCubeMeasure n).real {x | 4 * Real.sqrt n < |⟪onesVertex n, x⟫_ℝ|} ≤
      4 * Real.exp (-1) := by
  have h := talagrand_central_slab_tail_le hn (onesVertex_mem_cubeVertices n)
    (by norm_num : (0 : ℝ) ≤ 2)
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  have hexp : -(2 : ℝ) ^ 2 / 4 = -1 := by norm_num
  rwa [h4, hexp] at h

/-- Unconditional asymptotic normality $\|x\| - \sqrt{n} \xrightarrow{d} N(0, 1/2)$ under canonical
`stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem stdGaussian_norm_sub_sqrt_instantiation :
    TendstoInDistribution (fun n (x : EuclideanSpace ℝ (Fin n)) ↦ ‖x‖ - Real.sqrt n)
      atTop (id : ℝ → ℝ) (fun n ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))
      (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
  tendstoInDistribution_stdGaussian_norm_sub_sqrt fun n ↦
    HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- Unconditional $\sqrt{n}$-sphere concentration under canonical
`stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem stdGaussian_shell_concentration_instantiation {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | ε < |‖x‖ / Real.sqrt n - 1|}) atTop (𝓝 0) :=
  tendsto_stdGaussian_norm_div_sqrt_concentration hε fun n ↦
    HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))

end Papers.arxiv_2409_13046
