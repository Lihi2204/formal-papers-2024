module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convexity Testing over Gaussian Space: Core Definitions and Yao's Principle

This module formalizes the core query-testing framework of `arXiv:2410.17958`
(*Lower Bounds for Convexity Testing* by Chen, De, Nadimpalli, Servedio, and Waingarten,
Section 1 and Section 2.3):

* `Papers.arxiv_2410_17958.gaussianVol`: Gaussian volume $\mathrm{Vol}(K) = \gamma_n(K)$ under
  $N(0, I_n)$ on $\mathbb{R}^n$.
* `Papers.arxiv_2410_17958.Pconv` and `Papers.arxiv_2410_17958.distToConvex`: the class
  $\mathcal{P}_{\mathrm{conv}}(n)$ of convex subsets of $\mathbb{R}^n$ and distance to convexity
  $\mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) = \inf_{L \in \mathcal{P}_{\mathrm{conv}}}
  \mathrm{Vol}(K \triangle L)$, together with dimension-lifting (`distToConvex_preimage_projFirst`)
  and `toMeasurable` envelopes (`exists_measurable_superset_symmDiff`).
* `Papers.arxiv_2410_17958.DetAdaptiveAlg`, `DetNonAdaptiveAlg`, `RandAdaptiveAlg`, and
  `RandNonAdaptiveAlg`: deterministic and arbitrary-probability-space randomized adaptive and
  non-adaptive black-box membership-query algorithms, supporting both discrete and continuous
  internal randomness (such as Gaussian sample-based testers).
* `Papers.arxiv_2410_17958.IsConvexityTester`, `IsOneSidedConvexityTester`,
  `IsNonAdaptiveConvexityTester`, and `IsNonAdaptiveTolerantConvexityTester`: standard, one-sided,
  and $(\varepsilon_1, \varepsilon_2)$-tolerant convexity testers (`prelims.tex:79-91`).
* `Papers.arxiv_2410_17958.ae_isDetOneSided_of_isOneSidedConvexityTester`: via geometric
  Hahn–Banach separation over countable rational polyhedra, any randomized algorithm that accepts
  each convex set with probability $1$ almost surely selects a deterministic zero-error one-sided
  decision tree.
* `Papers.arxiv_2410_17958.yao_minimax` (`thm:yao-minimax`, `prelims.tex:96-101`),
  `yao_two_distributions`, `oneSided_adaptive_distinguish`, and `RandNonAdaptiveAlg.amplify45`:
  Yao's minimax principle and majority-vote confidence amplification.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_17958

/-! ### Euclidean space, Gaussian volume, and distance to convexity -/

/-- Ambient $n$-dimensional Euclidean space $\mathbb{R}^n$ equipped with the $\ell_2$ inner
product. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The standard multivariate Gaussian measure $N(0, I_n)$ on $\mathbb{R}^n$. -/
@[expose]
noncomputable def gaussianMeasure (n : ℕ) : Measure (Euc n) :=
  stdGaussian (Euc n)

theorem gaussianMeasure_eq_stdGaussian (n : ℕ) :
    gaussianMeasure n = stdGaussian (Euc n) :=
  rfl

instance isProbabilityMeasure_gaussianMeasure (n : ℕ) :
    IsProbabilityMeasure (gaussianMeasure n) := by
  unfold gaussianMeasure
  infer_instance

/-- Standard Gaussian volume $\mathrm{Vol}(K) = \Pr_{\boldsymbol{x} \sim N(0, I_n)}[\boldsymbol{x}
\in K]$ (`prelims.tex:12-15`). -/
@[expose]
noncomputable def gaussianVol {n : ℕ} (K : Set (Euc n)) : ℝ :=
  (gaussianMeasure n).real K

theorem gaussianVol_eq_measureReal {n : ℕ} (K : Set (Euc n)) :
    gaussianVol K = (gaussianMeasure n).real K :=
  rfl

theorem gaussianVol_nonneg {n : ℕ} (K : Set (Euc n)) : 0 ≤ gaussianVol K :=
  measureReal_nonneg

theorem gaussianVol_le_one {n : ℕ} (K : Set (Euc n)) : gaussianVol K ≤ 1 :=
  measureReal_le_one

@[simp]
theorem gaussianVol_empty (n : ℕ) : gaussianVol (∅ : Set (Euc n)) = 0 := by
  simp [gaussianVol]

@[simp]
theorem gaussianVol_univ (n : ℕ) : gaussianVol (univ : Set (Euc n)) = 1 := by
  simp [gaussianVol]

theorem gaussianVol_mono {n : ℕ} {A B : Set (Euc n)} (h : A ⊆ B) :
    gaussianVol A ≤ gaussianVol B :=
  measureReal_mono h

/-- The class $\mathcal{P}_{\mathrm{conv}}(n)$ of convex subsets of $\mathbb{R}^n$
(`prelims.tex:69-72`). -/
@[expose]
def Pconv (n : ℕ) : Set (Set (Euc n)) :=
  {L | Convex ℝ L}

theorem mem_Pconv_iff {n : ℕ} {L : Set (Euc n)} : L ∈ Pconv n ↔ Convex ℝ L :=
  Iff.rfl

theorem empty_mem_Pconv (n : ℕ) : (∅ : Set (Euc n)) ∈ Pconv n :=
  convex_empty

theorem univ_mem_Pconv (n : ℕ) : (univ : Set (Euc n)) ∈ Pconv n :=
  convex_univ

theorem Pconv_nonempty (n : ℕ) : (Pconv n).Nonempty :=
  ⟨∅, empty_mem_Pconv n⟩

/-- Distance of $K \subseteq \mathbb{R}^n$ to convexity with respect to $N(0, I_n)$,
$\mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) := \inf_{L \in \mathcal{P}_{\mathrm{conv}}}
\mathrm{Vol}(K \triangle L)$ (`prelims.tex:73-77`). -/
@[expose]
noncomputable def distToConvex {n : ℕ} (K : Set (Euc n)) : ℝ :=
  sInf ((fun L ↦ gaussianVol (symmDiff K L)) '' Pconv n)

private theorem bddBelow_image_Pconv {n : ℕ} (K : Set (Euc n)) :
    BddBelow ((fun L ↦ gaussianVol (symmDiff K L)) '' Pconv n) :=
  ⟨0, by rintro _ ⟨L, -, rfl⟩; exact gaussianVol_nonneg _⟩

theorem distToConvex_le_of_convex {n : ℕ} (K : Set (Euc n)) {L : Set (Euc n)}
    (hL : Convex ℝ L) : distToConvex K ≤ gaussianVol (symmDiff K L) :=
  csInf_le (bddBelow_image_Pconv K) ⟨L, hL, rfl⟩

theorem le_distToConvex_iff {n : ℕ} {K : Set (Euc n)} {ε : ℝ} :
    ε ≤ distToConvex K ↔ ∀ L ∈ Pconv n, ε ≤ gaussianVol (symmDiff K L) := by
  rw [distToConvex, le_csInf_iff (bddBelow_image_Pconv K) ((Pconv_nonempty n).image _)]
  simp

theorem distToConvex_nonneg {n : ℕ} (K : Set (Euc n)) : 0 ≤ distToConvex K :=
  le_distToConvex_iff.mpr fun _ _ ↦ gaussianVol_nonneg _

theorem distToConvex_le_one {n : ℕ} (K : Set (Euc n)) : distToConvex K ≤ 1 :=
  (distToConvex_le_of_convex K convex_empty).trans (gaussianVol_le_one _)

theorem distToConvex_eq_zero_of_convex {n : ℕ} {K : Set (Euc n)} (hK : Convex ℝ K) :
    distToConvex K = 0 :=
  le_antisymm
    ((distToConvex_le_of_convex K hK).trans_eq (by simp [symmDiff_self]))
    (distToConvex_nonneg K)

/-- Measurable-envelope helper: for any $K, L \subseteq \mathbb{R}^n$ (without requiring $L$ to be
Borel measurable), `toMeasurable` furnishes a Borel-measurable superset $M \supseteq K \triangle L$
with the exact same Gaussian volume. -/
theorem exists_measurable_superset_symmDiff {n : ℕ} (K L : Set (Euc n)) :
    ∃ M : Set (Euc n), MeasurableSet M ∧ symmDiff K L ⊆ M ∧
      gaussianVol M = gaussianVol (symmDiff K L) := by
  refine ⟨toMeasurable (gaussianMeasure n) (symmDiff K L),
    measurableSet_toMeasurable _ _, subset_toMeasurable _ _, ?_⟩
  simp [gaussianVol, measureReal_def, measure_toMeasurable]

/-! ### Orthogonal coordinate projection and cylinder dimension-lifting -/

/-- Orthogonal projection $\mathbb{R}^n \to \mathbb{R}^m$ onto the first $m \le n$ coordinates. -/
@[expose]
noncomputable def projFirst {m n : ℕ} (hmn : m ≤ n) (x : Euc n) : Euc m :=
  WithLp.toLp 2 fun i : Fin m ↦ x.ofLp (Fin.castLE hmn i)

theorem projFirst_ofLp {m n : ℕ} (hmn : m ≤ n) (x : Euc n) (i : Fin m) :
    (projFirst hmn x).ofLp i = x.ofLp (Fin.castLE hmn i) :=
  rfl

/-- `projFirst hmn` as a linear map. -/
@[expose]
noncomputable def projFirstLM {m n : ℕ} (hmn : m ≤ n) : Euc n →ₗ[ℝ] Euc m where
  toFun := projFirst hmn
  map_add' x y := by ext i; simp [projFirst]
  map_smul' c x := by ext i; simp [projFirst]

theorem projFirstLM_apply {m n : ℕ} (hmn : m ≤ n) (x : Euc n) :
    projFirstLM hmn x = projFirst hmn x :=
  rfl

@[fun_prop]
theorem continuous_projFirst {m n : ℕ} (hmn : m ≤ n) : Continuous (projFirst hmn) := by
  unfold projFirst
  fun_prop

@[fun_prop]
theorem measurable_projFirst {m n : ℕ} (hmn : m ≤ n) : Measurable (projFirst hmn) :=
  (continuous_projFirst hmn).measurable

/-- Slicing $\mathbb{R}^n$ along an auxiliary vector $z \in \mathbb{R}^{n - m}$ on the last
coordinates. -/
@[expose]
noncomputable def embedSlice {m n : ℕ} (hmn : m ≤ n) (x : Euc m) (z : Euc (n - m)) : Euc n :=
  WithLp.toLp 2 fun k : Fin n ↦
    if hk : (k : ℕ) < m then x.ofLp ⟨k, hk⟩
    else z.ofLp ⟨(k : ℕ) - m, by omega⟩

theorem embedSlice_ofLp {m n : ℕ} (hmn : m ≤ n) (x : Euc m) (z : Euc (n - m)) (k : Fin n) :
    (embedSlice hmn x z).ofLp k =
      if hk : (k : ℕ) < m then x.ofLp ⟨k, hk⟩ else z.ofLp ⟨(k : ℕ) - m, by omega⟩ :=
  rfl

@[simp]
theorem projFirst_embedSlice {m n : ℕ} (hmn : m ≤ n) (x : Euc m) (z : Euc (n - m)) :
    projFirst hmn (embedSlice hmn x z) = x := by
  ext i
  simp [projFirst, embedSlice]

/-- Splitting $\mathbb{R}^n \simeq \mathbb{R}^m \times \mathbb{R}^{n - m}$ preserves the standard
Gaussian measure. -/
theorem measurePreserving_splitGaussian {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (fun p : Euc m × Euc (n - m) ↦ embedSlice hmn p.1 p.2)
      ((gaussianMeasure m).prod (gaussianMeasure (n - m))) (gaussianMeasure n) := by
  have hm := measurePreserving_toLp_pi_gaussianReal (Fin m)
  have hd := measurePreserving_toLp_pi_gaussianReal (Fin (n - m))
  have hn := measurePreserving_toLp_pi_gaussianReal (Fin n)
  let eIdx : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    (finSumFinEquiv (m := m) (n := n - m)).trans (finCongr (by omega))
  have h1 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin m ⊕ Fin (n - m) ↦ gaussianReal 0 1)
  have h2 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin n ↦ gaussianReal 0 1) eIdx
  have hpi := h2.comp h1
  have hmeas : Measurable (fun p : Euc m × Euc (n - m) ↦ embedSlice hmn p.1 p.2) := by
    unfold embedSlice
    fun_prop
  refine ⟨hmeas, ?_⟩
  rw [gaussianMeasure, gaussianMeasure, gaussianMeasure, ← hm.map_eq, ← hd.map_eq, ← hn.map_eq,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map hmeas (by fun_prop), ← hpi.map_eq,
    Measure.map_map (by fun_prop) hpi.measurable]
  congr 1 with q : 1
  ext k
  simp only [Function.comp_apply, embedSlice, WithLp.ofLp_toLp]
  by_cases hk : (k : ℕ) < m
  · have he : eIdx (Sum.inl ⟨k, hk⟩) = k := by
      ext
      simp [eIdx]
    rw [← he]
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [he]
    simp only [hk, ↓reduceDIte]
    rfl
  · have he : eIdx (Sum.inr ⟨(k : ℕ) - m, by omega⟩) = k := by
      ext
      simp [eIdx]
      omega
    rw [← he]
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [he]
    simp only [hk, ↓reduceDIte]
    rfl

/-- Coordinate projection $\mathbb{R}^n \to \mathbb{R}^m$ preserves standard Gaussian measure. -/
theorem measurePreserving_projFirst {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (projFirst hmn) (gaussianMeasure n) (gaussianMeasure m) := by
  refine ⟨measurable_projFirst hmn, ?_⟩
  rw [← (measurePreserving_splitGaussian hmn).map_eq,
    Measure.map_map (measurable_projFirst hmn) (measurePreserving_splitGaussian hmn).measurable]
  have hcomp : (projFirst hmn ∘ fun p : Euc m × Euc (n - m) ↦ embedSlice hmn p.1 p.2) =
      Prod.fst := by
    funext p
    exact projFirst_embedSlice hmn p.1 p.2
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- Every integrable real function on a probability space attains a value at most its
expectation, and symmetrically a value at least its expectation. -/
theorem exists_le_integral_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ ω : Ω, g ω ≤ ∫ ω', g ω' ∂μ := by
  by_contra! hlt
  have hsub : Integrable (fun ω ↦ g ω - ∫ ω', g ω' ∂μ) μ := hg.sub (integrable_const _)
  have hpos : 0 < ∫ ω, (g ω - ∫ ω', g ω' ∂μ) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun ω ↦ sub_nonneg.mpr (hlt ω).le) hsub]
    have hsupp : Function.support (fun ω ↦ g ω - ∫ ω', g ω' ∂μ) = univ :=
      eq_univ_of_forall fun ω ↦ sub_ne_zero.mpr (hlt ω).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_self] at hpos
  exact lt_irrefl 0 hpos

theorem exists_ge_integral_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ ω : Ω, ∫ ω', g ω' ∂μ ≤ g ω := by
  obtain ⟨ω, hω⟩ := exists_le_integral_prob μ hg.neg
  refine ⟨ω, ?_⟩
  change -g ω ≤ ∫ ω', -g ω' ∂μ at hω
  rw [integral_neg] at hω
  linarith

/-- **Cylinder invariance of distance to convexity**: lifting any subset $K \subseteq \mathbb{R}^m$
to the cylinder $\pi_1^{-1}(K) \subseteq \mathbb{R}^n$ ($m \le n$) preserves `distToConvex`
identically. -/
theorem distToConvex_preimage_projFirst {m n : ℕ} (hmn : m ≤ n) (K : Set (Euc m)) :
    distToConvex (projFirst hmn ⁻¹' K) = distToConvex K := by
  apply le_antisymm
  · refine le_distToConvex_iff.mpr fun L hL ↦ ?_
    have hL' : Convex ℝ (projFirst hmn ⁻¹' L) := hL.linear_preimage (projFirstLM hmn)
    refine (distToConvex_le_of_convex (projFirst hmn ⁻¹' K) hL').trans ?_
    obtain ⟨M, hMm, hsub, hvol⟩ := exists_measurable_superset_symmDiff K L
    have hpre : symmDiff (projFirst hmn ⁻¹' K) (projFirst hmn ⁻¹' L) ⊆ projFirst hmn ⁻¹' M := by
      intro x hx
      apply hsub
      simpa [symmDiff] using hx
    calc gaussianVol (symmDiff (projFirst hmn ⁻¹' K) (projFirst hmn ⁻¹' L))
        ≤ gaussianVol (projFirst hmn ⁻¹' M) := gaussianVol_mono hpre
      _ = gaussianVol M := by
          unfold gaussianVol
          exact (measurePreserving_projFirst hmn).measureReal_preimage hMm.nullMeasurableSet
      _ = gaussianVol (symmDiff K L) := hvol
  · refine le_distToConvex_iff.mpr fun L' hL' ↦ ?_
    obtain ⟨M', hM'm, hsub', hvol'⟩ :=
      exists_measurable_superset_symmDiff (projFirst hmn ⁻¹' K) L'
    have hmp := measurePreserving_splitGaussian hmn
    let g : Euc (n - m) → ℝ :=
      fun z ↦ (gaussianMeasure m).real {x | embedSlice hmn x z ∈ M'}
    have hmeasE : MeasurableSet {p : Euc m × Euc (n - m) | embedSlice hmn p.1 p.2 ∈ M'} :=
      hM'm.preimage hmp.measurable
    have hgm : Measurable g := by
      unfold g
      simp only [measureReal_def]
      exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hmeasE)
    have hgi : Integrable g (gaussianMeasure (n - m)) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
    have hlint : ∫⁻ z, gaussianMeasure m {x | embedSlice hmn x z ∈ M'} ∂gaussianMeasure (n - m) =
        gaussianMeasure n M' :=
      (Measure.prod_apply_symm hmeasE).symm.trans (hmp.measure_preimage hM'm.nullMeasurableSet)
    have hint : ∫ z, g z ∂gaussianMeasure (n - m) = gaussianVol M' := by
      unfold g gaussianVol
      simp only [measureReal_def]
      exact (integral_toReal (measurable_measure_prodMk_right hmeasE).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans (congrArg ENNReal.toReal hlint)
    obtain ⟨z₀, hz₀⟩ := exists_le_integral_prob (gaussianMeasure (n - m)) hgi
    rw [hint] at hz₀
    let Lz : Set (Euc m) := {x | embedSlice hmn x z₀ ∈ L'}
    have hLz : Convex ℝ Lz := by
      intro x hx y hy a b ha hb hab
      have hlin : embedSlice hmn (a • x + b • y) z₀ =
          a • embedSlice hmn x z₀ + b • embedSlice hmn y z₀ := by
        ext k
        simp only [embedSlice, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs with hk
        · rfl
        · have hk' : (k : ℕ) - m < n - m := by omega
          linear_combination -(z₀.ofLp ⟨(k : ℕ) - m, hk'⟩) * hab
      change embedSlice hmn (a • x + b • y) z₀ ∈ L'
      rw [hlin]
      exact mem_Pconv_iff.1 hL' hx hy ha hb hab
    have hslice : symmDiff K Lz ⊆ {x | embedSlice hmn x z₀ ∈ M'} := by
      intro x hx
      apply hsub'
      simpa [Lz, symmDiff, projFirst_embedSlice] using hx
    calc distToConvex K
        ≤ gaussianVol (symmDiff K Lz) := distToConvex_le_of_convex K hLz
      _ ≤ g z₀ := gaussianVol_mono hslice
      _ ≤ gaussianVol M' := hz₀
      _ = gaussianVol (symmDiff (projFirst hmn ⁻¹' K) L') := hvol'

/-! ### Deterministic and randomized membership-query algorithms -/

/-- A deterministic adaptive query algorithm on $\mathbb{R}^n$ is a binary decision tree
querying points $x \in \mathbb{R}^n$ and outputting `Bool` (`true` = accept, `false` = reject). -/
abbrev DetAdaptiveAlg (n : ℕ) : Type :=
  Cslib.DecisionTree (Euc n) Bool

/-- Evaluate a deterministic adaptive query algorithm `T` on target set
$K \subseteq \mathbb{R}^n$. -/
@[expose]
noncomputable def evalSet {n : ℕ} (T : DetAdaptiveAlg n) (K : Set (Euc n)) : Bool :=
  T.eval fun x ↦ @decide (x ∈ K) (Classical.propDecidable _)

theorem evalSet_leaf {n : ℕ} (o : Bool) (K : Set (Euc n)) :
    evalSet (.leaf o) K = o :=
  rfl

theorem evalSet_node {n : ℕ} (x : Euc n) (tF tT : DetAdaptiveAlg n) (K : Set (Euc n)) :
    evalSet (.node x tF tT) K =
      cond (@decide (x ∈ K) (Classical.propDecidable _)) (evalSet tT K) (evalSet tF K) :=
  rfl

/-- The finite set of points queried by `T` along its execution path on $K$. -/
@[expose]
noncomputable def queriesSet {n : ℕ} (T : DetAdaptiveAlg n) (K : Set (Euc n)) : Finset (Euc n) :=
  @Cslib.DecisionTree.queries (Euc n) Bool (Classical.decEq _) T fun x ↦
    @decide (x ∈ K) (Classical.propDecidable _)

theorem queriesSet_leaf {n : ℕ} (o : Bool) (K : Set (Euc n)) :
    queriesSet (.leaf o) K = ∅ :=
  rfl

theorem mem_queriesSet_node {n : ℕ} {x z : Euc n} {tF tT : DetAdaptiveAlg n}
    {K : Set (Euc n)} :
    z ∈ queriesSet (.node x tF tT) K ↔
      z = x ∨ z ∈ cond (@decide (x ∈ K) (Classical.propDecidable _))
        (queriesSet tT K) (queriesSet tF K) := by
  classical
  simp only [queriesSet, Cslib.DecisionTree.queries_node, Finset.mem_insert]

theorem card_queriesSet_le_depth {n : ℕ} (T : DetAdaptiveAlg n) (K : Set (Euc n)) :
    (queriesSet T K).card ≤ T.depth :=
  @Cslib.DecisionTree.card_queries_le_depth (Euc n) Bool (Classical.decEq _) T _

theorem evalSet_eq_of_agree {n : ℕ} (T : DetAdaptiveAlg n) {K L : Set (Euc n)}
    (h : ∀ x ∈ queriesSet T K, (x ∈ L ↔ x ∈ K)) : evalSet T L = evalSet T K := by
  apply @Cslib.DecisionTree.eval_eq_of_forall_mem_queries (Euc n) Bool (Classical.decEq _) T
  intro x hx
  exact decide_eq_decide.2 (h x hx)

/-- A deterministic algorithm has one-sided error if it accepts every convex set
(`one-sided-adaptive-2.tex:383-396`). -/
@[expose]
def IsDetOneSided {n : ℕ} (T : DetAdaptiveAlg n) : Prop :=
  ∀ L ∈ Pconv n, evalSet T L = true

/-- Step-indexed query extractor along a bit-history `b` of length `k`, returning `0` once `T`
has reached a leaf. -/
@[expose]
def queryAtHistory {n : ℕ} : ∀ {k : ℕ}, DetAdaptiveAlg n → (Fin k → Bool) → Euc n
  | _, .leaf _, _ => 0
  | 0, .node x _ _, _ => x
  | _ + 1, .node _ tF tT, b =>
      cond (b 0) (queryAtHistory tT (fun i ↦ b i.succ)) (queryAtHistory tF (fun i ↦ b i.succ))

theorem queryAtHistory_zero_node {n : ℕ} (x : Euc n) (tF tT : DetAdaptiveAlg n)
    (b : Fin 0 → Bool) :
    queryAtHistory (k := 0) (.node x tF tT) b = x :=
  rfl

/-- Leaf output reached along a full depth-`q` bit-history `b`. -/
@[expose]
def outAtHistory {n : ℕ} : ∀ {q : ℕ}, DetAdaptiveAlg n → (Fin q → Bool) → Bool
  | _, .leaf o, _ => o
  | 0, .node _ tF _, _ => outAtHistory (q := 0) tF Fin.elim0
  | _ + 1, .node _ tF tT, b =>
      cond (b 0) (outAtHistory tT (fun i ↦ b i.succ)) (outAtHistory tF (fun i ↦ b i.succ))

/-- History of length `q` generated by running `T` on $K$. -/
@[expose]
noncomputable def historyOf {n : ℕ} : ∀ (q : ℕ), DetAdaptiveAlg n → Set (Euc n) → (Fin q → Bool)
  | 0, _, _ => Fin.elim0
  | q + 1, T, K =>
      let b0 := @decide (queryAtHistory (k := 0) T Fin.elim0 ∈ K) (Classical.propDecidable _)
      Fin.cons b0 (historyOf q
        (match T with
          | .leaf o => .leaf o
          | .node _ tF tT => cond b0 tT tF) K)

theorem historyOf_succ_node {n q : ℕ} (x : Euc n) (tF tT : DetAdaptiveAlg n)
    (K : Set (Euc n)) :
    historyOf (q + 1) (.node x tF tT) K =
      let b0 := @decide (x ∈ K) (Classical.propDecidable _)
      Fin.cons b0 (historyOf q (cond b0 tT tF) K) :=
  rfl

theorem evalSet_eq_outAtHistory {n : ℕ} :
    ∀ {q : ℕ} (T : DetAdaptiveAlg n) (_ : T.depth ≤ q) (K : Set (Euc n)),
      evalSet T K = outAtHistory T (historyOf q T K)
  | _, .leaf _, _, _ => rfl
  | 0, .node _ _ _, h, _ => by simp at h
  | q + 1, .node x tF tT, h, K => by
      simp only [Cslib.DecisionTree.depth_node, Nat.add_le_add_iff_right, max_le_iff] at h
      rw [evalSet, Cslib.DecisionTree.eval_node]
      by_cases hx : x ∈ K
      · simp only [hx, decide_true, Bool.cond_true, historyOf, queryAtHistory, outAtHistory,
          Fin.cons_zero, Fin.cons_succ]
        exact evalSet_eq_outAtHistory tT h.2 K
      · simp only [hx, decide_false, Bool.cond_false, historyOf, queryAtHistory, outAtHistory,
          Fin.cons_zero, Fin.cons_succ]
        exact evalSet_eq_outAtHistory tF h.1 K

/-- Stepwise construction of `historyOf` purely from `queryAtHistory` prefixes. -/
@[expose]
noncomputable def prefixHistory {n : ℕ} (T : DetAdaptiveAlg n) (K : Set (Euc n)) :
    ∀ k : ℕ, Fin k → Bool
  | 0 => Fin.elim0
  | k + 1 =>
      let prev := prefixHistory T K k
      Fin.snoc prev (@decide (queryAtHistory T prev ∈ K) (Classical.propDecidable _))

theorem prefixHistory_succ {n : ℕ} (T : DetAdaptiveAlg n) (K : Set (Euc n)) (k : ℕ) :
    prefixHistory T K (k + 1) =
      Fin.snoc (prefixHistory T K k)
        (@decide (queryAtHistory T (prefixHistory T K k) ∈ K) (Classical.propDecidable _)) :=
  rfl

private theorem queryAtHistory_snoc_step {n : ℕ} :
    ∀ (k : ℕ) (T : DetAdaptiveAlg n) (b : Fin k → Bool) (c : Bool),
      queryAtHistory (k := k + 1) T (Fin.cons c b) =
        queryAtHistory (k := k)
          (match T with | .leaf o => .leaf o | .node _ tF tT => cond c tT tF) b
  | _, .leaf _, _, _ => by simp [queryAtHistory]
  | _, .node _ tF tT, b, false => by simp [queryAtHistory]
  | _, .node _ tF tT, b, true => by simp [queryAtHistory]

private theorem prefixHistory_succ_cons {n : ℕ} (K : Set (Euc n)) :
    ∀ (k : ℕ) (T : DetAdaptiveAlg n),
      prefixHistory T K (k + 1) =
        let b0 := @decide (queryAtHistory (k := 0) T Fin.elim0 ∈ K) (Classical.propDecidable _)
        Fin.cons b0 (prefixHistory
          (match T with | .leaf o => .leaf o | .node _ tF tT => cond b0 tT tF) K k)
  | 0, T => by
      ext i
      fin_cases i
      rfl
  | k + 1, T => by
      let b0 := @decide (queryAtHistory (k := 0) T Fin.elim0 ∈ K) (Classical.propDecidable _)
      let T' : DetAdaptiveAlg n := match T with
        | .leaf o => .leaf o
        | .node _ tF tT => cond b0 tT tF
      have ih : prefixHistory T K (k + 1) = Fin.cons b0 (prefixHistory T' K k) :=
        prefixHistory_succ_cons K k T
      have hq : queryAtHistory T (prefixHistory T K (k + 1)) =
          queryAtHistory T' (prefixHistory T' K k) := by
        rw [ih, queryAtHistory_snoc_step]
      have hd : @decide (queryAtHistory T (prefixHistory T K (k + 1)) ∈ K)
            (Classical.propDecidable _) =
          @decide (queryAtHistory T' (prefixHistory T' K k) ∈ K) (Classical.propDecidable _) := by
        simp [hq]
      change Fin.snoc (α := fun _ ↦ Bool) (prefixHistory T K (k + 1))
          (@decide (queryAtHistory T (prefixHistory T K (k + 1)) ∈ K) (Classical.propDecidable _)) =
        Fin.cons b0 (Fin.snoc (α := fun _ ↦ Bool) (prefixHistory T' K k)
          (@decide (queryAtHistory T' (prefixHistory T' K k) ∈ K) (Classical.propDecidable _)))
      rw [hd, ih]
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ,
          Fin.snoc_last]
      · cases j using Fin.cases with
        | zero =>
            rw [Fin.snoc_castSucc, show (0 : Fin (k + 1)).castSucc = 0 from rfl,
              Fin.cons_zero, Fin.cons_zero]
        | succ j =>
            rw [Fin.snoc_castSucc, Fin.cons_succ,
              show j.succ.castSucc = j.castSucc.succ from rfl,
              Fin.cons_succ, Fin.snoc_castSucc]

theorem historyOf_eq_prefixHistory {n : ℕ} (q : ℕ) (T : DetAdaptiveAlg n) (K : Set (Euc n)) :
    historyOf q T K = prefixHistory T K q := by
  induction q generalizing T with
  | zero => ext i; exact i.elim0
  | succ q ih =>
      rw [prefixHistory_succ_cons, historyOf.eq_def]
      dsimp only
      simp only [ih]

/-- A deterministic non-adaptive $q$-query algorithm on $\mathbb{R}^n$: chooses $q$ query points
upfront and applies a Boolean decision rule to the $q$ oracle answers (`intro.tex:47`). -/
structure DetNonAdaptiveAlg (n q : ℕ) where
  /-- The $q$ non-adaptive query points in $\mathbb{R}^n$. -/
  queries : Fin q → Euc n
  /-- Post-processing rule mapping the $q$ membership bits to `Bool` (`true` = accept). -/
  decideOut : (Fin q → Bool) → Bool

/-- Evaluate a deterministic non-adaptive algorithm on $K \subseteq \mathbb{R}^n$. -/
@[expose]
noncomputable def DetNonAdaptiveAlg.evalSet {n q : ℕ} (A : DetNonAdaptiveAlg n q)
    (K : Set (Euc n)) : Bool :=
  A.decideOut fun i ↦ @decide (A.queries i ∈ K) (Classical.propDecidable _)

theorem DetNonAdaptiveAlg.evalSet_eq {n q : ℕ} (A : DetNonAdaptiveAlg n q) (K : Set (Euc n)) :
    A.evalSet K = A.decideOut fun i ↦ @decide (A.queries i ∈ K) (Classical.propDecidable _) :=
  rfl

/-- Direct complete-tree realization of a deterministic non-adaptive $q$-query algorithm. -/
@[expose]
def nonAdaptiveToTree {n : ℕ} :
    ∀ {q : ℕ}, (Fin q → Euc n) → ((Fin q → Bool) → Bool) → DetAdaptiveAlg n
  | 0, _, f => .leaf (f Fin.elim0)
  | _ + 1, pts, f =>
      .node (pts 0)
        (nonAdaptiveToTree (fun i ↦ pts i.succ) (fun r ↦ f (Fin.cons false r)))
        (nonAdaptiveToTree (fun i ↦ pts i.succ) (fun r ↦ f (Fin.cons true r)))

/-- Canonical embedding of a deterministic non-adaptive $q$-query algorithm as a depth-$q$
adaptive decision tree. -/
@[expose]
def DetNonAdaptiveAlg.toAdaptive {n q : ℕ} (A : DetNonAdaptiveAlg n q) : DetAdaptiveAlg n :=
  nonAdaptiveToTree A.queries A.decideOut

theorem DetNonAdaptiveAlg.depth_toAdaptive_le {n q : ℕ} (A : DetNonAdaptiveAlg n q) :
    A.toAdaptive.depth ≤ q := by
  unfold toAdaptive
  have hd : ∀ {m : ℕ} (pts : Fin m → Euc n) (f : (Fin m → Bool) → Bool),
      (nonAdaptiveToTree pts f).depth = m := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro pts f; simp [nonAdaptiveToTree, ih]
  exact (hd _ _).le

theorem DetNonAdaptiveAlg.evalSet_toAdaptive {n q : ℕ} (A : DetNonAdaptiveAlg n q)
    (K : Set (Euc n)) : Papers.arxiv_2410_17958.evalSet A.toAdaptive K = A.evalSet K := by
  classical
  unfold toAdaptive DetNonAdaptiveAlg.evalSet
  have he : ∀ {m : ℕ} (pts : Fin m → Euc n) (f : (Fin m → Bool) → Bool),
      Papers.arxiv_2410_17958.evalSet (nonAdaptiveToTree pts f) K =
        f fun i ↦ decide (pts i ∈ K) := by
    intro m
    induction m with
    | zero =>
        intro pts f
        dsimp [nonAdaptiveToTree, Papers.arxiv_2410_17958.evalSet, Cslib.DecisionTree.eval]
        congr 1
        ext i
        exact i.elim0
    | succ m ih =>
        intro pts f
        rw [nonAdaptiveToTree, Papers.arxiv_2410_17958.evalSet, Cslib.DecisionTree.eval_node]
        cases h0 : decide (pts 0 ∈ K) <;>
        · simp only [Bool.cond_false, Bool.cond_true]
          change Papers.arxiv_2410_17958.evalSet _ K = _
          rw [ih]
          congr 1 with i
          cases i using Fin.cases <;> simp [h0]
  exact he _ _

/-- Measurability helper for finite-index selection `p ↦ F (g p) p` when `ι` is countable. -/
private theorem measurable_select_fintype {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {g : α → ι} (hg : Measurable g) {F : ι → α → β} (hF : ∀ i, Measurable (F i)) :
    Measurable fun a ↦ F (g a) a := by
  intro s hs
  have hpre : (fun a ↦ F (g a) a) ⁻¹' s = ⋃ i : ι, (g ⁻¹' {i}) ∩ (F i ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨g a, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ hi ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hg (measurableSet_singleton i)).inter (hF i hs)

/-- A randomized $q$-query adaptive algorithm on $\mathbb{R}^n$, parameterized over an arbitrary
probability space `(State, coin)` so both discrete-coin (`PMF`) and continuous-coin (e.g.
Gaussian sample-based) testers are covered. -/
structure RandAdaptiveAlg (n q : ℕ) where
  /-- Internal randomness sample space. -/
  State : Type
  /-- Measurable space on internal coins. -/
  instMeas : MeasurableSpace State
  /-- Probability distribution over internal coins. -/
  coin : Measure State
  /-- `coin` is a probability measure. -/
  isProb : IsProbabilityMeasure coin
  /-- Decision tree executed on coin outcome `ω`. -/
  tree : State → DetAdaptiveAlg n
  /-- Worst-case query bound `≤ q` on every coin outcome. -/
  depth_le : ∀ ω, (tree ω).depth ≤ q
  /-- Stepwise query measurability in the internal coin. -/
  measurable_query : ∀ {k : ℕ} (b : Fin k → Bool),
    @Measurable State (Euc n) instMeas _ fun ω ↦ queryAtHistory (tree ω) b
  /-- Leaf-decision measurability in the internal coin. -/
  measurable_out : ∀ (b : Fin q → Bool),
    @Measurable State Bool instMeas _ fun ω ↦ outAtHistory (tree ω) b

attribute [instance] RandAdaptiveAlg.instMeas RandAdaptiveAlg.isProb

/-- Acceptance probability of a randomized adaptive algorithm `A` on $K \subseteq \mathbb{R}^n$. -/
@[expose]
noncomputable def RandAdaptiveAlg.acceptProb {n q : ℕ} (A : RandAdaptiveAlg n q)
    (K : Set (Euc n)) : ℝ :=
  A.coin.real {ω | evalSet (A.tree ω) K = true}

theorem RandAdaptiveAlg.acceptProb_eq_measureReal {n q : ℕ} (A : RandAdaptiveAlg n q)
    (K : Set (Euc n)) :
    A.acceptProb K = A.coin.real {ω | evalSet (A.tree ω) K = true} :=
  rfl

/-- Rejection probability of a randomized adaptive algorithm `A` on $K \subseteq \mathbb{R}^n$. -/
@[expose]
noncomputable def RandAdaptiveAlg.rejectProb {n q : ℕ} (A : RandAdaptiveAlg n q)
    (K : Set (Euc n)) : ℝ :=
  A.coin.real {ω | evalSet (A.tree ω) K = false}

theorem RandAdaptiveAlg.rejectProb_eq_measureReal {n q : ℕ} (A : RandAdaptiveAlg n q)
    (K : Set (Euc n)) :
    A.rejectProb K = A.coin.real {ω | evalSet (A.tree ω) K = false} :=
  rfl

/-- Joint measurability of adaptive execution `(ω_coin, ω_inst) ↦ evalSet (A.tree ω_coin)
(inst ω_inst)` whenever instance membership is jointly measurable. -/
theorem RandAdaptiveAlg.measurable_evalSet_prod {n q : ℕ} (A : RandAdaptiveAlg n q)
    {Ω : Type*} [MeasurableSpace Ω] {inst : Ω → Set (Euc n)}
    (hinst : Measurable fun p : Ω × Euc n ↦ @decide (p.2 ∈ inst p.1) (Classical.propDecidable _)) :
    Measurable fun p : A.State × Ω ↦ evalSet (A.tree p.1) (inst p.2) := by
  classical
  have hpref : ∀ k : ℕ,
      Measurable fun p : A.State × Ω ↦ prefixHistory (A.tree p.1) (inst p.2) k := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
        have hq : Measurable fun p : A.State × Ω ↦
            queryAtHistory (A.tree p.1) (prefixHistory (A.tree p.1) (inst p.2) k) :=
          measurable_select_fintype ih fun b ↦ (A.measurable_query b).comp measurable_fst
        have hmem : Measurable fun p : A.State × Ω ↦
            decide (queryAtHistory (A.tree p.1) (prefixHistory (A.tree p.1) (inst p.2) k) ∈
              inst p.2) :=
          hinst.comp (measurable_snd.prodMk hq)
        exact Measurable.of_eval fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [prefixHistory, Fin.snoc_last]
            exact hmem
          · simp only [prefixHistory, Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp ih
  have heq : (fun p : A.State × Ω ↦ evalSet (A.tree p.1) (inst p.2)) =
      fun p : A.State × Ω ↦ outAtHistory (A.tree p.1) (prefixHistory (A.tree p.1) (inst p.2) q)
        := by
    funext p
    rw [evalSet_eq_outAtHistory (A.tree p.1) (A.depth_le p.1), historyOf_eq_prefixHistory]
  rw [heq]
  exact measurable_select_fintype (hpref q) fun b ↦ (A.measurable_out b).comp measurable_fst

theorem RandAdaptiveAlg.measurable_evalSet_of_measurableSet {n q : ℕ} (A : RandAdaptiveAlg n q)
    {K : Set (Euc n)} (hK : MeasurableSet K) :
    Measurable fun ω : A.State ↦ evalSet (A.tree ω) K := by
  classical
  have hinst : Measurable fun p : Unit × Euc n ↦ decide (p.2 ∈ K) := by
    have hdec : (fun p : Unit × Euc n ↦ decide (p.2 ∈ K)) =
        fun p ↦ @ite _ (p.2 ∈ K) (Classical.propDecidable _) true false := by
      funext p
      by_cases hx : p.2 ∈ K <;> simp [hx]
    rw [hdec]
    exact Measurable.ite (hK.preimage measurable_snd) measurable_const measurable_const
  exact (A.measurable_evalSet_prod (inst := fun _ : Unit ↦ K) hinst).comp
    (measurable_id.prodMk (measurable_const (a := ())))

/-- Pull back a $q$-query adaptive algorithm on $\mathbb{R}^n$ ($m \le n$) to $\mathbb{R}^m$ via
cylinder lifting `projFirst hmn ⁻¹' K`. -/
@[expose]
noncomputable def RandAdaptiveAlg.pullbackProjFirst {m n q : ℕ} (hmn : m ≤ n)
    (A : RandAdaptiveAlg n q) : RandAdaptiveAlg m q where
  State := A.State
  instMeas := A.instMeas
  coin := A.coin
  isProb := A.isProb
  tree ω := (A.tree ω).mapQueries (projFirst hmn)
  depth_le ω := by simpa using A.depth_le ω
  measurable_query {k} b := by
    have hmap : ∀ (T : DetAdaptiveAlg n) {l : ℕ} (c : Fin l → Bool),
        queryAtHistory (T.mapQueries (projFirst hmn)) c = projFirst hmn (queryAtHistory T c) := by
      intro T
      induction T with
      | leaf o =>
          intro l c
          simp [Cslib.DecisionTree.mapQueries, queryAtHistory,
            show projFirst hmn 0 = 0 from map_zero (projFirstLM hmn)]
      | node x tF tT ihF ihT =>
          intro l c
          cases l with
          | zero => simp [Cslib.DecisionTree.mapQueries, queryAtHistory]
          | succ l =>
              cases hc : c 0 <;>
                simp [Cslib.DecisionTree.mapQueries, queryAtHistory, hc, ihF, ihT]
    simp_rw [hmap]
    exact (measurable_projFirst hmn).comp (A.measurable_query b)
  measurable_out b := by
    have hout : ∀ (T : DetAdaptiveAlg n) {l : ℕ} (c : Fin l → Bool),
        outAtHistory (T.mapQueries (projFirst hmn)) c = outAtHistory T c := by
      intro T
      induction T with
      | leaf o => intro l c; rfl
      | node x tF tT ihF ihT =>
          intro l c
          cases l with
          | zero => simp [Cslib.DecisionTree.mapQueries, outAtHistory, ihF]
          | succ l =>
              cases hc : c 0 <;>
                simp [Cslib.DecisionTree.mapQueries, outAtHistory, hc, ihF, ihT]
    simp_rw [hout]
    exact A.measurable_out b

theorem RandAdaptiveAlg.acceptProb_pullbackProjFirst {m n q : ℕ} (hmn : m ≤ n)
    (A : RandAdaptiveAlg n q) (K : Set (Euc m)) :
    (A.pullbackProjFirst hmn).acceptProb K = A.acceptProb (projFirst hmn ⁻¹' K) := by
  classical
  have hfn : ((fun x ↦ decide (x ∈ K)) ∘ projFirst hmn) =
      fun x ↦ decide (x ∈ projFirst hmn ⁻¹' K) := by
    funext x
    simp
  unfold acceptProb
  simp only [pullbackProjFirst, evalSet, Cslib.DecisionTree.eval_mapQueries, hfn]
  rfl

theorem RandAdaptiveAlg.rejectProb_pullbackProjFirst {m n q : ℕ} (hmn : m ≤ n)
    (A : RandAdaptiveAlg n q) (K : Set (Euc m)) :
    (A.pullbackProjFirst hmn).rejectProb K = A.rejectProb (projFirst hmn ⁻¹' K) := by
  classical
  have hfn : ((fun x ↦ decide (x ∈ K)) ∘ projFirst hmn) =
      fun x ↦ decide (x ∈ projFirst hmn ⁻¹' K) := by
    funext x
    simp
  unfold rejectProb
  simp only [pullbackProjFirst, evalSet, Cslib.DecisionTree.eval_mapQueries, hfn]
  rfl

/-- A randomized $q$-query non-adaptive algorithm on $\mathbb{R}^n$ (`prelims.tex:79-95`). -/
structure RandNonAdaptiveAlg (n q : ℕ) where
  /-- Internal randomness sample space. -/
  State : Type
  /-- Measurable space on internal coins. -/
  instMeas : MeasurableSpace State
  /-- Probability distribution over internal coins. -/
  coin : Measure State
  /-- `coin` is a probability measure. -/
  isProb : IsProbabilityMeasure coin
  /-- Deterministic $q$-query non-adaptive algorithm selected on coin outcome `ω`. -/
  run : State → DetNonAdaptiveAlg n q
  /-- Measurability of each query point in the internal coin. -/
  measurable_queries : ∀ i : Fin q,
    @Measurable State (Euc n) instMeas _ fun ω ↦ (run ω).queries i
  /-- Measurability of the Boolean decision rule on each fixed response vector. -/
  measurable_decideOut : ∀ r : Fin q → Bool,
    @Measurable State Bool instMeas _ fun ω ↦ (run ω).decideOut r

attribute [instance] RandNonAdaptiveAlg.instMeas RandNonAdaptiveAlg.isProb

/-- Acceptance probability of a randomized non-adaptive algorithm on $K \subseteq \mathbb{R}^n$. -/
@[expose]
noncomputable def RandNonAdaptiveAlg.acceptProb {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (K : Set (Euc n)) : ℝ :=
  A.coin.real {ω | (A.run ω).evalSet K = true}

theorem RandNonAdaptiveAlg.acceptProb_eq_measureReal {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (K : Set (Euc n)) :
    A.acceptProb K = A.coin.real {ω | (A.run ω).evalSet K = true} :=
  rfl

/-- Rejection probability of a randomized non-adaptive algorithm on $K \subseteq \mathbb{R}^n$. -/
@[expose]
noncomputable def RandNonAdaptiveAlg.rejectProb {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (K : Set (Euc n)) : ℝ :=
  A.coin.real {ω | (A.run ω).evalSet K = false}

theorem RandNonAdaptiveAlg.rejectProb_eq_measureReal {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (K : Set (Euc n)) :
    A.rejectProb K = A.coin.real {ω | (A.run ω).evalSet K = false} :=
  rfl

/-- Joint measurability of `(ω_coin, ω_inst) ↦ (A.run ω_coin).evalSet (inst ω_inst)` whenever
instance membership `(ω_inst, x) ↦ decide (x ∈ inst ω_inst)` is jointly measurable. -/
theorem RandNonAdaptiveAlg.measurable_evalSet_prod {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    {Ω : Type*} [MeasurableSpace Ω] {inst : Ω → Set (Euc n)}
    (hinst : Measurable fun p : Ω × Euc n ↦ @decide (p.2 ∈ inst p.1) (Classical.propDecidable _)) :
    Measurable fun p : A.State × Ω ↦ (A.run p.1).evalSet (inst p.2) := by
  classical
  have hresp : Measurable fun p : A.State × Ω ↦
      fun i : Fin q ↦ decide ((A.run p.1).queries i ∈ inst p.2) :=
    Measurable.of_eval fun i ↦
      hinst.comp (measurable_snd.prodMk ((A.measurable_queries i).comp measurable_fst))
  exact measurable_select_fintype hresp fun r ↦ (A.measurable_decideOut r).comp measurable_fst

theorem RandNonAdaptiveAlg.measurable_evalSet_of_measurableSet {n q : ℕ}
    (A : RandNonAdaptiveAlg n q) {K : Set (Euc n)} (hK : MeasurableSet K) :
    Measurable fun ω : A.State ↦ (A.run ω).evalSet K := by
  classical
  have hinst : Measurable fun p : Unit × Euc n ↦ decide (p.2 ∈ K) := by
    have hdec : (fun p : Unit × Euc n ↦ decide (p.2 ∈ K)) =
        fun p ↦ @ite _ (p.2 ∈ K) (Classical.propDecidable _) true false := by
      funext p
      by_cases hx : p.2 ∈ K <;> simp [hx]
    rw [hdec]
    exact Measurable.ite (hK.preimage measurable_snd) measurable_const measurable_const
  exact (A.measurable_evalSet_prod (inst := fun _ : Unit ↦ K) hinst).comp
    (measurable_id.prodMk (measurable_const (a := ())))

/-- Embed any randomized $q$-query non-adaptive algorithm as a randomized $q$-query adaptive
algorithm with identical acceptance and rejection probabilities on all sets. -/
@[expose]
noncomputable def RandNonAdaptiveAlg.toAdaptive {n q : ℕ}
    (A : RandNonAdaptiveAlg n q) : RandAdaptiveAlg n q where
  State := A.State
  instMeas := A.instMeas
  coin := A.coin
  isProb := A.isProb
  tree ω := (A.run ω).toAdaptive
  depth_le ω := (A.run ω).depth_toAdaptive_le
  measurable_query {k} b := by
    have hq : ∀ {m : ℕ} (pts : Fin m → Euc n) (f : (Fin m → Bool) → Bool)
        {l : ℕ} (c : Fin l → Bool),
        queryAtHistory (nonAdaptiveToTree pts f) c =
          if hl : l < m then pts ⟨l, hl⟩ else 0 := by
      intro m
      induction m with
      | zero => intro _ _ l _; simp [nonAdaptiveToTree, queryAtHistory]
      | succ m ih =>
          intro pts f l c
          cases l with
          | zero => simp [nonAdaptiveToTree, queryAtHistory]
          | succ l =>
              cases hc : c 0 <;>
                simp [nonAdaptiveToTree, queryAtHistory, hc, ih, Fin.succ]
    simp_rw [DetNonAdaptiveAlg.toAdaptive, hq]
    by_cases hk : k < q
    · simp [hk, A.measurable_queries ⟨k, hk⟩]
    · simp [hk, measurable_const]
  measurable_out b := by
    have ho : ∀ {m : ℕ} (pts : Fin m → Euc n) (f : (Fin m → Bool) → Bool)
        (c : Fin m → Bool),
        outAtHistory (nonAdaptiveToTree pts f) c = f c := by
      intro m
      induction m with
      | zero =>
          intro _ f c
          simp [nonAdaptiveToTree, outAtHistory, Subsingleton.elim Fin.elim0 c]
      | succ m ih =>
          intro pts f c
          cases hc : c 0 <;>
          · simp only [nonAdaptiveToTree, outAtHistory, hc, Bool.cond_false, Bool.cond_true, ih]
            congr 1 with i
            cases i using Fin.cases <;> simp [hc]
    simp_rw [DetNonAdaptiveAlg.toAdaptive, ho]
    exact A.measurable_decideOut b

theorem RandNonAdaptiveAlg.acceptProb_toAdaptive {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (K : Set (Euc n)) : A.toAdaptive.acceptProb K = A.acceptProb K := by
  unfold RandAdaptiveAlg.acceptProb RandNonAdaptiveAlg.acceptProb
  congr 1
  ext ω
  simp [toAdaptive, DetNonAdaptiveAlg.evalSet_toAdaptive]

theorem RandNonAdaptiveAlg.rejectProb_toAdaptive {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (K : Set (Euc n)) : A.toAdaptive.rejectProb K = A.rejectProb K := by
  unfold RandAdaptiveAlg.rejectProb RandNonAdaptiveAlg.rejectProb
  congr 1
  ext ω
  simp [toAdaptive, DetNonAdaptiveAlg.evalSet_toAdaptive]

/-- Pull back a $q$-query non-adaptive algorithm on $\mathbb{R}^n$ ($m \le n$) to $\mathbb{R}^m$
via cylinder lifting `projFirst hmn ⁻¹' K`. -/
@[expose]
noncomputable def RandNonAdaptiveAlg.pullbackProjFirst {m n q : ℕ} (hmn : m ≤ n)
    (A : RandNonAdaptiveAlg n q) : RandNonAdaptiveAlg m q where
  State := A.State
  instMeas := A.instMeas
  coin := A.coin
  isProb := A.isProb
  run ω :=
    { queries := fun i ↦ projFirst hmn ((A.run ω).queries i)
      decideOut := (A.run ω).decideOut }
  measurable_queries i := (measurable_projFirst hmn).comp (A.measurable_queries i)
  measurable_decideOut r := A.measurable_decideOut r

theorem RandNonAdaptiveAlg.acceptProb_pullbackProjFirst {m n q : ℕ} (hmn : m ≤ n)
    (A : RandNonAdaptiveAlg n q) (K : Set (Euc m)) :
    (A.pullbackProjFirst hmn).acceptProb K = A.acceptProb (projFirst hmn ⁻¹' K) := by
  unfold acceptProb
  congr 1

theorem RandNonAdaptiveAlg.rejectProb_pullbackProjFirst {m n q : ℕ} (hmn : m ≤ n)
    (A : RandNonAdaptiveAlg n q) (K : Set (Euc m)) :
    (A.pullbackProjFirst hmn).rejectProb K = A.rejectProb (projFirst hmn ⁻¹' K) := by
  unfold rejectProb
  congr 1

/-! ### Property testers and tolerant property testers (`prelims.tex:79-91`) -/

/-- A randomized adaptive $q$-query algorithm is an **$\varepsilon$-tester for convexity** over
$N(0, I_n)$ if it accepts every convex set with probability at least $2/3$ and rejects every set
with $\mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) \ge \varepsilon$ with probability at least
$2/3$ (`prelims.tex:79-84`). -/
@[expose]
def IsConvexityTester {n q : ℕ} (A : RandAdaptiveAlg n q) (ε : ℝ) : Prop :=
  (∀ K ∈ Pconv n, 2 / 3 ≤ A.acceptProb K) ∧
    (∀ K, ε ≤ distToConvex K → 2 / 3 ≤ A.rejectProb K)

/-- A randomized adaptive $q$-query algorithm is a **one-sided $\varepsilon$-tester for
convexity** over $N(0, I_n)$ if it accepts every convex set with probability $1$ and rejects every
set with $\mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) \ge \varepsilon$ with probability at least
$2/3$ (`intro.tex:48`, `prelims.tex:79-84`, `one-sided-adaptive-2.tex:9-11`). -/
@[expose]
def IsOneSidedConvexityTester {n q : ℕ} (A : RandAdaptiveAlg n q) (ε : ℝ) : Prop :=
  (∀ K ∈ Pconv n, A.acceptProb K = 1) ∧
    (∀ K, ε ≤ distToConvex K → 2 / 3 ≤ A.rejectProb K)

theorem IsOneSidedConvexityTester.toIsConvexityTester {n q : ℕ} {A : RandAdaptiveAlg n q} {ε : ℝ}
    (h : IsOneSidedConvexityTester A ε) : IsConvexityTester A ε :=
  ⟨fun K hK ↦ by linarith [h.1 K hK], h.2⟩

theorem IsOneSidedConvexityTester.pullback {m n q : ℕ} (hmn : m ≤ n) {A : RandAdaptiveAlg n q}
    {ε : ℝ} (h : IsOneSidedConvexityTester A ε) :
    IsOneSidedConvexityTester (A.pullbackProjFirst hmn) ε := by
  refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_⟩
  · rw [A.acceptProb_pullbackProjFirst hmn]
    exact h.1 _ (hK.linear_preimage (projFirstLM hmn))
  · rw [A.rejectProb_pullbackProjFirst hmn]
    exact h.2 _ (by rwa [distToConvex_preimage_projFirst hmn])

/-- A randomized non-adaptive $q$-query algorithm is an **$\varepsilon$-tester for convexity** over
$N(0, I_n)$ (`prelims.tex:79-84`). -/
@[expose]
def IsNonAdaptiveConvexityTester {n q : ℕ} (A : RandNonAdaptiveAlg n q) (ε : ℝ) : Prop :=
  (∀ K ∈ Pconv n, 2 / 3 ≤ A.acceptProb K) ∧
    (∀ K, ε ≤ distToConvex K → 2 / 3 ≤ A.rejectProb K)

/-- A randomized non-adaptive $q$-query algorithm is an **$(\varepsilon_1, \varepsilon_2)$-tolerant
tester for convexity** over $N(0, I_n)$ (`prelims.tex:85-90`). -/
@[expose]
def IsNonAdaptiveTolerantConvexityTester {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    (ε₁ ε₂ : ℝ) : Prop :=
  (∀ K, distToConvex K ≤ ε₁ → 2 / 3 ≤ A.acceptProb K) ∧
    (∀ K, ε₂ ≤ distToConvex K → 2 / 3 ≤ A.rejectProb K)

/-- Every $(0, \varepsilon)$-tolerant tester for convexity is a standard $\varepsilon$-tester
(`prelims.tex:90`). -/
theorem IsNonAdaptiveTolerantConvexityTester.toStandard {n q : ℕ} {A : RandNonAdaptiveAlg n q}
    {ε : ℝ} (h : IsNonAdaptiveTolerantConvexityTester A 0 ε) :
    IsNonAdaptiveConvexityTester A ε :=
  ⟨fun K hK ↦ h.1 K (distToConvex_eq_zero_of_convex hK).le, h.2⟩

theorem IsNonAdaptiveConvexityTester.pullback {m n q : ℕ} (hmn : m ≤ n)
    {A : RandNonAdaptiveAlg n q} {ε : ℝ} (h : IsNonAdaptiveConvexityTester A ε) :
    IsNonAdaptiveConvexityTester (A.pullbackProjFirst hmn) ε := by
  refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_⟩
  · rw [A.acceptProb_pullbackProjFirst hmn]
    exact h.1 _ (hK.linear_preimage (projFirstLM hmn))
  · rw [A.rejectProb_pullbackProjFirst hmn]
    exact h.2 _ (by rwa [distToConvex_preimage_projFirst hmn])

theorem IsNonAdaptiveTolerantConvexityTester.pullback {m n q : ℕ} (hmn : m ≤ n)
    {A : RandNonAdaptiveAlg n q} {ε₁ ε₂ : ℝ}
    (h : IsNonAdaptiveTolerantConvexityTester A ε₁ ε₂) :
    IsNonAdaptiveTolerantConvexityTester (A.pullbackProjFirst hmn) ε₁ ε₂ := by
  refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_⟩
  · rw [A.acceptProb_pullbackProjFirst hmn]
    exact h.1 _ (by rwa [distToConvex_preimage_projFirst hmn])
  · rw [A.rejectProb_pullbackProjFirst hmn]
    exact h.2 _ (by rwa [distToConvex_preimage_projFirst hmn])

/-! ### Rational polyhedra and almost-sure zero-error reduction for one-sided testers -/

/-- A closed rational halfspace $\{x \in \mathbb{R}^n \mid \sum_i a_i x_i \le b\}$ encoded by
$(a, b) \in \mathbb{Q}^n \times \mathbb{Q}$. -/
abbrev RatHalfspace (n : ℕ) : Type := (Fin n → ℚ) × ℚ

/-- A rational polyhedron encoded as a finite list of closed rational halfspaces. -/
abbrev RatPolyhedron (n : ℕ) : Type := List (RatHalfspace n)

/-- Geometric realization of a closed rational halfspace in $\mathbb{R}^n$. -/
@[expose]
def evalRatHalfspace {n : ℕ} (h : RatHalfspace n) : Set (Euc n) :=
  {x | ∑ i : Fin n, (h.1 i : ℝ) * x.ofLp i ≤ (h.2 : ℝ)}

/-- Geometric realization of a rational polyhedron in $\mathbb{R}^n$. -/
@[expose]
def evalRatPolyhedron {n : ℕ} (P : RatPolyhedron n) : Set (Euc n) :=
  ⋂ h ∈ P, evalRatHalfspace h

theorem convex_evalRatHalfspace {n : ℕ} (h : RatHalfspace n) :
    Convex ℝ (evalRatHalfspace h) := by
  let L : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin n, (h.1 i : ℝ) * x.ofLp i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_left_comm, Finset.mul_sum] }
  exact convex_halfSpace_le L.isLinear (h.2 : ℝ)

theorem measurableSet_evalRatHalfspace {n : ℕ} (h : RatHalfspace n) :
    MeasurableSet (evalRatHalfspace h) := by
  unfold evalRatHalfspace
  exact measurableSet_le (by fun_prop) measurable_const

theorem convex_evalRatPolyhedron {n : ℕ} (P : RatPolyhedron n) :
    Convex ℝ (evalRatPolyhedron P) :=
  convex_iInter₂ fun h _ ↦ convex_evalRatHalfspace h

theorem measurableSet_evalRatPolyhedron {n : ℕ} (P : RatPolyhedron n) :
    MeasurableSet (evalRatPolyhedron P) := by
  classical
  have heq : evalRatPolyhedron P = ⋂ h ∈ P.toFinset, evalRatHalfspace h := by
    ext x
    simp [evalRatPolyhedron]
  rw [heq]
  exact Finset.measurableSet_biInter P.toFinset fun h _ ↦ measurableSet_evalRatHalfspace h

/-- Strict separation of a point outside the convex hull of a finite set `Q₁` by a closed rational
halfspace. -/
private theorem exists_ratHalfspace_separating {n : ℕ} (Q₁ : Finset (Euc n)) {y : Euc n}
    (hy : y ∉ convexHull ℝ (Q₁ : Set (Euc n))) :
    ∃ h : RatHalfspace n, (Q₁ : Set (Euc n)) ⊆ evalRatHalfspace h ∧ y ∉ evalRatHalfspace h := by
  rcases Q₁.eq_empty_or_nonempty with rfl | hne
  · refine ⟨(fun _ ↦ 0, -1), by simp, ?_⟩
    simp [evalRatHalfspace]
  have hcomp : IsCompact (convexHull ℝ (Q₁ : Set (Euc n))) :=
    Q₁.finite_toSet.isCompact.convexHull
  obtain ⟨f, u, hfu, huy⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hcomp.isClosed hy
  have hf_sum (x : Euc n) : f x = ∑ i : Fin n, f (EuclideanSpace.single i 1) * x.ofLp i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [EuclideanSpace.basisFun_repr]
  let m₁ : ℝ := Q₁.sup' hne f
  have hm₁_lt : m₁ < u := (Finset.sup'_lt_iff hne).2 fun a ha ↦
    hfu a (subset_convexHull ℝ _ ha)
  let η : ℝ := (f y - m₁) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  let S : Finset (Euc n) := insert y Q₁
  let M : ℝ := 1 + S.sup' (Finset.insert_nonempty y Q₁) (fun z ↦ ∑ i : Fin n, |z.ofLp i|)
  have hM : 1 ≤ M := by
    dsimp [M]
    have : 0 ≤ S.sup' (Finset.insert_nonempty y Q₁) (fun z ↦ ∑ i : Fin n, |z.ofLp i|) :=
      le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.le_sup' (fun z : Euc n ↦ ∑ i : Fin n, |z.ofLp i|) (Finset.mem_insert_self y Q₁))
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hq_ex : ∀ i : Fin n, ∃ qi : ℚ,
      |(qi : ℝ) - f (EuclideanSpace.single i 1)| < η / M := fun i ↦ by
    have hδ : 0 < η / (2 * M) := div_pos hη (by positivity)
    have hhalf : η / (2 * M) = (η / M) / 2 := by field_simp
    obtain ⟨qi, hlo, hhi⟩ := exists_rat_btwn
      (show f (EuclideanSpace.single i 1) - η / (2 * M) <
        f (EuclideanSpace.single i 1) + η / (2 * M) by linarith)
    refine ⟨qi, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose qVec hqVec using hq_ex
  have herr : ∀ z ∈ S, |(∑ i : Fin n, (qVec i : ℝ) * z.ofLp i) - f z| ≤ η := fun z hz ↦ by
    rw [hf_sum z, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    calc |∑ i : Fin n, ((qVec i : ℝ) - f (EuclideanSpace.single i 1)) * z.ofLp i|
        ≤ ∑ i : Fin n, |((qVec i : ℝ) - f (EuclideanSpace.single i 1)) * z.ofLp i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (η / M) * |z.ofLp i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hqVec i).le (abs_nonneg _)
      _ = (η / M) * ∑ i : Fin n, |z.ofLp i| := (Finset.mul_sum _ _ _).symm
      _ ≤ (η / M) * M := by
          gcongr
          have hle := Finset.le_sup' (fun w : Euc n ↦ ∑ i : Fin n, |w.ofLp i|) hz
          dsimp [M]
          linarith
      _ = η := div_mul_cancel₀ η hMpos.ne'
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show m₁ + η < f y - η by dsimp [η]; linarith)
  refine ⟨(qVec, r), fun a ha ↦ ?_, ?_⟩
  · change ∑ i : Fin n, (qVec i : ℝ) * a.ofLp i ≤ (r : ℝ)
    have haS : a ∈ S := Finset.mem_insert_of_mem ha
    have h1 := (abs_sub_le_iff.1 (herr a haS)).1
    have h2 : f a ≤ m₁ := Finset.le_sup' f ha
    linarith
  · change ¬ (∑ i : Fin n, (qVec i : ℝ) * y.ofLp i ≤ (r : ℝ))
    have hyS : y ∈ S := Finset.mem_insert_self y Q₁
    have h1 := (abs_sub_le_iff.1 (herr y hyS)).2
    linarith

/-- Any pair of finite sets $(Q_1, Q_0)$ with $Q_0 \cap \mathrm{conv}(Q_1) = \emptyset$ can be
separated by a single rational polyhedron containing $Q_1$ and disjoint from $Q_0$. -/
private theorem exists_ratPolyhedron_separating {n : ℕ} (Q₁ Q₀ : Finset (Euc n))
    (hdisj : Disjoint (Q₀ : Set (Euc n)) (convexHull ℝ (Q₁ : Set (Euc n)))) :
    ∃ P : RatPolyhedron n, (Q₁ : Set (Euc n)) ⊆ evalRatPolyhedron P ∧
      Disjoint (Q₀ : Set (Euc n)) (evalRatPolyhedron P) := by
  have hall : ∀ y : Q₀, ∃ h : RatHalfspace n,
      (Q₁ : Set (Euc n)) ⊆ evalRatHalfspace h ∧ (y : Euc n) ∉ evalRatHalfspace h := fun y ↦
    exists_ratHalfspace_separating Q₁ (Set.disjoint_left.1 hdisj y.2)
  choose hOf hhOf using hall
  let P : RatPolyhedron n := Q₀.attach.toList.map hOf
  refine ⟨P, fun a ha ↦ ?_, Set.disjoint_left.2 fun y hy hp ↦ ?_⟩
  · simp only [evalRatPolyhedron, mem_iInter, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, P]
    exact fun y ↦ (hhOf y).1 ha
  · simp only [evalRatPolyhedron, mem_iInter, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, P] at hp
    exact (hhOf ⟨y, hy⟩).2 (hp ⟨y, hy⟩)

/-- **Rational-polyhedron characterization of deterministic one-sidedness**: a decision tree
accepts every convex subset of $\mathbb{R}^n$ iff it accepts every rational polyhedron. -/
theorem isDetOneSided_iff_forall_ratPolyhedron {n : ℕ} (T : DetAdaptiveAlg n) :
    IsDetOneSided T ↔ ∀ P : RatPolyhedron n, evalSet T (evalRatPolyhedron P) = true := by
  constructor
  · exact fun h P ↦ h (evalRatPolyhedron P) (convex_evalRatPolyhedron P)
  · intro h L hL
    classical
    let Q := queriesSet T L
    let Q₁ := Q.filter (· ∈ L)
    let Q₀ := Q.filter (· ∉ L)
    have hQ₁_sub : (Q₁ : Set (Euc n)) ⊆ L := by
      intro x hx
      simpa [Q₁] using (Finset.mem_filter.1 hx).2
    have hconv_sub : convexHull ℝ (Q₁ : Set (Euc n)) ⊆ L :=
      convexHull_min hQ₁_sub hL
    have hdisj : Disjoint (Q₀ : Set (Euc n)) (convexHull ℝ (Q₁ : Set (Euc n))) := by
      rw [Set.disjoint_left]
      intro x hx hcx
      exact (Finset.mem_filter.1 hx).2 (hconv_sub hcx)
    obtain ⟨P, hP₁, hP₀⟩ := exists_ratPolyhedron_separating Q₁ Q₀ hdisj
    have hagree : ∀ x ∈ queriesSet T L, (x ∈ evalRatPolyhedron P ↔ x ∈ L) := by
      intro x hx
      by_cases hxL : x ∈ L
      · have hx1 : x ∈ Q₁ := Finset.mem_filter.2 ⟨hx, hxL⟩
        exact ⟨fun _ ↦ hxL, fun _ ↦ hP₁ hx1⟩
      · have hx0 : x ∈ Q₀ := Finset.mem_filter.2 ⟨hx, hxL⟩
        exact ⟨fun hxP ↦ False.elim (Set.disjoint_left.1 hP₀ hx0 hxP),
          fun h' ↦ False.elim (hxL h')⟩
    rw [← evalSet_eq_of_agree T hagree]
    exact h P

/-- **Almost-sure zero-error reduction**: for any (possibly continuous-coin) randomized one-sided
convexity tester `A`, almost every coin outcome `ω` produces a deterministic zero-error one-sided
decision tree `IsDetOneSided (A.tree ω)`. -/
theorem ae_isDetOneSided_of_isOneSidedConvexityTester {n q : ℕ} {A : RandAdaptiveAlg n q}
    {ε : ℝ} (hA : IsOneSidedConvexityTester A ε) :
    ∀ᵐ ω ∂A.coin, IsDetOneSided (A.tree ω) := by
  simp_rw [isDetOneSided_iff_forall_ratPolyhedron]
  rw [ae_all_iff]
  intro P
  have hprob : A.acceptProb (evalRatPolyhedron P) = 1 :=
    hA.1 (evalRatPolyhedron P) (convex_evalRatPolyhedron P)
  have hm : MeasurableSet {ω : A.State | evalSet (A.tree ω) (evalRatPolyhedron P) = true} :=
    (A.measurable_evalSet_of_measurableSet (measurableSet_evalRatPolyhedron P))
      (measurableSet_singleton true)
  have h1 : A.coin {ω : A.State | evalSet (A.tree ω) (evalRatPolyhedron P) = true} = 1 := by
    unfold RandAdaptiveAlg.acceptProb at hprob
    rw [measureReal_def] at hprob
    have hle : A.coin {ω : A.State | evalSet (A.tree ω) (evalRatPolyhedron P) = true} ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    exact (ENNReal.toReal_eq_one_iff _).1 hprob
  have htot := measure_add_measure_compl (μ := A.coin) hm
  rw [h1, measure_univ] at htot
  rw [ae_iff]
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.1 (htot.trans (add_zero 1).symm)

/-- **Deterministic extraction for one-sided adaptive lower bounds**: if a probability distribution
`P_no` over measurable sets in $\mathbb{R}^n$ is $\varepsilon$-far from convex on a measurable
event $G$ of probability at least $p_{\mathrm{far}}$, and `A` is a randomized $q$-query one-sided
$\varepsilon$-tester, then there exists a deterministic zero-error one-sided decision tree `T` of
depth at most $q$ that rejects `inst ω` with `P_no`-probability at least $\frac{2}{3}
p_{\mathrm{far}}$. -/
theorem oneSided_adaptive_distinguish {n q : ℕ} {ε pFar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (Pno : Measure Ω) [IsProbabilityMeasure Pno]
    (inst : Ω → Set (Euc n))
    (hinst : Measurable fun p : Ω × Euc n ↦ @decide (p.2 ∈ inst p.1) (Classical.propDecidable _))
    {G : Set Ω} (hGm : MeasurableSet G) (hpFar : pFar ≤ Pno.real G)
    (hfar : ∀ ω ∈ G, ε ≤ distToConvex (inst ω))
    {A : RandAdaptiveAlg n q} (hA : IsOneSidedConvexityTester A ε) :
    ∃ T : DetAdaptiveAlg n, T.depth ≤ q ∧ IsDetOneSided T ∧
      2 / 3 * pFar ≤ Pno.real {ω | evalSet T (inst ω) = false} := by
  classical
  have hae := ae_isDetOneSided_of_isOneSidedConvexityTester hA
  let R : Set (A.State × Ω) :=
    {p | p.2 ∈ G ∧ evalSet (A.tree p.1) (inst p.2) = false}
  have hRm : MeasurableSet R :=
    (hGm.preimage measurable_snd).inter
      ((A.measurable_evalSet_prod hinst) (measurableSet_singleton false))
  let fCoin : A.State → ℝ := fun r ↦ Pno.real {ω | (r, ω) ∈ R}
  let fInst : Ω → ℝ := fun ω ↦ if ω ∈ G then A.rejectProb (inst ω) else 0
  have hfCoin_m : Measurable fCoin := by
    unfold fCoin
    simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hRm)
  have hfCoin_i : Integrable fCoin A.coin :=
    Integrable.of_bound hfCoin_m.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hfInst_m : Measurable fInst := by
    have hsec : Measurable fun ω : Ω ↦ A.coin.real {r | (r, ω) ∈ R} := by
      simp only [measureReal_def]
      exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hRm)
    have heq : fInst = fun ω ↦ A.coin.real {r | (r, ω) ∈ R} := by
      funext ω
      by_cases hω : ω ∈ G <;> simp [fInst, R, hω, RandAdaptiveAlg.rejectProb]
    rw [heq]
    exact hsec
  have hfInst_i : Integrable fInst Pno :=
    Integrable.of_bound hfInst_m.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ G
      · simp only [fInst, hω, ↓reduceIte, RandAdaptiveAlg.rejectProb, Real.norm_eq_abs,
          abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      · simp [fInst, hω])
  have hFubini : ∫ r, fCoin r ∂A.coin = ∫ ω, fInst ω ∂Pno := by
    have h1 : ∫⁻ r, Pno {ω | (r, ω) ∈ R} ∂A.coin = (A.coin.prod Pno) R :=
      (Measure.prod_apply hRm).symm
    have h2 : ∫⁻ ω, A.coin {r | (r, ω) ∈ R} ∂Pno = (A.coin.prod Pno) R :=
      (Measure.prod_apply_symm hRm).symm
    have hi1 : ∫ r, fCoin r ∂A.coin = ((A.coin.prod Pno) R).toReal := by
      unfold fCoin
      simp only [measureReal_def]
      exact (integral_toReal (measurable_measure_prodMk_left hRm).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans (congrArg ENNReal.toReal h1)
    have hi2 : ∫ ω, fInst ω ∂Pno = ((A.coin.prod Pno) R).toReal := by
      have heq : fInst = fun ω ↦ (A.coin {r | (r, ω) ∈ R}).toReal := by
        funext ω
        by_cases hω : ω ∈ G <;> simp [fInst, R, hω, RandAdaptiveAlg.rejectProb, measureReal_def]
      rw [heq]
      exact (integral_toReal (measurable_measure_prodMk_right hRm).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans (congrArg ENNReal.toReal h2)
    exact hi1.trans hi2.symm
  have hlb : 2 / 3 * pFar ≤ ∫ ω, fInst ω ∂Pno := by
    have hpt : ∀ ω, 2 / 3 * G.indicator (1 : Ω → ℝ) ω ≤ fInst ω := fun ω ↦ by
      by_cases hω : ω ∈ G
      · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one, fInst, ↓reduceIte]
        exact hA.2 (inst ω) (hfar ω hω)
      · simp [hω, fInst]
    calc 2 / 3 * pFar
        ≤ 2 / 3 * Pno.real G := by gcongr
      _ = ∫ ω, 2 / 3 * G.indicator (1 : Ω → ℝ) ω ∂Pno := by
          rw [integral_const_mul, integral_indicator_one hGm]
      _ ≤ ∫ ω, fInst ω ∂Pno :=
          integral_mono (((integrable_const _).indicator hGm).const_mul _) hfInst_i hpt
  -- Restrict to the measure-1 event `IsDetOneSided (A.tree r)`
  let S1 : Set A.State :=
    {r | ∀ P : RatPolyhedron n, evalSet (A.tree r) (evalRatPolyhedron P) = true}
  have hS1m : MeasurableSet S1 := by
    have heqS1 : S1 = ⋂ P : RatPolyhedron n,
        {r | evalSet (A.tree r) (evalRatPolyhedron P) = true} := by
      ext r
      simp [S1]
    rw [heqS1]
    exact MeasurableSet.iInter fun P ↦
      (A.measurable_evalSet_of_measurableSet (measurableSet_evalRatPolyhedron P))
        (measurableSet_singleton true)
  have hS1_ae : fCoin =ᵐ[A.coin] S1.indicator fCoin := by
    filter_upwards [hae] with r hr
    have hr' : r ∈ S1 := (isDetOneSided_iff_forall_ratPolyhedron (A.tree r)).1 hr
    simp [hr']
  have hint_ind : ∫ r, S1.indicator fCoin r ∂A.coin = ∫ r, fCoin r ∂A.coin :=
    integral_congr_ae hS1_ae.symm
  obtain ⟨r₀, hr₀⟩ := exists_ge_integral_prob A.coin (hfCoin_i.indicator hS1m)
  by_cases hmem : r₀ ∈ S1
  · exact ⟨A.tree r₀, A.depth_le r₀, (isDetOneSided_iff_forall_ratPolyhedron _).2 hmem,
      (hlb.trans_eq hFubini.symm).trans ((hint_ind.symm.le.trans hr₀).trans <| by
        rw [indicator_of_mem hmem]
        exact measureReal_mono fun ω hω ↦ hω.2)⟩
  · have hle0 : 2 / 3 * pFar ≤ 0 := by
      have h0 : S1.indicator fCoin r₀ = 0 := indicator_of_notMem hmem fCoin
      linarith [hlb, hFubini, hint_ind, hr₀, h0]
    have hne : S1.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : A.coin {r | r ∉ S1} = 0 := by
        rw [← ae_iff]
        filter_upwards [hae] with r hr
        exact (isDetOneSided_iff_forall_ratPolyhedron (A.tree r)).1 hr
      simp only [hemp, Set.mem_empty_iff_false, not_false_eq_true, Set.ofPred_true,
        measure_univ] at h0
      exact one_ne_zero h0
    obtain ⟨r₁, hr₁⟩ := hne
    exact ⟨A.tree r₁, A.depth_le r₁, (isDetOneSided_iff_forall_ratPolyhedron _).2 hr₁,
      hle0.trans measureReal_nonneg⟩

/-! ### Non-vacuity witnesses on intended-domain objects -/

/-- Non-vacuity witness: in dimension $n \ge 2$, the closed halfspace $\{x \in \mathbb{R}^n \mid
x_0 \le 0\}$ is a non-trivial convex set (`0 < Vol < 1`) with `distToConvex = 0`. -/
theorem nonvacuity_convex_halfspace {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : Set (Euc n), K ∈ Pconv n ∧ K.Nonempty ∧ Kᶜ.Nonempty ∧ distToConvex K = 0 := by
  have h0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, h0⟩
  let K : Set (Euc n) := {x | x.ofLp i0 ≤ 0}
  have hK : Convex ℝ K := by
    let L : Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp i0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact convex_halfSpace_le L.isLinear 0
  refine ⟨K, hK, ⟨0, by simp [K]⟩, ⟨EuclideanSpace.single i0 1, ?_⟩,
    distToConvex_eq_zero_of_convex hK⟩
  simp [K]

end Papers.arxiv_2410_17958


