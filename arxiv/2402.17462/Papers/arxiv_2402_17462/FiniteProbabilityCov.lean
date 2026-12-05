module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import Papers.arxiv_2402_17462.PiecewiseQuadratic
public import Papers.arxiv_2402_17462.PairwiseCovariancePoly
public import Papers.arxiv_2402_17462.SimplexQuadratic
public import Papers.arxiv_2402_17462.CovarianceProperties
public import TauCeti.Probability.Moments.Covariance

/-!
# Finite-Family Covariance Algorithm and Covariance Matrices

Closed-form calculation of upper and lower covariances and variances under finitely many
probability measures $\mathcal{P} = \{P_1, \dots, P_K\}$, standard-simplex quadratic-programming
equivalence, upper and lower covariance matrices, and the covariance matrix uncertainty set
induced by the credal convex hull.

## Main declarations

* `stdSimplex_measure_mem_credalConvexHull`, `exists_stdSimplex_moments_eq_of_mem_credalConvexHull`,
  `upperCovariance_range_eq_sSup_bilinearSimplexObj`.
* `integral_half_add_sub_sq_sub_eq`, `upperCovariance_range_eq_sSup_sInf_saddleQuad`,
  `upperCovariance_range_eq_sSup_sInf_saddleQuad_ereal`, `upperCovariance_range_eq_sup'_pairs`.
* `upperVariance_eq_upperCovariance_self`, `upperVariance_range_eq_sup'_pairs`,
  `upperVariance_pair_eq_sup`.
* `upperCovariance_range_eq_sup`, `upperCovariance_range_eq_sup_of_two_le`,
  `lowerCovariance_range_eq_neg_upperCovariance_neg`.
* `upperCovMatrix`, `lowerCovMatrix`, `isSymm_upperCovMatrix`, `isSymm_lowerCovMatrix`,
  `posSemidef_upperCovMatrix_finTwo`, `covMatrixUncertaintySet`,
  `posSemidef_of_mem_covMatrixUncertaintySet`, `entrywise_bounds_of_mem_covMatrixUncertaintySet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`):

* Proposition 2.5 (`\label{pp25}`, lines 243–260): `upperVariance_range_eq_sup'_pairs`,
  `upperVariance_pair_eq_sup`.
* Equations `\label{eee1}` & `\label{eq_ucov_rewrite}` (lines 727–736):
  `integral_half_add_sub_sq_sub_eq`, `upperCovariance_range_eq_sSup_sInf_saddleQuad`,
  `upperCovariance_range_eq_sSup_sInf_saddleQuad_ereal`,
  `upperCovariance_range_eq_sSup_sInf_integral_ereal`.
* Proposition 4.2 (`\label{lem_ucov}`, lines 756–760) & Corollary 4.3 (lines 799–803):
  `upperCovariance_range_eq_sup'_pairs`, `upperVariance_range_eq_sup'_pairs`.
* Theorem 4.4 (`\label{thm_cal_cov}`, `\label{eq_qij}`, `\label{eq_muij}`, lines 809–826) &
  Remark 4.5 (lines 862–866): `upperCovariance_range_eq_sup`,
  `upperCovariance_range_eq_sup_of_two_le`, `lowerCovariance_range_eq_neg_upperCovariance_neg`.
* Equation `\label{co1}` (lines 877–880), Definition 4.7 & Proposition 4.8 (lines 922–931):
  `upperCovMatrix`, `lowerCovMatrix`, `isSymm_upperCovMatrix`, `isSymm_lowerCovMatrix`,
  `posSemidef_upperCovMatrix_finTwo`, `covMatrixUncertaintySet`,
  `posSemidef_of_mem_covMatrixUncertaintySet`, `entrywise_bounds_of_mem_covMatrixUncertaintySet`.
* Proposition 5.1 (`\label{e51}`, lines 944–963): `stdSimplex_measure_mem_credalConvexHull`,
  `exists_stdSimplex_moments_eq_of_mem_credalConvexHull`,
  `upperCovariance_range_eq_sSup_bilinearSimplexObj`.
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Optimization Set
open scoped ENNReal ProbabilityTheory Matrix

/-! ### 1. Finite credal simplex and quadratic-programming representation -/

section FiniteCredalSimplex
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random variable in `L^2(P_i)` for every `i : Fin K` has finite upper second moment on
`Set.range P`. -/
theorem hasFiniteUpperSqMoment_range {K : ℕ} {P : Fin K → Measure Ω} {X : Ω → ℝ}
    (hX : ∀ i, MemLp X 2 (P i)) :
    HasFiniteUpperSqMoment (Set.range P) X := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hX i
  · have hEq : (fun Q : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂Q) '' Set.range P =
        Set.range (fun i : Fin K ↦ ∫ ω, X ω ^ 2 ∂(P i)) := by
      ext z; simp
    rw [hEq]
    exact (Set.finite_range _).bddAbove

/-- A random variable in `L^2(P₁)` and `L^2(P₂)` has finite upper second moment on `{P₁, P₂}`. -/
theorem hasFiniteUpperSqMoment_pair {P₁ P₂ : Measure Ω} {X : Ω → ℝ}
    (hX₁ : MemLp X 2 P₁) (hX₂ : MemLp X 2 P₂) :
    HasFiniteUpperSqMoment ({P₁, P₂} : Set (Measure Ω)) X := by
  have hrange : ({P₁, P₂} : Set (Measure Ω)) = Set.range ![P₁, P₂] := by
    ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  rw [hrange]
  exact hasFiniteUpperSqMoment_range fun i ↦ by fin_cases i <;> assumption

private lemma measure_sum_fin_eq_sum {K : ℕ} (P : Fin K → Measure Ω) (l : Fin K → ℝ) :
    Measure.sum (fun i : Fin K ↦ ENNReal.ofReal (l i) • P i) =
      ∑ i : Fin K, ENNReal.ofReal (l i) • P i := by
  ext s hs
  simp

/-- Every weight vector `s : Convexity.StdSimplex ℝ (Fin K)` defines a convex combination measure
`Measure.sum (fun i ↦ ENNReal.ofReal (s.weights i) • P i)` in `credalConvexHull (Set.range P)`. -/
theorem stdSimplex_measure_mem_credalConvexHull {K : ℕ} (P : Fin K → Measure Ω)
    (s : Convexity.StdSimplex ℝ (Fin K)) :
    Measure.sum (fun i : Fin K ↦ ENNReal.ofReal ((s.weights : Fin K → ℝ) i) • P i) ∈
      credalConvexHull (Set.range P) := by
  have hs := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨s, rfl⟩
  rw [measure_sum_fin_eq_sum]
  exact ⟨K, P, (s.weights : Fin K → ℝ), fun i ↦ ⟨i, rfl⟩, hs.1, hs.2, rfl⟩

/-- Every measure `Q ∈ credalConvexHull (Set.range P)` has the same first and cross moments
`(E_Q[X], E_Q[Y], E_Q[XY])` as a standard-simplex mixture `s : Convexity.StdSimplex ℝ (Fin K)`
(`Proposition 5.1`, `\label{e51}`). -/
theorem exists_stdSimplex_moments_eq_of_mem_credalConvexHull {K : ℕ}
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i))
    {Q : Measure Ω} (hQ : Q ∈ credalConvexHull (Set.range P)) :
    ∃ s : Convexity.StdSimplex ℝ (Fin K),
      let l : Fin K → ℝ := (s.weights : Fin K → ℝ)
      (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q) =
        (∑ i, l i * ∫ ω, X ω ∂(P i), ∑ i, l i * ∫ ω, Y ω ∂(P i),
          ∑ i, l i * ∫ ω, X ω * Y ω ∂(P i)) := by
  obtain ⟨n, Qs, w, hQs, hw0, hw1, rfl⟩ := mem_credalConvexHull_iff.mp hQ
  choose idx hidx using hQs
  let l : Fin K → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ idx j = i), w j
  have hl0 : ∀ i, 0 ≤ l i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hw0 j
  have hl1 : ∑ i, l i = 1 := by
    dsimp only [l]
    rw [← hw1, Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  obtain ⟨s, hs_eq⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hl0, hl1⟩
  have hs_coord : ∀ i : Fin K, (s.weights : Fin K → ℝ) i = l i := fun i ↦ congrFun hs_eq i
  have hlin : ∀ f : Ω → ℝ, (∀ i, Integrable f (P i)) →
      ∫ ω, f ω ∂(∑ j : Fin n, ENNReal.ofReal (w j) • Qs j) = ∑ i, l i * ∫ ω, f ω ∂(P i) := by
    intro f hf
    rw [integral_of_mem_credalConvexHull hw0 rfl fun j ↦ hidx j ▸ hf (idx j)]
    have hterm : ∑ j : Fin n, w j * ∫ ω, f ω ∂(Qs j) =
        ∑ j : Fin n, w j * ∫ ω, f ω ∂(P (idx j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hidx j]
    rw [hterm]
    dsimp only [l]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) (f := fun j ↦ w j * ∫ ω, f ω ∂(P (idx j)))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  refine ⟨s, ?_⟩
  dsimp only
  simp_rw [hs_coord]
  have hXi : ∀ i, Integrable X (P i) := fun i ↦ have := hP i; (hX i).integrable one_le_two
  have hYi : ∀ i, Integrable Y (P i) := fun i ↦ have := hP i; (hY i).integrable one_le_two
  have hXYi : ∀ i, Integrable (fun ω ↦ X ω * Y ω) (P i) := fun i ↦
    have := hP i; (hX i).integrable_mul (hY i)
  rw [hlin X hXi, hlin Y hYi, hlin (fun ω ↦ X ω * Y ω) hXYi]

/-- Covariance under a standard-simplex mixture equals `bilinearSimplexObj` applied to the
simplex weights (`Proposition 5.1`, `\label{e51}`). -/
theorem covariance_measureSum_eq_bilinearSimplexObj {K : ℕ}
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i))
    {l : Fin K → ℝ} (hl0 : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) :
    cov[X, Y; Measure.sum (fun i : Fin K ↦ ENNReal.ofReal (l i) • P i)] =
      bilinearSimplexObj (fun i ↦ ∫ ω, X ω ∂(P i)) (fun i ↦ ∫ ω, Y ω ∂(P i))
        (fun i ↦ ∫ ω, X ω * Y ω ∂(P i)) l := by
  rw [measure_sum_fin_eq_sum]
  have hmem : (∑ i : Fin K, ENNReal.ofReal (l i) • P i) ∈ credalConvexHull (Set.range P) :=
    ⟨K, P, l, fun i ↦ ⟨i, rfl⟩, hl0, hl1, rfl⟩
  have hprob : ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by rintro _ ⟨i, rfl⟩; exact hP i
  have := isProbabilityMeasure_of_mem_credalConvexHull hprob hmem
  have hXq := (hasFiniteUpperSqMoment_range hX).mem_credalConvexHull.1 _ hmem
  have hYq := (hasFiniteUpperSqMoment_range hY).mem_credalConvexHull.1 _ hmem
  rw [covariance_eq_sub hXq hYq,
    integral_of_mem_credalConvexHull hl0 rfl fun i ↦ (hX i).integrable_mul (hY i),
    integral_of_mem_credalConvexHull hl0 rfl fun i ↦ (hX i).integrable one_le_two,
    integral_of_mem_credalConvexHull hl0 rfl fun i ↦ (hY i).integrable one_le_two,
    bilinearSimplexObj_apply]
  rfl

/-- **Proposition 5.1 (`\label{e51}`)**: for a finite family of probability measures
`P : Fin K → Measure Ω` (`[NeZero K]`), the upper covariance `upperCovariance (Set.range P) X Y`
equals the supremum of `bilinearSimplexObj` over `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem upperCovariance_range_eq_sSup_bilinearSimplexObj {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    upperCovariance (Set.range P) X Y =
      sSup (Set.range fun s : Convexity.StdSimplex ℝ (Fin K) ↦
        bilinearSimplexObj (fun i ↦ ∫ ω, X ω ∂(P i)) (fun i ↦ ∫ ω, Y ω ∂(P i))
          (fun i ↦ ∫ ω, X ω * Y ω ∂(P i)) (s.weights : Fin K → ℝ)) := by
  have hprob : ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by rintro _ ⟨i, rfl⟩; exact hP i
  rw [upperCovariance_eq_sSup_credalConvexHull (Set.range_nonempty P) hprob
    (hasFiniteUpperSqMoment_range hX) (hasFiniteUpperSqMoment_range hY)]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨s, hs⟩ := exists_stdSimplex_moments_eq_of_mem_credalConvexHull hP hX hY hQ
    refine ⟨s, ?_⟩
    have hQprob := isProbabilityMeasure_of_mem_credalConvexHull hprob hQ
    have hXq := (hasFiniteUpperSqMoment_range hX).mem_credalConvexHull.1 Q hQ
    have hYq := (hasFiniteUpperSqMoment_range hY).mem_credalConvexHull.1 Q hQ
    have h1 : ∫ ω, X ω ∂Q = ∑ i, (s.weights : Fin K → ℝ) i * ∫ ω, X ω ∂(P i) :=
      congrArg Prod.fst hs
    have h2 : ∫ ω, Y ω ∂Q = ∑ i, (s.weights : Fin K → ℝ) i * ∫ ω, Y ω ∂(P i) :=
      congrArg (fun p ↦ p.2.1) hs
    have h3 : ∫ ω, X ω * Y ω ∂Q = ∑ i, (s.weights : Fin K → ℝ) i * ∫ ω, X ω * Y ω ∂(P i) :=
      congrArg (fun p ↦ p.2.2) hs
    rw [covariance_eq_sub hXq hYq, bilinearSimplexObj_apply]
    simp only [Pi.mul_apply, dotProduct]
    rw [h1, h2, h3]
  · rintro ⟨s, rfl⟩
    have hs := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨s, rfl⟩
    exact ⟨Measure.sum (fun i : Fin K ↦ ENNReal.ofReal ((s.weights : Fin K → ℝ) i) • P i),
      stdSimplex_measure_mem_credalConvexHull P s,
      covariance_measureSum_eq_bilinearSimplexObj hP hX hY hs.1 hs.2⟩

/-- Coordinate-simplex form of `upperCovariance_range_eq_sSup_bilinearSimplexObj`
(`Proposition 5.1`, `\label{e51}`). -/
theorem upperCovariance_range_eq_sSup_bilinearSimplexObj_simplex {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    upperCovariance (Set.range P) X Y =
      sSup (bilinearSimplexObj (fun i ↦ ∫ ω, X ω ∂(P i)) (fun i ↦ ∫ ω, Y ω ∂(P i))
        (fun i ↦ ∫ ω, X ω * Y ω ∂(P i)) ''
        {l : Fin K → ℝ | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}) := by
  rw [upperCovariance_range_eq_sSup_bilinearSimplexObj hP hX hY,
    image_bilinearSimplexObj_simplex_eq_range_stdSimplex]

end FiniteCredalSimplex

/-! ### 2. Saddle identities and pairwise reduction for upper covariance -/

section SaddleAndPairwiseReduction
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Polarization expansion of $E_P[(U - \alpha)^2 - (V - \beta)^2]$ for $U = (X + Y)/2$ and
$V = (X - Y)/2$ (`\label{eee1}` to `\label{eq_ucov_rewrite}`). -/
theorem integral_half_add_sub_sq_sub_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (α β : ℝ) :
    ∫ ω, (((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) ∂P =
      α ^ 2 - 2 * ((∫ ω, X ω ∂P + ∫ ω, Y ω ∂P) / 2) * α - β ^ 2 +
        2 * ((∫ ω, X ω ∂P - ∫ ω, Y ω ∂P) / 2) * β + ∫ ω, X ω * Y ω ∂P := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have h1 : Integrable (fun ω ↦ α * X ω + α * Y ω) P := (hXi.const_mul α).add (hYi.const_mul α)
  have h2 : Integrable (fun ω ↦ β * X ω - β * Y ω) P := (hXi.const_mul β).sub (hYi.const_mul β)
  have hpt :
      (fun ω ↦ ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) =
      fun ω ↦ (X ω * Y ω - (α * X ω + α * Y ω) + (β * X ω - β * Y ω)) + (α ^ 2 - β ^ 2) := by
    ext ω; ring
  rw [hpt, integral_add (f := fun ω ↦ X ω * Y ω - (α * X ω + α * Y ω) + (β * X ω - β * Y ω))
      ((hXY.sub h1).add h2) (integrable_const _),
    integral_add (f := fun ω ↦ X ω * Y ω - (α * X ω + α * Y ω)) (hXY.sub h1) h2,
    integral_sub (f := fun ω ↦ X ω * Y ω) hXY h1,
    integral_add (f := fun ω ↦ α * X ω) (hXi.const_mul α) (hYi.const_mul α),
    integral_sub (f := fun ω ↦ β * X ω) (hXi.const_mul β) (hYi.const_mul β),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  ring

/-- Real max-min-max saddle identity for finite-family upper covariance
(`Equation \label{eq_ucov_rewrite}`). -/
theorem upperCovariance_range_eq_sSup_sInf_saddleQuad {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    upperCovariance (Set.range P) X Y =
      sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            α ^ 2 - 2 * ((∫ ω, X ω ∂(P i) + ∫ ω, Y ω ∂(P i)) / 2) * α - β ^ 2 +
              2 * ((∫ ω, X ω ∂(P i) - ∫ ω, Y ω ∂(P i)) / 2) * β +
              ∫ ω, X ω * Y ω ∂(P i)))) := by
  rw [upperCovariance_range_eq_sSup_bilinearSimplexObj_simplex hP hX hY,
    sSup_bilinearSimplexObj_eq_sSup_sInf_saddleQuad]

private lemma coe_sInf_range_eq_ereal {f : ℝ → ℝ} (hbdd : BddBelow (Set.range f)) :
    sInf (Set.range fun α : ℝ ↦ ((f α : ℝ) : EReal)) = ((sInf (Set.range f) : ℝ) : EReal) := by
  refine le_antisymm ?_
    (le_csInf ⟨((f 0 : ℝ) : EReal), ⟨0, rfl⟩⟩ fun _ ⟨α, hα⟩ ↦
      hα ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨α, rfl⟩))
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_top_or_lt_top b with rfl | htop
  · exact le_top
  · rcases eq_bot_or_bot_lt b with rfl | hbot
    · exact absurd hb (not_lt_of_ge bot_le)
    · lift b to ℝ using ⟨htop.ne, hbot.ne'⟩
      obtain ⟨_, ⟨α, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
        (EReal.coe_lt_coe_iff.mp hb)
      exact (csInf_le (OrderBot.bddBelow (Set.range fun α : ℝ ↦ ((f α : ℝ) : EReal)))
        ⟨α, rfl⟩).trans (EReal.coe_le_coe_iff.mpr hlt.le)

private lemma coe_sSup_range_eq_ereal {g : ℝ → ℝ} (hbdd : BddAbove (Set.range g)) :
    sSup (Set.range fun β : ℝ ↦ ((g β : ℝ) : EReal)) = ((sSup (Set.range g) : ℝ) : EReal) := by
  refine le_antisymm
    (csSup_le ⟨((g 0 : ℝ) : EReal), ⟨0, rfl⟩⟩ fun _ ⟨β, hβ⟩ ↦
      hβ ▸ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨β, rfl⟩)) ?_
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  rcases eq_bot_or_bot_lt b with rfl | hbot
  · exact bot_le
  · rcases eq_top_or_lt_top b with rfl | htop
    · exact absurd hb (not_lt_of_ge le_top)
    · lift b to ℝ using ⟨htop.ne, hbot.ne'⟩
      obtain ⟨_, ⟨β, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g)
        (EReal.coe_lt_coe_iff.mp hb)
      exact (EReal.coe_le_coe_iff.mpr hlt.le).trans
        (le_csSup (OrderTop.bddAbove (Set.range fun β : ℝ ↦ ((g β : ℝ) : EReal))) ⟨β, rfl⟩)

/-- `EReal` saddle identity (`Equation \label{eq_ucov_rewrite}`):
$\overline{C}(X, Y) = \sup_{\beta \in \mathbb{R}} \inf_{\alpha \in \mathbb{R}} \max_{1 \le i \le K}
(\alpha^2 - 2\mu_i\alpha - \beta^2 + 2\nu_i\beta + \kappa_i)$. -/
theorem upperCovariance_range_eq_sSup_sInf_saddleQuad_ereal {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    (upperCovariance (Set.range P) X Y : EReal) =
      sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            α ^ 2 - 2 * ((∫ ω, X ω ∂(P i) + ∫ ω, Y ω ∂(P i)) / 2) * α - β ^ 2 +
              2 * ((∫ ω, X ω ∂(P i) - ∫ ω, Y ω ∂(P i)) / 2) * β +
              ∫ ω, X ω * Y ω ∂(P i)) : ℝ) : EReal))) := by
  let u : Fin K → ℝ := fun i ↦ (∫ ω, X ω ∂(P i) + ∫ ω, Y ω ∂(P i)) / 2
  let v : Fin K → ℝ := fun i ↦ (∫ ω, X ω ∂(P i) - ∫ ω, Y ω ∂(P i)) / 2
  let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω * Y ω ∂(P i)
  rw [upperCovariance_range_eq_sSup_sInf_saddleQuad hP hX hY,
    ← coe_sSup_range_eq_ereal (bddAbove_range_sInf_sup'_saddleQuad u v κ)]
  congr 1; congr 1; funext β
  exact (coe_sInf_range_eq_ereal (bddBelow_range_sup'_saddleQuad u v κ β)).symm

/-- `EReal` polarization saddle identity (`Equation \label{eee1}`):
$\overline{C}(X, Y) = \sup_{\beta \in \mathbb{R}} \inf_{\alpha \in \mathbb{R}} \max_{1 \le i \le K}
E_{P_i}[(U - \alpha)^2 - (V - \beta)^2]$. -/
theorem upperCovariance_range_eq_sSup_sInf_integral_ereal {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    (upperCovariance (Set.range P) X Y : EReal) =
      sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            ∫ ω, (((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) ∂(P i)) : ℝ) :
              EReal))) := by
  rw [upperCovariance_range_eq_sSup_sInf_saddleQuad_ereal hP hX hY]
  congr 1; congr 1; funext β; congr 1; congr 1; funext α; congr 1
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
    (integral_half_add_sub_sq_sub_eq (hX i) (hY i) α β).symm

/-- **Proposition 4.2 (`\label{lem_ucov}`)**: for $K \ge 2$ probability measures
`P : Fin K → Measure Ω`, the upper covariance under `Set.range P` equals the maximum over strict
index pairs $i < j$ of the two-measure upper covariance `upperCovariance {P i, P j} X Y`. -/
theorem upperCovariance_range_eq_sup'_pairs {K : ℕ} (hK : 2 ≤ K)
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    upperCovariance (Set.range P) X Y =
      (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
        (fun p ↦ upperCovariance ({P p.1, P p.2} : Set (Measure Ω)) X Y) := by
  have : NeZero K := ⟨by omega⟩
  intro hPairs
  let u : Fin K → ℝ := fun i ↦ (∫ ω, X ω ∂(P i) + ∫ ω, Y ω ∂(P i)) / 2
  let v : Fin K → ℝ := fun i ↦ (∫ ω, X ω ∂(P i) - ∫ ω, Y ω ∂(P i)) / 2
  let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω * Y ω ∂(P i)
  rw [upperCovariance_range_eq_sSup_sInf_saddleQuad hP hX hY,
    sSup_sInf_sup'_saddleQuad_eq_sup'_pairs hK u v κ]
  refine Finset.sup'_congr hPairs rfl fun p _ ↦ ?_
  have hrange : ({P p.1, P p.2} : Set (Measure Ω)) = Set.range ![P p.1, P p.2] := by
    ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  rw [hrange, upperCovariance_range_eq_sSup_sInf_saddleQuad
    (fun t ↦ by fin_cases t <;> exact hP _)
    (fun t ↦ by fin_cases t <;> exact hX _)
    (fun t ↦ by fin_cases t <;> exact hY _)]
  have hsup2 : ∀ f : Fin 2 → ℝ,
      Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
    intro f
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
    fin_cases t <;> [exact le_max_left _ _; exact le_max_right _ _]
  simp_rw [hsup2, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [u, v, κ]

end SaddleAndPairwiseReduction

/-! ### 3. Upper variance pairwise reduction and two-measure formula -/

section UpperVarianceFinite
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper variance coincides with the diagonal upper covariance $\overline{C}(X, X)$. -/
theorem upperVariance_eq_upperCovariance_self {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) :
    upperVariance 𝓟 X = upperCovariance 𝓟 X X := by
  rw [upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX,
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hX]
  congr 1
  refine Set.image_congr fun Q hQ ↦ ?_
  have := isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  exact (covariance_self (hX.mem_credalConvexHull.1 Q hQ).aemeasurable).symm

/-- **Corollary 4.3 / Proposition 2.5 (`\label{pp25}`, part 1)**: for $K \ge 2$ probability
measures `P : Fin K → Measure Ω`, the upper variance under `Set.range P` equals the maximum over
strict pairs $i < j$ of `upperVariance {P i, P j} X`. -/
theorem upperVariance_range_eq_sup'_pairs {K : ℕ} (hK : 2 ≤ K)
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) :
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    upperVariance (Set.range P) X =
      (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
        (fun p ↦ upperVariance ({P p.1, P p.2} : Set (Measure Ω)) X) := by
  have : NeZero K := ⟨by omega⟩
  have hprob : ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by rintro _ ⟨i, rfl⟩; exact hP i
  intro hPairs
  rw [upperVariance_eq_upperCovariance_self (Set.range_nonempty P) hprob
      (hasFiniteUpperSqMoment_range hX),
    upperCovariance_range_eq_sup'_pairs hK hP hX hX]
  refine Finset.sup'_congr hPairs rfl fun p _ ↦ ?_
  have hprob2 : ∀ Q ∈ ({P p.1, P p.2} : Set (Measure Ω)), IsProbabilityMeasure Q := by
    rintro Q (rfl | rfl) <;> exact hP _
  exact (upperVariance_eq_upperCovariance_self ⟨P p.1, by simp⟩ hprob2
    (hasFiniteUpperSqMoment_pair (hX p.1) (hX p.2))).symm

/-- **Proposition 2.5 (`\label{pp25}`, part 2)**: closed-form upper variance under two
probability measures $\{P_1, P_2\}$ via `pairQuadEval` and `pairQuadClamp`. -/
theorem upperVariance_pair_eq_sup (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X : Ω → ℝ} (hX₁ : MemLp X 2 P₁) (hX₂ : MemLp X 2 P₂) :
    upperVariance ({P₁, P₂} : Set (Measure Ω)) X =
      max (Var[X; P₁]) (max (Var[X; P₂])
        (pairQuadEval (∫ ω, X ω ∂P₁) (∫ ω, X ω ^ 2 ∂P₁)
          (pairQuadClamp (∫ ω, X ω ∂P₁) (∫ ω, X ω ^ 2 ∂P₁)
            (∫ ω, X ω ∂P₂) (∫ ω, X ω ^ 2 ∂P₂)))) := by
  have hprob : ∀ Q ∈ ({P₁, P₂} : Set (Measure Ω)), IsProbabilityMeasure Q := by
    rintro Q (rfl | rfl) <;> infer_instance
  have hprob2 : ∀ t : Fin 2, IsProbabilityMeasure (![P₁, P₂] t) := fun t ↦ by
    fin_cases t <;> [exact ‹IsProbabilityMeasure P₁›; exact ‹IsProbabilityMeasure P₂›]
  have hX2 : ∀ t : Fin 2, MemLp X 2 (![P₁, P₂] t) := fun t ↦ by
    fin_cases t <;> [exact hX₁; exact hX₂]
  have hrange : ({P₁, P₂} : Set (Measure Ω)) = Set.range ![P₁, P₂] := by
    ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  rw [upperVariance_eq_upperCovariance_self ⟨P₁, by simp⟩ hprob
      (hasFiniteUpperSqMoment_pair hX₁ hX₂),
    hrange,
    upperCovariance_range_eq_sSup_sInf_saddleQuad hprob2 hX2 hX2]
  have huniv2 : ∀ f : Fin 2 → ℝ,
      Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
    intro f
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
    fin_cases t <;> [exact le_max_left _ _; exact le_max_right _ _]
  set μ₁ : ℝ := ∫ ω, X ω ∂P₁
  set μ₂ : ℝ := ∫ ω, X ω ∂P₂
  set d₁ : ℝ := ∫ ω, X ω ^ 2 ∂P₁
  set d₂ : ℝ := ∫ ω, X ω ^ 2 ∂P₂
  have hsq1 : ∫ ω, X ω * X ω ∂P₁ = d₁ := by dsimp only [d₁]; simp_rw [sq]
  have hsq2 : ∫ ω, X ω * X ω ∂P₂ = d₂ := by dsimp only [d₂]; simp_rw [sq]
  set C : ℝ := max (max (d₁ - μ₁ ^ 2) (d₂ - μ₂ ^ 2))
    (pairQuadEval μ₁ d₁ (pairQuadClamp μ₁ d₁ μ₂ d₂))
  have hslice : ∀ β : ℝ,
      sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
          α ^ 2 - 2 * ((∫ ω, X ω ∂(![P₁, P₂] i) + ∫ ω, X ω ∂(![P₁, P₂] i)) / 2) * α - β ^ 2 +
            2 * ((∫ ω, X ω ∂(![P₁, P₂] i) - ∫ ω, X ω ∂(![P₁, P₂] i)) / 2) * β +
            ∫ ω, X ω * X ω ∂(![P₁, P₂] i))) = C - β ^ 2 := by
    intro β
    have hfn :
        (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
            α ^ 2 - 2 * ((∫ ω, X ω ∂(![P₁, P₂] i) + ∫ ω, X ω ∂(![P₁, P₂] i)) / 2) * α - β ^ 2 +
              2 * ((∫ ω, X ω ∂(![P₁, P₂] i) - ∫ ω, X ω ∂(![P₁, P₂] i)) / 2) * β +
              ∫ ω, X ω * X ω ∂(![P₁, P₂] i))) =
        (fun z : ℝ ↦ z - β ^ 2) ''
          (Set.range fun α : ℝ ↦ max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂)) := by
      ext z
      simp only [huniv2, Matrix.cons_val_zero, Matrix.cons_val_one, hsq1, hsq2, Set.mem_range,
        Set.mem_image, exists_exists_eq_and]
      refine exists_congr fun α ↦ ?_
      suffices h :
          max (α ^ 2 - 2 * ((∫ ω, X ω ∂P₁ + ∫ ω, X ω ∂P₁) / 2) * α - β ^ 2 +
                2 * ((∫ ω, X ω ∂P₁ - ∫ ω, X ω ∂P₁) / 2) * β + ∫ ω, X ω ^ 2 ∂P₁)
              (α ^ 2 - 2 * ((∫ ω, X ω ∂P₂ + ∫ ω, X ω ∂P₂) / 2) * α - β ^ 2 +
                2 * ((∫ ω, X ω ∂P₂ - ∫ ω, X ω ∂P₂) / 2) * β + ∫ ω, X ω ^ 2 ∂P₂) =
            max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂) - β ^ 2 by
        rw [h]
      dsimp only [μ₁, μ₂, d₁, d₂]
      rw [← max_sub_sub_right]
      congr 1 <;> ring
    rw [hfn, ← Monotone.map_csInf_of_continuousAt (f := fun z : ℝ ↦ z - β ^ 2)
      (by fun_prop) (fun _ _ h ↦ sub_le_sub_right h _)
      (Set.range_nonempty _) ⟨(d₁ - μ₁ ^ 2) ⊓ (d₂ - μ₂ ^ 2), ?_⟩]
    · rw [sInf_range_max_quad μ₁ d₁ μ₂ d₂]
    · rintro _ ⟨α, rfl⟩
      exact (inf_le_left.trans (by linarith [sq_nonneg (α - μ₁)])).trans (le_max_left _ _)
  have houter :
      (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
            α ^ 2 - 2 * ((∫ ω, X ω ∂(![P₁, P₂] i) + ∫ ω, X ω ∂(![P₁, P₂] i)) / 2) * α - β ^ 2 +
              2 * ((∫ ω, X ω ∂(![P₁, P₂] i) - ∫ ω, X ω ∂(![P₁, P₂] i)) / 2) * β +
              ∫ ω, X ω * X ω ∂(![P₁, P₂] i)))) =
      Set.range fun β : ℝ ↦ C - β ^ 2 := by
    ext z; simp only [Set.mem_range, hslice]
  have hgreat : IsGreatest (Set.range fun β : ℝ ↦ C - β ^ 2) C :=
    ⟨⟨0, by ring⟩, fun _ ⟨β, hβ⟩ ↦ hβ ▸ by linarith [sq_nonneg β]⟩
  have hv1 : d₁ - μ₁ ^ 2 = Var[X; P₁] := by
    rw [variance_eq_sub hX₁]; simp only [Pi.pow_apply, d₁, μ₁]
  have hv2 : d₂ - μ₂ ^ 2 = Var[X; P₂] := by
    rw [variance_eq_sub hX₂]; simp only [Pi.pow_apply, d₂, μ₂]
  rw [houter, hgreat.csSup_eq]
  dsimp only [C]
  rw [hv1, hv2, max_assoc]

end UpperVarianceFinite

/-! ### 4. Closed-form algorithm for finite-family upper and lower covariances -/

section FiniteCovarianceAlgorithm
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 4.4 (`\label{thm_cal_cov}`, `\label{eq_qij}`, `\label{eq_muij}`)**: closed-form
formula for `upperCovariance (Set.range P) X Y` over all $K \ge 1$ (`[NeZero K]`) in terms of
individual covariances $c_i = C_{P_i}(X, Y)$ and pairwise polynomials $q_{ij}(\tilde{\mu}_{ij})$
for $1 \le i \le j \le K$. -/
theorem upperCovariance_range_eq_sup {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    let a : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let b : Fin K → ℝ := fun i ↦ ∫ ω, Y ω ∂(P i)
    let c : Fin K → ℝ := fun i ↦ cov[X, Y; P i]
    upperCovariance (Set.range P) X Y =
      max (Finset.univ.sup' Finset.univ_nonempty c)
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup' ⟨(0, 0), by simp⟩
          (fun p ↦ pairCovQuad (a p.1) (b p.1) (c p.1) (a p.2) (b p.2) (c p.2)
            (pairCovClamp (a p.1) (b p.1) (c p.1) (a p.2) (b p.2) (c p.2)))) := by
  intro a b c
  rw [upperCovariance_range_eq_sSup_bilinearSimplexObj_simplex hP hX hY,
    sSup_image_bilinearSimplexObj]
  have hc : (fun i : Fin K ↦ ∫ ω, X ω * Y ω ∂(P i) - a i * b i) = c := by
    ext i
    have := hP i
    exact (covariance_eq_sub (hX i) (hY i)).symm
  congr 1
  · congr 1
  · refine Finset.sup'_congr ⟨(0, 0), by simp⟩ rfl fun p _ ↦ ?_
    rw [qpPairQuad_eq_pairCovQuad, qpPairClamp_eq_pairCovClamp]
    have hp1 : ∫ ω, X ω * Y ω ∂(P p.1) - a p.1 * b p.1 = c p.1 := congrFun hc p.1
    have hp2 : ∫ ω, X ω * Y ω ∂(P p.2) - a p.2 * b p.2 = c p.2 := congrFun hc p.2
    dsimp only [a, b] at hp1 hp2 ⊢
    rw [hp1, hp2]

/-- **Algorithm of Upper Covariance (strict-pairs form, $K \ge 2$)**: closed-form upper
covariance maximizing over individual covariances $c_i$ and strict index pairs $i < j$. -/
theorem upperCovariance_range_eq_sup_of_two_le {K : ℕ} (hK : 2 ≤ K)
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    let a : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let b : Fin K → ℝ := fun i ↦ ∫ ω, Y ω ∂(P i)
    let c : Fin K → ℝ := fun i ↦ cov[X, Y; P i]
    upperCovariance (Set.range P) X Y =
      max (Finset.univ.sup' hUniv c)
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
          (fun p ↦ pairCovQuad (a p.1) (b p.1) (c p.1) (a p.2) (b p.2) (c p.2)
            (pairCovClamp (a p.1) (b p.1) (c p.1) (a p.2) (b p.2) (c p.2)))) := by
  have : NeZero K := ⟨by omega⟩
  intro hUniv hPairs a b c
  rw [upperCovariance_range_eq_sSup_bilinearSimplexObj_simplex hP hX hY,
    sSup_image_bilinearSimplexObj_of_two_le hK]
  have hc : (fun i : Fin K ↦ ∫ ω, X ω * Y ω ∂(P i) - a i * b i) = c := by
    ext i
    have := hP i
    exact (covariance_eq_sub (hX i) (hY i)).symm
  congr 1
  · congr 1
  · refine Finset.sup'_congr hPairs rfl fun p _ ↦ ?_
    rw [qpPairQuad_eq_pairCovQuad, qpPairClamp_eq_pairCovClamp]
    have hp1 : ∫ ω, X ω * Y ω ∂(P p.1) - a p.1 * b p.1 = c p.1 := congrFun hc p.1
    have hp2 : ∫ ω, X ω * Y ω ∂(P p.2) - a p.2 * b p.2 = c p.2 := congrFun hc p.2
    dsimp only [a, b] at hp1 hp2 ⊢
    rw [hp1, hp2]

/-- **Remark 4.5**: lower covariance under a finite probability family reduces to upper
covariance via $\underline{C}(X, Y) = -\overline{C}(X, -Y)$. -/
theorem lowerCovariance_range_eq_neg_upperCovariance_neg {K : ℕ} [NeZero K]
    {P : Fin K → Measure Ω} (hP : ∀ i, IsProbabilityMeasure (P i))
    {X Y : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (hY : ∀ i, MemLp Y 2 (P i)) :
    lowerCovariance (Set.range P) X Y = -upperCovariance (Set.range P) X (-Y) := by
  have hprob : ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by rintro _ ⟨i, rfl⟩; exact hP i
  exact lowerCovariance_neg_right (Set.range_nonempty P) hprob
    (hasFiniteUpperSqMoment_range hX) (hasFiniteUpperSqMoment_range hY)

end FiniteCovarianceAlgorithm

/-! ### 5. Upper/lower covariance matrices and uncertainty set -/

section CovarianceMatrices
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper covariance matrix $\overline{\Sigma} = (\overline{C}(X_i, X_j))_{1 \le i,j \le n}$
(`Equation \label{co1}`). -/
noncomputable def upperCovMatrix {n : ℕ} (𝓟 : Set (Measure Ω)) (X : Fin n → Ω → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ upperCovariance 𝓟 (X i) (X j)

/-- Definitional formula for `Papers.«arxiv-2402.17462».upperCovMatrix`. -/
theorem upperCovMatrix_def {n : ℕ} (𝓟 : Set (Measure Ω)) (X : Fin n → Ω → ℝ) :
    upperCovMatrix 𝓟 X = fun i j ↦ upperCovariance 𝓟 (X i) (X j) :=
  rfl

@[simp, grind =]
theorem upperCovMatrix_apply {n : ℕ} (𝓟 : Set (Measure Ω)) (X : Fin n → Ω → ℝ) (i j : Fin n) :
    upperCovMatrix 𝓟 X i j = upperCovariance 𝓟 (X i) (X j) :=
  rfl

/-- Lower covariance matrix $\underline{\Sigma} = (\underline{C}(X_i, X_j))_{1 \le i,j \le n}$
(`Equation \label{co1}`). -/
noncomputable def lowerCovMatrix {n : ℕ} (𝓟 : Set (Measure Ω)) (X : Fin n → Ω → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ lowerCovariance 𝓟 (X i) (X j)

/-- Definitional formula for `Papers.«arxiv-2402.17462».lowerCovMatrix`. -/
theorem lowerCovMatrix_def {n : ℕ} (𝓟 : Set (Measure Ω)) (X : Fin n → Ω → ℝ) :
    lowerCovMatrix 𝓟 X = fun i j ↦ lowerCovariance 𝓟 (X i) (X j) :=
  rfl

@[simp, grind =]
theorem lowerCovMatrix_apply {n : ℕ} (𝓟 : Set (Measure Ω)) (X : Fin n → Ω → ℝ) (i j : Fin n) :
    lowerCovMatrix 𝓟 X i j = lowerCovariance 𝓟 (X i) (X j) :=
  rfl

/-- The upper covariance matrix `upperCovMatrix 𝓟 X` is symmetric (`Equation \label{co1}`). -/
theorem isSymm_upperCovMatrix {n : ℕ} {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, HasFiniteUpperSqMoment 𝓟 (X i)) :
    (upperCovMatrix 𝓟 X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, upperCovMatrix_apply]
  exact upperCovariance_comm h𝓟_ne h𝓟_prob (hX j) (hX i)

/-- The lower covariance matrix `lowerCovMatrix 𝓟 X` is symmetric (`Equation \label{co1}`). -/
theorem isSymm_lowerCovMatrix {n : ℕ} {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, HasFiniteUpperSqMoment 𝓟 (X i)) :
    (lowerCovMatrix 𝓟 X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, lowerCovMatrix_apply]
  exact lowerCovariance_comm h𝓟_ne h𝓟_prob (hX j) (hX i)

/-- For two random variables (`Fin 2`), the $2 \times 2$ upper covariance matrix
`upperCovMatrix 𝓟 X` is positive semidefinite (`Section 4`, line 880). -/
theorem posSemidef_upperCovMatrix_finTwo {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Fin 2 → Ω → ℝ}
    (hX : ∀ i, HasFiniteUpperSqMoment 𝓟 (X i)) :
    (upperCovMatrix 𝓟 X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_upperCovMatrix h𝓟_ne h𝓟_prob hX), ?_⟩
  intro v
  have hsymm : upperCovMatrix 𝓟 X 1 0 = upperCovMatrix 𝓟 X 0 1 :=
    upperCovariance_comm h𝓟_ne h𝓟_prob (hX 1) (hX 0)
  have hd0 : upperCovMatrix 𝓟 X 0 0 = upperVariance 𝓟 (X 0) :=
    (upperVariance_eq_upperCovariance_self h𝓟_ne h𝓟_prob (hX 0)).symm
  have hd1 : upperCovMatrix 𝓟 X 1 1 = upperVariance 𝓟 (X 1) :=
    (upperVariance_eq_upperCovariance_self h𝓟_ne h𝓟_prob (hX 1)).symm
  have hcs := abs_upperCovariance_le_sqrt_mul h𝓟_ne h𝓟_prob (hX 0) (hX 1)
  set a : ℝ := upperVariance 𝓟 (X 0)
  set b : ℝ := upperVariance 𝓟 (X 1)
  set c : ℝ := upperCovariance 𝓟 (X 0) (X 1)
  have ha : 0 ≤ a := upperVariance_nonneg 𝓟 (X 0)
  have hb : 0 ≤ b := upperVariance_nonneg 𝓟 (X 1)
  have hquad : star v ⬝ᵥ (upperCovMatrix 𝓟 X *ᵥ v) =
      v 0 ^ 2 * a + 2 * v 0 * v 1 * c + v 1 ^ 2 * b := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two]
    rw [hsymm, hd0, hd1]
    dsimp only [a, b, c]
    rw [upperCovMatrix_apply]
    ring
  have habs_prod : -(2 * |v 0| * |v 1| * Real.sqrt (a * b)) ≤ 2 * v 0 * v 1 * c := by
    have h1 : -(|v 0| * |v 1| * |c|) ≤ v 0 * v 1 * c := by
      have := neg_abs_le (v 0 * v 1 * c)
      rwa [abs_mul, abs_mul] at this
    have h2 : |v 0| * |v 1| * |c| ≤ |v 0| * |v 1| * Real.sqrt (a * b) :=
      mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have hsq_id : (|v 0| * Real.sqrt a - |v 1| * Real.sqrt b) ^ 2 =
      v 0 ^ 2 * a - 2 * |v 0| * |v 1| * Real.sqrt (a * b) + v 1 ^ 2 * b := by
    calc (|v 0| * Real.sqrt a - |v 1| * Real.sqrt b) ^ 2
        = |v 0| ^ 2 * Real.sqrt a ^ 2 - 2 * |v 0| * |v 1| * (Real.sqrt a * Real.sqrt b) +
            |v 1| ^ 2 * Real.sqrt b ^ 2 := by ring
      _ = v 0 ^ 2 * a - 2 * |v 0| * |v 1| * Real.sqrt (a * b) + v 1 ^ 2 * b := by
          rw [sq_abs, sq_abs, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha b]
  rw [hquad]
  linarith [sq_nonneg (|v 0| * Real.sqrt a - |v 1| * Real.sqrt b)]

/-- Uncertainty set of covariance matrices
$\mathcal{C}_{\Sigma} = \{\Sigma_Q : Q \in \mathrm{co}(\mathcal{P})\}$ induced by the credal
convex hull (`Definition 4.7`, lines 922–925). -/
noncomputable def covMatrixUncertaintySet {n : ℕ} (𝓟 : Set (Measure Ω))
    (X : Ω → EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {TauCeti.covMatrix (Q.map X) | Q ∈ credalConvexHull 𝓟}

/-- Definitional formula for `Papers.«arxiv-2402.17462».covMatrixUncertaintySet`. -/
theorem covMatrixUncertaintySet_def {n : ℕ} (𝓟 : Set (Measure Ω))
    (X : Ω → EuclideanSpace ℝ (Fin n)) :
    covMatrixUncertaintySet 𝓟 X = {TauCeti.covMatrix (Q.map X) | Q ∈ credalConvexHull 𝓟} :=
  rfl

@[simp, grind =]
theorem mem_covMatrixUncertaintySet_iff {n : ℕ} {𝓟 : Set (Measure Ω)}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ covMatrixUncertaintySet 𝓟 X ↔
      ∃ Q ∈ credalConvexHull 𝓟, TauCeti.covMatrix (Q.map X) = M :=
  Iff.rfl

private lemma memLp_two_vec_of_mem_credalConvexHull {n : ℕ} {𝓟 : Set (Measure Ω)}
    {Q : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hQ : Q ∈ credalConvexHull 𝓟) (hX : ∀ P ∈ 𝓟, MemLp X 2 P) : MemLp X 2 Q := by
  classical
  obtain ⟨m, P, w, hP, _, _, rfl⟩ := mem_credalConvexHull_iff.mp hQ
  suffices h : ∀ s : Finset (Fin m), MemLp X 2 (∑ i ∈ s, ENNReal.ofReal (w i) • P i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [MemLp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hX (P i) (hP i)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Every matrix in `covMatrixUncertaintySet 𝓟 X` is positive semidefinite
(`Section 4`, line 926). -/
theorem posSemidef_of_mem_covMatrixUncertaintySet {n : ℕ} {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ P ∈ 𝓟, MemLp X 2 P)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ covMatrixUncertaintySet 𝓟 X) :
    M.PosSemidef := by
  obtain ⟨Q, hQ, rfl⟩ := mem_covMatrixUncertaintySet_iff.mp hM
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hXQ : MemLp X 2 Q := memLp_two_vec_of_mem_credalConvexHull hQ hX
  have hXaem : AEMeasurable X Q := hXQ.aestronglyMeasurable.aemeasurable
  have hmap_prob : IsProbabilityMeasure (Q.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXaem).mpr hQprob
  have hmap_lp : MemLp id 2 (Q.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXaem).2 hXQ
  exact TauCeti.posSemidef_covMatrix (Q.map X) hmap_lp

/-- **Proposition 4.8 (`lines 928–931`)**: every matrix $\Sigma \in \mathcal{C}_{\Sigma}$ has
entries bounded entrywise between the lower and upper covariances:
$\underline{C}(X_i, X_j) \le \Sigma_{ij} \le \overline{C}(X_i, X_j)$. -/
theorem entrywise_bounds_of_mem_covMatrixUncertaintySet {n : ℕ} {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n, HasFiniteUpperSqMoment 𝓟 (fun ω ↦ X ω i))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ covMatrixUncertaintySet 𝓟 X) (i j : Fin n) :
    lowerCovariance 𝓟 (fun ω ↦ X ω i) (fun ω ↦ X ω j) ≤ M i j ∧
      M i j ≤ upperCovariance 𝓟 (fun ω ↦ X ω i) (fun ω ↦ X ω j) := by
  obtain ⟨Q, hQ, rfl⟩ := mem_covMatrixUncertaintySet_iff.mp hM
  have hcoord : ∀ k : Fin n, MemLp (fun ω ↦ X ω k) 2 Q := fun k ↦
    (hX k).mem_credalConvexHull.1 Q hQ
  have hpi_aem : AEMeasurable (fun ω (k : Fin n) ↦ X ω k) Q :=
    aemeasurable_pi_iff.mpr fun k ↦ (hcoord k).aemeasurable
  have hX_eq : X = fun ω ↦ WithLp.toLp 2 (fun k ↦ X ω k) :=
    funext fun ω ↦ (WithLp.toLp_ofLp 2 (X ω)).symm
  have hcont : Continuous (fun v : Fin n → ℝ ↦ WithLp.toLp 2 v) := by fun_prop
  have hXaem : AEMeasurable X Q := by
    rw [hX_eq]
    exact hcont.measurable.comp_aemeasurable hpi_aem
  have hproj_meas : ∀ k : Fin n, AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z k)
      (Q.map X) := fun k ↦
    (EuclideanSpace.proj k).continuous.aestronglyMeasurable
  have hentry : TauCeti.covMatrix (Q.map X) i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; Q] := by
    rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj_meas i) (hproj_meas j) hXaem]
  rw [hentry,
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob (hX i) (hX j),
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob (hX i) (hX j)]
  exact ⟨csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob (hX i) (hX j)) ⟨Q, hQ, rfl⟩,
    le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob (hX i) (hX j)) ⟨Q, hQ, rfl⟩⟩

end CovarianceMatrices

end Papers.arxiv_2402_17462
