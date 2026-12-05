module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2406_12264.KowalskiFavard
public import Papers.arxiv_2406_12264.LpNeuralProjection

/-!
# Hilbert-Space `L²([-1, 1]^d)` Neural Projection Operators and Kowalski's Criterion

Formalizes Section 4 (`\label{sec:L_2}`, lines 416–461) of `arXiv:2406.12264v5` on top of
`Papers.arxiv_2406_12264.KowalskiFavard` and `Papers.arxiv_2406_12264.LpNeuralProjection`:

1. Hypercube domain `[-1, 1]^d`: `hypercubeSet`, `isCompact_hypercubeSet`,
   `instCompactSpaceHypercubeSet`, `compactSpace_hypercubeSet`.
2. Kowalski `L²` continuity and Riesz density (`Lemma 4.2`):
   `kowalski_functional_apply_orthonormal`, `kowalski_norm_functional_le`,
   `kowalski_exists_norm_bound`, `kowalski_riesz_density_L2_block`,
   `kowalski_riesz_density_L2`, `kowalski_riesz_density_L2_dimOne`.
3. Hilbert-space universal approximation (`Theorem 4.3`):
   `l2NeuralProjectionUniversal`, `l2NeuralProjectionUniversal_dimOne`.
4. Complete orthonormal polynomial corollary (`line 460`):
   `l2IntegralFunctional`, `isOrthogonalPolySeq_l2IntegralFunctional`,
   `abs_l2IntegralFunctional_le`, `norm_polyProjCLM_le_one_of_orthonormal`,
   `l2OrthonormalPolyUniversal`. (The concrete `d = 1` Legendre witness is in
   `HilbertProjectionWitness`.)

## Main declarations

- `Papers.arxiv_2406_12264.hypercubeSet`,
  `Papers.arxiv_2406_12264.isCompact_hypercubeSet`,
  `Papers.arxiv_2406_12264.instCompactSpaceHypercubeSet`,
  `Papers.arxiv_2406_12264.compactSpace_hypercubeSet`.
- `Papers.arxiv_2406_12264.kowalski_functional_apply_orthonormal`,
  `Papers.arxiv_2406_12264.kowalski_norm_functional_le`,
  `Papers.arxiv_2406_12264.kowalski_exists_norm_bound`,
  `Papers.arxiv_2406_12264.kowalski_riesz_density_L2_block`,
  `Papers.arxiv_2406_12264.kowalski_riesz_density_L2`,
  `Papers.arxiv_2406_12264.kowalski_riesz_density_L2_dimOne`.
- `Papers.arxiv_2406_12264.l2NeuralProjectionUniversal`,
  `Papers.arxiv_2406_12264.l2NeuralProjectionUniversal_dimOne`.
- `Papers.arxiv_2406_12264.l2IntegralFunctional`,
  `Papers.arxiv_2406_12264.isOrthogonalPolySeq_l2IntegralFunctional`,
  `Papers.arxiv_2406_12264.abs_l2IntegralFunctional_le`,
  `Papers.arxiv_2406_12264.norm_polyProjCLM_le_one_of_orthonormal`,
  `Papers.arxiv_2406_12264.l2OrthonormalPolyUniversal`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`, lines 416–461):
- Hypercube domain (line 418): `hypercubeSet`, `isCompact_hypercubeSet`,
  `compactSpace_hypercubeSet`.
- `\label{hyp:Kow}` (lines 422–436): formalized in `KowalskiFavard` (`KowalskiHypothesis`,
  `kowalskiFunctional`).
- `\label{lem:Kow}` (lines 440–446): `kowalski_functional_apply_orthonormal`,
  `kowalski_norm_functional_le`, `kowalski_exists_norm_bound`, `kowalski_riesz_density_L2_block`,
  `kowalski_riesz_density_L2`, `kowalski_riesz_density_L2_dimOne`.
- `\label{thm:linear_universal_L2}` / `\label{ineq:linear_approx_L2}` (lines 449–458):
  `l2NeuralProjectionUniversal`, `l2NeuralProjectionUniversal_dimOne`.
- Complete orthonormal specialization (`ρ = 1`, line 460): `l2IntegralFunctional`,
  `norm_polyProjCLM_le_one_of_orthonormal`, `l2OrthonormalPolyUniversal`.
-/

public section

open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace
open MeasureTheory NeuralNetwork

namespace Papers.arxiv_2406_12264

private lemma holderConjugate_two_two : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ENNReal.HolderConjugate.instTwoTwo

/-! ### 1. Hypercube Domain `[-1, 1]^d` -/

section HypercubeDomain

/-- The `d`-dimensional closed hypercube `[-1, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`
(Section 4, line 418). -/
def hypercubeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1}

theorem hypercubeSet_def (d : ℕ) :
    hypercubeSet d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1} := by
  simp [hypercubeSet]

@[simp, grind =]
theorem mem_hypercubeSet_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ hypercubeSet d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := by
  simp [hypercubeSet]

/-- The hypercube `[-1, 1]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_hypercubeSet (d : ℕ) : IsCompact (hypercubeSet d) := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : hypercubeSet d =
      WithLp.toLp 2 '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [mem_hypercubeSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [heq]
  exact hpi.image (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- Canonical `CompactSpace` instance on `hypercubeSet d`. -/
scoped instance instCompactSpaceHypercubeSet (d : ℕ) : CompactSpace (hypercubeSet d) :=
  isCompact_iff_compactSpace.mp (isCompact_hypercubeSet d)

/-- `CompactSpace` witness for `hypercubeSet d`. -/
theorem compactSpace_hypercubeSet (d : ℕ) : CompactSpace (hypercubeSet d) :=
  instCompactSpaceHypercubeSet d

end HypercubeDomain

/-! ### 2. Kowalski `L²` Continuity and Riesz Density (`Lemma 4.2`) -/

section KowalskiRieszDensity

attribute [local instance] compactSpace_hypercubeSet

private lemma norm_sq_sum_smul_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} {e : ι → H} (he : Orthonormal ℝ e)
    (s : Finset ι) (α : ι → ℝ) :
    ‖∑ k ∈ s, α k • e k‖ ^ 2 = ∑ k ∈ s, (α k) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp [sq]
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hnk; exact absurd hk hnk

/-- **Kowalski Functional Evaluation on `qSeq` (`Lemma 4.2`, step 1)**:
when `qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j` with `0 ∈ s k` and `KowalskiHypothesis pSeq`,
orthogonality against `pSeq 0 = 1` collapses `kowalskiFunctional pSeq hKow (qSeq k)` to the
zeroth mode `C_coeff k 0 * kowalskiFunctional pSeq hKow (pSeq 0 ^ 2)`. -/
theorem kowalski_functional_apply_orthonormal {d : ℕ}
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq)
    {qSeq : ℕ → MvPolynomial (Fin d) ℝ} {s : ℕ → Finset ℕ} {C_coeff : ℕ → ℕ → ℝ}
    (h0s : ∀ k, 0 ∈ s k) (hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j) (k : ℕ) :
    kowalskiFunctional pSeq hKow (qSeq k) =
      C_coeff k 0 * kowalskiFunctional pSeq hKow (pSeq 0 ^ 2) := by
  have hp0 := kowalskiHypothesis_pSeq_zero hKow
  rw [hq_exp k, map_sum, Finset.sum_eq_single 0]
  · rw [LinearMap.map_smul, smul_eq_mul, sq, hp0, mul_one]
  · intro j _ hj0
    rw [LinearMap.map_smul, smul_eq_mul, kowalskiFunctional_pSeq_ne_zero hKow hj0, mul_zero]
  · intro hnot; exact absurd (h0s k) hnot

/-- **Explicit `L²` Continuity Bound for Kowalski's Functional (`Lemma 4.2`, step 2)**:
for every multivariate polynomial `P`,
`|ℒ P| ≤ (|ℒ (pSeq 0 ^ 2)| * Real.sqrt (∑' k, (C_coeff k 0) ^ 2)) * ‖polyToLp 2 μ P‖`,
where `ℒ = kowalskiFunctional pSeq hKow`. -/
theorem kowalski_norm_functional_le {d : ℕ}
    (μ : Measure (hypercubeSet d)) [IsFiniteMeasure μ]
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq)
    {qSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (horth_q : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq k)))
    (hspan_q : Submodule.span ℝ (Set.range qSeq) = ⊤)
    {s : ℕ → Finset ℕ} {C_coeff : ℕ → ℕ → ℝ}
    (h0s : ∀ k, 0 ∈ s k) (hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j)
    (hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2)) (P : MvPolynomial (Fin d) ℝ) :
    |kowalskiFunctional pSeq hKow P| ≤
      (|kowalskiFunctional pSeq hKow (pSeq 0 ^ 2)| * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2)) *
        ‖polyToLp 2 μ P‖ := by
  have hP_mem : P ∈ Submodule.span ℝ (Set.range qSeq) := by rw [hspan_q]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_mem
  let S_P : Finset ℕ := c.support
  let α : ℕ → ℝ := fun k ↦ c k
  have hP_eq : P = ∑ k ∈ S_P, α k • qSeq k := by rw [← hc, Finsupp.sum]
  have hLP : kowalskiFunctional pSeq hKow P =
      kowalskiFunctional pSeq hKow (pSeq 0 ^ 2) * ∑ k ∈ S_P, α k * C_coeff k 0 := by
    rw [hP_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul,
      kowalski_functional_apply_orthonormal hKow h0s hq_exp k]
    ring
  have hnorm_sq : ‖polyToLp 2 μ P‖ ^ 2 = ∑ k ∈ S_P, (α k) ^ 2 := by
    have hLp_eq : polyToLp 2 μ P = ∑ k ∈ S_P, α k • polyToLp 2 μ (qSeq k) := by
      rw [hP_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.map_smul]
    rw [hLp_eq]
    exact norm_sq_sum_smul_orthonormal horth_q S_P α
  have hcs : (∑ k ∈ S_P, α k * C_coeff k 0) ^ 2 ≤
      ‖polyToLp 2 μ P‖ ^ 2 * (∑' k : ℕ, (C_coeff k 0) ^ 2) := by
    rw [hnorm_sq]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_P α (fun k ↦ C_coeff k 0)
    have h2 : ∑ k ∈ S_P, (C_coeff k 0) ^ 2 ≤ ∑' k : ℕ, (C_coeff k 0) ^ 2 :=
      hsumm.sum_le_tsum S_P fun k _ ↦ sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun k _ ↦ sq_nonneg (α k)))
  have habs_sum : |∑ k ∈ S_P, α k * C_coeff k 0| ≤
      ‖polyToLp 2 μ P‖ * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    calc
      Real.sqrt ((∑ k ∈ S_P, α k * C_coeff k 0) ^ 2)
        ≤ Real.sqrt (‖polyToLp 2 μ P‖ ^ 2 * (∑' k : ℕ, (C_coeff k 0) ^ 2)) :=
          Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (‖polyToLp 2 μ P‖ ^ 2) * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = ‖polyToLp 2 μ P‖ * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hLP, abs_mul]
  calc
    |kowalskiFunctional pSeq hKow (pSeq 0 ^ 2)| * |∑ k ∈ S_P, α k * C_coeff k 0|
      ≤ |kowalskiFunctional pSeq hKow (pSeq 0 ^ 2)| *
          (‖polyToLp 2 μ P‖ * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2)) :=
        mul_le_mul_of_nonneg_left habs_sum (abs_nonneg _)
    _ = (|kowalskiFunctional pSeq hKow (pSeq 0 ^ 2)| * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2)) *
          ‖polyToLp 2 μ P‖ := by
        ring

/-- Existence of the `L²` continuity constant for Kowalski's Favard functional. -/
theorem kowalski_exists_norm_bound {d : ℕ}
    (μ : Measure (hypercubeSet d)) [IsFiniteMeasure μ]
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq)
    {qSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (horth_q : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq k)))
    (hspan_q : Submodule.span ℝ (Set.range qSeq) = ⊤)
    {s : ℕ → Finset ℕ} {C_coeff : ℕ → ℕ → ℝ}
    (h0s : ∀ k, 0 ∈ s k) (hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j)
    (hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2)) :
    ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ,
      |kowalskiFunctional pSeq hKow P| ≤ C * ‖polyToLp 2 μ P‖ :=
  ⟨|kowalskiFunctional pSeq hKow (pSeq 0 ^ 2)| * Real.sqrt (∑' k : ℕ, (C_coeff k 0) ^ 2),
    kowalski_norm_functional_le μ hKow horth_q hspan_q h0s hq_exp hsumm⟩

/-- **Kowalski `L²([-1, 1]^d)` Block-Orthogonal Riesz Representation (`Lemma 4.2` without
block-diagonality)**: under `KowalskiHypothesis pSeq` alone, if `qSeq` is an orthonormal
polynomial sequence with dense span in `Lp ℝ 2 μ` expanding as
`qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j` with `0 ∈ s k` and
`Summable (fun k ↦ (C_coeff k 0) ^ 2)`, then `kowalskiFunctional pSeq hKow` extends continuously
to `Lp ℝ 2 μ` and is represented by a strictly positive-definite density `ρ : Lp ℝ 2 μ` that
makes distinct total-degree blocks orthogonal and admits a complete `ρ`-orthonormal polynomial
basis `pSeq'`. -/
theorem kowalski_riesz_density_L2_block {d : ℕ}
    (μ : Measure (hypercubeSet d)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq)
    {qSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (horth_q : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq k)))
    (hspan_q : Submodule.span ℝ (Set.range qSeq) = ⊤)
    {s : ℕ → Finset ℕ} {C_coeff : ℕ → ℕ → ℝ}
    (h0s : ∀ k, 0 ∈ s k) (hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j)
    (hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2)) :
    let hL_bound := kowalski_exists_norm_bound μ hKow horth_q hspan_q h0s hq_exp hsumm
    ∃ ρ : Lp ℝ 2 μ,
      (∀ f : Lp ℝ 2 μ,
        extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
          (kowalskiFunctional pSeq hKow) hL_bound f =
          ∫ x : hypercubeSet d, ρ x * f x ∂μ) ∧
      (∀ P : MvPolynomial (Fin d) ℝ, P ≠ 0 →
        0 < ∫ x : hypercubeSet d, ρ x * (polyToLp 2 μ (P ^ 2)) x ∂μ) ∧
      (∀ i k : ℕ, (pSeq i).totalDegree ≠ (pSeq k).totalDegree →
        ∫ x : hypercubeSet d, ρ x * (polyToLp 2 μ (pSeq i * pSeq k)) x ∂μ = 0) ∧
      ∃ pSeq' : ℕ → MvPolynomial (Fin d) ℝ,
        IsOrthogonalPolySeq (kowalskiFunctional pSeq hKow) pSeq' ∧
        Submodule.span ℝ (Set.range pSeq') = ⊤ ∧
        ∀ i k : ℕ,
          ∫ x : hypercubeSet d, ρ x * (polyToLp 2 μ (pSeq' i * pSeq' k)) x ∂μ =
            if i = k then 1 else 0 := by
  intro hL_bound
  obtain ⟨ρ, hρ_ext, hρ_poly⟩ :=
    exists_riesz_density_of_polyFunctional (hpq := holderConjugate_two_two)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (kowalskiFunctional pSeq hKow) hL_bound
  obtain ⟨pSeq', horth', hspan', hortho'⟩ := exists_orthonormalPolySeq_of_kowalski hKow
  refine ⟨ρ, hρ_ext, ?_, ?_, pSeq', horth', hspan', ?_⟩
  · intro P hP
    rw [← hρ_poly (P ^ 2)]
    exact kowalskiFunctional_sq_pos hKow hP
  · intro i k hik
    rw [← hρ_poly (pSeq i * pSeq k)]
    exact kowalskiFunctional_block_orth hKow i k hik
  · intro i k
    rw [← hρ_poly (pSeq' i * pSeq' k)]
    exact hortho' i k

/-- **Kowalski `L²([-1, 1]^d)` Riesz Representation Lemma (`Lemma 4.2`, lines
440–446)**: under `KowalskiHypothesis pSeq` and `KowalskiBlockDiag hKow`, if `qSeq` is an
orthonormal polynomial sequence with dense span in `Lp ℝ 2 μ` expanding as
`qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j` with `0 ∈ s k` and
`Summable (fun k ↦ (C_coeff k 0) ^ 2)`, then `kowalskiFunctional pSeq hKow` extends continuously
to `Lp ℝ 2 μ` and is represented by a density `ρ : Lp ℝ 2 μ` with
`∫ x, ρ x * (pSeq i * pSeq k)(x) ∂μ = δ_{ik} m_k` (`m_k ≠ 0`). -/
theorem kowalski_riesz_density_L2 {d : ℕ}
    (μ : Measure (hypercubeSet d)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq)
    (hdiag : KowalskiBlockDiag hKow)
    {qSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (horth_q : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq k)))
    (hspan_q : Submodule.span ℝ (Set.range qSeq) = ⊤)
    {s : ℕ → Finset ℕ} {C_coeff : ℕ → ℕ → ℝ}
    (h0s : ∀ k, 0 ∈ s k) (hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j)
    (hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2)) :
    let hL_bound := kowalski_exists_norm_bound μ hKow horth_q hspan_q h0s hq_exp hsumm
    ∃ (ρ : Lp ℝ 2 μ) (m : ℕ → ℝ),
      (∀ k : ℕ, m k ≠ 0) ∧
      (∀ f : Lp ℝ 2 μ,
        extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
          (kowalskiFunctional pSeq hKow) hL_bound f =
          ∫ x : hypercubeSet d, ρ x * f x ∂μ) ∧
      ∀ i k : ℕ,
        ∫ x : hypercubeSet d, ρ x * (polyToLp 2 μ (pSeq i * pSeq k)) x ∂μ =
          if i = k then m k else 0 := by
  intro hL_bound
  have horth := kowalskiFunctional_isOrthogonalPolySeq_of_blockDiag hKow hdiag
  obtain ⟨horth_ne, horth_sq⟩ := (isOrthogonalPolySeq_iff _ pSeq).mp horth
  obtain ⟨ρ, hρ_ext, hρ_poly⟩ :=
    exists_riesz_density_of_polyFunctional (hpq := holderConjugate_two_two)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (kowalskiFunctional pSeq hKow) hL_bound
  refine ⟨ρ, fun k ↦ kowalskiFunctional pSeq hKow (pSeq k ^ 2), horth_sq, hρ_ext, fun i k ↦ ?_⟩
  rw [← hρ_poly (pSeq i * pSeq k)]
  split_ifs with hik
  · subst hik; dsimp only; rw [← sq]
  · exact horth_ne i k hik

/-- **Univariate (`d = 1`) Kowalski `L²([-1, 1])` Riesz Representation Lemma (`Lemma 4.2`)**:
in dimension `d = 1`, `KowalskiBlockDiag hKow` holds automatically from `KowalskiHypothesis pSeq`,
yielding the full `Lemma 4.2` conclusion without an explicit block-diagonality assumption. -/
theorem kowalski_riesz_density_L2_dimOne
    (μ : Measure (hypercubeSet 1)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq : ℕ → MvPolynomial (Fin 1) ℝ} (hKow : KowalskiHypothesis pSeq)
    {qSeq : ℕ → MvPolynomial (Fin 1) ℝ}
    (horth_q : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq k)))
    (hspan_q : Submodule.span ℝ (Set.range qSeq) = ⊤)
    {s : ℕ → Finset ℕ} {C_coeff : ℕ → ℕ → ℝ}
    (h0s : ∀ k, 0 ∈ s k) (hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j)
    (hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2)) :
    let hL_bound := kowalski_exists_norm_bound μ hKow horth_q hspan_q h0s hq_exp hsumm
    ∃ (ρ : Lp ℝ 2 μ) (m : ℕ → ℝ),
      (∀ k : ℕ, m k ≠ 0) ∧
      (∀ f : Lp ℝ 2 μ,
        extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
          (kowalskiFunctional pSeq hKow) hL_bound f =
          ∫ x : hypercubeSet 1, ρ x * f x ∂μ) ∧
      ∀ i k : ℕ,
        ∫ x : hypercubeSet 1, ρ x * (polyToLp 2 μ (pSeq i * pSeq k)) x ∂μ =
          if i = k then m k else 0 :=
  kowalski_riesz_density_L2 μ hKow (kowalskiBlockDiag_of_dim_one hKow)
    horth_q hspan_q h0s hq_exp hsumm

end KowalskiRieszDensity

/-! ### 3. Hilbert-Space Universal Approximation (`Theorem 4.3`) -/

section HilbertUniversalApproximation

attribute [local instance] compactSpace_hypercubeSet

/-- **Universal Approximation on `L²([-1, 1]^d)` (`Theorem 4.3`, lines 449–458)**:
if `pSeq₁` and `pSeq₂` satisfy
`KowalskiHypothesis`, `KowalskiBlockDiag`, and the `L²`-orthonormal expansion hypotheses of
`kowalski_riesz_density_L2`, have dense polynomial spans in `Lp ℝ 2 μ`, and induce uniformly
bounded projections `P_n`, then any continuous operator `T : Lp ℝ 2 μ → Lp ℝ 2 μ` is uniformly
approximated within `ε > 0` on any compact set `X ⊆ Lp ℝ 2 μ` by a single-hidden-layer
`Real.sigmoid` `NeuralProjectionOperator` with `op.L₁ = kowalskiFunctional pSeq₁ hKow₁` and
`op.L₂ = kowalskiFunctional pSeq₂ hKow₂`. -/
theorem l2NeuralProjectionUniversal {d : ℕ}
    (μ : Measure (hypercubeSet d)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq₁ : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow₁ : KowalskiHypothesis pSeq₁) (hdiag₁ : KowalskiBlockDiag hKow₁)
    {qSeq₁ : ℕ → MvPolynomial (Fin d) ℝ}
    (horth_q₁ : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq₁ k)))
    (hspan_q₁ : Submodule.span ℝ (Set.range qSeq₁) = ⊤)
    {s₁ : ℕ → Finset ℕ} {C_coeff₁ : ℕ → ℕ → ℝ}
    (h0s₁ : ∀ k, 0 ∈ s₁ k) (hq_exp₁ : ∀ k, qSeq₁ k = ∑ j ∈ s₁ k, C_coeff₁ k j • pSeq₁ j)
    (hsumm₁ : Summable (fun k ↦ (C_coeff₁ k 0) ^ 2))
    (hunif₁ : ∃ C > 0, ∀ n : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (kowalskiFunctional pSeq₁ hKow₁)
        (kowalski_exists_norm_bound μ hKow₁ horth_q₁ hspan_q₁ h0s₁ hq_exp₁ hsumm₁)
        pSeq₁ n‖ ≤ C)
    {pSeq₂ : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow₂ : KowalskiHypothesis pSeq₂) (hdiag₂ : KowalskiBlockDiag hKow₂)
    {qSeq₂ : ℕ → MvPolynomial (Fin d) ℝ}
    (horth_q₂ : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq₂ k)))
    (hspan_q₂ : Submodule.span ℝ (Set.range qSeq₂) = ⊤)
    {s₂ : ℕ → Finset ℕ} {C_coeff₂ : ℕ → ℕ → ℝ}
    (h0s₂ : ∀ k, 0 ∈ s₂ k) (hq_exp₂ : ∀ k, qSeq₂ k = ∑ j ∈ s₂ k, C_coeff₂ k j • pSeq₂ j)
    (hsumm₂ : Summable (fun k ↦ (C_coeff₂ k 0) ^ 2))
    (hunif₂ : ∃ C > 0, ∀ m : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (kowalskiFunctional pSeq₂ hKow₂)
        (kowalski_exists_norm_bound μ hKow₂ horth_q₂ hspan_q₂ h0s₂ hq_exp₂ hsumm₂)
        pSeq₂ m‖ ≤ C)
    {T : Lp ℝ 2 μ → Lp ℝ 2 μ} {X : Set (Lp ℝ 2 μ)} (hX : IsCompact X) (hT : Continuous T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (op : NeuralProjectionOperator d d)
      (φ₁ : polySpanSubmodule 2 μ op.pSeq₁ op.r₁ ≃L[ℝ] EuclideanSpace ℝ (Fin op.n))
      (φ₂ : polySpanSubmodule 2 μ op.pSeq₂ op.r₂ ≃L[ℝ] EuclideanSpace ℝ (Fin op.m)),
      op.pSeq₁ = pSeq₁ ∧ op.pSeq₂ = pSeq₂ ∧
      op.L₁ = kowalskiFunctional pSeq₁ hKow₁ ∧ op.L₂ = kowalskiFunctional pSeq₂ hKow₂ ∧
      op.fNet.hiddenLength = 1 ∧ op.ρNet₁.hiddenLength = 1 ∧ op.ρNet₂.hiddenLength = 1 ∧
      ∀ f ∈ X, ‖T f - op.eval φ₁ φ₂ f‖ < ε := by
  have hL₁_bound := kowalski_exists_norm_bound μ hKow₁ horth_q₁ hspan_q₁ h0s₁ hq_exp₁ hsumm₁
  have hL₂_bound := kowalski_exists_norm_bound μ hKow₂ horth_q₂ hspan_q₂ h0s₂ hq_exp₂ hsumm₂
  have horth₁ := kowalskiFunctional_isOrthogonalPolySeq_of_blockDiag hKow₁ hdiag₁
  have horth₂ := kowalskiFunctional_isOrthogonalPolySeq_of_blockDiag hKow₂ hdiag₂
  have hdense₁ := dense_iUnion_polySpanSubmodule_of_span_eq_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    μ pSeq₁ (kowalskiHypothesis_span_eq_top hKow₁)
  have hdense₂ := dense_iUnion_polySpanSubmodule_of_span_eq_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    μ pSeq₂ (kowalskiHypothesis_span_eq_top hKow₂)
  exact lpNeuralProjectionUniversal (by norm_num : (1 : ℝ≥0∞) < 2) holderConjugate_two_two
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (by norm_num : (1 : ℝ≥0∞) < 2) holderConjugate_two_two
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
    hL₁_bound horth₁ hdense₁ hunif₁ hL₂_bound horth₂ hdense₂ hunif₂ hX hT hε

/-- **Univariate (`d = 1`) Universal Approximation on `L²([-1, 1])` (`Theorem 4.3`)**:
eliminates `KowalskiBlockDiag` via `kowalskiBlockDiag_of_dim_one`. -/
theorem l2NeuralProjectionUniversal_dimOne
    (μ : Measure (hypercubeSet 1)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq₁ : ℕ → MvPolynomial (Fin 1) ℝ} (hKow₁ : KowalskiHypothesis pSeq₁)
    {qSeq₁ : ℕ → MvPolynomial (Fin 1) ℝ}
    (horth_q₁ : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq₁ k)))
    (hspan_q₁ : Submodule.span ℝ (Set.range qSeq₁) = ⊤)
    {s₁ : ℕ → Finset ℕ} {C_coeff₁ : ℕ → ℕ → ℝ}
    (h0s₁ : ∀ k, 0 ∈ s₁ k) (hq_exp₁ : ∀ k, qSeq₁ k = ∑ j ∈ s₁ k, C_coeff₁ k j • pSeq₁ j)
    (hsumm₁ : Summable (fun k ↦ (C_coeff₁ k 0) ^ 2))
    (hunif₁ : ∃ C > 0, ∀ n : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (kowalskiFunctional pSeq₁ hKow₁)
        (kowalski_exists_norm_bound μ hKow₁ horth_q₁ hspan_q₁ h0s₁ hq_exp₁ hsumm₁)
        pSeq₁ n‖ ≤ C)
    {pSeq₂ : ℕ → MvPolynomial (Fin 1) ℝ} (hKow₂ : KowalskiHypothesis pSeq₂)
    {qSeq₂ : ℕ → MvPolynomial (Fin 1) ℝ}
    (horth_q₂ : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq₂ k)))
    (hspan_q₂ : Submodule.span ℝ (Set.range qSeq₂) = ⊤)
    {s₂ : ℕ → Finset ℕ} {C_coeff₂ : ℕ → ℕ → ℝ}
    (h0s₂ : ∀ k, 0 ∈ s₂ k) (hq_exp₂ : ∀ k, qSeq₂ k = ∑ j ∈ s₂ k, C_coeff₂ k j • pSeq₂ j)
    (hsumm₂ : Summable (fun k ↦ (C_coeff₂ k 0) ^ 2))
    (hunif₂ : ∃ C > 0, ∀ m : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (kowalskiFunctional pSeq₂ hKow₂)
        (kowalski_exists_norm_bound μ hKow₂ horth_q₂ hspan_q₂ h0s₂ hq_exp₂ hsumm₂)
        pSeq₂ m‖ ≤ C)
    {T : Lp ℝ 2 μ → Lp ℝ 2 μ} {X : Set (Lp ℝ 2 μ)} (hX : IsCompact X) (hT : Continuous T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (op : NeuralProjectionOperator 1 1)
      (φ₁ : polySpanSubmodule 2 μ op.pSeq₁ op.r₁ ≃L[ℝ] EuclideanSpace ℝ (Fin op.n))
      (φ₂ : polySpanSubmodule 2 μ op.pSeq₂ op.r₂ ≃L[ℝ] EuclideanSpace ℝ (Fin op.m)),
      op.pSeq₁ = pSeq₁ ∧ op.pSeq₂ = pSeq₂ ∧
      op.L₁ = kowalskiFunctional pSeq₁ hKow₁ ∧ op.L₂ = kowalskiFunctional pSeq₂ hKow₂ ∧
      op.fNet.hiddenLength = 1 ∧ op.ρNet₁.hiddenLength = 1 ∧ op.ρNet₂.hiddenLength = 1 ∧
      ∀ f ∈ X, ‖T f - op.eval φ₁ φ₂ f‖ < ε :=
  l2NeuralProjectionUniversal μ hKow₁ (kowalskiBlockDiag_of_dim_one hKow₁)
    horth_q₁ hspan_q₁ h0s₁ hq_exp₁ hsumm₁ hunif₁
    hKow₂ (kowalskiBlockDiag_of_dim_one hKow₂)
    horth_q₂ hspan_q₂ h0s₂ hq_exp₂ hsumm₂ hunif₂ hX hT hε

end HilbertUniversalApproximation

/-! ### 4. Complete Orthonormal Polynomial Corollary (`line 460`) -/

section OrthonormalPolynomialCorollary

attribute [local instance] compactSpace_hypercubeSet

/-- The `L²`-integration linear functional `ℒ(P) = ∫ x, P(x) dμ` corresponding to the unit
Riesz weight density `ρ = 1` (Section 4, line 460). -/
noncomputable def l2IntegralFunctional {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ x : S, (polyToLp 2 μ P) x ∂μ
  map_add' P Q := by
    rw [map_add]
    exact (integral_congr_ae (Lp.coeFn_add (polyToLp 2 μ P) (polyToLp 2 μ Q))).trans
      (integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two))
  map_smul' c P := by
    rw [map_smul, RingHom.id_apply]
    refine (integral_congr_ae (Lp.coeFn_smul c (polyToLp 2 μ P))).trans ?_
    simp_rw [Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul c _

theorem l2IntegralFunctional_def {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (P : MvPolynomial (Fin d) ℝ) :
    l2IntegralFunctional μ P = ∫ x : S, (polyToLp 2 μ P) x ∂μ := by
  simp [l2IntegralFunctional]

@[simp, grind =]
theorem l2IntegralFunctional_apply {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (P : MvPolynomial (Fin d) ℝ) :
    l2IntegralFunctional μ P = ∫ x : S, (polyToLp 2 μ P) x ∂μ := by
  simp [l2IntegralFunctional]

/-- On products `P * Q`, `l2IntegralFunctional μ (P * Q)` equals the `L²` inner product
`⟪polyToLp 2 μ P, polyToLp 2 μ Q⟫` (Section 4, line 460). -/
theorem l2IntegralFunctional_mul_eq_inner {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (P Q : MvPolynomial (Fin d) ℝ) :
    l2IntegralFunctional μ (P * Q) = ⟪polyToLp 2 μ P, polyToLp 2 μ Q⟫ := by
  rw [l2IntegralFunctional_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [polyToLp_coeFn 2 μ (P * Q), polyToLp_coeFn 2 μ P, polyToLp_coeFn 2 μ Q]
    with x hpq hp hq
  rw [hpq, hp, hq, map_mul, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Any `L²`-orthonormal polynomial sequence is orthogonal with respect to
`l2IntegralFunctional μ`. -/
theorem isOrthogonalPolySeq_l2IntegralFunctional {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (horth : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (pSeq k))) :
    IsOrthogonalPolySeq (l2IntegralFunctional μ) pSeq := by
  rw [isOrthogonalPolySeq_iff]
  refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · rw [l2IntegralFunctional_mul_eq_inner, horth.2 hij]
  · rw [sq, l2IntegralFunctional_mul_eq_inner, real_inner_self_eq_norm_sq, horth.1 k, one_pow]
    exact one_ne_zero

/-- Explicit `L²` continuity bound `|ℒ(P)| ≤ √(μ(S)) ‖P‖₂` for `l2IntegralFunctional μ`. -/
theorem abs_l2IntegralFunctional_le {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (P : MvPolynomial (Fin d) ℝ) :
    |l2IntegralFunctional μ P| ≤ Real.sqrt (μ.real Set.univ) * ‖polyToLp 2 μ P‖ := by
  have h1 : l2IntegralFunctional μ P = ⟪polyToLp 2 μ 1, polyToLp 2 μ P⟫ := by
    rw [← l2IntegralFunctional_mul_eq_inner, one_mul]
  have hnorm1_sq : ‖polyToLp 2 μ (1 : MvPolynomial (Fin d) ℝ)‖ ^ 2 = μ.real Set.univ := by
    rw [← real_inner_self_eq_norm_sq, ← l2IntegralFunctional_mul_eq_inner, one_mul,
      l2IntegralFunctional_apply]
    have hae : (polyToLp 2 μ (1 : MvPolynomial (Fin d) ℝ) : S → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [polyToLp_coeFn 2 μ 1] with x hx
      rw [hx, map_one]
    rw [integral_congr_ae hae]
    simp [Measure.real]
  have hnorm1 : ‖polyToLp 2 μ (1 : MvPolynomial (Fin d) ℝ)‖ = Real.sqrt (μ.real Set.univ) := by
    rw [← hnorm1_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, ← hnorm1]
  exact abs_real_inner_le_norm _ _

private lemma extendPolyFunctional_l2IntegralFunctional_eq_inner {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ,
      |l2IntegralFunctional μ P| ≤ C * ‖polyToLp 2 μ P‖)
    (f : Lp ℝ 2 μ) :
    extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (l2IntegralFunctional μ) hL_bound f =
      ⟪polyToLp 2 μ 1, f⟫ := by
  let L_ext :=
    extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (l2IntegralFunctional μ) hL_bound
  let L_inn := innerSL ℝ (polyToLp 2 μ (1 : MvPolynomial (Fin d) ℝ))
  have hclosed : IsClosed {g : Lp ℝ 2 μ | L_ext g = L_inn g} :=
    isClosed_eq L_ext.continuous L_inn.continuous
  have hsub : Set.range (polyToLp (S := S) 2 μ) ⊆ {g : Lp ℝ 2 μ | L_ext g = L_inn g} := by
    rintro _ ⟨P, rfl⟩
    change extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
        (l2IntegralFunctional μ) hL_bound (polyToLp 2 μ P) = ⟪polyToLp 2 μ 1, polyToLp 2 μ P⟫
    rw [extendPolyFunctional_polyToLp, ← l2IntegralFunctional_mul_eq_inner, one_mul]
  have hcl := closure_minimal hsub hclosed
  rw [(denseRange_polyToLp (S := S) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ).closure_range] at hcl
  exact hcl (Set.mem_univ f)

/-- For an `L²`-orthonormal polynomial sequence `pSeq`, the exact projection `P_n` under
`l2IntegralFunctional μ` is orthogonal and satisfies `‖P_n‖ ≤ 1` uniformly in `n` by
Pythagoras' theorem (Section 4, line 460). -/
theorem norm_polyProjCLM_le_one_of_orthonormal {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (horth : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (pSeq k)))
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ,
      |l2IntegralFunctional μ P| ≤ C * ‖polyToLp 2 μ P‖) (n : ℕ) :
    ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (l2IntegralFunctional μ) hL_bound pSeq n‖ ≤
      1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, polyProjCLM_apply]
  set e : ℕ → Lp ℝ 2 μ := fun k ↦ polyToLp 2 μ (pSeq k)
  have hcoeff : ∀ k : ℕ,
      extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (l2IntegralFunctional μ) hL_bound
          (mulContinuousLp (polyEvalCMap S (pSeq k)) f) / l2IntegralFunctional μ (pSeq k ^ 2) =
        ⟪e k, f⟫ := fun k ↦ by
    have hden : l2IntegralFunctional μ (pSeq k ^ 2) = 1 := by
      rw [sq, l2IntegralFunctional_mul_eq_inner, real_inner_self_eq_norm_sq, horth.1 k, one_pow]
    rw [hden, div_one, extendPolyFunctional_l2IntegralFunctional_eq_inner, L2.inner_def,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [polyToLp_coeFn 2 μ 1, polyToLp_coeFn 2 μ (pSeq k),
      mulContinuousLp_coeFn (polyEvalCMap S (pSeq k)) f] with x h1 hk hmul
    rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, h1, hmul, hk,
      map_one, polyEvalCMap_apply]
    ring
  have hPf_eq : polyProj (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (l2IntegralFunctional μ) hL_bound
      pSeq n f = ∑ k : Fin (n + 1), ⟪e k, f⟫ • e k := by
    rw [polyProj_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k]
  set Pf : Lp ℝ 2 μ :=
    polyProj (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ (l2IntegralFunctional μ) hL_bound pSeq n f
  have horth_rem : ⟪Pf, f - Pf⟫ = 0 := by
    rw [hPf_eq, sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp horth, Fin.val_eq_val,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ k]; simp
  have hpyth : ‖f‖ ^ 2 = ‖Pf‖ ^ 2 + ‖f - Pf‖ ^ 2 := by
    have h1 := norm_add_sq_real Pf (f - Pf)
    rw [add_sub_cancel, horth_rem] at h1
    linarith
  nlinarith [norm_nonneg Pf, norm_nonneg f, sq_nonneg ‖f - Pf‖]

/-- **Complete Orthonormal Polynomial Corollary (`Section 4`, line 460)**:
when `pSeq₁, pSeq₂ : ℕ → MvPolynomial (Fin d) ℝ` are complete orthonormal polynomial sequences in
`Lp ℝ 2 μ` on `hypercubeSet d`, taking `L₁ = L₂ = l2IntegralFunctional μ` (`ρ = 1`), orthogonality,
functional continuity, and uniform projection boundedness (`‖P_n‖ ≤ 1`) hold automatically, so
single-hidden-layer `Real.sigmoid` `NeuralProjectionOperator`s uniformly approximate any
continuous `T : Lp ℝ 2 μ → Lp ℝ 2 μ` on compact sets. -/
theorem l2OrthonormalPolyUniversal {d : ℕ}
    (μ : Measure (hypercubeSet d)) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {pSeq₁ pSeq₂ : ℕ → MvPolynomial (Fin d) ℝ}
    (horth₁ : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (pSeq₁ k)))
    (hspan₁ : Submodule.span ℝ (Set.range pSeq₁) = ⊤)
    (horth₂ : Orthonormal ℝ (fun k ↦ polyToLp 2 μ (pSeq₂ k)))
    (hspan₂ : Submodule.span ℝ (Set.range pSeq₂) = ⊤)
    {T : Lp ℝ 2 μ → Lp ℝ 2 μ} {X : Set (Lp ℝ 2 μ)} (hX : IsCompact X) (hT : Continuous T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (op : NeuralProjectionOperator d d)
      (φ₁ : polySpanSubmodule 2 μ op.pSeq₁ op.r₁ ≃L[ℝ] EuclideanSpace ℝ (Fin op.n))
      (φ₂ : polySpanSubmodule 2 μ op.pSeq₂ op.r₂ ≃L[ℝ] EuclideanSpace ℝ (Fin op.m)),
      op.pSeq₁ = pSeq₁ ∧ op.pSeq₂ = pSeq₂ ∧
      op.L₁ = l2IntegralFunctional μ ∧ op.L₂ = l2IntegralFunctional μ ∧
      op.fNet.hiddenLength = 1 ∧ op.ρNet₁.hiddenLength = 1 ∧ op.ρNet₂.hiddenLength = 1 ∧
      ∀ f ∈ X, ‖T f - op.eval φ₁ φ₂ f‖ < ε := by
  have hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ,
      |l2IntegralFunctional μ P| ≤ C * ‖polyToLp 2 μ P‖ :=
    ⟨Real.sqrt (μ.real Set.univ), abs_l2IntegralFunctional_le μ⟩
  have hdense₁ : Dense (⋃ n : ℕ, (polySpanSubmodule 2 μ pSeq₁ n : Set (Lp ℝ 2 μ))) :=
    dense_iUnion_polySpanSubmodule_of_span_eq_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ pSeq₁ hspan₁
  have hdense₂ : Dense (⋃ m : ℕ, (polySpanSubmodule 2 μ pSeq₂ m : Set (Lp ℝ 2 μ))) :=
    dense_iUnion_polySpanSubmodule_of_span_eq_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ pSeq₂ hspan₂
  have hunif₁ : ∃ C > 0, ∀ n : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
        (l2IntegralFunctional μ) hL_bound pSeq₁ n‖ ≤ C :=
    ⟨1, zero_lt_one, norm_polyProjCLM_le_one_of_orthonormal μ horth₁ hL_bound⟩
  have hunif₂ : ∃ C > 0, ∀ m : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
        (l2IntegralFunctional μ) hL_bound pSeq₂ m‖ ≤ C :=
    ⟨1, zero_lt_one, norm_polyProjCLM_le_one_of_orthonormal μ horth₂ hL_bound⟩
  exact lpNeuralProjectionUniversal (by norm_num : (1 : ℝ≥0∞) < 2) holderConjugate_two_two
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (by norm_num : (1 : ℝ≥0∞) < 2) holderConjugate_two_two
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
    hL_bound (isOrthogonalPolySeq_l2IntegralFunctional μ horth₁) hdense₁ hunif₁
    hL_bound (isOrthogonalPolySeq_l2IntegralFunctional μ horth₂) hdense₂ hunif₂ hX hT hε

end OrthonormalPolynomialCorollary

end Papers.arxiv_2406_12264
