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

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Papers.arxiv_2406_12264.HilbertProjection

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Concrete Legendre Polynomial Witness on `L²([-1, 1])`

Instantiates Section 4 (`\label{sec:L_2}`, lines 416–461) of `arXiv:2406.12264v5` on the
one-dimensional hypercube `hypercubeSet 1` equipped with restricted Lebesgue measure
`hypercube1Measure`:

1. Classical Legendre polynomials `legendreMvPoly` and `L²`-orthonormal Legendre polynomials
   `legendreUnitMvPoly` in `MvPolynomial (Fin 1) ℝ`, together with the normalized Favard functional
   `legendreFavardFunctional`.
2. Verification of Bonnet's three-term recurrence and the unweakened `KowalskiHypothesis`
   (`Hypothesis 4.1`, including `LinearIndependent` and positive definiteness of
   `kowalskiMomentBlock` for every left-inverse sequence `D`), Riesz density (`Lemma 4.2`), and
   universal neural projection approximation (`Theorem 4.3`) in
   `exists_legendre_hypercube1_kowalski_witness`.

## Main declarations

- `Papers.arxiv_2406_12264.legendreMvPoly`,
  `Papers.arxiv_2406_12264.legendreMvPoly_def`,
  `Papers.arxiv_2406_12264.legendreUnitMvPoly`,
  `Papers.arxiv_2406_12264.legendreUnitMvPoly_def`,
  `Papers.arxiv_2406_12264.hypercube1Measure`,
  `Papers.arxiv_2406_12264.hypercube1Measure_def`,
  `Papers.arxiv_2406_12264.isFiniteMeasure_volume_hypercube1`,
  `Papers.arxiv_2406_12264.legendreFavardFunctional`,
  `Papers.arxiv_2406_12264.legendreFavardFunctional_def`,
  `Papers.arxiv_2406_12264.exists_legendre_hypercube1_kowalski_witness`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`, lines 416–461):
- Concrete Legendre instantiation of `\label{hyp:Kow}`, and
  `\label{thm:linear_universal_L2}` on `[-1, 1]`:
  `legendreMvPoly`, `legendreUnitMvPoly`, `legendreFavardFunctional`,
  `exists_legendre_hypercube1_kowalski_witness`.
-/

public section

open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace
open MeasureTheory NeuralNetwork PaperLib

namespace Papers.arxiv_2406_12264

section LegendreHypercubeWitness

attribute [local instance] compactSpace_hypercubeSet

/-- Classical degree-`k` Legendre polynomial embedded into `MvPolynomial (Fin 1) ℝ` via
`X_0 ↦ Polynomial.legendre k`. -/
noncomputable def legendreMvPoly (k : ℕ) : MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) (Polynomial.legendre k)

theorem legendreMvPoly_def (k : ℕ) :
    legendreMvPoly k = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) (Polynomial.legendre k) := by
  simp [legendreMvPoly]

/-- `L²([-1, 1])`-orthonormal Legendre polynomial `√((2k + 1) / 2) P_k(X_0)` in
`MvPolynomial (Fin 1) ℝ`. -/
noncomputable def legendreUnitMvPoly (k : ℕ) : MvPolynomial (Fin 1) ℝ :=
  MvPolynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / 2)) * legendreMvPoly k

theorem legendreUnitMvPoly_def (k : ℕ) :
    legendreUnitMvPoly k =
      MvPolynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / 2)) * legendreMvPoly k := by
  simp [legendreUnitMvPoly]

/-- Canonical restricted Lebesgue measure on `hypercubeSet 1`. -/
noncomputable def hypercube1Measure : Measure (hypercubeSet 1) :=
  Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin 1)))

theorem hypercube1Measure_def :
    hypercube1Measure =
      Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  simp [hypercube1Measure]

/-- The restricted Lebesgue measure `hypercube1Measure` on `hypercubeSet 1` is finite. -/
theorem isFiniteMeasure_volume_hypercube1 :
    IsFiniteMeasure hypercube1Measure where
  measure_univ_lt_top := by
    rw [hypercube1Measure_def, Measure.comap_apply _ Subtype.val_injective
      (fun s hs ↦ (isCompact_hypercubeSet 1).measurableSet.subtype_image hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_val]
    exact (isCompact_hypercubeSet 1).measure_lt_top

attribute [local instance] isFiniteMeasure_volume_hypercube1

/-- Normalized probability Favard functional `ℒ(P) = (1 / 2) ∫_{-1}^1 P(x) dx` on
`hypercubeSet 1` (`ℒ(1) = 1`, `ℒ(P_k²) = 1 / (2k + 1)`). -/
noncomputable def legendreFavardFunctional : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • l2IntegralFunctional hypercube1Measure

theorem legendreFavardFunctional_def (P : MvPolynomial (Fin 1) ℝ) :
    legendreFavardFunctional P =
      (1 / 2 : ℝ) * ∫ x : hypercubeSet 1, (polyToLp (2 : ℝ≥0∞) hypercube1Measure P) x
        ∂hypercube1Measure := by
  simp [legendreFavardFunctional, l2IntegralFunctional_apply]

private lemma exists_legendre_univariate_coeffs : ∀ (d : ℕ) (p : ℝ[X]), p.natDegree ≤ d →
    ∃ a : Fin (d + 1) → ℝ,
      p = ∑ k : Fin (d + 1), Polynomial.C (a k) * (Polynomial.legendre k).map (algebraMap ℚ ℝ)
  | 0, p, hp =>
      ⟨fun _ ↦ p.coeff 0, by simpa using Polynomial.eq_C_of_natDegree_le_zero hp⟩
  | d + 1, p, hp => by
      let L : ℝ[X] := (Polynomial.legendre (d + 1)).map (algebraMap ℚ ℝ)
      have hL_deg : L.natDegree = d + 1 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
          Polynomial.natDegree_legendre]
      have hL_lc : L.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hL_deg; omega
      let c : ℝ := p.coeff (d + 1) / L.leadingCoeff
      let q : ℝ[X] := p - Polynomial.C c * L
      have hq_deg : q.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
        · simp only [q, c, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hLc : L.coeff (d + 1) = L.leadingCoeff := by
            rw [← hL_deg, Polynomial.coeff_natDegree]
          rw [hLc, div_mul_cancel₀ _ hL_lc, sub_self]
        · simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hL_deg.le.trans_lt hgt)]
      obtain ⟨b, hb⟩ := exists_legendre_univariate_coeffs d q hq_deg
      refine ⟨Fin.lastCases c b, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last]
      rw [← hb]; dsimp [q, L]; abel

private lemma aeval_map_legendre_X0 (k : ℕ) :
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
        ((Polynomial.legendre k).map (algebraMap ℚ ℝ)) =
      legendreMvPoly k := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap ℝ (MvPolynomial (Fin 1) ℝ)).comp (algebraMap ℚ ℝ) =
      algebraMap ℚ (MvPolynomial (Fin 1) ℝ) := RingHom.ext fun q ↦ by simp
  rw [hcomp, ← Polynomial.aeval_def, legendreMvPoly_def]

private lemma legendre_bonnet_recurrence_mv (k : ℕ) :
    MvPolynomial.X (0 : Fin 1) * legendreMvPoly k =
      (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) • legendreMvPoly (k + 1) +
        if 0 < k then ((k : ℝ) / (2 * (k : ℝ) + 1)) • legendreMvPoly (k - 1) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [legendreMvPoly_def, Polynomial.legendre_one, Polynomial.legendre_zero, mul_comm]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hrec := congrArg
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ))
      (Polynomial.map_legendre_succ_of_one_le (R := ℝ) hk1)
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      aeval_map_legendre_X0] at hrec
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk_plus1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hq1 : algebraMap ℝ (MvPolynomial (Fin 1) ℝ)
          (algebraMap ℚ ℝ ((2 * (k : ℚ) + 1) / (k + 1))) =
        (((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) • (1 : MvPolynomial (Fin 1) ℝ)) := by
      rw [Algebra.algebraMap_eq_smul_one]
      congr 1
      simp
    have hq2 : algebraMap ℝ (MvPolynomial (Fin 1) ℝ)
          (algebraMap ℚ ℝ ((k : ℚ) / (k + 1))) =
        (((k : ℝ) / ((k : ℝ) + 1)) • (1 : MvPolynomial (Fin 1) ℝ)) := by
      rw [Algebra.algebraMap_eq_smul_one]
      congr 1
      simp
    rw [hq1, hq2, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul] at hrec
    rw [ite_eq_left hpos]
    have hscale := congrArg
      (fun P : MvPolynomial (Fin 1) ℝ ↦ (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) • P) hrec
    simp only [smul_sub, smul_smul] at hscale
    have hc1 : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) = 1 := by
      field_simp [h2k1, hk_plus1]
    have hc2 : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * ((k : ℝ) / ((k : ℝ) + 1)) =
        (k : ℝ) / (2 * (k : ℝ) + 1) := by
      field_simp [h2k1, hk_plus1]
    rw [hc1, hc2, one_smul] at hscale
    exact eq_add_of_sub_eq hscale.symm

private lemma integral_hypercube1_eval (P : MvPolynomial (Fin 1) ℝ) :
    ∫ x : hypercubeSet 1, (polyToLp (2 : ℝ≥0∞) hypercube1Measure P) x ∂hypercube1Measure =
      ∫ t in (-1 : ℝ)..1, MvPolynomial.eval (fun _ : Fin 1 ↦ t) P := by
  have hae : ∫ x : hypercubeSet 1, (polyToLp (2 : ℝ≥0∞) hypercube1Measure P) x
        ∂hypercube1Measure =
      ∫ x : hypercubeSet 1, MvPolynomial.eval (fun i ↦ x.1.ofLp i) P ∂hypercube1Measure := by
    refine integral_congr_ae ?_
    filter_upwards [polyToLp_coeFn 2 hypercube1Measure P] with x hx
    exact hx
  rw [hae, hypercube1Measure_def,
    MeasureTheory.integral_subtype_comap (isCompact_hypercubeSet 1).measurableSet
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ MvPolynomial.eval (fun i ↦ x.ofLp i) P)]
  let e : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he_emb : MeasurableEmbedding e :=
    ((PiLp.continuous_toLp 2 fun _ : Fin 1 ↦ ℝ).measurableEmbedding
      (WithLp.toLp_injective 2)).comp (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
  have hpre : e ⁻¹' hypercubeSet 1 = Set.Icc (-1 : ℝ) 1 := by
    ext t
    simp [e, mem_hypercubeSet_iff]
  rw [← he_mp.setIntegral_preimage_emb he_emb, hpre]
  simp [e, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma eval_legendreMvPoly (k : ℕ) (t : ℝ) :
    MvPolynomial.eval (fun _ : Fin 1 ↦ t) (legendreMvPoly k) =
      Polynomial.aeval t (Polynomial.legendre k) := by
  rw [legendreMvPoly_def, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.hom_eval₂ (p := Polynomial.legendre k)
      (f := algebraMap ℚ (MvPolynomial (Fin 1) ℝ))
      (g := MvPolynomial.eval (fun _ : Fin 1 ↦ t))
      (x := MvPolynomial.X (0 : Fin 1))]
  simp only [MvPolynomial.eval_X]
  congr 1
  ext q
  simp

private lemma legendreFavardFunctional_mul_eq (m n : ℕ) :
    legendreFavardFunctional (legendreMvPoly m * legendreMvPoly n) =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  rw [legendreFavardFunctional_def, integral_hypercube1_eval]
  simp_rw [map_mul, eval_legendreMvPoly]
  rw [Polynomial.integral_aeval_legendre_mul m n]
  split_ifs with hmn
  · subst hmn
    have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2m1]
  · ring

private lemma legendreFavardFunctional_one : legendreFavardFunctional 1 = 1 := by
  have h0 : legendreMvPoly 0 = 1 := by simp [legendreMvPoly_def]
  have h1 := legendreFavardFunctional_mul_eq 0 0
  rw [h0, mul_one] at h1
  simpa using h1

private lemma isOrthogonalPolySeq_legendreMvPoly :
    IsOrthogonalPolySeq legendreFavardFunctional legendreMvPoly := by
  rw [isOrthogonalPolySeq_iff]
  refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · rw [legendreFavardFunctional_mul_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  · rw [sq, legendreFavardFunctional_mul_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    positivity

private lemma orthonormal_legendreUnitMvPoly :
    Orthonormal ℝ (fun k ↦ polyToLp (2 : ℝ≥0∞) hypercube1Measure (legendreUnitMvPoly k)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [← l2IntegralFunctional_mul_eq_inner, l2IntegralFunctional_apply, integral_hypercube1_eval]
  simp_rw [legendreUnitMvPoly_def, map_mul, MvPolynomial.eval_C, eval_legendreMvPoly]
  have hfun : (fun t : ℝ ↦
      (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Polynomial.aeval t (Polynomial.legendre m)) *
        (Real.sqrt ((2 * (n : ℝ) + 1) / 2) * Polynomial.aeval t (Polynomial.legendre n))) =
      fun t ↦ (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)) *
        (Polynomial.aeval t (Polynomial.legendre m) *
          Polynomial.aeval t (Polynomial.legendre n)) := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_aeval_legendre_mul m n]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) / 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]
    have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2m1]
  · ring

private lemma totalDegree_aeval_X0 (p : ℝ[X]) (hp : p ≠ 0) :
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) p).totalDegree =
      p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.aeval_eq_sum_range]
    have hsum_le : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ p.natDegree) →
        (∑ i ∈ s,
          p.coeff i • (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ i).totalDegree ≤
          p.natDegree := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert i s hi ih =>
        intro hs
        rw [Finset.sum_insert hi]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
          exact (MvPolynomial.totalDegree_X_pow (R := ℝ) (0 : Fin 1) i).trans_le
            (hs i (Finset.mem_insert_self i s))
        · exact ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    exact hsum_le (Finset.range (p.natDegree + 1)) fun i hi ↦
      Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · let m : Fin 1 →₀ ℕ := Finsupp.single 0 p.natDegree
    have hcoeff :
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) p).coeff m ≠ 0 := by
      rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single p.natDegree]
      · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp
      · intro b _ hbp
        rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Finsupp.single_injective 0 h) hbp),
          smul_eq_mul, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree)) hnot
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)).trans_eq'
      (by simp [m])

private lemma span_legendreMvPoly_eq_top :
    Submodule.span ℝ (Set.range legendreMvPoly) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hm_eq : MvPolynomial.monomial m (P.coeff m) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
        (Polynomial.monomial (m 0) (P.coeff m)) := by
    have hsingle : Finsupp.single (0 : Fin 1) (m 0) = m := Finsupp.ext fun i ↦ by
      rw [Fin.eq_zero i]
      exact Finsupp.single_eq_same
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, hsingle]
  rw [hm_eq]
  let p : ℝ[X] := Polynomial.monomial (m 0) (P.coeff m)
  obtain ⟨a, ha⟩ := exists_legendre_univariate_coeffs p.natDegree p le_rfl
  change Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) p ∈
    Submodule.span ℝ (Set.range legendreMvPoly)
  rw [ha, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [Polynomial.aeval_mul, Polynomial.aeval_C, aeval_map_legendre_X0,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ (a k) (Submodule.subset_span ⟨k.1, rfl⟩)

private lemma span_legendreUnitMvPoly_eq_top :
    Submodule.span ℝ (Set.range legendreUnitMvPoly) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  have hP : P ∈ Submodule.span ℝ (Set.range legendreMvPoly) := by
    rw [span_legendreMvPoly_eq_top]; trivial
  refine Submodule.span_induction
    (p := fun Q _ ↦ Q ∈ Submodule.span ℝ (Set.range legendreUnitMvPoly))
    ?_ (zero_mem _) (fun _ _ _ _ ih1 ih2 ↦ add_mem ih1 ih2)
    (fun c _ _ ih ↦ Submodule.smul_mem _ c ih) hP
  rintro _ ⟨k, rfl⟩
  let c : ℝ := Real.sqrt ((2 * (k : ℝ) + 1) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have heq : legendreMvPoly k = c⁻¹ • legendreUnitMvPoly k := by
    rw [legendreUnitMvPoly_def, MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [heq]
  exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨k, rfl⟩)

private lemma linearIndependent_legendreMvPoly : LinearIndependent ℝ legendreMvPoly := by
  rw [linearIndependent_iff']
  intro s g hsum k hk
  have hmul := congrArg (· * legendreMvPoly k) hsum
  have hL := congrArg legendreFavardFunctional hmul
  rw [Finset.sum_mul] at hL
  simp_rw [smul_mul_assoc, map_sum, LinearMap.map_smul, smul_eq_mul] at hL
  rw [zero_mul, map_zero] at hL
  obtain ⟨horth_ne, horth_sq⟩ :=
    (isOrthogonalPolySeq_iff legendreFavardFunctional legendreMvPoly).mp
      isOrthogonalPolySeq_legendreMvPoly
  rw [Finset.sum_eq_single k] at hL
  · rw [← sq] at hL
    exact (mul_eq_zero.mp hL).resolve_right (horth_sq k)
  · intro j _ hjk
    rw [horth_ne j k hjk, mul_zero]
  · intro hnk
    exact absurd hk hnk

private lemma kowalskiHypothesis_legendreMvPoly : KowalskiHypothesis legendreMvPoly := by
  rw [kowalskiHypothesis_iff]
  let rDim : ℕ → ℕ := fun _ ↦ 1
  let pVec : ∀ k : ℕ, Fin (rDim k) → MvPolynomial (Fin 1) ℝ := fun k _ ↦ legendreMvPoly k
  let idx : ∀ k : ℕ, Fin (rDim k) → ℕ := fun k _ ↦ k
  let A : ∀ k : ℕ, Matrix (Fin 1 × Fin (rDim k)) (Fin (rDim (k + 1))) ℝ :=
    fun k ↦ Matrix.of fun _ _ ↦ ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)
  let B : ∀ k : ℕ, Matrix (Fin 1 × Fin (rDim k)) (Fin (rDim k)) ℝ := fun _ ↦ 0
  let C : ∀ k : ℕ, Matrix (Fin 1 × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ :=
    fun k ↦ Matrix.of fun _ _ ↦ (k : ℝ) / (2 * (k : ℝ) + 1)
  let D₀ : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin 1 × Fin (rDim k)) ℝ :=
    fun k ↦ Matrix.of fun _ _ ↦ (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)
  let I_mat : ∀ k : ℕ, Matrix (Fin (rDim k)) (Fin (rDim k)) ℝ :=
    fun k ↦ Matrix.of fun _ _ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1)
  let I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ := I_mat 0
  have hD₀A : ∀ k : ℕ, D₀ k * A k = 1 := fun k ↦ by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [D₀, A, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
      Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hI_posdef : ∀ k : ℕ, (I_mat k).PosDef := fun k ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [I_mat]
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; rw [Fin.eq_zero i]; exact h)
      simp only [I_mat, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ) + 1) := by positivity
      have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
      nlinarith
  have hblocks :
      ∀ (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin 1 × Fin (rDim k)) ℝ),
        (∀ k : ℕ, D k * A k = 1) →
        ∀ j : ℕ, (kowalskiMomentBlock rDim C D I₀ j).PosDef := by
    intro D hD
    have hD_eq : ∀ k : ℕ, D k 0 (0, 0) = (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := fun k ↦ by
      have hmul := congr_fun (congr_fun (hD k) 0) 0
      simp only [rDim, A, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        at hmul
      have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      calc
        D k 0 (0, 0) =
            D k 0 (0, 0) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
              ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) := by field_simp [h1, h2]
        _ = 1 * ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) := by rw [hmul]
        _ = (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := one_mul _
    have hblock_eq : ∀ j : ℕ, kowalskiMomentBlock rDim C D I₀ j = I_mat j := by
      intro j
      induction j with
      | zero => simp [I₀]
      | succ j ih =>
        rw [kowalskiMomentBlock_succ, ih]
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        simp only [rDim, Matrix.mul_apply, blockPerm_apply, Matrix.transpose_apply,
          Matrix.of_apply, I_mat, C, Fintype.sum_prod_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hD_eq j]
        have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        have h3 : (2 * ((j : ℝ) + 1) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [h1, h2, h3]
    intro j
    rw [hblock_eq j]
    exact hI_posdef j
  refine ⟨rDim, pVec, idx, A, B, C, I₀,
    rfl, by simp [legendreMvPoly_def],
    fun k _ ↦ by
      have hmap : legendreMvPoly k =
          Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
            ((Polynomial.legendre k).map (algebraMap ℚ ℝ)) := (aeval_map_legendre_X0 k).symm
      dsimp only [pVec]
      rw [hmap,
        totalDegree_aeval_X0 ((Polynomial.legendre k).map (algebraMap ℚ ℝ))
          (Polynomial.map_ne_zero (Polynomial.legendre_ne_zero k)),
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
        Polynomial.natDegree_legendre],
    fun _ _ ↦ rfl,
    fun ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h ↦ by
      dsimp [idx] at h; subst h; rw [Fin.eq_zero a₁, Fin.eq_zero a₂],
    fun k ↦ ⟨⟨k, 0⟩, rfl⟩,
    linearIndependent_legendreMvPoly,
    span_legendreMvPoly_eq_top,
    fun k ↦ by
      apply le_antisymm
      · exact (Matrix.rank_le_card_width (A k)).trans (by simp [rDim])
      · have h1 : (1 : Matrix (Fin (rDim (k + 1))) (Fin (rDim (k + 1))) ℝ).rank ≤
            (A k).rank := by
          rw [← hD₀A k]; exact Matrix.rank_mul_le_right (D₀ k) (A k)
        simpa [rDim] using h1,
    fun k i a ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero a]
      simp only [pVec, A, B, C, rDim, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.of_apply, Matrix.zero_apply, zero_smul, add_zero]
      exact legendre_bonnet_recurrence_mv k,
    hI_posdef 0,
    hblocks⟩

private lemma kowalskiFunctional_legendreMvPoly_eq_smul :
    kowalskiFunctional legendreMvPoly kowalskiHypothesis_legendreMvPoly =
      (kowalskiFunctional legendreMvPoly kowalskiHypothesis_legendreMvPoly 1) •
        legendreFavardFunctional := by
  refine (kowalskiFunctional_eq_of_basis kowalskiHypothesis_legendreMvPoly
    ((kowalskiFunctional legendreMvPoly kowalskiHypothesis_legendreMvPoly 1) •
      legendreFavardFunctional) ?_ ?_).symm
  · simp [legendreFavardFunctional_one]
  · intro j hj
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hj0 : legendreMvPoly j = legendreMvPoly j * legendreMvPoly 0 := by
      simp [legendreMvPoly_def]
    rw [hj0, legendreFavardFunctional_mul_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      mul_zero]

/-- **Concrete `d = 1` Legendre Witness on `hypercubeSet 1` (`Section 4`)**:
on `hypercubeSet 1` equipped with `μ = hypercube1Measure`, the classical Legendre polynomials
`legendreMvPoly` satisfy the unweakened `KowalskiHypothesis` with Favard functional `c₀ •
legendreFavardFunctional` (`0 < c₀`), the normalized Legendre polynomials `legendreUnitMvPoly` form
a complete orthonormal sequence in `Lp ℝ 2 μ` expanding diagonally in `legendreMvPoly`,
`kowalski_riesz_density_L2_dimOne` yields the Riesz density `ρ : Lp ℝ 2 μ`, and
`l2NeuralProjectionUniversal_dimOne` yields single-hidden-layer `Real.sigmoid`
`NeuralProjectionOperator 1 1`s uniformly approximating every continuous operator
`T : Lp ℝ 2 μ → Lp ℝ 2 μ` on compact sets. -/
theorem exists_legendre_hypercube1_kowalski_witness :
    KowalskiHypothesis legendreMvPoly ∧
      IsOrthogonalPolySeq legendreFavardFunctional legendreMvPoly ∧
      Orthonormal ℝ (fun k ↦ polyToLp (2 : ℝ≥0∞) hypercube1Measure (legendreUnitMvPoly k)) ∧
      Submodule.span ℝ (Set.range legendreUnitMvPoly) = ⊤ ∧
      (∃ (ρ : Lp ℝ 2 hypercube1Measure) (m : ℕ → ℝ),
        (∀ k : ℕ, m k ≠ 0) ∧
        ∀ i k : ℕ,
          ∫ x : hypercubeSet 1,
              ρ x * (polyToLp (2 : ℝ≥0∞) hypercube1Measure
                (legendreMvPoly i * legendreMvPoly k)) x ∂hypercube1Measure =
            if i = k then m k else 0) ∧
      ∀ {T : Lp ℝ 2 hypercube1Measure → Lp ℝ 2 hypercube1Measure}
          {X : Set (Lp ℝ 2 hypercube1Measure)},
        IsCompact X → Continuous T → ∀ {ε : ℝ}, 0 < ε →
        ∃ (op : NeuralProjectionOperator 1 1)
          (φ₁ : polySpanSubmodule 2 hypercube1Measure op.pSeq₁ op.r₁ ≃L[ℝ]
            EuclideanSpace ℝ (Fin op.n))
          (φ₂ : polySpanSubmodule 2 hypercube1Measure op.pSeq₂ op.r₂ ≃L[ℝ]
            EuclideanSpace ℝ (Fin op.m)),
          op.pSeq₁ = legendreMvPoly ∧ op.pSeq₂ = legendreMvPoly ∧
          (∃ c₀ : ℝ, 0 < c₀ ∧ op.L₁ = c₀ • legendreFavardFunctional ∧
            op.L₂ = c₀ • legendreFavardFunctional) ∧
          op.fNet.hiddenLength = 1 ∧ op.ρNet₁.hiddenLength = 1 ∧ op.ρNet₂.hiddenLength = 1 ∧
          ∀ f ∈ X, ‖T f - op.eval φ₁ φ₂ f‖ < ε := by
  let μ := hypercube1Measure
  let hKow := kowalskiHypothesis_legendreMvPoly
  let L_kow := kowalskiFunctional legendreMvPoly hKow
  let c₀ : ℝ := L_kow 1
  have hc₀_pos : 0 < c₀ := kowalskiFunctional_one_pos hKow
  have hL_kow_eq : L_kow = c₀ • legendreFavardFunctional :=
    kowalskiFunctional_legendreMvPoly_eq_smul
  let s : ℕ → Finset ℕ := fun k ↦ insert 0 {k}
  let C_coeff : ℕ → ℕ → ℝ := fun k j ↦
    if j = k then Real.sqrt ((2 * (k : ℝ) + 1) / 2) else 0
  have h0s : ∀ k, 0 ∈ s k := fun k ↦ Finset.mem_insert_self 0 {k}
  have hq_exp : ∀ k, legendreUnitMvPoly k = ∑ j ∈ s k, C_coeff k j • legendreMvPoly j := fun k ↦ by
    rw [Finset.sum_eq_single k]
    · simp only [C_coeff, ↓reduceIte, legendreUnitMvPoly_def, MvPolynomial.C_eq_algebraMap,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    · intro j _ hjk; simp [C_coeff, hjk]
    · intro hnot
      exact absurd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self k))) hnot
  have hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : (0 : ℕ) ≠ k := Ne.symm (Finset.notMem_singleton.mp hk)
    simp [C_coeff, hk0]
  have hL_bound := kowalski_exists_norm_bound μ hKow orthonormal_legendreUnitMvPoly
    span_legendreUnitMvPoly_eq_top h0s hq_exp hsumm
  have hunif : ∃ C > 0, ∀ n : ℕ,
      ‖polyProjCLM (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ L_kow hL_bound legendreMvPoly n‖ ≤ C := by
    have hL_int : ∃ C : ℝ, ∀ P : MvPolynomial (Fin 1) ℝ,
        |l2IntegralFunctional μ P| ≤ C * ‖polyToLp 2 μ P‖ :=
      ⟨Real.sqrt (μ.real Set.univ), abs_l2IntegralFunctional_le μ⟩
    have hunif_unit := norm_polyProjCLM_le_one_of_orthonormal μ
      orthonormal_legendreUnitMvPoly hL_int
    refine ⟨1, zero_lt_one, fun n ↦ (hunif_unit n).trans_eq' ?_⟩
    congr 1; ext1 f
    rw [polyProjCLM_apply, polyProjCLM_apply, polyProj_def, polyProj_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let c : ℝ := Real.sqrt ((2 * (k : ℝ) + 1) / 2)
    have hunit : legendreUnitMvPoly k = c • legendreMvPoly k := by
      rw [legendreUnitMvPoly_def, MvPolynomial.C_eq_algebraMap,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hden : l2IntegralFunctional μ (legendreUnitMvPoly k ^ 2) = 1 := by
      rw [sq, l2IntegralFunctional_mul_eq_inner, real_inner_self_eq_norm_sq,
        orthonormal_legendreUnitMvPoly.1 k, one_pow]
    have hnum : extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
        (l2IntegralFunctional μ) hL_int
        (mulContinuousLp (polyEvalCMap (hypercubeSet 1) (legendreUnitMvPoly k)) f) =
      c * ((2 / c₀) * extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
        L_kow hL_bound
        (mulContinuousLp (polyEvalCMap (hypercubeSet 1) (legendreMvPoly k)) f)) := by
      have hscale_ext : ∀ g : Lp ℝ 2 μ,
          extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
            (l2IntegralFunctional μ) hL_int g =
          (2 / c₀) * extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
            L_kow hL_bound g := by
        intro g
        have hcl : IsClosed {u : Lp ℝ 2 μ |
            extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
              (l2IntegralFunctional μ) hL_int u =
            (2 / c₀) * extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
              L_kow hL_bound u} :=
          isClosed_eq (extendPolyFunctional _ _ _ _).continuous
            (continuous_const.mul (extendPolyFunctional _ _ _ _).continuous)
        have hsub : Set.range (polyToLp (S := hypercubeSet 1) 2 μ) ⊆
            {u : Lp ℝ 2 μ |
              extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
                (l2IntegralFunctional μ) hL_int u =
              (2 / c₀) * extendPolyFunctional (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ
                L_kow hL_bound u} := by
          rintro _ ⟨P, rfl⟩
          simp only [Set.mem_ofPred_eq, extendPolyFunctional_polyToLp]
          rw [hL_kow_eq]
          change l2IntegralFunctional μ P =
            (2 / c₀) * (c₀ * ((1 / 2 : ℝ) * l2IntegralFunctional μ P))
          field_simp [hc₀_pos.ne']
        have hmem := closure_minimal hsub hcl
        rw [(denseRange_polyToLp (S := hypercubeSet 1)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ).closure_range] at hmem
        exact hmem (Set.mem_univ g)
      have hmul_scale :
          mulContinuousLp (polyEvalCMap (hypercubeSet 1) (legendreUnitMvPoly k)) f =
            c • mulContinuousLp (polyEvalCMap (hypercubeSet 1) (legendreMvPoly k)) f := by
        refine Lp.ext ?_
        filter_upwards [mulContinuousLp_coeFn
            (polyEvalCMap (hypercubeSet 1) (legendreUnitMvPoly k)) f,
          mulContinuousLp_coeFn (polyEvalCMap (hypercubeSet 1) (legendreMvPoly k)) f,
          Lp.coeFn_smul c
            (mulContinuousLp (polyEvalCMap (hypercubeSet 1) (legendreMvPoly k)) f)]
          with x h1 h2 h3
        simp only [Pi.smul_apply, smul_eq_mul, h1, h3, h2]
        rw [hunit, map_smul, ContinuousMap.smul_apply]
        ring
      rw [hmul_scale, ← mulContinuousLpCLM_apply, ← ContinuousLinearMap.comp_apply,
        map_smul, ContinuousLinearMap.comp_apply, mulContinuousLpCLM_apply,
        smul_eq_mul, hscale_ext]
    have hden2 : L_kow (legendreMvPoly k ^ 2) = c₀ / (2 * (k : ℝ) + 1) := by
      rw [hL_kow_eq, LinearMap.smul_apply, smul_eq_mul, sq, legendreFavardFunctional_mul_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    have hcsq : c ^ 2 = (2 * (k : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
    rw [hden, div_one, hnum, hden2, hunit, map_smul, smul_smul]
    congr 1
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    calc
      c * ((2 / c₀) * extendPolyFunctional _ μ L_kow hL_bound _) * c
        = c ^ 2 * ((2 / c₀) * extendPolyFunctional _ μ L_kow hL_bound _) := by ring
      _ = ((2 * (k : ℝ) + 1) / 2) *
            ((2 / c₀) * extendPolyFunctional _ μ L_kow hL_bound _) := by rw [hcsq]
      _ = extendPolyFunctional _ μ L_kow hL_bound _ /
            (c₀ / (2 * (k : ℝ) + 1)) := by field_simp [hc₀_pos.ne', h2k1]
  obtain ⟨ρ, m, hm_ne, _, hρ_orth⟩ := kowalski_riesz_density_L2_dimOne μ hKow
    orthonormal_legendreUnitMvPoly span_legendreUnitMvPoly_eq_top h0s hq_exp hsumm
  refine ⟨hKow, isOrthogonalPolySeq_legendreMvPoly,
    orthonormal_legendreUnitMvPoly, span_legendreUnitMvPoly_eq_top,
    ⟨ρ, m, hm_ne, hρ_orth⟩, fun {T X} hX hT {ε} hε ↦ ?_⟩
  obtain ⟨op, φ₁, φ₂, hp₁, hp₂, hL₁, hL₂, hlenf, hlen₁, hlen₂, happrox⟩ :=
    l2NeuralProjectionUniversal_dimOne μ hKow
      orthonormal_legendreUnitMvPoly span_legendreUnitMvPoly_eq_top h0s hq_exp hsumm hunif
      hKow
      orthonormal_legendreUnitMvPoly span_legendreUnitMvPoly_eq_top h0s hq_exp hsumm hunif
      hX hT hε
  exact ⟨op, φ₁, φ₂, hp₁, hp₂, ⟨c₀, hc₀_pos, hL₁.trans hL_kow_eq, hL₂.trans hL_kow_eq⟩,
    hlenf, hlen₁, hlen₂, happrox⟩

end LegendreHypercubeWitness

end Papers.arxiv_2406_12264
