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

public import Papers.arxiv_2406_12264.HilbertProjection

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre

/-!
# Dimension-Two Counterexample to Unconditional Scalar Orthogonality in `Lemma 4.2`

Constructs an explicit `d = 2` polynomial basis `pSeq : ℕ → MvPolynomial (Fin 2) ℝ` on the
probability hypercube `(hypercubeSet 2, hypercube2Measure)` (normalized Lebesgue measure on
`[-1, 1]^2`) satisfying every hypothesis of `kowalski_riesz_density_L2` except `KowalskiBlockDiag`:

1. `pSeq` agrees with the normalized tensor-product Legendre basis `qSeq` at total degree `0` and
   all total degrees `k ≥ 2`, while at degree `1` it uses the non-orthogonal basis `X_0` and
   `X_0 + X_1`.
2. `pSeq` satisfies the unweakened `KowalskiHypothesis pSeq` (`Hypothesis 4.1`), including
   `rank (A k) = rDim (k + 1)` and positive definiteness of `kowalskiMomentBlock` for every
   left-inverse sequence `D k * A k = 1` (proved by identifying each moment block with the
   `l2IntegralFunctional`-Gram matrix of `pVec`).
3. `qSeq` is orthonormal in `Lp ℝ 2 hypercube2Measure` with dense span, expanding finitely in
   `pSeq` with `0 ∈ s k` and `C_coeff k 0 = 0` for `k ≥ 1`.
4. `KowalskiBlockDiag hKow` fails (`kowalskiFunctional pSeq hKow (pSeq 1 * pSeq 2) ≠ 0`), and no
   density `ρ : Lp ℝ 2 hypercube2Measure` with nonzero scalars `(m k)` can make `pSeq` scalar
   `ρ`-orthogonal, establishing sharpness of `KowalskiBlockDiag` in `Lemma 4.2` and `Theorem 4.3`
   for `d ≥ 2`.
-/

public section

open Matrix
open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace
open MeasureTheory PaperLib

namespace Papers.arxiv_2406_12264

section CounterexampleHelpers

attribute [local instance] compactSpace_hypercubeSet

/-! ### 1. Probability Measure on `hypercubeSet 2` and Product Integral Evaluation -/

private noncomputable def hypercube2Vol : Measure (hypercubeSet 2) :=
  Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin 2)))

private noncomputable def hypercube2Measure : Measure (hypercubeSet 2) :=
  (4⁻¹ : ℝ≥0∞) • hypercube2Vol

private lemma isFiniteMeasure_hypercube2Vol : IsFiniteMeasure hypercube2Vol where
  measure_univ_lt_top := by
    rw [hypercube2Vol, Measure.comap_apply _ Subtype.val_injective
      (fun s hs ↦ (isCompact_hypercubeSet 2).measurableSet.subtype_image hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_val]
    exact (isCompact_hypercubeSet 2).measure_lt_top

private lemma isFiniteMeasure_hypercube2Measure : IsFiniteMeasure hypercube2Measure where
  measure_univ_lt_top := by
    have _ := isFiniteMeasure_hypercube2Vol
    rw [hypercube2Measure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top hypercube2Vol Set.univ)

attribute [local instance] isFiniteMeasure_hypercube2Measure

private noncomputable def prodMvPoly (p q : ℚ[X]) : MvPolynomial (Fin 2) ℝ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p *
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q

private lemma eval_prodMvPoly (p q : ℚ[X]) (y : Fin 2 → ℝ) :
    MvPolynomial.eval y (prodMvPoly p q) =
      Polynomial.aeval (y 0) p * Polynomial.aeval (y 1) q := by
  have hev : ∀ (i : Fin 2) (r : ℚ[X]),
      MvPolynomial.eval y (Polynomial.aeval (MvPolynomial.X i) r) =
        Polynomial.aeval (y i) r := fun i r ↦ by
    rw [Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.hom_eval₂ (p := r) (f := algebraMap ℚ (MvPolynomial (Fin 2) ℝ))
        (g := MvPolynomial.eval y) (x := MvPolynomial.X i)]
    simp only [MvPolynomial.eval_X]
    congr 1
    ext z
    simp
  rw [prodMvPoly, map_mul, hev 0 p, hev 1 q]

private lemma l2IntegralFunctional_hypercube2_prodMvPoly (p q : ℚ[X]) :
    l2IntegralFunctional hypercube2Measure (prodMvPoly p q) =
      (1 / 4 : ℝ) * ((∫ t in (-1 : ℝ)..1, Polynomial.aeval t p) *
        (∫ t in (-1 : ℝ)..1, Polynomial.aeval t q)) := by
  have hae : ∫ x : hypercubeSet 2, (polyToLp (2 : ℝ≥0∞) hypercube2Measure (prodMvPoly p q)) x
        ∂hypercube2Measure =
      ∫ x : hypercubeSet 2, MvPolynomial.eval (fun i ↦ x.1.ofLp i) (prodMvPoly p q)
        ∂hypercube2Measure := by
    refine integral_congr_ae ?_
    filter_upwards [polyToLp_coeFn 2 hypercube2Measure (prodMvPoly p q)] with x hx
    exact hx
  rw [l2IntegralFunctional_apply, hae, hypercube2Measure, integral_smul_measure, smul_eq_mul,
    show (4⁻¹ : ℝ≥0∞).toReal = (1 / 4 : ℝ) by norm_num]
  congr 1
  rw [hypercube2Vol,
    MeasureTheory.integral_subtype_comap (isCompact_hypercubeSet 2).measurableSet
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ x.ofLp i) (prodMvPoly p q))]
  let e : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have he_emb : MeasurableEmbedding e :=
    (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).measurableEmbedding (WithLp.toLp_injective 2)
  have hpre : e ⁻¹' hypercubeSet 2 = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext y
    simp only [Set.mem_preimage, mem_hypercubeSet_iff, e, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  rw [← he_mp.setIntegral_preimage_emb he_emb, hpre]
  have hev : (fun y : Fin 2 → ℝ ↦
      MvPolynomial.eval (fun i ↦ (e y).ofLp i) (prodMvPoly p q)) =
      fun y ↦ Polynomial.aeval (y 0) p * Polynomial.aeval (y 1) q := by
    ext y
    simpa [e] using eval_prodMvPoly p q y
  rw [hev]
  rw [volume_pi, Measure.restrict_pi_pi]
  let f : Fin 2 → ℝ → ℝ := ![fun t ↦ Polynomial.aeval t p, fun t ↦ Polynomial.aeval t q]
  have hprod : (fun y : Fin 2 → ℝ ↦ Polynomial.aeval (y 0) p * Polynomial.aeval (y 1) q) =
      fun y ↦ ∏ i : Fin 2, f i (y i) := by
    ext y
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod, integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)),
    Fin.prod_univ_two]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-! ### 2. Normalized 2D Tensor Legendre Polynomials -/

private noncomputable def leg2 (i : Fin 2) (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  Polynomial.aeval (MvPolynomial.X i) (Polynomial.legendre m)

private noncomputable def probLeg2 (i : Fin 2) (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (Real.sqrt (2 * (m : ℝ) + 1)) * leg2 i m

private noncomputable def qPoly (m n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  probLeg2 0 m * probLeg2 1 n

private lemma qPoly_eq_smul_prodMvPoly (m n : ℕ) :
    qPoly m n =
      (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) •
        prodMvPoly (Polynomial.legendre m) (Polynomial.legendre n) := by
  rw [qPoly, probLeg2, probLeg2, prodMvPoly, leg2, leg2]
  simp only [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    mul_smul_comm, one_mul, smul_smul]
  rw [mul_comm (Real.sqrt (2 * (n : ℝ) + 1))]

private lemma l2IntegralFunctional_qPoly_mul (m₁ n₁ m₂ n₂ : ℕ) :
    l2IntegralFunctional hypercube2Measure (qPoly m₁ n₁ * qPoly m₂ n₂) =
      if m₁ = m₂ ∧ n₁ = n₂ then 1 else 0 := by
  have hmul : qPoly m₁ n₁ * qPoly m₂ n₂ =
      (Real.sqrt (2 * (m₁ : ℝ) + 1) * Real.sqrt (2 * (m₂ : ℝ) + 1) *
        (Real.sqrt (2 * (n₁ : ℝ) + 1) * Real.sqrt (2 * (n₂ : ℝ) + 1))) •
        prodMvPoly (Polynomial.legendre m₁ * Polynomial.legendre m₂)
          (Polynomial.legendre n₁ * Polynomial.legendre n₂) := by
    rw [qPoly_eq_smul_prodMvPoly, qPoly_eq_smul_prodMvPoly, prodMvPoly, prodMvPoly, prodMvPoly,
      map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · ring
    · ring
  rw [hmul, LinearMap.map_smul, smul_eq_mul, l2IntegralFunctional_hypercube2_prodMvPoly]
  simp_rw [map_mul, Polynomial.integral_aeval_legendre_mul]
  by_cases hm : m₁ = m₂ <;> by_cases hn : n₁ = n₂
  · subst hm hn
    simp only [↓reduceIte, and_self]
    have h1 : (0 : ℝ) < 2 * (m₁ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 2 * (n₁ : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt h1.le, Real.mul_self_sqrt h2.le]
    field_simp [h1.ne', h2.ne']
    norm_num
  · simp [hm, hn]
  · simp [hm, hn]
  · simp [hm, hn]

private lemma rat_smul_X_pow (i : Fin 2) (c : ℚ) (k : ℕ) :
    c • (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ k =
      MvPolynomial.monomial (Finsupp.single i k) (algebraMap ℚ ℝ c) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, Algebra.smul_def, mul_one]

private lemma totalDegree_aeval_X_le (i : Fin 2) (p : ℚ[X]) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  have hsum_le : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ p.natDegree) →
      (∑ k ∈ s, p.coeff k • (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ k).totalDegree ≤
        p.natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      rw [Finset.sum_insert hk]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
        exact (MvPolynomial.totalDegree_X_pow (R := ℝ) i k).trans_le
          (hs k (Finset.mem_insert_self k s))
      · exact ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
  exact hsum_le (Finset.range (p.natDegree + 1)) fun k hk ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)

private lemma totalDegree_prodMvPoly {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (prodMvPoly p q).totalDegree = p.natDegree + q.natDegree := by
  apply le_antisymm
  · rw [prodMvPoly]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_aeval_X_le 0 p) (totalDegree_aeval_X_le 1 q))
  · let e : Fin 2 →₀ ℕ := Finsupp.single 0 p.natDegree + Finsupp.single 1 q.natDegree
    have hcoeff : (prodMvPoly p q).coeff e ≠ 0 := by
      rw [prodMvPoly, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single p.natDegree, Finset.sum_eq_single q.natDegree]
      · rw [rat_smul_X_pow, rat_smul_X_pow, MvPolynomial.monomial_mul_monomial, ← map_mul,
          MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rw [← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff]
        have hne : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
          mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
            (Polynomial.leadingCoeff_ne_zero.mpr hq)
        simpa [map_zero] using (algebraMap ℚ ℝ).injective.ne hne
      · intro b _ hbq
        rw [rat_smul_X_pow, rat_smul_X_pow, MvPolynomial.monomial_mul_monomial, ← map_mul,
          MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        simp only [e, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
        exact absurd h1 hbq
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q.natDegree)) hnot
      · intro a _ hap
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [rat_smul_X_pow, rat_smul_X_pow, MvPolynomial.monomial_mul_monomial, ← map_mul,
          MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        simp only [e, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
        exact absurd h0 hap
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree)) hnot
    have hsum_e : p.natDegree + q.natDegree = e.sum (fun _ n ↦ n) := by
      simp [e, Finsupp.sum_add_index']
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)).trans_eq'
      hsum_e.symm

private lemma totalDegree_qPoly (m n : ℕ) : (qPoly m n).totalDegree = m + n := by
  rw [qPoly_eq_smul_prodMvPoly]
  have hc : Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have htd :
      ((Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) •
        prodMvPoly (Polynomial.legendre m) (Polynomial.legendre n)).totalDegree =
      (prodMvPoly (Polynomial.legendre m) (Polynomial.legendre n)).totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.totalDegree_smul_le _ _
    · have hinv := MvPolynomial.totalDegree_smul_le
        (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1))⁻¹
        ((Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) •
          prodMvPoly (Polynomial.legendre m) (Polynomial.legendre n))
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
  rw [htd, totalDegree_prodMvPoly (Polynomial.legendre_ne_zero m) (Polynomial.legendre_ne_zero n),
    Polynomial.natDegree_legendre, Polynomial.natDegree_legendre]

private lemma exists_legendre_univariate_coeffs_rat : ∀ (d : ℕ) (p : ℚ[X]), p.natDegree ≤ d →
    ∃ a : Fin (d + 1) → ℚ, p = ∑ k : Fin (d + 1), Polynomial.C (a k) * Polynomial.legendre k
  | 0, p, hp =>
      ⟨fun _ ↦ p.coeff 0, by simpa using Polynomial.eq_C_of_natDegree_le_zero hp⟩
  | d + 1, p, hp => by
      let L : ℚ[X] := Polynomial.legendre (d + 1)
      have hL_deg : L.natDegree = d + 1 := Polynomial.natDegree_legendre (d + 1)
      have hL_lc : L.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero _)
      let c : ℚ := p.coeff (d + 1) / L.leadingCoeff
      let q : ℚ[X] := p - Polynomial.C c * L
      have hq_deg : q.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
        · simp only [q, c, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hLc : L.coeff (d + 1) = L.leadingCoeff := by
            rw [← hL_deg, Polynomial.coeff_natDegree]
          rw [hLc, div_mul_cancel₀ _ hL_lc, sub_self]
        · simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hL_deg.le.trans_lt hgt)]
      obtain ⟨b, hb⟩ := exists_legendre_univariate_coeffs_rat d q hq_deg
      refine ⟨Fin.lastCases c b, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last]
      rw [← hb]; dsimp [q, L]; abel

private lemma span_qPoly_eq_top :
    Submodule.span ℝ (Set.range (fun mn : ℕ × ℕ ↦ qPoly mn.1 mn.2)) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  let p : ℚ[X] := Polynomial.X ^ (m 0)
  let q : ℚ[X] := Polynomial.X ^ (m 1)
  obtain ⟨a, ha⟩ := exists_legendre_univariate_coeffs_rat p.natDegree p le_rfl
  obtain ⟨b, hb⟩ := exists_legendre_univariate_coeffs_rat q.natDegree q le_rfl
  have hm_eq : MvPolynomial.monomial m (P.coeff m) = P.coeff m • prodMvPoly p q := by
    have hsupp : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m :=
      Finsupp.ext fun i ↦ by fin_cases i <;> simp
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ m 0 *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ m 1 = MvPolynomial.monomial m 1 := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        hsupp]
    rw [prodMvPoly, show Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) p =
        MvPolynomial.X 0 ^ m 0 by simp [p],
      show Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) q =
        MvPolynomial.X 1 ^ m 1 by simp [q],
      hX, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm_eq]
  refine Submodule.smul_mem _ _ ?_
  have hprod : prodMvPoly p q =
      ∑ i : Fin (p.natDegree + 1), ∑ j : Fin (q.natDegree + 1),
        ((algebraMap ℚ ℝ (a i) * (Real.sqrt (2 * (i.1 : ℝ) + 1))⁻¹) *
          (algebraMap ℚ ℝ (b j) * (Real.sqrt (2 * (j.1 : ℝ) + 1))⁻¹)) • qPoly i.1 j.1 := by
    rw [prodMvPoly]
    conv_lhs => rw [ha, hb]
    simp only [map_sum, map_mul, Polynomial.aeval_C]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : Real.sqrt (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
    have hj : Real.sqrt (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
    rw [qPoly_eq_smul_prodMvPoly, prodMvPoly, smul_smul]
    have hmul_c : (algebraMap ℚ ℝ (a i) * (Real.sqrt (2 * (i.1 : ℝ) + 1))⁻¹) *
        (algebraMap ℚ ℝ (b j) * (Real.sqrt (2 * (j.1 : ℝ) + 1))⁻¹) *
        (Real.sqrt (2 * (i.1 : ℝ) + 1) * Real.sqrt (2 * (j.1 : ℝ) + 1)) =
        algebraMap ℚ ℝ (a i) * algebraMap ℚ ℝ (b j) := by
      field_simp [hi, hj]
    have hrat : ∀ r : ℚ, algebraMap ℚ (MvPolynomial (Fin 2) ℝ) r =
        MvPolynomial.C (algebraMap ℚ ℝ r) := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ ℝ (MvPolynomial (Fin 2) ℝ), MvPolynomial.algebraMap_eq]
    rw [hmul_c, Algebra.smul_def, MvPolynomial.algebraMap_eq, hrat (a i), hrat (b j)]
    rw [map_mul (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)]
    ring
  rw [hprod]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i.1, j.1), rfl⟩)

private lemma l2IntegralFunctional_sq_pos {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) :
    0 < l2IntegralFunctional hypercube2Measure (P ^ 2) := by
  have hmem : P ∈ Submodule.span ℝ (Set.range (fun mn : ℕ × ℕ ↦ qPoly mn.1 mn.2)) := by
    rw [span_qPoly_eq_top]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hP_eq : P = ∑ mn ∈ c.support, c mn • qPoly mn.1 mn.2 := by rw [← hc, Finsupp.sum]
  have hc_ne : c.support.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hP
    rw [hP_eq, h0, Finset.sum_empty]
  have hsq : l2IntegralFunctional hypercube2Measure (P ^ 2) = ∑ mn ∈ c.support, (c mn) ^ 2 := by
    rw [sq, hP_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, LinearMap.map_smul,
      smul_eq_mul, l2IntegralFunctional_qPoly_mul]
    refine Finset.sum_congr rfl fun mn₁ hmn₁ ↦ ?_
    rw [Finset.sum_eq_single mn₁]
    · simp [sq]
    · intro mn₂ _ hne
      have hne' : ¬ (mn₁.1 = mn₂.1 ∧ mn₁.2 = mn₂.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2).symm
      simp [hne']
    · intro hnot; exact absurd hmn₁ hnot
  rw [hsq]
  obtain ⟨mn₀, hmn₀⟩ := hc_ne
  exact Finset.sum_pos' (fun mn _ ↦ sq_nonneg (c mn))
    ⟨mn₀, hmn₀, sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hmn₀)⟩

/-! ### 3. Bonnet Recurrence for `probLeg2` and `qPoly` -/

private noncomputable def βCoeff (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / Real.sqrt ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))

private lemma βCoeff_pos (n : ℕ) : 0 < βCoeff n := by
  rw [βCoeff]; positivity

private lemma mul_probLeg2 (i : Fin 2) (m : ℕ) :
    MvPolynomial.X i * probLeg2 i m =
      βCoeff m • probLeg2 i (m + 1) +
        if 0 < m then βCoeff (m - 1) • probLeg2 i (m - 1) else 0 := by
  cases m with
  | zero =>
    simp only [probLeg2, leg2, Nat.cast_zero, mul_zero, zero_add, mul_one,
      Real.sqrt_one, map_one, Polynomial.legendre_zero, Polynomial.legendre_one,
      Polynomial.aeval_X, lt_self_iff_false, ↓reduceIte, add_zero]
    rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, βCoeff]
    norm_num
  | succ k =>
    have hbon := Polynomial.aeval_legendre_mul_add_two (R := MvPolynomial (Fin 2) ℝ) k
      (MvPolynomial.X i)
    change ((k : MvPolynomial (Fin 2) ℝ) + 2) * leg2 i (k + 2) =
        (2 * (k : MvPolynomial (Fin 2) ℝ) + 3) * MvPolynomial.X i * leg2 i (k + 1) -
          ((k : MvPolynomial (Fin 2) ℝ) + 1) * leg2 i k at hbon
    have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hk3 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    have hk5 : (0 : ℝ) < 2 * (k : ℝ) + 5 := by positivity
    have hs1 : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
    have hs3 : Real.sqrt (2 * (k : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr hk3).ne'
    have hs5 : Real.sqrt (2 * (k : ℝ) + 5) ≠ 0 := (Real.sqrt_pos.mpr hk5).ne'
    have hbon_smul : ((k : ℝ) + 2) • leg2 i (k + 2) =
        (2 * (k : ℝ) + 3) • (MvPolynomial.X i * leg2 i (k + 1)) -
          ((k : ℝ) + 1) • leg2 i k := by
      simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, map_natCast,
        map_ofNat, map_one, mul_assoc] using hbon
    have hX_leg : MvPolynomial.X i * leg2 i (k + 1) =
        (((k : ℝ) + 2) / (2 * (k : ℝ) + 3)) • leg2 i (k + 2) +
          (((k : ℝ) + 1) / (2 * (k : ℝ) + 3)) • leg2 i k := by
      have hscale := congrArg (fun P : MvPolynomial (Fin 2) ℝ ↦ ((2 * (k : ℝ) + 3)⁻¹) • P)
        (eq_add_of_sub_eq hbon_smul.symm)
      rw [smul_smul, inv_mul_cancel₀ hk3.ne', one_smul, smul_add, smul_smul, smul_smul] at hscale
      simpa only [div_eq_inv_mul, mul_comm] using hscale
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, probLeg2,
      MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      mul_smul_comm, one_mul, smul_smul]
    rw [hX_leg, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      rw [βCoeff]
      push_cast
      rw [show 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 by ring,
        show 2 * ((k : ℝ) + 1) + 3 = 2 * (k : ℝ) + 5 by ring,
        show 2 * ((k : ℝ) + 1 + 1) + 1 = 2 * (k : ℝ) + 5 by ring,
        Real.sqrt_mul hk3.le]
      field_simp [hs3, hs5, hk3.ne']
      rw [Real.sq_sqrt hk3.le]
      ring
    · congr 1
      rw [βCoeff]
      push_cast
      rw [show 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 by ring,
        Real.sqrt_mul hk1.le]
      field_simp [hs1, hs3, hk3.ne']
      rw [Real.sq_sqrt hk3.le]

private lemma mul_X0_qPoly (m n : ℕ) :
    MvPolynomial.X 0 * qPoly m n =
      βCoeff m • qPoly (m + 1) n +
        if 0 < m then βCoeff (m - 1) • qPoly (m - 1) n else 0 := by
  rw [qPoly, ← mul_assoc, mul_probLeg2 0 m, add_mul, smul_mul_assoc]
  congr 1
  split_ifs with hm
  · rw [smul_mul_assoc]; rfl
  · simp

private lemma mul_X1_qPoly (m n : ℕ) :
    MvPolynomial.X 1 * qPoly m n =
      βCoeff n • qPoly m (n + 1) +
        if 0 < n then βCoeff (n - 1) • qPoly m (n - 1) else 0 := by
  rw [qPoly, mul_left_comm, mul_probLeg2 1 n, mul_add, mul_smul_comm]
  congr 1
  split_ifs with hn
  · rw [mul_smul_comm]; rfl
  · simp

/-! ### 4. Graded Block Basis `pVec`, Triangular Indexing `idx`, and `KowalskiHypothesis` -/

private def triNum (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma triNum_succ (k : ℕ) : triNum (k + 1) = triNum k + (k + 1) := by
  dsimp [triNum]
  have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma triNum_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : triNum k₁ ≤ triNum k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [triNum_succ]; omega)

private def triIdx (k : ℕ) (a : Fin (k + 1)) : ℕ := triNum k + a.1

private lemma triIdx_injective :
    Function.Injective (fun ka : Σ k : ℕ, Fin (k + 1) ↦ triIdx ka.1 ka.2) := by
  rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ heq
  dsimp only [triIdx] at heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle : triNum (k₁ + 1) ≤ triNum k₂ := triNum_mono hlt
    rw [triNum_succ] at hle
    omega
  · have ha : a₁ = a₂ := Fin.ext (by omega)
    subst ha; rfl
  · have hle : triNum (k₂ + 1) ≤ triNum k₁ := triNum_mono hgt
    rw [triNum_succ] at hle
    omega

private def invTriIdx : ℕ → Σ k : ℕ, Fin (k + 1)
  | 0 => ⟨0, 0⟩
  | n + 1 =>
    if h : (invTriIdx n).2.1 + 1 < (invTriIdx n).1 + 1 then
      ⟨(invTriIdx n).1, ⟨(invTriIdx n).2.1 + 1, h⟩⟩
    else ⟨(invTriIdx n).1 + 1, ⟨0, Nat.zero_lt_succ _⟩⟩

private lemma triIdx_invTriIdx (n : ℕ) :
    triIdx (invTriIdx n).1 (invTriIdx n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : (invTriIdx n).2.1 + 1 < (invTriIdx n).1 + 1
    · have hinv : invTriIdx (n + 1) = ⟨(invTriIdx n).1, ⟨(invTriIdx n).2.1 + 1, h⟩⟩ := by
        simp [invTriIdx, h]
      rw [hinv]
      dsimp only [triIdx] at ih ⊢
      omega
    · have hinv : invTriIdx (n + 1) = ⟨(invTriIdx n).1 + 1, ⟨0, Nat.zero_lt_succ _⟩⟩ := by
        simp [invTriIdx, h]
      rw [hinv]
      dsimp only [triIdx] at ih ⊢
      have := (invTriIdx n).2.isLt
      rw [triNum_succ]
      omega

private lemma triIdx_surjective :
    Function.Surjective (fun ka : Σ k : ℕ, Fin (k + 1) ↦ triIdx ka.1 ka.2) :=
  fun n ↦ ⟨invTriIdx n, triIdx_invTriIdx n⟩

private lemma invTriIdx_triIdx (k : ℕ) (a : Fin (k + 1)) :
    invTriIdx (triIdx k a) = ⟨k, a⟩ :=
  triIdx_injective (triIdx_invTriIdx (triIdx k a))

private noncomputable def qVec (k : ℕ) (a : Fin (k + 1)) : MvPolynomial (Fin 2) ℝ :=
  qPoly (k - a.1) a.1

private noncomputable def qSeq (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  qVec (invTriIdx n).1 (invTriIdx n).2

private noncomputable def pVec : ∀ k : ℕ, Fin (k + 1) → MvPolynomial (Fin 2) ℝ
  | 0, _ => 1
  | 1, a => if a.1 = 0 then MvPolynomial.X 0 else MvPolynomial.X 0 + MvPolynomial.X 1
  | k + 2, a => qVec (k + 2) a

private noncomputable def pSeq (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  pVec (invTriIdx n).1 (invTriIdx n).2

private lemma qPoly_zero_zero : qPoly 0 0 = 1 := by
  rw [qPoly, probLeg2, probLeg2, leg2, leg2]
  simp [Polynomial.legendre_zero]

private lemma qPoly_one_zero : qPoly 1 0 = Real.sqrt 3 • MvPolynomial.X 0 := by
  rw [qPoly, probLeg2, probLeg2, leg2, leg2]
  simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_one,
    Polynomial.legendre_zero, Polynomial.aeval_X, map_one, Real.sqrt_one, mul_one]
  rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
  norm_num

private lemma qPoly_zero_one : qPoly 0 1 = Real.sqrt 3 • MvPolynomial.X 1 := by
  rw [qPoly, probLeg2, probLeg2, leg2, leg2]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, Polynomial.legendre_zero,
    Polynomial.legendre_one, map_one, Polynomial.aeval_X, Real.sqrt_one, mul_one, one_mul]
  rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
  norm_num

private lemma qPoly_two_zero :
    qPoly 2 0 = Real.sqrt 5 • ((3 / 2 : ℝ) • MvPolynomial.X 0 ^ 2 - (1 / 2 : ℝ) • 1) := by
  rw [qPoly, probLeg2, probLeg2, leg2, leg2, Polynomial.legendre_two]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_zero,
    map_one, Real.sqrt_one, mul_one, map_sub, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, IsScalarTower.algebraMap_apply ℚ ℝ (MvPolynomial (Fin 2) ℝ),
    MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  norm_num

private lemma qPoly_one_one : qPoly 1 1 = (3 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [qPoly, probLeg2, probLeg2, leg2, leg2]
  simp only [Nat.cast_one, Polynomial.legendre_one, Polynomial.aeval_X,
    MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    mul_smul_comm, one_mul, smul_smul]
  norm_num

private lemma pSeq_zero : pSeq 0 = 1 := rfl

private lemma pSeq_one : pSeq 1 = MvPolynomial.X 0 := by
  change pVec 1 ⟨0, by norm_num⟩ = MvPolynomial.X 0
  simp [pVec]

private lemma pSeq_two : pSeq 2 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  change pVec 1 ⟨1, by norm_num⟩ = MvPolynomial.X 0 + MvPolynomial.X 1
  simp [pVec]

private lemma pSeq_three : pSeq 3 = qPoly 2 0 := by
  change pVec 2 ⟨0, by norm_num⟩ = qPoly 2 0
  simp [pVec, qVec]

private lemma pSeq_four : pSeq 4 = qPoly 1 1 := by
  change pVec 2 ⟨1, by norm_num⟩ = qPoly 1 1
  simp [pVec, qVec]

private lemma totalDegree_pVec (k : ℕ) (a : Fin (k + 1)) : (pVec k a).totalDegree = k := by
  match k with
  | 0 => simp [pVec]
  | 1 =>
    dsimp only [pVec]
    split_ifs
    · exact MvPolynomial.totalDegree_X 0
    · apply le_antisymm
      · exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le)
      · have hc : ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).coeff
            (Finsupp.single 0 1)) ≠ 0 := by
          have h01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
            simp at this
          have hadd : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).coeff
                (Finsupp.single 0 1) =
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).coeff
                (Finsupp.single 0 1) +
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).coeff
                (Finsupp.single 0 1) := by
            rw [AddMonoidAlgebra.coeff_add]; rfl
          rw [hadd, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h01)]
          norm_num
        exact (MvPolynomial.le_totalDegree
          (MvPolynomial.mem_support_iff.mpr hc)).trans_eq' (by simp)
  | m + 2 =>
    dsimp only [pVec, qVec]
    rw [totalDegree_qPoly]
    omega

private lemma orthonormal_qSeq :
    Orthonormal ℝ (fun k ↦ polyToLp (2 : ℝ≥0∞) hypercube2Measure (qSeq k)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [← l2IntegralFunctional_mul_eq_inner, qSeq, qSeq, qVec, qVec, l2IntegralFunctional_qPoly_mul]
  split_ifs with hmn hmn_eq hmn_eq
  · rfl
  · exfalso
    have hpair : invTriIdx m = invTriIdx n := by
      rcases hmn with ⟨hsub, ha⟩
      rcases h1 : invTriIdx m with ⟨k₁, a₁⟩
      rcases h2 : invTriIdx n with ⟨k₂, a₂⟩
      rw [h1, h2] at hsub ha
      dsimp only at hsub ha
      have := a₁.isLt
      have := a₂.isLt
      have hk : k₁ = k₂ := by omega
      subst hk
      have ha' : a₁ = a₂ := Fin.ext ha
      subst ha'
      rfl
    exact hmn_eq (by rw [← triIdx_invTriIdx m, ← triIdx_invTriIdx n, hpair])
  · exfalso
    subst hmn_eq
    exact hmn ⟨rfl, rfl⟩
  · rfl

private lemma span_qSeq_eq_top : Submodule.span ℝ (Set.range qSeq) = ⊤ := by
  have hrange : Set.range qSeq = Set.range (fun mn : ℕ × ℕ ↦ qPoly mn.1 mn.2) := by
    ext P
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨((invTriIdx n).1 - (invTriIdx n).2.1, (invTriIdx n).2.1), rfl⟩
    · rintro ⟨⟨m, n⟩, rfl⟩
      refine ⟨triIdx (m + n) ⟨n, by omega⟩, ?_⟩
      dsimp only [qSeq, qVec]
      rw [invTriIdx_triIdx]
      simp
  rw [hrange, span_qPoly_eq_top]

private lemma linearIndependent_qSeq : LinearIndependent ℝ qSeq := by
  rw [linearIndependent_iff']
  intro s g hsum k hk
  have hmul := congrArg (· * qSeq k) hsum
  have hL := congrArg (l2IntegralFunctional hypercube2Measure) hmul
  rw [Finset.sum_mul, zero_mul, map_zero] at hL
  simp_rw [smul_mul_assoc, map_sum, LinearMap.map_smul, smul_eq_mul] at hL
  have hL_q : ∀ i j : ℕ,
      l2IntegralFunctional hypercube2Measure (qSeq i * qSeq j) = if i = j then 1 else 0 := by
    intro i j
    rw [l2IntegralFunctional_mul_eq_inner]
    exact (orthonormal_iff_ite.mp orthonormal_qSeq) i j
  rw [Finset.sum_eq_single k] at hL
  · simpa [hL_q k k] using hL
  · intro j _ hjk
    simp [hL_q j k, hjk]
  · intro hnot
    exact absurd hk hnot

private lemma pSeq_eq_qSeq_of_three_le {n : ℕ} (hn : 3 ≤ n) : pSeq n = qSeq n := by
  dsimp only [pSeq, qSeq]
  rcases hinv : invTriIdx n with ⟨k, a⟩
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hk_le : k ≤ 1 := by omega
    have htri : triIdx k a < 3 := by
      interval_cases k
      · have ha : a = 0 := Fin.ext (by have := a.2; omega); subst ha; decide
      · fin_cases a <;> decide
    have heq := triIdx_invTriIdx n
    rw [hinv] at heq
    dsimp only at heq
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  rfl

private lemma span_pSeq_eq_top : Submodule.span ℝ (Set.range pSeq) = ⊤ := by
  rw [eq_top_iff, ← span_qSeq_eq_top, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · have hn : n = 0 := by omega
    subst hn
    have hq0 : qSeq 0 = pSeq 0 := by change qPoly 0 0 = 1; exact qPoly_zero_zero
    rw [hq0]
    exact Submodule.subset_span ⟨0, rfl⟩
  · have hq1 : qSeq 1 = Real.sqrt 3 • pSeq 1 := by
      change qPoly 1 0 = Real.sqrt 3 • pSeq 1
      rw [qPoly_one_zero, pSeq_one]
    rw [hq1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
    · omega
    · have hq2 : qSeq 2 = Real.sqrt 3 • (pSeq 2 - pSeq 1) := by
        change qPoly 0 1 = Real.sqrt 3 • (pSeq 2 - pSeq 1)
        rw [qPoly_zero_one, pSeq_two, pSeq_one, add_sub_cancel_left]
      rw [hq2]
      exact Submodule.smul_mem _ _
        (sub_mem (Submodule.subset_span ⟨2, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
    · rw [← pSeq_eq_qSeq_of_three_le (by omega)]
      exact Submodule.subset_span ⟨n, rfl⟩

private lemma linearIndependent_pSeq : LinearIndependent ℝ pSeq := by
  rw [linearIndependent_iff']
  intro s g hsum
  have hq0 : qSeq 0 = pSeq 0 := by change qPoly 0 0 = 1; exact qPoly_zero_zero
  have hq1 : qSeq 1 = Real.sqrt 3 • pSeq 1 := by
    change qPoly 1 0 = Real.sqrt 3 • pSeq 1
    rw [qPoly_one_zero, pSeq_one]
  have hq2 : qSeq 2 = Real.sqrt 3 • (pSeq 2 - pSeq 1) := by
    change qPoly 0 1 = Real.sqrt 3 • (pSeq 2 - pSeq 1)
    rw [qPoly_zero_one, pSeq_two, pSeq_one, add_sub_cancel_left]
  let g' : ℕ → ℝ := fun j ↦
    if j = 1 then (if 1 ∈ s then g 1 * (Real.sqrt 3)⁻¹ else 0) +
      (if 2 ∈ s then g 2 * (Real.sqrt 3)⁻¹ else 0)
    else if j = 2 then (if 2 ∈ s then g 2 * (Real.sqrt 3)⁻¹ else 0)
    else if j ∈ s then g j else 0
  let s' : Finset ℕ := insert 1 (insert 2 s)
  have hsum_q : ∑ j ∈ s', g' j • qSeq j = 0 := by
    have hsplit : ∑ j ∈ s', g' j • qSeq j = ∑ j ∈ s, g j • pSeq j := by
      have h1 : ∑ j ∈ s', g' j • qSeq j =
          ((if 1 ∈ s then g 1 * (Real.sqrt 3)⁻¹ else 0) +
            (if 2 ∈ s then g 2 * (Real.sqrt 3)⁻¹ else 0)) • qSeq 1 +
          (if 2 ∈ s then g 2 * (Real.sqrt 3)⁻¹ else 0) • qSeq 2 +
          ∑ j ∈ (s.erase 1).erase 2, g j • qSeq j := by
        have hs'_eq : s' = insert 1 (insert 2 ((s.erase 1).erase 2)) := by
          ext j
          simp only [s', Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hs'_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest : ∑ j ∈ (s.erase 1).erase 2, g' j • qSeq j =
            ∑ j ∈ (s.erase 1).erase 2, g j • qSeq j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : j ≠ 2 := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjs : j ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
          simp [g', hj1, hj2, hjs]
        rw [hrest]
        simp only [g', ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
        abel
      have h2 : ∑ j ∈ s, g j • pSeq j =
          (if 1 ∈ s then g 1 • pSeq 1 else 0) + (if 2 ∈ s then g 2 • pSeq 2 else 0) +
          ∑ j ∈ (s.erase 1).erase 2, g j • pSeq j := by
        have hstep1 : ∑ j ∈ s, g j • pSeq j =
            (if 1 ∈ s then g 1 • pSeq 1 else 0) + ∑ j ∈ s.erase 1, g j • pSeq j := by
          by_cases h1s : 1 ∈ s
          · rw [← Finset.add_sum_erase s _ h1s, ite_eq_left_iff.mpr fun h ↦ absurd h1s h]
          · rw [Finset.erase_eq_of_notMem h1s, ite_eq_right_iff.mpr fun h ↦ absurd h h1s, zero_add]
        have hstep2 : ∑ j ∈ s.erase 1, g j • pSeq j =
            (if 2 ∈ s then g 2 • pSeq 2 else 0) + ∑ j ∈ (s.erase 1).erase 2, g j • pSeq j := by
          by_cases h2s : 2 ∈ s
          · have h2e : 2 ∈ s.erase 1 := Finset.mem_erase.mpr ⟨by decide, h2s⟩
            rw [← Finset.add_sum_erase (s.erase 1) _ h2e,
              ite_eq_left_iff.mpr fun h ↦ absurd h2s h]
          · rw [Finset.erase_eq_of_notMem (fun h ↦ h2s (Finset.mem_erase.mp h).2),
              ite_eq_right_iff.mpr fun h ↦ absurd h h2s, zero_add]
        rw [hstep1, hstep2, add_assoc]
      rw [h1, h2]
      have htail : ∑ j ∈ (s.erase 1).erase 2, g j • qSeq j =
          ∑ j ∈ (s.erase 1).erase 2, g j • pSeq j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj2 : j ≠ 2 := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [hq0]
        · rw [pSeq_eq_qSeq_of_three_le (by omega)]
      rw [htail]
      congr 1
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      by_cases h1s : 1 ∈ s <;> by_cases h2s : 2 ∈ s
      · simp only [h1s, h2s, ↓reduceIte, hq1, hq2, smul_sub, smul_smul]
        rw [show (g 1 * (Real.sqrt 3)⁻¹ + g 2 * (Real.sqrt 3)⁻¹) * Real.sqrt 3 = g 1 + g 2 by
            field_simp [hs3],
          show g 2 * (Real.sqrt 3)⁻¹ * Real.sqrt 3 = g 2 by field_simp [hs3], add_smul]
        module
      · simp only [h1s, h2s, ↓reduceIte, hq1, smul_smul, add_zero, zero_smul]
        rw [show g 1 * (Real.sqrt 3)⁻¹ * Real.sqrt 3 = g 1 by field_simp [hs3]]
      · simp only [h1s, h2s, ↓reduceIte, hq1, hq2, smul_sub, smul_smul, zero_add]
        rw [show g 2 * (Real.sqrt 3)⁻¹ * Real.sqrt 3 = g 2 by field_simp [hs3]]
        module
      · simp [h1s, h2s]
    rw [hsplit, hsum]
  have hg' := (linearIndependent_iff'.mp linearIndependent_qSeq) s' g' hsum_q
  intro k hk
  have hs3 : (Real.sqrt 3)⁻¹ ≠ 0 := by positivity
  by_cases hk1 : k = 1
  · subst hk1
    have h2 : g' 2 = 0 := hg' 2 (by simp [s'])
    have h1 : g' 1 = 0 := hg' 1 (by simp [s'])
    simp only [g', ↓reduceIte, hk, show (2 : ℕ) ≠ 1 by decide] at h1 h2
    by_cases h2s : 2 ∈ s
    · simp only [h2s, ↓reduceIte] at h1 h2
      rw [h2, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hs3
    · simp only [h2s, ↓reduceIte] at h1
      rw [add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hs3
  · by_cases hk2 : k = 2
    · subst hk2
      have h2 := hg' 2 (by simp [s'])
      simp only [g', show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hk] at h2
      exact (mul_eq_zero.mp h2).resolve_right hs3
    · have hk_eq := hg' k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))
      simpa [g', hk1, hk2, hk] using hk_eq

private lemma l2IntegralFunctional_pVec_mul_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k)
    (a : Fin (j + 1)) (b : Fin (k + 1)) :
    l2IntegralFunctional hypercube2Measure (pVec j a * pVec k b) = 0 := by
  have hp_in_q : ∀ m (c : Fin (m + 1)), ∃ f : Fin (m + 1) → ℝ,
      pVec m c = ∑ e : Fin (m + 1), f e • qVec m e := by
    intro m c
    match m with
    | 0 =>
      refine ⟨fun _ ↦ 1, ?_⟩
      simp [pVec, qVec, qPoly_zero_zero]
    | 1 =>
      have hq0 : qVec 1 0 = Real.sqrt 3 • MvPolynomial.X 0 := qPoly_one_zero
      have hq1 : qVec 1 1 = Real.sqrt 3 • MvPolynomial.X 1 := qPoly_zero_one
      rcases (by omega : c.1 = 0 ∨ c.1 = 1) with hc | hc
      · refine ⟨![(Real.sqrt 3)⁻¹, 0], ?_⟩
        rw [Fin.sum_univ_two]
        simp [pVec, hc, hq0, smul_smul]
      · refine ⟨![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹], ?_⟩
        rw [Fin.sum_univ_two]
        simp [pVec, hc, hq0, hq1, smul_smul]
    | m' + 2 =>
      refine ⟨fun e ↦ if e = c then 1 else 0, ?_⟩
      simp [pVec]
  obtain ⟨f, hf⟩ := hp_in_q j a
  obtain ⟨g, hg⟩ := hp_in_q k b
  rw [hf, hg, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, LinearMap.map_smul,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
  rw [qVec, qVec, l2IntegralFunctional_qPoly_mul]
  have hne : ¬ (j - e₁.1 = k - e₂.1 ∧ e₁.1 = e₂.1) := fun ⟨_, _⟩ ↦ hjk (by omega)
  simp [hne]

private noncomputable def recA : ∀ k : ℕ, Matrix (Fin 2 × Fin (k + 1)) (Fin (k + 2)) ℝ
  | 0 => Matrix.of fun ia b ↦
      if ia.1 = 0 then (if b.1 = 0 then 1 else 0) else (if b.1 = 0 then -1 else 1)
  | 1 => Matrix.of fun ia b ↦
      if ia.1 = 0 then
        if ia.2.1 = 0 then (if b.1 = 0 then 2 / (3 * Real.sqrt 5) else 0)
        else (if b.1 = 0 then 2 / (3 * Real.sqrt 5) else if b.1 = 1 then 1 / 3 else 0)
      else
        if ia.2.1 = 0 then (if b.1 = 1 then 1 / 3 else 0)
        else (if b.1 = 1 then 1 / 3 else if b.1 = 2 then 2 / (3 * Real.sqrt 5) else 0)
  | k + 2 => Matrix.of fun ia b ↦
      if ia.1 = 0 then (if b.1 = ia.2.1 then βCoeff (k + 2 - ia.2.1) else 0)
      else (if b.1 = ia.2.1 + 1 then βCoeff ia.2.1 else 0)

private noncomputable def recC : ∀ k : ℕ, Matrix (Fin 2 × Fin (k + 1)) (Fin ((k - 1) + 1)) ℝ
  | 0 => 0
  | 1 => Matrix.of fun ia _ ↦
      if ia.1 = 0 then 1 / 3 else (if ia.2.1 = 0 then 0 else 1 / 3)
  | 2 => Matrix.of fun ia b ↦
      if ia.1 = 0 then
        if ia.2.1 = 0 then (if b.1 = 0 then βCoeff 1 * Real.sqrt 3 else 0)
        else if ia.2.1 = 1 then
          (if b.1 = 0 then -(βCoeff 0 * Real.sqrt 3) else βCoeff 0 * Real.sqrt 3)
        else 0
      else
        if ia.2.1 = 0 then 0
        else if ia.2.1 = 1 then (if b.1 = 0 then βCoeff 0 * Real.sqrt 3 else 0)
        else (if b.1 = 0 then -(βCoeff 1 * Real.sqrt 3) else βCoeff 1 * Real.sqrt 3)
  | k + 3 => Matrix.of fun ia b ↦
      if ia.1 = 0 then (if ia.2.1 < k + 3 ∧ b.1 = ia.2.1 then βCoeff (k + 3 - ia.2.1 - 1) else 0)
      else (if 0 < ia.2.1 ∧ b.1 + 1 = ia.2.1 then βCoeff (ia.2.1 - 1) else 0)

private noncomputable def recD0 : ∀ k : ℕ, Matrix (Fin (k + 2)) (Fin 2 × Fin (k + 1)) ℝ
  | 0 => Matrix.of fun b ia ↦
      if b.1 = 0 then (if ia.1 = 0 then 1 else 0) else 1
  | 1 => Matrix.of fun b ia ↦
      if b.1 = 0 then (if ia = (0, 0) then 3 * Real.sqrt 5 / 2 else 0)
      else if b.1 = 1 then (if ia = (1, 0) then 3 else 0)
      else if ia = (1, 0) then -(3 * Real.sqrt 5 / 2)
      else if ia = (1, 1) then 3 * Real.sqrt 5 / 2 else 0
  | k + 2 => Matrix.of fun b ia ↦
      if b.1 < k + 3 then (if ia.1 = 0 ∧ ia.2.1 = b.1 then (βCoeff (k + 2 - b.1))⁻¹ else 0)
      else (if ia.1 = 1 ∧ ia.2.1 = k + 2 then (βCoeff (k + 2))⁻¹ else 0)

private lemma recD0_mul_recA (k : ℕ) : recD0 k * recA k = 1 := by
  ext b c
  rw [Matrix.mul_apply, Matrix.one_apply]
  match k with
  | 0 =>
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
        dsimp only [recD0, recA, Matrix.of_apply]
        norm_num
  | 1 =>
    fin_cases b <;> fin_cases c <;>
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [recD0, recA, Matrix.of_apply]
        norm_num
  | m + 2 =>
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    by_cases hb : b.1 < m + 3
    · have hc_eq : (∑ a : Fin (m + 3),
          recD0 (m + 2) b (0, a) * recA (m + 2) (0, a) c) =
          if b = c then 1 else 0 := by
        let b' : Fin (m + 3) := ⟨b.1, hb⟩
        rw [Finset.sum_eq_single b']
        · simp only [recD0, recA, Matrix.of_apply, hb, ↓reduceIte, true_and, b']
          have hne : βCoeff (m + 2 - b.1) ≠ 0 := (βCoeff_pos _).ne'
          by_cases hbc : b = c
          · subst hbc; simp [inv_mul_cancel₀ hne]
          · have hbc' : c.1 ≠ b.1 := fun h ↦ hbc (Fin.ext h.symm)
            simp [hbc, hbc']
        · intro a _ hab
          have hab' : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
          simp [recD0, hb, hab']
        · intro hnot; exact absurd (Finset.mem_univ b') hnot
      have h1_eq : (∑ a : Fin (m + 3),
          recD0 (m + 2) b (1, a) * recA (m + 2) (1, a) c) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [recD0, hb]
      rw [hc_eq, h1_eq, add_zero]
    · have hb_val : b.1 = m + 3 := by have := b.isLt; omega
      have h0_eq : (∑ a : Fin (m + 3),
          recD0 (m + 2) b (0, a) * recA (m + 2) (0, a) c) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [recD0, hb]
      have h1_eq : (∑ a : Fin (m + 3),
          recD0 (m + 2) b (1, a) * recA (m + 2) (1, a) c) =
          if b = c then 1 else 0 := by
        let last : Fin (m + 3) := ⟨m + 2, by omega⟩
        rw [Finset.sum_eq_single last]
        · simp only [recD0, recA, Matrix.of_apply, hb, ↓reduceIte, true_and, last]
          have hne : βCoeff (m + 2) ≠ 0 := (βCoeff_pos _).ne'
          by_cases hbc : b = c
          · subst hbc; simp [hb_val, inv_mul_cancel₀ hne]
          · have hbc' : c.1 ≠ m + 3 := fun h ↦ hbc (Fin.ext (hb_val.trans h.symm))
            simp [hbc, hbc']
        · intro a _ hal
          have hal' : a.1 ≠ m + 2 := fun h ↦ hal (Fin.ext h)
          simp [recD0, hb, hal']
        · intro hnot; exact absurd (Finset.mem_univ last) hnot
      rw [h0_eq, h1_eq, zero_add]

private lemma pVec_recurrence (k : ℕ) (i : Fin 2) (a : Fin (k + 1)) :
    MvPolynomial.X i * pVec k a =
      (∑ b : Fin (k + 2), recA k (i, a) b • pVec (k + 1) b) +
      (∑ b : Fin (k + 1), (0 : Matrix (Fin 2 × Fin (k + 1)) (Fin (k + 1)) ℝ) (i, a) b • pVec k b) +
      (if 0 < k then ∑ b : Fin ((k - 1) + 1), recC k (i, a) b • pVec (k - 1) b else 0) := by
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  match k with
  | 0 =>
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [Fin.sum_univ_two]
      simp [pVec, recA]
    · rw [Fin.sum_univ_two]
      simp [pVec, recA]
  | 1 =>
    simp only [Nat.zero_lt_one, ↓reduceIte]
    have hX0sq : MvPolynomial.X 0 * MvPolynomial.X (0 : Fin 2) =
        (2 / (3 * Real.sqrt 5)) • qPoly 2 0 + (1 / 3 : ℝ) • 1 := by
      have h := mul_X0_qPoly 1 0
      simp only [Nat.zero_lt_one, ↓reduceIte, Nat.sub_self, qPoly_one_zero, qPoly_zero_zero,
        mul_smul_comm] at h
      have hscale := congrArg (fun P : MvPolynomial (Fin 2) ℝ ↦ (Real.sqrt 3)⁻¹ • P) h
      rw [smul_smul, inv_mul_cancel₀ hs3, one_smul, smul_add, smul_smul, smul_smul] at hscale
      rw [hscale]
      congr 1
      · congr 1; rw [βCoeff]; norm_num
        rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [hs3, hs5]
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)).symm
      · congr 1; rw [βCoeff]; norm_num
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
    have hX1sq : MvPolynomial.X 1 * MvPolynomial.X (1 : Fin 2) =
        (2 / (3 * Real.sqrt 5)) • qPoly 0 2 + (1 / 3 : ℝ) • 1 := by
      have h := mul_X1_qPoly 0 1
      simp only [Nat.zero_lt_one, ↓reduceIte, Nat.sub_self, qPoly_zero_one, qPoly_zero_zero,
        mul_smul_comm] at h
      have hscale := congrArg (fun P : MvPolynomial (Fin 2) ℝ ↦ (Real.sqrt 3)⁻¹ • P) h
      rw [smul_smul, inv_mul_cancel₀ hs3, one_smul, smul_add, smul_smul, smul_smul] at hscale
      rw [hscale]
      congr 1
      · congr 1; rw [βCoeff]; norm_num
        rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [hs3, hs5]
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)).symm
      · congr 1; rw [βCoeff]; norm_num
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
    have hX01 : MvPolynomial.X 0 * MvPolynomial.X (1 : Fin 2) = (1 / 3 : ℝ) • qPoly 1 1 := by
      rw [qPoly_one_one, smul_smul]; norm_num
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases hi with rfl | rfl <;> rcases ha with rfl | rfl <;>
      · dsimp only [pVec, qVec, recA, recC, Matrix.of_apply]
        rw [Fin.sum_univ_three, Fin.sum_univ_one]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (1 : Fin 2) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide,
          show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, zero_smul, add_zero, zero_add]
        first
        | exact hX0sq
        | (rw [mul_add, hX0sq, hX01]; module)
        | (rw [mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0), hX01])
        | (rw [mul_add, mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0), hX01, hX1sq]; module)
  | 2 =>
    simp only [Nat.zero_lt_two, ↓reduceIte, Nat.reduceSub, pVec, qVec, recA, recC,
      Matrix.of_apply]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [Fin.isValue, ↓reduceIte, show (0 : ℕ) + 2 = 2 by rfl,
        show (1 : ℕ) + 2 = 3 by rfl]
      conv_lhs => rw [mul_X0_qPoly (2 - a.1) a.1]
      have hA_eq : (∑ b : Fin 4,
          (if b.1 = a.1 then βCoeff (2 - a.1) else 0) • qPoly (3 - b.1) b.1) =
          βCoeff (2 - a.1) • qPoly (2 - a.1 + 1) a.1 := by
        rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
        · simp [show 3 - a.1 = 2 - a.1 + 1 by omega]
        · intro b _ hba
          have hba' : b.1 ≠ a.1 := fun h ↦ hba (Fin.ext h)
          simp [hba']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hA_eq]
      fin_cases a <;>
        simp [Fin.sum_univ_two, qPoly_one_zero, qPoly_zero_one, smul_smul]
    · simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl]
      conv_lhs => rw [mul_X1_qPoly (2 - a.1) a.1]
      have hA_eq : (∑ b : Fin 4,
          (if b.1 = a.1 + 1 then βCoeff a.1 else 0) • qPoly (3 - b.1) b.1) =
          βCoeff a.1 • qPoly (2 - a.1) (a.1 + 1) := by
        rw [Finset.sum_eq_single ⟨a.1 + 1, by omega⟩]
        · simp [show 3 - (a.1 + 1) = 2 - a.1 by omega]
        · intro b _ hba
          have hba' : b.1 ≠ a.1 + 1 := fun h ↦ hba (Fin.ext h)
          simp [hba']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hA_eq]
      fin_cases a <;>
        simp [Fin.sum_univ_two, qPoly_one_zero, qPoly_zero_one, smul_smul]
  | m + 3 =>
    have hp_prev : ∀ b : Fin (m + 3 - 1 + 1), pVec (m + 3 - 1) b = qPoly (m + 2 - b.1) b.1 := by
      have h : ∀ (n : ℕ) (b : Fin (n + 1)), n = m + 2 → pVec n b = qPoly (m + 2 - b.1) b.1 := by
        rintro _ b rfl; rfl
      exact fun b ↦ h (m + 3 - 1) b (by omega)
    simp_rw [hp_prev]
    simp only [Nat.succ_pos, ↓reduceIte, pVec, qVec, recA, recC, Matrix.of_apply]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [↓reduceIte]
      conv_lhs => rw [mul_X0_qPoly (m + 1 + 2 - a.1) a.1]
      have hA_eq : (∑ b : Fin (m + 5),
          (if b.1 = a.1 then βCoeff (m + 1 + 2 - a.1) else 0) • qPoly (m + 2 + 2 - b.1) b.1) =
          βCoeff (m + 1 + 2 - a.1) • qPoly (m + 1 + 2 - a.1 + 1) a.1 := by
        rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
        · simp [show m + 2 + 2 - a.1 = m + 1 + 2 - a.1 + 1 by omega]
        · intro b _ hba
          have hba' : b.1 ≠ a.1 := fun h ↦ hba (Fin.ext h)
          simp [hba']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hC_eq : (∑ b : Fin (m + 3 - 1 + 1),
          (if a.1 < m + 3 ∧ b.1 = a.1 then βCoeff (m + 3 - a.1 - 1) else 0) •
            qPoly (m + 2 - b.1) b.1) =
          if 0 < m + 1 + 2 - a.1 then
            βCoeff (m + 1 + 2 - a.1 - 1) • qPoly (m + 1 + 2 - a.1 - 1) a.1
          else 0 := by
        by_cases ha : a.1 < m + 3
        · have hpos : 0 < m + 1 + 2 - a.1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
            Finset.sum_eq_single ⟨a.1, by omega⟩]
          · simp [ha, show m + 2 - a.1 = m + 1 + 2 - a.1 - 1 by omega,
              show m + 3 - a.1 - 1 = m + 1 + 2 - a.1 - 1 by omega]
          · intro b _ hba
            have hba' : b.1 ≠ a.1 := fun h ↦ hba (Fin.ext (by dsimp only; omega))
            simp [hba']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hpos : ¬ (0 < m + 1 + 2 - a.1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
          exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      rw [hA_eq, hC_eq]
    · simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      conv_lhs => rw [mul_X1_qPoly (m + 1 + 2 - a.1) a.1]
      have hA_eq : (∑ b : Fin (m + 5),
          (if b.1 = a.1 + 1 then βCoeff a.1 else 0) • qPoly (m + 2 + 2 - b.1) b.1) =
          βCoeff a.1 • qPoly (m + 1 + 2 - a.1) (a.1 + 1) := by
        rw [Finset.sum_eq_single ⟨a.1 + 1, by omega⟩]
        · simp [show m + 2 + 2 - (a.1 + 1) = m + 1 + 2 - a.1 by omega]
        · intro b _ hba
          have hba' : b.1 ≠ a.1 + 1 := fun h ↦ hba (Fin.ext h)
          simp [hba']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hC_eq : (∑ b : Fin (m + 3 - 1 + 1),
          (if 0 < a.1 ∧ b.1 + 1 = a.1 then βCoeff (a.1 - 1) else 0) •
            qPoly (m + 2 - b.1) b.1) =
          if 0 < a.1 then βCoeff (a.1 - 1) • qPoly (m + 1 + 2 - a.1) (a.1 - 1) else 0 := by
        by_cases ha : 0 < a.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
            Finset.sum_eq_single ⟨a.1 - 1, by have := a.isLt; omega⟩]
          · simp [ha, show a.1 - 1 + 1 = a.1 by omega, show m + 2 - (a.1 - 1) =
              m + 1 + 2 - a.1 by omega]
          · intro b _ hba
            have hba' : b.1 + 1 ≠ a.1 := fun h ↦ hba (Fin.ext (by dsimp only; omega))
            simp [hba']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
          exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      rw [hA_eq, hC_eq]

private lemma kowalskiHypothesis_pSeq : KowalskiHypothesis pSeq := by
  rw [kowalskiHypothesis_iff]
  let rDim : ℕ → ℕ := fun k ↦ k + 1
  let B : ∀ k : ℕ, Matrix (Fin 2 × Fin (rDim k)) (Fin (rDim k)) ℝ := fun _ ↦ 0
  let I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ := 1
  let L := l2IntegralFunctional hypercube2Measure
  let G : ∀ j : ℕ, Matrix (Fin (rDim j)) (Fin (rDim j)) ℝ :=
    fun j ↦ Matrix.of fun a b ↦ L (pVec j a * pVec j b)
  have hL1 : L 1 = 1 := by
    have h0 := l2IntegralFunctional_qPoly_mul 0 0 0 0
    simpa [qPoly_zero_zero, L] using h0
  have hG_posDef : ∀ j : ℕ, (G j).PosDef := fun j ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext a b; simp [G, mul_comm]
    · let P : MvPolynomial (Fin 2) ℝ := ∑ a : Fin (rDim j), v a • pVec j a
      have hP : P ≠ 0 := by
        intro h0
        have hp_eq : ∀ a : Fin (rDim j), pVec j a = pSeq (triIdx j a) := fun a ↦ by
          rw [pSeq, invTriIdx_triIdx]
        have hsum : ∑ a : Fin (rDim j), v a • pSeq (triIdx j a) = 0 := by
          simpa only [P, ← hp_eq] using h0
        have hinj : Function.Injective (fun a : Fin (rDim j) ↦ triIdx j a) := fun a₁ a₂ h ↦ by
          have := triIdx_injective (a₁ := ⟨j, a₁⟩) (a₂ := ⟨j, a₂⟩) h
          exact eq_of_heq (Sigma.ext_iff.mp this).2
        have hli := (Fintype.linearIndependent_iff.mp
          (linearIndependent_pSeq.comp (fun a : Fin (rDim j) ↦ triIdx j a) hinj)) v hsum
        exact hv (funext hli)
      have hquad : star v ⬝ᵥ (G j *ᵥ v) = L (P ^ 2) := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
        rw [sq]
        dsimp only [P]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, LinearMap.map_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hquad]
      exact l2IntegralFunctional_sq_pos hP
  have hblocks :
      ∀ (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin 2 × Fin (rDim k)) ℝ),
        (∀ k : ℕ, D k * recA k = 1) →
        ∀ j : ℕ, (kowalskiMomentBlock rDim recC D I₀ j).PosDef := by
    intro D hD
    have hblock_eq : ∀ j : ℕ, kowalskiMomentBlock rDim recC D I₀ j = G j := by
      intro j
      induction j with
      | zero =>
        ext a b
        have ha : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp a.2))
        have hb : b = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp b.2))
        subst ha hb
        simp [G, pVec, hL1, I₀]
      | succ m ih =>
        rw [kowalskiMomentBlock_succ, ih]
        ext a b
        have hp_succ : pVec (m + 1) a =
            (∑ x : Fin 2 × Fin (rDim m), D m a x • (MvPolynomial.X x.1 * pVec m x.2)) -
            (if 0 < m then
              ∑ x : Fin 2 × Fin (rDim m),
                D m a x • ∑ e : Fin (rDim (m - 1)), recC m x e • pVec (m - 1) e
            else 0) := by
          have hrhs : ∑ x : Fin 2 × Fin (rDim m), D m a x •
              ∑ c : Fin (rDim (m + 1)), recA m x c • pVec (m + 1) c = pVec (m + 1) a := by
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            have hDA : ∀ c : Fin (rDim (m + 1)),
                (∑ x : Fin 2 × Fin (rDim m), D m a x * recA m x c) =
                  (1 : Matrix (Fin (rDim (m + 1))) (Fin (rDim (m + 1))) ℝ) a c := fun c ↦ by
              simpa [Matrix.mul_apply] using congr_fun (congr_fun (hD m) a) c
            simp_rw [← Finset.sum_smul, hDA, Matrix.one_apply]; simp
          have hrec : ∀ x : Fin 2 × Fin (rDim m),
              ∑ c : Fin (rDim (m + 1)), recA m x c • pVec (m + 1) c =
                MvPolynomial.X x.1 * pVec m x.2 -
                  (if 0 < m then ∑ e : Fin (rDim (m - 1)), recC m x e • pVec (m - 1) e else 0) := by
            intro x
            have hr := pVec_recurrence m x.1 x.2
            simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hr
            exact eq_sub_iff_add_eq.mpr hr.symm
          conv_lhs => rw [← hrhs]
          simp_rw [hrec, smul_sub, Finset.sum_sub_distrib]
          split_ifs with hm <;> simp
        have hLHS : L (pVec (m + 1) a * pVec (m + 1) b) =
            ∑ x : Fin 2 × Fin (rDim m),
              D m a x * L (pVec m x.2 * (MvPolynomial.X x.1 * pVec (m + 1) b)) := by
          conv_lhs => rw [hp_succ]
          simp only [sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum,
            LinearMap.map_smul, smul_eq_mul]
          have hzero : L ((if 0 < m then ∑ x : Fin 2 × Fin (rDim m), D m a x •
              ∑ e : Fin (rDim (m - 1)), recC m x e • pVec (m - 1) e else 0) *
                pVec (m + 1) b) = 0 := by
            split_ifs with hm
            · simp only [Finset.sum_mul, smul_mul_assoc, map_sum, LinearMap.map_smul, smul_eq_mul]
              exact Finset.sum_eq_zero fun x _ ↦ by
                rw [Finset.sum_eq_zero fun e _ ↦ by
                  rw [l2IntegralFunctional_pVec_mul_eq_zero_of_ne (by omega) e b, mul_zero],
                    mul_zero]
            · simp
          rw [hzero, sub_zero]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 2; ring
        have hRHS : (D m * blockPerm (G m * ((recC (m + 1))ᵀ :
              Matrix (Fin (rDim m)) (Fin 2 × Fin (rDim (m + 1))) ℝ))) a b =
            ∑ x : Fin 2 × Fin (rDim m),
              D m a x * ∑ e : Fin (rDim m), recC (m +
                1) (x.1, b) e * L (pVec m x.2 * pVec m e) := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ ↦ congrArg (D m a x * ·) ?_
          rw [blockPerm_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [G, Matrix.of_apply, Matrix.transpose_apply]
          ring
        conv_rhs => dsimp only [G]; rw [Matrix.of_apply, hLHS]
        conv_lhs => rw [hRHS]
        refine Finset.sum_congr rfl fun x _ ↦ congrArg (D m a x * ·) ?_
        rw [pVec_recurrence (m + 1) x.1 b]
        simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Nat.succ_pos,
          ↓reduceIte, mul_add, Finset.mul_sum, mul_smul_comm, map_add,
          map_sum, LinearMap.map_smul, smul_eq_mul]
        have hA0 : ∑ e : Fin (rDim (m + 2)),
            recA (m + 1) (x.1, b) e * L (pVec m x.2 * pVec (m + 2) e) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            rw [l2IntegralFunctional_pVec_mul_eq_zero_of_ne (by omega) x.2 e, mul_zero]
        rw [hA0, zero_add]
        have hC_sum : ∀ (n : ℕ) (hn : n = m)
            (f : Fin (n + 1) → ℝ) (g : Fin (rDim m) → ℝ),
            (∀ e : Fin (n + 1), f e = g ⟨e.1, by dsimp only [rDim]; have := e.isLt; omega⟩) →
            (∑ e : Fin (rDim m), g e * L (pVec m x.2 * pVec m e)) =
              ∑ e : Fin (n + 1), f e * L (pVec m x.2 * pVec n e) := by
          rintro _ rfl f g hfg
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hfg e]
        exact hC_sum (m + 1 - 1) (Nat.add_sub_cancel m 1)
          (fun e ↦ recC (m + 1) (x.1, b) e) (fun e ↦ recC (m + 1) (x.1, b) e)
          (fun _ ↦ rfl)
    intro j
    rw [hblock_eq j]
    exact hG_posDef j
  have hI0_eq : I₀ = G 0 := by
    ext a b
    have ha : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp a.2))
    have hb : b = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp b.2))
    subst ha hb
    simp [I₀, G, pVec, hL1]
  refine ⟨rDim, pVec, triIdx, recA, B, recC, I₀,
    rfl, pSeq_zero, totalDegree_pVec,
    fun k a ↦ by rw [pSeq, invTriIdx_triIdx],
    triIdx_injective, triIdx_surjective,
    linearIndependent_pSeq, span_pSeq_eq_top,
    fun k ↦ by
      apply le_antisymm
      · exact (Matrix.rank_le_card_width (recA k)).trans (by simp [rDim])
      · have h1 : (1 : Matrix (Fin (rDim (k + 1))) (Fin (rDim (k + 1))) ℝ).rank ≤
            (recA k).rank := by
          rw [← recD0_mul_recA k]; exact Matrix.rank_mul_le_right (recD0 k) (recA k)
        simpa [rDim] using h1,
    pVec_recurrence,
    hI0_eq ▸ hG_posDef 0,
    hblocks⟩

private lemma pSeq_one_mul_two_eq :
    pSeq 1 * pSeq 2 =
      (1 / 3 : ℝ) • (pSeq 0 * pSeq 0) +
      (2 / (3 * Real.sqrt 5)) • (pSeq 0 * pSeq 3) +
      (1 / 3 : ℝ) • (pSeq 0 * pSeq 4) := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [pSeq_zero, pSeq_one, pSeq_two, pSeq_three, pSeq_four, qPoly_two_zero, qPoly_one_one]
  simp only [one_mul, smul_sub, smul_smul]
  rw [show (2 / (3 * Real.sqrt 5)) * (Real.sqrt 5 * (3 / 2)) = 1 by field_simp [hs5]]
  rw [show (2 / (3 * Real.sqrt 5)) * (Real.sqrt 5 * (1 / 2)) = 1 / 3 by field_simp [hs5]]
  rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num]
  simp only [one_smul]
  rw [mul_add, ← sq]
  abel

end CounterexampleHelpers

/-! ### 5. Main Counterexample Theorem (`Lemma 4.2` / `Theorem 4.3` for `d ≥ 2`) -/

section MainCounterexample

attribute [local instance] compactSpace_hypercubeSet
attribute [local instance] isFiniteMeasure_hypercube2Measure

/-- **Counterexample to Unconditional Scalar Orthogonality in `Lemma 4.2` / `Theorem 4.3` for
`d ≥ 2`**: on `(hypercubeSet 2, hypercube2Measure)`, `pSeq` satisfies the unweakened
`KowalskiHypothesis` and `qSeq` satisfies all `L²`-orthonormal expansion hypotheses of
`kowalski_riesz_density_L2`, yet `KowalskiBlockDiag hKow` fails and no density `ρ : Lp ℝ 2 μ`
with nonzero scalars `(m k)` can make `pSeq` scalar `ρ`-orthogonal. -/
theorem exists_dimTwo_kowalskiHypothesis_not_blockDiag_and_not_riesz_orth :
    ∃ (μ : Measure (hypercubeSet 2)) (_ : IsFiniteMeasure μ) (_ : μ.WeaklyRegular)
      (pSeq : ℕ → MvPolynomial (Fin 2) ℝ) (hKow : KowalskiHypothesis pSeq)
      (qSeq : ℕ → MvPolynomial (Fin 2) ℝ) (s : ℕ → Finset ℕ) (C_coeff : ℕ → ℕ → ℝ),
      Orthonormal ℝ (fun k ↦ polyToLp 2 μ (qSeq k)) ∧
      Submodule.span ℝ (Set.range qSeq) = ⊤ ∧
      (∀ k, 0 ∈ s k) ∧
      (∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j) ∧
      Summable (fun k ↦ (C_coeff k 0) ^ 2) ∧
      ¬ KowalskiBlockDiag hKow ∧
      ¬ ∃ (ρ : Lp ℝ 2 μ) (m : ℕ → ℝ),
          (∀ k : ℕ, m k ≠ 0) ∧
          ∀ i k : ℕ,
            ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq i * pSeq k)) x ∂μ =
              if i = k then m k else 0 := by
  let μ := hypercube2Measure
  let hKow := kowalskiHypothesis_pSeq
  let s : ℕ → Finset ℕ := fun k ↦ if k = 2 then {0, 1, 2} else insert 0 {k}
  let C_coeff : ℕ → ℕ → ℝ := fun k j ↦
    if k = 0 then (if j = 0 then 1 else 0)
    else if k = 1 then (if j = 1 then Real.sqrt 3 else 0)
    else if k = 2 then (if j = 1 then -Real.sqrt 3 else if j = 2 then Real.sqrt 3 else 0)
    else (if j = k then 1 else 0)
  have h0s : ∀ k, 0 ∈ s k := fun k ↦ by
    dsimp only [s]; split_ifs <;> simp
  have hq_exp : ∀ k, qSeq k = ∑ j ∈ s k, C_coeff k j • pSeq j := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [s, C_coeff, qSeq, invTriIdx, qVec, qPoly_zero_zero, pSeq_zero]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [s, C_coeff, qSeq, invTriIdx, qVec, qPoly_one_zero, pSeq_one]
      · rcases eq_or_ne k 2 with rfl | hk2
        · simp only [s, C_coeff, ↓reduceIte]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_smul,
            zero_add]
          change qPoly 0 1 = -Real.sqrt 3 • pSeq 1 + Real.sqrt 3 • pSeq 2
          rw [qPoly_zero_one, pSeq_one, pSeq_two]
          module
        · rw [← pSeq_eq_qSeq_of_three_le (by omega)]
          simp only [s, C_coeff, hk0, hk1, hk2, ↓reduceIte]
          rw [Finset.sum_insert (by simp [hk0.symm]), Finset.sum_singleton]
          simp [hk0.symm]
  have hsumm : Summable (fun k ↦ (C_coeff k 0) ^ 2) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;>
      simp [C_coeff, hk0, hk0.symm, hk1, hk2]
  have hnot_diag : ¬ KowalskiBlockDiag hKow := by
    intro hdiag
    rw [kowalskiBlockDiag_iff] at hdiag
    have hdeg12 : (pSeq 1).totalDegree = (pSeq 2).totalDegree := by
      change (pVec 1 ⟨0, by norm_num⟩).totalDegree = (pVec 1 ⟨1, by norm_num⟩).totalDegree
      rw [totalDegree_pVec, totalDegree_pVec]
    have h0 := hdiag 1 2 (by decide) hdeg12
    have hL := congrArg (kowalskiFunctional pSeq hKow) pSeq_one_mul_two_eq
    rw [h0, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, pSeq_zero, one_mul, one_mul, one_mul,
      kowalskiFunctional_pSeq_ne_zero hKow (by decide : (3 : ℕ) ≠ 0),
      kowalskiFunctional_pSeq_ne_zero hKow (by decide : (4 : ℕ) ≠ 0),
      mul_zero, mul_zero, add_zero, add_zero] at hL
    have hpos := kowalskiFunctional_one_pos hKow
    linarith
  have hnot_orth : ¬ ∃ (ρ : Lp ℝ 2 μ) (m : ℕ → ℝ),
      (∀ k : ℕ, m k ≠ 0) ∧
      ∀ i k : ℕ,
        ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq i * pSeq k)) x ∂μ =
          if i = k then m k else 0 := by
    rintro ⟨ρ, m, hm_ne, horth⟩
    have hLp_eq : polyToLp 2 μ (pSeq 1 * pSeq 2) =
        (1 / 3 : ℝ) • polyToLp 2 μ (pSeq 0 * pSeq 0) +
        (2 / (3 * Real.sqrt 5)) • polyToLp 2 μ (pSeq 0 * pSeq 3) +
        (1 / 3 : ℝ) • polyToLp 2 μ (pSeq 0 * pSeq 4) := by
      rw [pSeq_one_mul_two_eq, map_add, map_add, map_smul, map_smul, map_smul]
    have hint : ∀ P : MvPolynomial (Fin 2) ℝ,
        Integrable (fun x : hypercubeSet 2 ↦ ρ x * (polyToLp 2 μ P) x) μ := fun P ↦ by
      have h := (Lp.memLp ρ).integrable_mul (Lp.memLp (polyToLp 2 μ P))
      simpa only [Pi.mul_def] using h
    have h12 : ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq 1 * pSeq 2)) x ∂μ = 0 := by
      simpa using horth 1 2
    have h00 : ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq 0 * pSeq 0)) x ∂μ = m 0 := by
      simpa using horth 0 0
    have h03 : ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq 0 * pSeq 3)) x ∂μ = 0 := by
      simpa using horth 0 3
    have h04 : ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq 0 * pSeq 4)) x ∂μ = 0 := by
      simpa using horth 0 4
    have hae : (fun x : hypercubeSet 2 ↦ ρ x * (polyToLp 2 μ (pSeq 1 * pSeq 2)) x) =ᵐ[μ]
        fun x ↦ (1 / 3 : ℝ) * (ρ x * (polyToLp 2 μ (pSeq 0 * pSeq 0)) x) +
          (2 / (3 * Real.sqrt 5)) * (ρ x * (polyToLp 2 μ (pSeq 0 * pSeq 3)) x) +
          (1 / 3 : ℝ) * (ρ x * (polyToLp 2 μ (pSeq 0 * pSeq 4)) x) := by
      filter_upwards [Lp.coeFn_add ((1 / 3 : ℝ) • polyToLp 2 μ (pSeq 0 * pSeq 0) +
          (2 / (3 * Real.sqrt 5)) • polyToLp 2 μ (pSeq 0 * pSeq 3))
          ((1 / 3 : ℝ) • polyToLp 2 μ (pSeq 0 * pSeq 4)),
        Lp.coeFn_add ((1 / 3 : ℝ) • polyToLp 2 μ (pSeq 0 * pSeq 0))
          ((2 / (3 * Real.sqrt 5)) • polyToLp 2 μ (pSeq 0 * pSeq 3)),
        Lp.coeFn_smul (1 / 3 : ℝ) (polyToLp 2 μ (pSeq 0 * pSeq 0)),
        Lp.coeFn_smul (2 / (3 * Real.sqrt 5)) (polyToLp 2 μ (pSeq 0 * pSeq 3)),
        Lp.coeFn_smul (1 / 3 : ℝ) (polyToLp 2 μ (pSeq 0 * pSeq 4))] with x h1 h2 hs1 hs2 hs3
      rw [hLp_eq, h1, Pi.add_apply, h2, Pi.add_apply, hs1, hs2, hs3]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hcalc : ∫ x : hypercubeSet 2, ρ x * (polyToLp 2 μ (pSeq 1 * pSeq 2)) x ∂μ =
        (1 / 3 : ℝ) * m 0 := by
      rw [integral_congr_ae hae, integral_add, integral_add,
        integral_const_mul, integral_const_mul, integral_const_mul, h00, h03, h04]
      · ring
      · exact (hint _).const_mul _
      · exact (hint _).const_mul _
      · exact ((hint _).const_mul _).add ((hint _).const_mul _)
      · exact (hint _).const_mul _
    rw [h12] at hcalc
    exact hm_ne 0 (by linarith)
  exact ⟨μ, isFiniteMeasure_hypercube2Measure, inferInstance, pSeq, hKow, qSeq, s, C_coeff,
    orthonormal_qSeq, span_qSeq_eq_top, h0s, hq_exp, hsumm, hnot_diag, hnot_orth⟩

end MainCounterexample

end Papers.arxiv_2406_12264
