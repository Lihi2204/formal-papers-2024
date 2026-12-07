module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v2), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.GaussianRateDistortion

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Structure of the Dual Maximizer and Non-Vacuity for the Vector Compound RDF Counterexample

This module establishes the two-dimensional (`Fin 2`) Bures–Wasserstein dual maximizer
structure, eigenvalue bounds, interior witness, and standing-hypothesis non-vacuity for the
$S_0 = \mathrm{diag}(4, 1)$, $r = 1$, $D = 1$ counterexample in `arXiv:2405.06528v2`:

- `S0_posDef`, `S0_trace`, `integral_norm_sq_le_of_wassersteinEDist_le`: basic properties of
  $S_0 = \mathrm{diag}(4, 1)$ and second-moment bounds on the 2-Wasserstein ball.
- `buresWasserstein_diagonal_sq`, `eigenvalues_diagonal_fin2`,
  `gaussianRDF_fin2_eq_of_eigenvalues_gt_half`: diagonal Bures–Wasserstein and reverse-waterfilling
  rate-distortion formulas in dimension two.
- `rateDistortion_counterexample_nonvacuous`: standing-hypothesis, strict positivity, and
  finiteness witness for `dualCompoundRDF P₀ ε 1 1` and `primalCompoundRDF P₀ ε 1 1`.
- `maximizer_diagonal` and `maximizer_interior_witness`: diagonality of the dual maximizer $S^*$
  on the Bures–Wasserstein boundary and existence of an interior covariance witness $S'$ with
  strictly larger quadratic-form trace ratio.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### 0. Basic `Fin 2` Utilities, Moment Bounds, and Non-Vacuity -/

/-- The reference covariance matrix $S_0 = \mathrm{diag}(4, 1)$ is positive definite. -/
lemma S0_posDef : (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- The trace of $S_0 = \mathrm{diag}(4, 1)$ equals $5$. -/
lemma S0_trace : (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 5 := by
  simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

private lemma det_le_trace_sq_of_posSemidef_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : M.det ≤ M.trace ^ 2 := by
  have hsym : M 1 0 = M 0 1 := by
    simpa only [star_trivial] using (hM.isHermitian.apply 1 0).symm
  have h00 : 0 ≤ M 0 0 := hM.diag_nonneg
  have h11 : 0 ≤ M 1 1 := hM.diag_nonneg
  rw [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, hsym]
  nlinarith [sq_nonneg (M 0 1)]

private lemma wassersteinEDist_dirac_zero_memLp {ι : Type*} [Fintype ι]
    (P : Measure (V ι)) [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    TauCeti.wassersteinEDist 2 P (Measure.dirac 0) =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P)) := by
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 2 P 0]
  have hint : Integrable (fun x : V ι ↦ ‖x‖ ^ 2) P := hP.norm.integrable_sq
  have hsq : eLpNorm (fun x : V ι ↦ edist x 0) 2 P ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂P) := by
    rw [← ENNReal.toReal_ofNat 2,
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist_left.aemeasurable,
      ENNReal.toReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_zero_right, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
  calc eLpNorm (fun x : V ι ↦ edist x 0) 2 P
      = (eLpNorm (fun x : V ι ↦ edist x 0) 2 P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ = ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by rw [hsq]
    _ = ENNReal.ofReal (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
          ← Real.sqrt_eq_rpow]

private lemma wassersteinEDist_dirac_zero_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian (0 : V ι) S) (Measure.dirac 0) =
      ENNReal.ofReal (Real.sqrt S.trace) := by
  rw [wassersteinEDist_dirac_zero_memLp _ IsGaussian.memLp_two_id,
    integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq IsGaussian.memLp_two_id,
    covMatrix_multivariateGaussian 0 hS, integral_id_multivariateGaussian, norm_zero,
    zero_pow two_ne_zero, add_zero]

/-- Any $L^2$ probability measure in the unit 2-Wasserstein ball around $\mathcal{N}(0, S_0)$
satisfies $\mathbb{E}[\|X\|^2] \le (1 + \sqrt{5})^2 < 11$. -/
lemma integral_norm_sq_le_of_wassersteinEDist_le
    {P : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hW : TauCeti.wassersteinEDist 2 P (multivariateGaussian 0 (Matrix.diagonal ![4, 1])) ≤
      ENNReal.ofReal 1) :
    ∫ x, ‖x‖ ^ 2 ∂P ≤ (1 + Real.sqrt 5) ^ 2 ∧ ∫ x, ‖x‖ ^ 2 ∂P < 11 := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let P₀ : Measure (V (Fin 2)) := multivariateGaussian 0 S₀
  have htri := TauCeti.wassersteinEDist_triangle (p := 2) measurable_edist one_le_two
    P P₀ (Measure.dirac 0)
  have hP₀_d := wassersteinEDist_dirac_zero_gaussian S0_posDef.posSemidef
  rw [S0_trace] at hP₀_d
  have hP_d := wassersteinEDist_dirac_zero_memLp P hP
  have hle_enn : ENNReal.ofReal (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P)) ≤
      ENNReal.ofReal (1 + Real.sqrt 5) := by
    rw [← hP_d]
    calc TauCeti.wassersteinEDist 2 P (Measure.dirac 0)
        ≤ TauCeti.wassersteinEDist 2 P P₀ + TauCeti.wassersteinEDist 2 P₀ (Measure.dirac 0) :=
          htri
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (Real.sqrt 5) := add_le_add hW hP₀_d.le
      _ = ENNReal.ofReal (1 + Real.sqrt 5) :=
          (ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg 5)).symm
  have hsqrt_le : Real.sqrt (∫ x, ‖x‖ ^ 2 ∂P) ≤ 1 + Real.sqrt 5 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hint_sq : ∫ x, ‖x‖ ^ 2 ∂P ≤ (1 + Real.sqrt 5) ^ 2 := by
    rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hsqrt5_lt : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt_11 : (1 + Real.sqrt 5) ^ 2 < 11 := by
    have h1 : (1 + Real.sqrt 5) ^ 2 < (1 + 9 / 4 : ℝ) ^ 2 := by gcongr
    linarith [show (1 + 9 / 4 : ℝ) ^ 2 < 11 by norm_num]
  exact ⟨hint_sq, hint_sq.trans_lt hlt_11⟩

private lemma primalCompoundRDF_S0_ne_top {ε : ℝ} (hε : 0 < ε) :
    primalCompoundRDF (multivariateGaussian (0 : V (Fin 2)) (Matrix.diagonal ![4, 1]))
      ε 1 1 ≠ ⊤ := by
  let P₀ : Measure (V (Fin 2)) := multivariateGaussian 0 (Matrix.diagonal ![4, 1])
  let SZ : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
  have hSZ : SZ.PosDef := Matrix.PosDef.one.smul (by norm_num)
  let κ := additiveChannelKernel (1 : Matrix (Fin 2) (Fin 2) ℝ) (multivariateGaussian 0 SZ)
  let C : ℝ := 2⁻¹ * Real.log (13 ^ 2 / SZ.det)
  have hprimal_le : primalCompoundRDF P₀ ε 1 1 ≤ ENNReal.ofReal C := by
    refine le_trans (sInf_le ⟨κ, inferInstance, ?_, rfl⟩) ?_
    · intro P_X hPX hmem hW
      have hX : MemLp id 2 P_X := memLp_two_of_memLp_two_add hε.le hmem
      have hshift := additiveChannelKernel_shifted_distortion_and_info hX
        (1 : Matrix (Fin 2) (Fin 2) ℝ) hSZ.posSemidef
      dsimp only at hshift
      simp only [sub_self, map_zero, LinearMap.zero_apply, Matrix.zero_mul, zero_add] at hshift
      obtain ⟨hint, hdist, _⟩ := hshift
      exact ⟨hint, by rw [hdist]; simp [SZ]⟩
    · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun hmem hW ↦ ?_
      have hX : MemLp id 2 P_X := memLp_two_of_memLp_two_add hε.le hmem
      have hSX : (TauCeti.covMatrix P_X).PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
      have hmi := additiveChannelMutualInfo_le_multivariateGaussian
        (1 : Matrix (Fin 2) (Fin 2) ℝ) hX hSZ
      rw [additiveChannelMutualInfo_multivariateGaussian 1 0 hSX hSZ] at hmi
      change channelMutualInfo P_X κ ≤ _
      refine hmi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have hM : (1 * TauCeti.covMatrix P_X * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + SZ).PosSemidef :=
        (posDef_mul_posSemidef_mul_transpose_add 1 hSX hSZ).posSemidef
      have htr_X : (TauCeti.covMatrix P_X).trace < 11 :=
        (trace_covMatrix_le_integral_norm_sq hX).trans_lt
          (integral_norm_sq_le_of_wassersteinEDist_le hX hW).2
      have htr_M :
          (1 * TauCeti.covMatrix P_X * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + SZ).trace ≤ 13 := by
        simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_add, SZ,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
        linarith
      have hdet_M :
          (1 * TauCeti.covMatrix P_X * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + SZ).det ≤ 13 ^ 2 :=
        (det_le_trace_sq_of_posSemidef_fin2 hM).trans (pow_le_pow_left₀ hM.trace_nonneg htr_M 2)
      exact Real.log_le_log
        (div_pos (posDef_mul_posSemidef_mul_transpose_add 1 hSX hSZ).det_pos hSZ.det_pos)
        (div_le_div_of_nonneg_right hdet_M hSZ.det_pos.le)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprimal_le

private lemma cfc_sqrt_diagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    CFC.sqrt (Matrix.diagonal fun i ↦ a i ^ 2) = Matrix.diagonal a := by
  have hsq : Matrix.diagonal (fun i ↦ a i ^ 2) = Matrix.diagonal a * Matrix.diagonal a := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  rw [hsq, CFC.sqrt_mul_self (Matrix.diagonal a) (Matrix.PosSemidef.diagonal ha).nonneg]

/-- The Bures–Wasserstein distance between diagonal positive semidefinite matrices
$\mathrm{diag}(a_i^2)$ and $\mathrm{diag}(b_i^2)$ equals the $\ell_2$ distance between
$a$ and $b$. -/
lemma buresWasserstein_diagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    buresWasserstein (Matrix.diagonal fun i ↦ a i ^ 2) (Matrix.diagonal fun i ↦ b i ^ 2) =
      Real.sqrt (∑ i : ι, (a i - b i) ^ 2) := by
  have hprod :
      CFC.sqrt (Matrix.diagonal fun i ↦ a i ^ 2) * (Matrix.diagonal fun i ↦ b i ^ 2) *
        CFC.sqrt (Matrix.diagonal fun i ↦ a i ^ 2) =
      Matrix.diagonal fun i ↦ (a i * b i) ^ 2 := by
    rw [cfc_sqrt_diagonal_sq ha, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  rw [buresWasserstein_eq_sqrt_trace, hprod,
    cfc_sqrt_diagonal_sq (fun i ↦ mul_nonneg (ha i) (hb i)),
    Matrix.trace_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
  congr 1
  calc ∑ i : ι, a i ^ 2 + ∑ i : ι, b i ^ 2 - 2 * ∑ i : ι, a i * b i
      = ∑ i : ι, (a i ^ 2 + b i ^ 2 - 2 * (a i * b i)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ i : ι, (a i - b i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring

/-- The eigenvalues of a $2 \times 2$ diagonal positive semidefinite matrix $\mathrm{diag}(a, b)$
are $\{a, b\}$ in some order. -/
lemma eigenvalues_diagonal_fin2 {a b : ℝ}
    (hS : (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    let ev := hS.isHermitian.eigenvalues
    (ev 0 = a ∧ ev 1 = b) ∨ (ev 0 = b ∧ ev 1 = a) := by
  intro ev
  have htr : ev 0 + ev 1 = a + b := by
    have h := hS.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h.symm
  have hdet : ev 0 * ev 1 = a * b := by
    have h := hS.isHermitian.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h.symm
  have hroot : (ev 0 - a) * (ev 0 - b) = 0 := by
    calc (ev 0 - a) * (ev 0 - b) = ev 0 ^ 2 - (a + b) * ev 0 + a * b := by ring
      _ = ev 0 ^ 2 - (ev 0 + ev 1) * ev 0 + ev 0 * ev 1 := by rw [htr, hdet]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hroot with h0 | h0
  · left; exact ⟨sub_eq_zero.mp h0, by linarith⟩
  · right; exact ⟨sub_eq_zero.mp h0, by linarith⟩

/-- When both eigenvalues of a $2 \times 2$ positive semidefinite matrix $S$ exceed $1/2$, its
Gaussian rate-distortion function at distortion $D = 1$ equals $\frac{1}{2}\log(4 \det S)$. -/
lemma gaussianRDF_fin2_eq_of_eigenvalues_gt_half {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h0 : 2⁻¹ < hS.isHermitian.eigenvalues 0)
    (h1 : 2⁻¹ < hS.isHermitian.eigenvalues 1) :
    gaussianRDF S 1 = ENNReal.ofReal (2⁻¹ * Real.log (4 * S.det)) := by
  let ev := hS.isHermitian.eigenvalues
  have htr_sum : ev 0 + ev 1 = S.trace := by
    simpa [ev, Fin.sum_univ_two] using hS.isHermitian.trace_eq_sum_eigenvalues.symm
  have hdet_prod : ev 0 * ev 1 = S.det := by
    simpa [ev, Fin.prod_univ_two] using hS.isHermitian.det_eq_prod_eigenvalues.symm
  obtain ⟨θ, _, hθ_sum, hR_eq⟩ := gaussianRDF_eq_reverseWaterfilling hS zero_lt_one (by linarith)
  rw [Fin.sum_univ_two] at hθ_sum hR_eq
  have hθ_eq : θ = 2⁻¹ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [min_le_right (ev 0) θ, min_le_right (ev 1) θ]
    · linarith [lt_min h0 hgt, lt_min h1 hgt]
  rw [hR_eq, hθ_eq,
    max_eq_right (Real.log_pos ((one_lt_div (by norm_num)).mpr h0)).le,
    max_eq_right (Real.log_pos ((one_lt_div (by norm_num)).mpr h1)).le]
  have hev0 : 0 < ev 0 := (by norm_num : (0 : ℝ) < 2⁻¹).trans h0
  have hev1 : 0 < ev 1 := (by norm_num : (0 : ℝ) < 2⁻¹).trans h1
  have hlog : Real.log (ev 0 / 2⁻¹) + Real.log (ev 1 / 2⁻¹) = Real.log (4 * S.det) := by
    rw [← Real.log_mul (div_pos hev0 (by norm_num)).ne' (div_pos hev1 (by norm_num)).ne']
    congr 1; rw [← hdet_prod]; ring
  rw [← mul_add, hlog]

private lemma gaussianRDF_fin2_lt_log81_of_eigenvalue_le_half {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (htr : S.trace < 11)
    (hmin : hS.isHermitian.eigenvalues 0 ≤ 2⁻¹ ∨ hS.isHermitian.eigenvalues 1 ≤ 2⁻¹) :
    gaussianRDF S 1 < ENNReal.ofReal (2⁻¹ * Real.log 81) := by
  have hlog81_pos : 0 < 2⁻¹ * Real.log 81 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  by_cases htr1 : S.trace ≤ 1
  · let SZ : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
    have hSZ : SZ.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have htr_feas :
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1) * S * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1)ᵀ +
          SZ).trace ≤ 1 := by simp [SZ]
    have hle := gaussianRDF_le (1 : Matrix (Fin 2) (Fin 2) ℝ) hSZ htr_feas
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hle
    have hM_psd : (S + SZ).PosSemidef := hS.add hSZ.posSemidef
    have hM_pd : (S + SZ).PosDef := by
      simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
        posDef_mul_posSemidef_mul_transpose_add (1 : Matrix (Fin 2) (Fin 2) ℝ) hS hSZ
    have htr_M : (S + SZ).trace ≤ 2 := by
      simp only [Matrix.trace_add, SZ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_ofNat, smul_eq_mul]; linarith
    have hdet_M : (S + SZ).det ≤ 1 := by
      have hsym : (S + SZ) 1 0 = (S + SZ) 0 1 := by
        simpa only [star_trivial] using (hM_psd.isHermitian.apply 1 0).symm
      rw [Matrix.det_fin_two, hsym]; rw [Matrix.trace, Fin.sum_univ_two] at htr_M
      simp only [Matrix.diag_apply] at htr_M
      nlinarith [hM_psd.diag_nonneg (i := 0), hM_psd.diag_nonneg (i := 1),
        sq_nonneg ((S + SZ) 0 1), sq_nonneg ((S + SZ) 0 0 - (S + SZ) 1 1)]
    have hdet_SZ : SZ.det = 4⁻¹ := by
      simp only [SZ, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]; norm_num
    have hdiv_lt : (S + SZ).det / SZ.det < 81 := by
      rw [hdet_SZ]
      calc (S + SZ).det / (4⁻¹ : ℝ) = 4 * (S + SZ).det := by ring
        _ ≤ 4 * 1 := by linarith
        _ < 81 := by norm_num
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hlog81_pos).mpr
      (mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hM_pd.det_pos hSZ.det_pos) hdiv_lt)
        (by norm_num)))
  · let ev := hS.isHermitian.eigenvalues
    have hev : ∀ i, 0 ≤ ev i := hS.eigenvalues_nonneg
    have htr_sum : ev 0 + ev 1 = S.trace := by
      simpa [ev, Fin.sum_univ_two] using hS.isHermitian.trace_eq_sum_eigenvalues.symm
    obtain ⟨θ, hθ_pos, hθ_sum, hR_eq⟩ :=
      gaussianRDF_eq_reverseWaterfilling hS zero_lt_one (not_le.mp htr1)
    rw [Fin.sum_univ_two] at hθ_sum hR_eq
    have hbound_pair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ 2⁻¹ → u + v < 11 →
        min u θ + min v θ = 1 →
        2⁻¹ * max 0 (Real.log (u / θ)) + 2⁻¹ * max 0 (Real.log (v / θ)) <
          2⁻¹ * Real.log 81 := by
      intro u v hu hv hu_le huv_lt hsum
      have hθ_ge : 2⁻¹ ≤ θ := by
        by_contra hθ_lt; linarith [not_le.mp hθ_lt, min_le_right u θ, min_le_right v θ]
      have hlog_u : Real.log (u / θ) ≤ 0 :=
        Real.log_nonpos (div_nonneg hu hθ_pos.le) ((div_le_one hθ_pos).mpr (hu_le.trans hθ_ge))
      rw [max_eq_left hlog_u, mul_zero, zero_add]
      have hv_lt22 : v / θ < 22 := by
        calc v / θ ≤ v / 2⁻¹ := div_le_div_of_nonneg_left hv (by norm_num) hθ_ge
          _ = 2 * v := by ring
          _ < 22 := by linarith
      have hmax_lt : max 0 (Real.log (v / θ)) < Real.log 81 := by
        refine max_lt (Real.log_pos (by norm_num)) ?_
        rcases eq_or_lt_of_le hv with rfl | hv_pos
        · simp only [zero_div, Real.log_zero]; exact Real.log_pos (by norm_num)
        · exact Real.log_lt_log (div_pos hv_pos hθ_pos) (hv_lt22.trans (by norm_num))
      linarith
    rw [hR_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff hlog81_pos).mpr ?_
    rcases hmin with h0 | h1
    · exact hbound_pair (ev 0) (ev 1) (hev 0) (hev 1) h0 (by linarith) hθ_sum
    · rw [add_comm]; exact hbound_pair (ev 1) (ev 0) (hev 1) (hev 0) h1 (by linarith) (by linarith)

private lemma dualCompoundRDF_S0_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (2⁻¹ * Real.log 81) ≤
      dualCompoundRDF (multivariateGaussian (0 : V (Fin 2)) (Matrix.diagonal ![4, 1])) ε 1 1 := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let S_test : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(5 / 2 : ℝ) ^ 2, (9 / 5 : ℝ) ^ 2]
  have hS_test : S_test.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hbw : buresWasserstein S_test S₀ ≤ 1 := by
    have hS0_sq : S₀ = Matrix.diagonal fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℝ) i ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₀]; norm_num
    have hSt_sq :
        S_test = Matrix.diagonal fun i : Fin 2 ↦ (![5 / 2, 9 / 5] : Fin 2 → ℝ) i ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_test]
    rw [hSt_sq, hS0_sq, buresWasserstein_diagonal_sq (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((5 / 2 : ℝ) - 2) ^ 2 + ((9 / 5 : ℝ) - 1) ^ 2 = 89 / 100 by norm_num,
      Real.sqrt_le_one]
    norm_num
  have hval : gaussianRDF S_test 1 = ENNReal.ofReal (2⁻¹ * Real.log 81) := by
    have hev := eigenvalues_diagonal_fin2 hS_test
    dsimp only at hev
    have h0 : 2⁻¹ < hS_test.isHermitian.eigenvalues 0 := by
      rcases hev with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
    have h1 : 2⁻¹ < hS_test.isHermitian.eigenvalues 1 := by
      rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
    rw [gaussianRDF_fin2_eq_of_eigenvalues_gt_half hS_test h0 h1]
    congr 2; simp [S_test, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  rw [dualCompoundRDF_multivariateGaussian_eq S0_posDef.posSemidef hε zero_le_one zero_lt_one,
    ← hval]
  exact le_iSup₂_of_le S_test hS_test (le_iSup_of_le hbw le_rfl)

/-- **Standing-hypothesis and finiteness witness**: for $S_0 = \mathrm{diag}(4, 1)$,
$P_0 = \mathcal{N}(0, S_0)$, $r = 1$, $D = 1$, and any $\varepsilon > 0$, all standing assumptions
hold, `dualCompoundRDF P₀ ε 1 1` is strictly positive, and both `dualCompoundRDF P₀ ε 1 1` and
`primalCompoundRDF P₀ ε 1 1` are finite. -/
theorem rateDistortion_counterexample_nonvacuous {ε : ℝ} (hε : 0 < ε) :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    S₀.PosDef ∧ IsProbabilityMeasure P₀ ∧ MemLp id (ENNReal.ofReal (2 + ε)) P₀ ∧
      (0 : ℝ) < 1 ∧ dualCompoundRDF P₀ ε 1 1 ≠ ⊤ ∧ primalCompoundRDF P₀ ε 1 1 ≠ ⊤ ∧
      0 < dualCompoundRDF P₀ ε 1 1 := by
  dsimp only
  have hprimal := primalCompoundRDF_S0_ne_top hε
  have hpos : 0 < dualCompoundRDF (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (Matrix.diagonal ![4, 1])) ε 1 1 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).trans_le
      (dualCompoundRDF_S0_lower_bound hε)
  exact ⟨S0_posDef, inferInstance, IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top, zero_lt_one,
    ne_top_of_le_ne_top hprimal (dualCompoundRDF_le_primalCompoundRDF _ ε 1 1), hprimal, hpos⟩

/-! ### 1. Structure of the Dual Maximizer $S^*$ and Interior Witness $S'$ -/

private lemma wassersteinEDist_map_orthogonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ ν : Measure (V ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    TauCeti.wassersteinEDist 2 (μ.map U.toEuclideanLin) (ν.map U.toEuclideanLin) ≤
      TauCeti.wassersteinEDist 2 μ ν := by
  let φ : V ι → V ι := U.toEuclideanLin
  have hφ_meas : Measurable φ := by fun_prop
  have hnorm : ∀ x y : V ι, edist (φ x) (φ y) = edist x y := fun x y ↦ by
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub]
    have hadj : Uᵀ.toEuclideanLin = LinearMap.adjoint U.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial U,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hsq : ‖φ (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← LinearMap.adjoint_inner_left, ← hadj]
      simp only [φ, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU,
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hnorm_eq : ‖φ (x - y)‖ = ‖x - y‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (φ (x - y))), ← Real.sqrt_sq (norm_nonneg (x - y)), hsq]
    rw [← ofReal_norm, ← ofReal_norm, hnorm_eq]
  obtain ⟨γ, hγ, hγ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2)
    two_ne_zero ENNReal.ofNat_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hγ' : TauCeti.IsCoupling (γ.map (Prod.map φ φ)) (μ.map φ) (ν.map φ) := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst (hφ_meas.prodMap hφ_meas),
        show Prod.fst ∘ Prod.map φ φ = φ ∘ Prod.fst from rfl,
        ← Measure.map_map hφ_meas measurable_fst, ← Measure.fst, hγ.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd (hφ_meas.prodMap hφ_meas),
        show Prod.snd ∘ Prod.map φ φ = φ ∘ Prod.snd from rfl,
        ← Measure.map_map hφ_meas measurable_snd, ← Measure.snd, hγ.snd_eq]
  have heLp : eLpNorm (fun z : V ι × V ι ↦ edist z.1 z.2) 2 (γ.map (Prod.map φ φ)) =
      eLpNorm (fun z : V ι × V ι ↦ edist z.1 z.2) 2 γ := by
    rw [← ENNReal.rpow_one (eLpNorm _ 2 _), ← ENNReal.rpow_one (eLpNorm _ 2 γ),
      show (1 : ℝ) = (2 : ℝ) * 2⁻¹ by norm_num, ENNReal.rpow_mul, ENNReal.rpow_mul,
      ← ENNReal.toReal_ofNat 2,
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable,
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable,
      ENNReal.toReal_ofNat,
      lintegral_map' (measurable_edist.pow_const _).aemeasurable
        (hφ_meas.prodMap hφ_meas).aemeasurable]
    congr 1; exact lintegral_congr fun z ↦ by simp [hnorm z.1 z.2]
  exact (TauCeti.wassersteinEDist_le hγ' 2).trans_eq (heLp.trans hγ_eq)

private lemma buresWasserstein_orthogonal_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ U : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hU₁ : U * Uᵀ = 1) (hU₂ : Uᵀ * U = 1) :
    buresWasserstein (U * S₁ * Uᵀ) (U * S₂ * Uᵀ) = buresWasserstein S₁ S₂ := by
  have hUS₁ : (U * S₁ * Uᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₁.mul_mul_conjTranspose_same U
  have hUS₂ : (U * S₂ * Uᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₂.mul_mul_conjTranspose_same U
  have hmap {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
      (multivariateGaussian (0 : V ι) S).map U.toEuclideanLin =
        multivariateGaussian 0 (U * S * Uᵀ) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι) hS U 0
  have hback {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
      (multivariateGaussian (0 : V ι) (U * S * Uᵀ)).map Uᵀ.toEuclideanLin =
        multivariateGaussian 0 S := by
    have hUS : (U * S * Uᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same U
    have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι) hUS Uᵀ 0
    simp only [map_zero, add_zero, Matrix.transpose_transpose] at h
    have hcov : Uᵀ * (U * S * Uᵀ) * U = S := by
      calc Uᵀ * (U * S * Uᵀ) * U = (Uᵀ * U) * S * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = S := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
    rwa [hcov] at h
  have hW₁ : TauCeti.wassersteinEDist 2 (multivariateGaussian (0 : V ι) (U * S₁ * Uᵀ))
      (multivariateGaussian 0 (U * S₂ * Uᵀ)) ≤
      TauCeti.wassersteinEDist 2 (multivariateGaussian (0 : V ι) S₁)
        (multivariateGaussian 0 S₂) := by
    rw [← hmap hS₁, ← hmap hS₂]; exact wassersteinEDist_map_orthogonal_le _ _ hU₂
  have hW₂ : TauCeti.wassersteinEDist 2 (multivariateGaussian (0 : V ι) S₁)
      (multivariateGaussian 0 S₂) ≤
      TauCeti.wassersteinEDist 2 (multivariateGaussian (0 : V ι) (U * S₁ * Uᵀ))
        (multivariateGaussian 0 (U * S₂ * Uᵀ)) := by
    rw [← hback hS₁, ← hback hS₂]
    exact wassersteinEDist_map_orthogonal_le _ _
      (by simpa only [Matrix.transpose_transpose] using hU₁)
  have hW_eq := le_antisymm hW₁ hW₂
  rw [wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein hUS₁ hUS₂,
    wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein hS₁ hS₂] at hW_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (buresWasserstein_nonneg _ _)
    (buresWasserstein_nonneg _ _)).mp hW_eq

private lemma posDef_sub_half_of_eigenvalues_gt_half {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h0 : 2⁻¹ < hS.isHermitian.eigenvalues 0)
    (h1 : 2⁻¹ < hS.isHermitian.eigenvalues 1) :
    (S - (2⁻¹ : ℝ) • 1).PosDef := by
  let u := hS.isHermitian.eigenvectorUnitary
  let ev := hS.isHermitian.eigenvalues
  let U : Matrix (Fin 2) (Fin 2) ℝ := u
  have hU₁ : U * Uᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      u.2.2
  have hS_eq : S = U * Matrix.diagonal ev * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian.spectral_theorem
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ ev i - 2⁻¹
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have hsub_eq : S - (2⁻¹ : ℝ) • 1 = U * D * Uᵀ := by
    rw [hS_eq]
    calc U * Matrix.diagonal ev * Uᵀ - (2⁻¹ : ℝ) • 1
        = U * Matrix.diagonal ev * Uᵀ - U * ((2⁻¹ : ℝ) • 1) * Uᵀ := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU₁]
      _ = U * (Matrix.diagonal ev - (2⁻¹ : ℝ) • 1) * Uᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * D * Uᵀ := by congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  rw [hsub_eq]
  have hdetU : U.det ≠ 0 := fun h0_det ↦ by
    have h1_det : (U * Uᵀ).det = 0 := by rw [Matrix.det_mul, h0_det, zero_mul]
    rw [hU₁, Matrix.det_one] at h1_det; exact one_ne_zero h1_det
  have hpsd : (U * D * Uᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.posSemidef.mul_mul_conjTranspose_same U
  have hdet_pos : 0 < (U * D * Uᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show U.det * D.det * U.det = D.det * (U.det * U.det) by ring]
    exact mul_pos hD.det_pos (mul_self_pos.mpr hdetU)
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_pos.ne'

private lemma maximizer_has_eigenvalues_gt_half {ε : ℝ} (hε : 0 < ε) :
    ∃ (Sstar : Matrix (Fin 2) (Fin 2) ℝ) (hSstar : Sstar.PosSemidef),
      buresWasserstein Sstar (Matrix.diagonal ![4, 1]) ≤ 1 ∧
      dualCompoundRDF (multivariateGaussian (0 : V (Fin 2)) (Matrix.diagonal ![4, 1])) ε 1 1 =
        gaussianRDF Sstar 1 ∧
      2⁻¹ < hSstar.isHermitian.eigenvalues 0 ∧ 2⁻¹ < hSstar.isHermitian.eigenvalues 1 ∧
      ENNReal.ofReal (2⁻¹ * Real.log 81) ≤ gaussianRDF Sstar 1 ∧
      gaussianRDF Sstar 1 = ENNReal.ofReal (2⁻¹ * Real.log (4 * Sstar.det)) := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let P₀ : Measure (V (Fin 2)) := multivariateGaussian 0 S₀
  obtain ⟨Sstar, hSstar, hbw_star, hR_star⟩ :=
    exists_gaussian_attains_dualCompoundRDF S0_posDef.posSemidef hε zero_le_one zero_lt_one
  have hR_gauss : dualCompoundRDF P₀ ε 1 1 = gaussianRDF Sstar 1 := by
    rwa [sourceRDF_multivariateGaussian_eq_gaussianRDF hSstar zero_lt_one] at hR_star
  have hW_star := gaussian_mem_wassersteinBall_of_buresWasserstein_le hSstar S0_posDef.posSemidef
    hbw_star
  have htr_lt : Sstar.trace < 11 := by
    have hmom := (integral_norm_sq_le_of_wassersteinEDist_le IsGaussian.memLp_two_id hW_star).2
    rwa [integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq IsGaussian.memLp_two_id,
      covMatrix_multivariateGaussian 0 hSstar, integral_id_multivariateGaussian, norm_zero,
      zero_pow two_ne_zero, add_zero] at hmom
  have hlb := (dualCompoundRDF_S0_lower_bound hε).trans_eq hR_gauss
  have hev0_gt : 2⁻¹ < hSstar.isHermitian.eigenvalues 0 := by
    by_contra hle; exact (gaussianRDF_fin2_lt_log81_of_eigenvalue_le_half hSstar htr_lt
      (Or.inl (not_lt.mp hle))).not_ge hlb
  have hev1_gt : 2⁻¹ < hSstar.isHermitian.eigenvalues 1 := by
    by_contra hle; exact (gaussianRDF_fin2_lt_log81_of_eigenvalue_le_half hSstar htr_lt
      (Or.inr (not_lt.mp hle))).not_ge hlb
  exact ⟨Sstar, hSstar, hbw_star, hR_gauss, hev0_gt, hev1_gt, hlb,
    gaussianRDF_fin2_eq_of_eigenvalues_gt_half hSstar hev0_gt hev1_gt⟩

private lemma buresWasserstein_diag_fin2_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbw : (a - 2) ^ 2 + (b - 1) ^ 2 ≤ 1) :
    buresWasserstein (Matrix.diagonal ![a ^ 2, b ^ 2]) (Matrix.diagonal ![4, 1]) ≤ 1 := by
  have hS0_sq : (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℝ) i ^ 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hS_sq : (Matrix.diagonal ![a ^ 2, b ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℝ) i ^ 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hS_sq, hS0_sq, buresWasserstein_diagonal_sq (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> norm_num), Fin.sum_univ_two, Real.sqrt_le_one]
  simpa using hbw

private lemma gaussianRDF_diagonal_le_dual {ε aStar bStar : ℝ} (hε : 0 < ε)
    (ha : 0 < aStar) (hb : 0 < bStar)
    (hmax_val : dualCompoundRDF (multivariateGaussian (0 : V (Fin 2)) (Matrix.diagonal ![4, 1]))
      ε 1 1 = ENNReal.ofReal (2⁻¹ * Real.log (4 * (aStar * bStar) ^ 2)))
    (hpos_log : 0 < 2⁻¹ * Real.log (4 * (aStar * bStar) ^ 2))
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha2 : 2⁻¹ < a ^ 2) (hb2 : 2⁻¹ < b ^ 2)
    (hbw : (a - 2) ^ 2 + (b - 1) ^ 2 ≤ 1) : a * b ≤ aStar * bStar := by
  let S_new : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a ^ 2, b ^ 2]
  have hS_new : S_new.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity
  have hev_new := eigenvalues_diagonal_fin2 hS_new
  dsimp only at hev_new
  have hbw_new := buresWasserstein_diag_fin2_le_one ha0 hb0 hbw
  have hle_R : gaussianRDF S_new 1 ≤
      ENNReal.ofReal (2⁻¹ * Real.log (4 * (aStar * bStar) ^ 2)) := by
    rw [← hmax_val, dualCompoundRDF_multivariateGaussian_eq S0_posDef.posSemidef hε
      zero_le_one zero_lt_one]
    exact le_iSup₂_of_le S_new hS_new (le_iSup_of_le hbw_new le_rfl)
  rw [gaussianRDF_fin2_eq_of_eigenvalues_gt_half hS_new
      (by rcases hev_new with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption)
      (by rcases hev_new with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption),
    ENNReal.ofReal_le_ofReal_iff hpos_log.le] at hle_R
  have hdet_new : S_new.det = (a * b) ^ 2 := by
    simp [S_new, Matrix.det_diagonal, Fin.prod_univ_two]; ring
  have h4_le : 4 * S_new.det ≤ 4 * (aStar * bStar) ^ 2 :=
    (Real.log_le_log_iff (by rw [hdet_new]; nlinarith [ha2, hb2])
      (by positivity)).mp (by linarith)
  rw [hdet_new] at h4_le
  nlinarith [mul_nonneg ha0 hb0, mul_pos ha hb]

/-- The dual maximizer on the unit Bures–Wasserstein ball around $S_0 = \mathrm{diag}(4, 1)$ is
achieved by a diagonal covariance matrix $\mathrm{diag}((a^*)^2, (b^*)^2)$ whose entries exceed
$1/2$ and maximize $a b$ over the corresponding Bures–Wasserstein disk. -/
lemma maximizer_diagonal {ε : ℝ} (hε : 0 < ε) :
    ∃ aStar bStar : ℝ, 0 < aStar ∧ 0 < bStar ∧ 2⁻¹ < aStar ^ 2 ∧ 2⁻¹ < bStar ^ 2 ∧
      (aStar - 2) ^ 2 + (bStar - 1) ^ 2 ≤ 1 ∧ 81 ≤ 4 * (aStar * bStar) ^ 2 ∧
      dualCompoundRDF (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (Matrix.diagonal ![4, 1])) ε 1 1 =
        ENNReal.ofReal (2⁻¹ * Real.log (4 * (Matrix.diagonal ![aStar ^ 2, bStar ^ 2]).det)) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2⁻¹ < a ^ 2 → 2⁻¹ < b ^ 2 →
        (a - 2) ^ 2 + (b - 1) ^ 2 ≤ 1 → a * b ≤ aStar * bStar) := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let P₀ : Measure (V (Fin 2)) := multivariateGaussian 0 S₀
  obtain ⟨Sstar, hSstar, hbw_star, hR_gauss, hev0_gt, hev1_gt, hlb, hSstar_eq_val⟩ :=
    maximizer_has_eigenvalues_gt_half hε
  have hsub_pd : (Sstar - (2⁻¹ : ℝ) • 1).PosDef :=
    posDef_sub_half_of_eigenvalues_gt_half hSstar hev0_gt hev1_gt
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hJt : Jᵀ = J := Matrix.diagonal_transpose _
  have hJJ : J * J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJS₀ : J * S₀ * Jᵀ = S₀ := by
    rw [hJt]; ext i j; fin_cases i <;> fin_cases j <;> simp [J, S₀]
  have hbw_J : buresWasserstein (J * Sstar * Jᵀ) S₀ ≤ 1 := by
    rw [← hJS₀, buresWasserstein_orthogonal_conj hSstar S0_posDef.posSemidef
      (by rw [hJt, hJJ]) (by rw [hJt, hJJ])]
    exact hbw_star
  have hJ_psd : (J * Sstar * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSstar.mul_mul_conjTranspose_same J
  let Stilde : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • Sstar + (2⁻¹ : ℝ) • (J * Sstar * Jᵀ)
  have hStilde_ball := (convex_buresWasserstein_ball S0_posDef.posSemidef 1)
    ⟨hSstar, hbw_star⟩ ⟨hJ_psd, hbw_J⟩ (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hsym : Sstar 1 0 = Sstar 0 1 := by
    simpa only [star_trivial] using (hSstar.isHermitian.apply 1 0).symm
  have hStilde_diag : Stilde = Matrix.diagonal ![Sstar 0 0, Sstar 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Stilde, J, hJt] <;> ring
  have hdiag (k : Fin 2) : 2⁻¹ < Sstar k k := by
    have hne : (Pi.single k (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have hk := congrFun h0 k; simp at hk
    simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using hsub_pd.re_dotProduct_pos hne
  have hStilde_psd : (Matrix.diagonal ![Sstar 0 0, Sstar 1 1]).PosSemidef := by
    rw [← hStilde_diag]; exact hStilde_ball.1
  have hev_tilde := eigenvalues_diagonal_fin2 hStilde_psd
  dsimp only at hev_tilde
  have hStilde_val : gaussianRDF Stilde 1 = ENNReal.ofReal (2⁻¹ * Real.log (4 * Stilde.det)) := by
    rw [show Stilde = Matrix.diagonal ![Sstar 0 0, Sstar 1 1] from hStilde_diag]
    exact gaussianRDF_fin2_eq_of_eigenvalues_gt_half hStilde_psd
      (by rcases hev_tilde with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hdiag _)
      (by rcases hev_tilde with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact hdiag _)
  have hmax_tilde : gaussianRDF Stilde 1 ≤ dualCompoundRDF P₀ ε 1 1 := by
    rw [dualCompoundRDF_multivariateGaussian_eq S0_posDef.posSemidef hε zero_le_one zero_lt_one]
    exact le_iSup₂_of_le Stilde hStilde_ball.1 (le_iSup_of_le hStilde_ball.2 le_rfl)
  have h4tilde_gt : 1 < 4 * Stilde.det := by
    rw [hStilde_diag, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hdiag 0, hdiag 1]
  have hSstar_log_pos : 0 < 2⁻¹ * Real.log (4 * Sstar.det) := by
    rw [← ENNReal.ofReal_pos, ← hSstar_eq_val, ← hR_gauss]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.log_pos h4tilde_gt))).trans_le
      (hStilde_val ▸ hmax_tilde)
  have h4star_pos : 0 < 4 * Sstar.det := by
    have hdet_ev := hSstar.isHermitian.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at hdet_ev; simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet_ev
    have h0 : 0 < hSstar.isHermitian.eigenvalues 0 := (by norm_num : (0 : ℝ) < 2⁻¹).trans hev0_gt
    have h1 : 0 < hSstar.isHermitian.eigenvalues 1 := (by norm_num : (0 : ℝ) < 2⁻¹).trans hev1_gt
    rw [hdet_ev]; positivity
  have hdet_le : Stilde.det ≤ Sstar.det := by
    rw [hStilde_val, hR_gauss, hSstar_eq_val, ENNReal.ofReal_le_ofReal_iff hSstar_log_pos.le]
      at hmax_tilde
    have hlog_le : Real.log (4 * Stilde.det) ≤ Real.log (4 * Sstar.det) := by linarith
    linarith [(Real.log_le_log_iff (by linarith) h4star_pos).mp hlog_le]
  have h01 : Sstar 0 1 = 0 := by
    rw [hStilde_diag, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.det_fin_two, hsym] at hdet_le
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_le
    nlinarith [sq_nonneg (Sstar 0 1)]
  let aStar := Real.sqrt (Sstar 0 0)
  let bStar := Real.sqrt (Sstar 1 1)
  have ha_pos : 0 < aStar := Real.sqrt_pos.mpr (by linarith [hdiag 0])
  have hb_pos : 0 < bStar := Real.sqrt_pos.mpr (by linarith [hdiag 1])
  have ha_sq : aStar ^ 2 = Sstar 0 0 := Real.sq_sqrt (by linarith [hdiag 0])
  have hb_sq : bStar ^ 2 = Sstar 1 1 := Real.sq_sqrt (by linarith [hdiag 1])
  have hSstar_diag : Sstar = Matrix.diagonal ![aStar ^ 2, bStar ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha_sq, hb_sq, h01, hsym]
  have hbw_ab : (aStar - 2) ^ 2 + (bStar - 1) ^ 2 ≤ 1 := by
    have hbw_sq := pow_le_pow_left₀ (buresWasserstein_nonneg Sstar S₀) hbw_star 2
    have hS0_sq : S₀ = Matrix.diagonal fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℝ) i ^ 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₀]; norm_num
    rw [one_pow, hSstar_diag, show (Matrix.diagonal ![aStar ^ 2, bStar ^ 2]) =
        Matrix.diagonal fun i : Fin 2 ↦ (![aStar, bStar] : Fin 2 → ℝ) i ^ 2 by
      ext i j; fin_cases i <;> fin_cases j <;> simp, hS0_sq,
      buresWasserstein_diagonal_sq (fun i ↦ by fin_cases i <;> dsimp <;> positivity)
        (fun i ↦ by fin_cases i <;> norm_num),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two] at hbw_sq
    simpa using hbw_sq
  have hdet_star : Sstar.det = (aStar * bStar) ^ 2 := by
    rw [hSstar_diag, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h81_le : 81 ≤ 4 * (aStar * bStar) ^ 2 := by
    have hlog81 : (ENNReal.ofReal (2⁻¹ * Real.log 81) : ℝ≥0∞) ≤
        ENNReal.ofReal (2⁻¹ * Real.log (4 * Sstar.det)) := hlb.trans_eq hSstar_eq_val
    rw [ENNReal.ofReal_le_ofReal_iff hSstar_log_pos.le] at hlog81
    rw [← hdet_star]
    exact (Real.log_le_log_iff (by norm_num) (by rw [hdet_star]; positivity)).mp (by linarith)
  have hR_ab : dualCompoundRDF P₀ ε 1 1 =
    ENNReal.ofReal (2⁻¹ * Real.log (4 * (aStar * bStar) ^ 2)) :=
    (hR_gauss.trans hSstar_eq_val).trans (by rw [hdet_star])
  refine ⟨aStar, bStar, ha_pos, hb_pos, by linarith [hdiag 0], by linarith [hdiag 1], hbw_ab,
    h81_le, hR_gauss.trans (hSstar_diag ▸ hSstar_eq_val), fun a b ha hb ha2 hb2 hbw_new ↦
      gaussianRDF_diagonal_le_dual hε ha_pos hb_pos hR_ab (hdet_star ▸ hSstar_log_pos)
        ha hb ha2 hb2 hbw_new⟩

private lemma maximizer_boundary_tangent {aStar bStar : ℝ}
    (ha : 0 < aStar) (hb : 0 < bStar)
    (hbw : (aStar - 2) ^ 2 + (bStar - 1) ^ 2 ≤ 1) (h81 : 81 ≤ 4 * (aStar * bStar) ^ 2)
    (hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2⁻¹ < a ^ 2 → 2⁻¹ < b ^ 2 →
      (a - 2) ^ 2 + (b - 1) ^ 2 ≤ 1 → a * b ≤ aStar * bStar) :
    bStar < aStar ∧ 0 < aStar - 2 ∧ 0 < bStar - 1 ∧
      (aStar - 2) ^ 2 + (bStar - 1) ^ 2 = 1 ∧ (aStar - 2) * aStar = (bStar - 1) * bStar := by
  have hab_ge : 9 / 2 ≤ aStar * bStar := by nlinarith [mul_pos ha hb]
  have hba_lt : bStar < aStar := by
    by_contra hle
    have hge : aStar ≤ bStar := not_lt.mp hle
    have hdiff_sq : 1 ≤ ((bStar - 1) - (aStar - 2)) ^ 2 := by nlinarith
    have hpar : ((aStar - 2) + (bStar - 1)) ^ 2 + ((bStar - 1) - (aStar - 2)) ^ 2 =
        2 * ((aStar - 2) ^ 2 + (bStar - 1) ^ 2) := by ring
    have hsum_le : aStar + bStar ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (aStar - bStar)]
  have hu : 0 < aStar - 2 := by
    by_contra hle; have hle2 : aStar ≤ 2 := by linarith [not_lt.mp hle]
    nlinarith
  have hv : 0 < bStar - 1 := by
    by_contra hle; have hle1 : bStar ≤ 1 := by linarith [not_lt.mp hle]
    nlinarith
  let u : ℝ := aStar - 2
  let v : ℝ := bStar - 1
  have huv_eq : u ^ 2 + v ^ 2 = 1 := by
    by_contra hne
    have hlt : u ^ 2 + v ^ 2 < 1 := lt_of_le_of_ne hbw hne
    let δ : ℝ := min 1 ((1 - (u ^ 2 + v ^ 2)) / (2 * (u + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) (by linarith))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hmul : δ * (2 * (u + 1)) ≤ 1 - (u ^ 2 + v ^ 2) :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hbw' : ((aStar + δ) - 2) ^ 2 + (bStar - 1) ^ 2 ≤ 1 := by
      have hsq : δ ^ 2 ≤ δ := by nlinarith
      have hrew : ((aStar + δ) - 2) ^ 2 + (bStar - 1) ^ 2 = (u + δ) ^ 2 + v ^ 2 := by
        dsimp [u, v]; ring
      rw [hrew]; nlinarith
    have hprod := hmax (aStar + δ) bStar (by linarith) hb.le (by nlinarith) (by nlinarith) hbw'
    nlinarith
  let aFun : ℝ → ℝ := fun s ↦ 2 + u * (1 - s ^ 2) / (1 + s ^ 2) - v * (2 * s) / (1 + s ^ 2)
  let bFun : ℝ → ℝ := fun s ↦ 1 + v * (1 - s ^ 2) / (1 + s ^ 2) + u * (2 * s) / (1 + s ^ 2)
  have hcircle : ∀ s : ℝ, (aFun s - 2) ^ 2 + (bFun s - 1) ^ 2 = 1 := fun s ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [aFun, bFun]; field_simp; nlinarith [huv_eq]
  have ha_diff : ∀ s : ℝ, aFun s - aStar = (-2 * v * s - 2 * u * s ^ 2) / (1 + s ^ 2) := fun s ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [aFun]; rw [show aStar = 2 + u by dsimp [u]; ring]; field_simp; ring
  have hb_diff : ∀ s : ℝ, bFun s - bStar = (2 * u * s - 2 * v * s ^ 2) / (1 + s ^ 2) := fun s ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [bFun]; rw [show bStar = 1 + v by dsimp [v]; ring]; field_simp; ring
  have ha0 : aFun 0 = aStar := by simp [aFun, u]
  have hb0 : bFun 0 = bStar := by simp [bFun, v]
  have ha_cont : Continuous aFun := by fun_prop (disch := intro x; positivity)
  have hb_cont : Continuous bFun := by fun_prop (disch := intro x; positivity)
  have hev_a : ∀ᶠ s in 𝓝 (0 : ℝ), 2 < aFun s :=
    ha_cont.continuousAt.eventually (by rw [ha0]; exact lt_mem_nhds (by linarith))
  have hev_b : ∀ᶠ s in 𝓝 (0 : ℝ), 1 < bFun s :=
    hb_cont.continuousAt.eventually (by rw [hb0]; exact lt_mem_nhds (by linarith))
  have hev_max : ∀ᶠ s in 𝓝 (0 : ℝ), aFun s * bFun s ≤ aStar * bStar := by
    filter_upwards [hev_a, hev_b] with s hsa hsb
    exact hmax (aFun s) (bFun s) (by linarith) (by linarith) (by nlinarith) (by nlinarith)
      (hcircle s).le
  let q : ℝ → ℝ := fun s ↦
    (1 + s ^ 2)⁻¹ * ((-2 * v - 2 * u * s) * bStar + aStar * (2 * u - 2 * v * s)) +
      ((1 + s ^ 2) ^ 2)⁻¹ * s * (-2 * v - 2 * u * s) * (2 * u - 2 * v * s)
  have hq_cont : ContinuousAt q 0 := by fun_prop (disch := positivity)
  have hq_val : q 0 = 2 * (u * aStar - v * bStar) := by simp [q]; ring
  have hq_eq : ∀ s : ℝ, s ≠ 0 → (aFun s * bFun s - aStar * bStar) / s = q s := fun s hs ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    have hsplit : aFun s * bFun s - aStar * bStar =
        (aFun s - aStar) * bStar + aStar * (bFun s - bStar) +
          (aFun s - aStar) * (bFun s - bStar) := by ring
    rw [hsplit, ha_diff, hb_diff]; dsimp only [q]; field_simp
  have hle_zero : 2 * (u * aStar - v * bStar) ≤ 0 := by
    refine le_of_tendsto (hq_val ▸ hq_cont.tendsto.mono_left (nhdsWithin_le_nhds (s :=
      Set.Ioi 0))) ?_
    filter_upwards [(hev_max.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with s ⟨hs_max, hs_pos⟩
    rw [← hq_eq s hs_pos.ne']
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs_max) hs_pos.le
  have hge_zero : 0 ≤ 2 * (u * aStar - v * bStar) := by
    refine ge_of_tendsto (hq_val ▸ hq_cont.tendsto.mono_left (nhdsWithin_le_nhds (s :=
      Set.Iio 0))) ?_
    filter_upwards [(hev_max.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
        (self_mem_nhdsWithin : Set.Iio (0 : ℝ) ∈ 𝓝[<] 0)] with s ⟨hs_max, hs_neg⟩
    rw [← hq_eq s hs_neg.ne]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hs_max) hs_neg.le
  exact ⟨hba_lt, hu, hv, huv_eq, by linarith⟩

/-- Given a diagonal maximizer $(a^*, b^*)$ on the unit Bures–Wasserstein disk around $(2, 1)$,
there exists an interior point $(a', b')$ strictly inside the disk satisfying
$(a')^2 / (a^*)^4 + (b')^2 / (b^*)^4 > 1 / (a^*)^2 + 1 / (b^*)^2$. -/
lemma maximizer_interior_witness {aStar bStar : ℝ}
    (ha : 0 < aStar) (hb : 0 < bStar)
    (hbw : (aStar - 2) ^ 2 + (bStar - 1) ^ 2 ≤ 1) (h81 : 81 ≤ 4 * (aStar * bStar) ^ 2)
    (hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2⁻¹ < a ^ 2 → 2⁻¹ < b ^ 2 →
      (a - 2) ^ 2 + (b - 1) ^ 2 ≤ 1 → a * b ≤ aStar * bStar) :
    ∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧ (a' - 2) ^ 2 + (b' - 1) ^ 2 < 1 ∧
      a' ^ 2 / aStar ^ 4 + b' ^ 2 / bStar ^ 4 > 1 / aStar ^ 2 + 1 / bStar ^ 2 := by
  obtain ⟨hba_lt, hu, hv, huv_eq, huv_rel⟩ := maximizer_boundary_tangent ha hb hbw h81 hmax
  let u : ℝ := aStar - 2
  let v : ℝ := bStar - 1
  let aFun : ℝ → ℝ := fun s ↦ 2 + u * (1 - s ^ 2) / (1 + s ^ 2) - v * (2 * s) / (1 + s ^ 2)
  let bFun : ℝ → ℝ := fun s ↦ 1 + v * (1 - s ^ 2) / (1 + s ^ 2) + u * (2 * s) / (1 + s ^ 2)
  have hcircle : ∀ s : ℝ, (aFun s - 2) ^ 2 + (bFun s - 1) ^ 2 = 1 := fun s ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [aFun, bFun]; field_simp; nlinarith [huv_eq]
  have ha_diff : ∀ s : ℝ, aFun s - aStar = (-2 * v * s - 2 * u * s ^ 2) / (1 + s ^ 2) := fun s ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [aFun]; rw [show aStar = 2 + u by dsimp [u]; ring]; field_simp; ring
  have hb_diff : ∀ s : ℝ, bFun s - bStar = (2 * u * s - 2 * v * s ^ 2) / (1 + s ^ 2) := fun s ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [bFun]; rw [show bStar = 1 + v by dsimp [v]; ring]; field_simp; ring
  have ha0 : aFun 0 = aStar := by simp [aFun, u]
  have hb0 : bFun 0 = bStar := by simp [bFun, v]
  have ha_cont : Continuous aFun := by fun_prop (disch := intro x; positivity)
  have hb_cont : Continuous bFun := by fun_prop (disch := intro x; positivity)
  have hev_a : ∀ᶠ s in 𝓝 (0 : ℝ), 2 < aFun s :=
    ha_cont.continuousAt.eventually (by rw [ha0]; exact lt_mem_nhds (by linarith))
  have hev_b : ∀ᶠ s in 𝓝 (0 : ℝ), 1 < bFun s :=
    hb_cont.continuousAt.eventually (by rw [hb0]; exact lt_mem_nhds (by linarith))
  let g : ℝ → ℝ := fun s ↦ aFun s ^ 2 / aStar ^ 4 + bFun s ^ 2 / bStar ^ 4 -
    (1 / aStar ^ 2 + 1 / bStar ^ 2)
  let r : ℝ → ℝ := fun s ↦
    ((-2 * v - 2 * u * s) / (1 + s ^ 2)) * (aFun s + aStar) / aStar ^ 4 +
      ((2 * u - 2 * v * s) / (1 + s ^ 2)) * (bFun s + bStar) / bStar ^ 4
  have hr_cont : ContinuousAt r 0 := by
    have hc1 : ContinuousAt (fun s : ℝ ↦ (-2 * v - 2 * u * s) / (1 + s ^ 2)) 0 := by
      fun_prop (disch := positivity)
    have hc2 : ContinuousAt (fun s : ℝ ↦ (2 * u - 2 * v * s) / (1 + s ^ 2)) 0 := by
      fun_prop (disch := positivity)
    exact (((hc1.mul (ha_cont.continuousAt.add continuousAt_const)).div_const _).add
      ((hc2.mul (hb_cont.continuousAt.add continuousAt_const)).div_const _))
  have hr_pos : 0 < r 0 := by
    have hv_eq : v = u * aStar / bStar := (eq_div_iff hb.ne').mpr huv_rel.symm
    have hr_val : r 0 = 4 * (u / bStar) * (1 / bStar ^ 2 - 1 / aStar ^ 2) := by
      dsimp [r]; rw [ha0, hb0, hv_eq]; field_simp; ring
    rw [hr_val]
    have hinv : 0 < 1 / bStar ^ 2 - 1 / aStar ^ 2 := by
      rw [sub_pos, one_div_lt_one_div (sq_pos_of_pos ha) (sq_pos_of_pos hb)]; nlinarith
    exact mul_pos (mul_pos (by norm_num) (div_pos hu hb)) hinv
  have hr_eq : ∀ s : ℝ, s ≠ 0 → g s / s = r s := fun s hs ↦ by
    have hd : 1 + s ^ 2 ≠ 0 := by positivity
    dsimp only [g, r]
    rw [show (-2 * v - 2 * u * s) / (1 + s ^ 2) = (aFun s - aStar) / s by rw [ha_diff]; field_simp,
      show (2 * u - 2 * v * s) / (1 + s ^ 2) = (bFun s - bStar) / s by rw [hb_diff]; field_simp]
    field_simp; ring
  obtain ⟨s, ⟨⟨hs_r, hsa⟩, hsb⟩, hs_pos⟩ :=
    ((((hr_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
        (lt_mem_nhds hr_pos)).and
      (hev_a.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).and
      (hev_b.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>.exists
  have hg_pos : 0 < g s := (div_pos_iff_of_pos_right hs_pos).mp (hr_eq s hs_pos.ne' ▸ hs_r)
  let a1 : ℝ := aFun s
  let b1 : ℝ := bFun s
  let φ₁ : ℝ → ℝ := fun δ ↦ 2 + (1 - δ) * (a1 - 2)
  let φ₂ : ℝ → ℝ := fun δ ↦ 1 + (1 - δ) * (b1 - 1)
  let φ : ℝ → ℝ := fun δ ↦ φ₁ δ ^ 2 / aStar ^ 4 + φ₂ δ ^ 2 / bStar ^ 4 -
    (1 / aStar ^ 2 + 1 / bStar ^ 2)
  have hφ0 : φ 0 = g s := by dsimp [φ, φ₁, φ₂, g, a1, b1]; ring
  have hev_φ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < φ δ :=
    ((by fun_prop : ContinuousAt φ 0).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (hφ0 ▸ hg_pos))
  have hev_φ₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < φ₁ δ :=
    ((by fun_prop : ContinuousAt φ₁ 0).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by dsimp [φ₁, a1]; linarith))
  have hev_φ₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < φ₂ δ :=
    ((by fun_prop : ContinuousAt φ₂ 0).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by dsimp [φ₂, b1]; linarith))
  have hev_δ1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_φ, hδ_a, hδ_b, hδ1, hδ0⟩ :=
    (hev_φ.and (hev_φ₁.and (hev_φ₂.and (hev_δ1.and self_mem_nhdsWithin)))).exists
  refine ⟨φ₁ δ, φ₂ δ, hδ_a, hδ_b, ?_, by dsimp [φ] at hδ_φ; linarith⟩
  rw [show (φ₁ δ - 2) ^ 2 + (φ₂ δ - 1) ^ 2 =
      (1 - δ) ^ 2 * ((a1 - 2) ^ 2 + (b1 - 1) ^ 2) by dsimp [φ₁, φ₂]; ring,
    show (a1 - 2) ^ 2 + (b1 - 1) ^ 2 = 1 from hcircle s, mul_one]
  nlinarith [sub_pos.mpr hδ1]

end Papers.arxiv_2405_06528

end
