module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.MehlerSemigroup

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-Order Gaussian Poincaré Inequality via Mehler Interpolation

Exact derivative of the squared $L^2(\gamma)$ norm along the trigonometric Mehler semigroup and the
resulting second-order Gaussian Poincaré inequality for $C^3$ scalar functions whose value and mean
gradient vanish under `stdGaussian E`, supporting Thomas A. Courtade and Max Fathi, *Stability of
the Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.mehlerSq_inner_ibp`: Gaussian integration-by-parts formula reducing
  $\int 2 P_\theta h \cdot \partial_\theta(P_\theta h)\,d\gamma$ to
  $-2\sin\theta\cos\theta \sum_j \int (P_\theta(\partial_j h))^2\,d\gamma$.
- `Papers.arxiv_2405_01441.hasDerivAt_mehlerSq`: exact derivative
  $\frac{d}{d\theta}\int (P_\theta h)^2\,d\gamma = -2\sin\theta\cos\theta \sum_j \int
  (P_\theta(\partial_j h))^2\,d\gamma$.
- `Papers.arxiv_2405_01441.second_order_gaussian_poincare`: second-order Gaussian spectral gap
  $2 \int f^2\,d\gamma \le \sum_j \int (Df(x)e_j)^2\,d\gamma$ when $\int f\,d\gamma = 0$ and
  $\int Df\,d\gamma = 0$.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): second-order spectral gap along the
  Mehler interpolation.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fderiv_eval_fderiv {h : E → ℝ} (hdf : ContDiff ℝ 1 (fderiv ℝ h)) (z v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ h y w) z v = fderiv ℝ (fderiv ℝ h) z v w := by
  rw [((hdf.differentiable one_ne_zero z).hasFDerivAt.clm_apply
    (hasFDerivAt_const w z)).fderiv]
  simp

private lemma abs_inner_unit_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (x : E') {e : E'} (he : ‖e‖ = 1) : |⟪x, e⟫_ℝ| ≤ ‖x‖ :=
  (abs_real_inner_le_norm x e).trans_eq (by rw [he, mul_one])

end Helpers

section SecondOrderPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian integration-by-parts identity for the Mehler time derivative integrand:
$\int 2 P_\theta h \cdot \partial_\theta(P_\theta h)\,d\gamma =
-2\sin\theta\cos\theta \sum_j \int (P_\theta(\partial_j h))^2\,d\gamma$. -/
theorem mehlerSq_inner_ibp {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {A₀ A₁ B₀ B₁ : ℝ} (hA : ∀ x : E, |h x| ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ h x‖ ≤ B₀)
    (hB₁ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ B₁) (θ : ℝ) :
    ∫ x, 2 * mehlerAvg h θ x * mehlerDeriv h θ x ∂stdGaussian E =
      -2 * Real.sin θ * Real.cos θ *
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ h z (stdOrthonormalBasis ℝ E j)) θ x) ^ 2
            ∂stdGaussian E := by
  let γ := stdGaussian E
  let b := stdOrthonormalBasis ℝ E
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ h 0)).trans (hB₀ 0)
  have hB1 : 0 ≤ B₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ h) 0)).trans (hB₁ 0)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hdf_cd : ContDiff ℝ 1 (fderiv ℝ h) := (contDiff_succ_iff_fderiv.mp hh).2.2
  have hddf_cont : Continuous (fderiv ℝ (fderiv ℝ h)) := hdf_cd.continuous_fderiv one_ne_zero
  let A₀' : ℝ := max A₀ 0; let A₁' : ℝ := max A₁ 0
  have hA₀'_nn : 0 ≤ A₀' := le_max_right A₀ 0; have hA₁'_nn : 0 ≤ A₁' := le_max_right A₁ 0
  let M₁ : ℝ := ∫ y : E, ‖y‖ ∂γ
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hAM_nn : 0 ≤ A₁' * M₁ := mul_nonneg hA₁'_nn hM₁_nn
  have hnorm_int : Integrable (fun y : E ↦ ‖y‖) γ := by
    simpa using integrable_norm_pow_gaussian (E := E) 1
  have hP_bd (t : ℝ) (x : E) : |mehlerAvg h t x| ≤ A₀' + A₁' * ‖x‖ + A₁' * M₁ :=
    abs_mehlerAvg_le_of_linear_bound hh1.continuous hA t x
  let P' : ℝ → E → ℝ := mehlerDeriv h
  have hdf_cont : Continuous (fderiv ℝ h) := hh1.continuous_fderiv one_ne_zero
  have hP_cont (t : ℝ) : Continuous (mehlerAvg h t) :=
    (contDiff_one_mehlerAvg hh1 hA hB₀ t).continuous
  let Pθ : E → ℝ := mehlerAvg h θ
  have hPθ_cd : ContDiff ℝ 1 Pθ := contDiff_one_mehlerAvg hh1 hA hB₀ θ
  have hPθ_fderiv (x v : E) :
      fderiv ℝ Pθ x v = Real.cos θ * mehlerAvg (fun z ↦ fderiv ℝ h z v) θ x := by
    rw [(hasFDerivAt_mehlerAvg hh1 hA hB₀ θ x).fderiv, smul_apply, smul_eq_mul]
    congr 1
    have hint_fd : Integrable (fun y ↦ fderiv ℝ h (Real.cos θ • x + Real.sin θ • y)) γ :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B₀
        (ae_of_all _ fun y ↦ hB₀ _)
    rw [ContinuousLinearMap.integral_apply hint_fd v, mehlerAvg_def]
  have hdf_j_bd (j : Fin (Module.finrank ℝ E)) (z : E) : |fderiv ℝ h z (b j)| ≤ B₀ :=
    abs_clm_unit_le (hB₀ z) (b.orthonormal.1 j)
  have hddf_jj_bd (j : Fin (Module.finrank ℝ E)) (z : E) :
      |fderiv ℝ (fderiv ℝ h) z (b j) (b j)| ≤ B₁ := by
    simpa [b.orthonormal.1 j] using abs_clm2_apply_unit_le (hB₁ z) (b j) (b.orthonormal.1 j)
  have hP'_expand (x : E) :
      P' θ x = ∑ j : Fin (Module.finrank ℝ E),
        (-Real.sin θ * ⟪x, b j⟫_ℝ * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x +
          Real.cos θ * ∫ y, ⟪y, b j⟫_ℝ *
            fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j) ∂γ) := by
    have hvec (y : E) :
        -Real.sin θ • x + Real.cos θ • y =
          ∑ j : Fin (Module.finrank ℝ E),
            (-Real.sin θ * ⟪x, b j⟫_ℝ + Real.cos θ * ⟪y, b j⟫_ℝ) • b j := by
      conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, add_smul, real_inner_comm]
    have hpt (y : E) :
        fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y) =
          ∑ j : Fin (Module.finrank ℝ E),
            (-Real.sin θ * ⟪x, b j⟫_ℝ *
                fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j) +
              Real.cos θ * (⟪y, b j⟫_ℝ *
                fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j))) := by
      rw [hvec y, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hint_a (j : Fin (Module.finrank ℝ E)) :
        Integrable (fun y ↦
          -Real.sin θ * ⟪x, b j⟫_ℝ * fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j)) γ :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable
        (|-Real.sin θ * ⟪x, b j⟫_ℝ| * B₀) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hdf_j_bd j _) (abs_nonneg _))
    have hint_b (j : Fin (Module.finrank ℝ E)) :
        Integrable (fun y ↦
          Real.cos θ * (⟪y, b j⟫_ℝ * fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j))) γ := by
      refine (hnorm_int.const_mul B₀).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hy_j := abs_inner_unit_le y (b.orthonormal.1 j)
      have hdf_j := hdf_j_bd j (Real.cos θ • x + Real.sin θ • y)
      calc |Real.cos θ| * (|⟪y, b j⟫_ℝ| * |fderiv ℝ h _ (b j)|)
          ≤ 1 * (‖y‖ * B₀) := by gcongr; exact Real.abs_cos_le_one θ
        _ = B₀ * ‖y‖ := by ring
    dsimp only [P']
    have hint_sum (j : Fin (Module.finrank ℝ E)) :
        Integrable (fun y ↦
          -Real.sin θ * ⟪x, b j⟫_ℝ * fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j) +
            Real.cos θ *
              (⟪y, b j⟫_ℝ * fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j))) γ :=
      (hint_a j).add (hint_b j)
    simp_rw [mehlerDeriv_def, hpt]
    rw [integral_finsetSum _ fun j _ ↦ hint_sum j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add (hint_a j) (hint_b j), integral_const_mul, integral_const_mul, mehlerAvg_def]
  have hy_ibp (x : E) (j : Fin (Module.finrank ℝ E)) :
      ∫ y, ⟪y, b j⟫_ℝ * fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j) ∂γ =
        Real.sin θ * ∫ y, fderiv ℝ (fderiv ℝ h) (Real.cos θ • x + Real.sin θ • y)
          (b j) (b j) ∂γ := by
    let hy_fn : E → ℝ := fun y ↦ fderiv ℝ h (Real.cos θ • x + Real.sin θ • y) (b j)
    have hhy_cd : ContDiff ℝ 1 hy_fn :=
      (hdf_cd.comp (contDiff_const.add (contDiff_const.smul contDiff_id))).clm_apply contDiff_const
    have hhy_fd (y v : E) :
        fderiv ℝ hy_fn y v =
          Real.sin θ * fderiv ℝ (fderiv ℝ h) (Real.cos θ • x + Real.sin θ • y) v (b j) := by
      have hlin : HasFDerivAt (fun z : E ↦ Real.cos θ • x + Real.sin θ • z)
          (Real.sin θ • ContinuousLinearMap.id ℝ E) y := by
        simpa using ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul (Real.sin θ)).const_add
          (Real.cos θ • x)
      have happ := ((hdf_cd.differentiable one_ne_zero _).hasFDerivAt.comp y hlin).clm_apply
        (hasFDerivAt_const (b j) y)
      change fderiv ℝ (fun z ↦ ((fderiv ℝ h ∘ fun w ↦ Real.cos θ • x + Real.sin θ • w) z) (b j))
        y v = _
      rw [happ.fderiv]
      simp [smul_apply]
    have hxh : Integrable (fun y ↦ ⟪y, b j⟫_ℝ * hy_fn y) γ := by
      refine (hnorm_int.const_mul B₀).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |⟪y, b j⟫_ℝ| * |hy_fn y|
          ≤ ‖y‖ * B₀ := mul_le_mul (abs_inner_unit_le y (b.orthonormal.1 j)) (hdf_j_bd j _)
              (abs_nonneg _) (norm_nonneg _)
        _ = B₀ * ‖y‖ := mul_comm _ _
    have hdh : Integrable (fun y ↦ fderiv ℝ hy_fn y (b j)) γ :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B₁
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, hhy_fd, abs_mul]
          calc |Real.sin θ| *
                |fderiv ℝ (fderiv ℝ h) (Real.cos θ • x + Real.sin θ • y) (b j) (b j)|
              ≤ 1 * B₁ := mul_le_mul (Real.abs_sin_le_one θ) (hddf_jj_bd j _)
                  (abs_nonneg _) zero_le_one
            _ = B₁ := one_mul B₁)
    have hibp := integral_inner_mul_eq_integral_fderiv_stdGaussian hhy_cd j hxh hdh
    simp_rw [hhy_fd, integral_const_mul] at hibp
    exact hibp
  have hx_ibp (j : Fin (Module.finrank ℝ E)) :
      ∫ x, ⟪x, b j⟫_ℝ * (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x) ∂γ =
        ∫ x, (Real.cos θ * (mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x) ^ 2 +
          Pθ x * (Real.cos θ * ∫ y, fderiv ℝ (fderiv ℝ h)
            (Real.cos θ • x + Real.sin θ • y) (b j) (b j) ∂γ)) ∂γ := by
    let fj : E → ℝ := fun z ↦ fderiv ℝ h z (b j)
    let g_j : E → ℝ := mehlerAvg fj θ
    have hfj_cd : ContDiff ℝ 1 fj := hdf_cd.clm_apply contDiff_const
    have hfj_bd (z : E) : |fj z| ≤ B₀ + 0 * ‖z‖ := by
      simpa using hdf_j_bd j z
    have hfj_fd (z v : E) : fderiv ℝ fj z v = fderiv ℝ (fderiv ℝ h) z v (b j) :=
      fderiv_eval_fderiv hdf_cd z v (b j)
    have hdfj_bd (z : E) : ‖fderiv ℝ fj z‖ ≤ B₁ :=
      ContinuousLinearMap.opNorm_le_bound _ hB1 fun v ↦ by
        rw [hfj_fd]; exact abs_clm2_apply_unit_le (hB₁ z) v (b.orthonormal.1 j)
    have hg_j_cd : ContDiff ℝ 1 g_j := contDiff_one_mehlerAvg hfj_cd hfj_bd hdfj_bd θ
    have hg_j_fd (x v : E) :
        fderiv ℝ g_j x v =
          Real.cos θ * ∫ y, fderiv ℝ (fderiv ℝ h)
            (Real.cos θ • x + Real.sin θ • y) v (b j) ∂γ := by
      rw [(hasFDerivAt_mehlerAvg hfj_cd hfj_bd hdfj_bd θ x).fderiv, smul_apply, smul_eq_mul]
      congr 1
      have hint_fd2 : Integrable (fun y ↦ fderiv ℝ fj (Real.cos θ • x + Real.sin θ • y)) γ :=
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B₁
          (ae_of_all _ fun y ↦ hdfj_bd _)
      rw [ContinuousLinearMap.integral_apply hint_fd2 v]
      exact integral_congr_ae (ae_of_all _ fun y ↦ hfj_fd _ v)
    have hg_j_bd (x : E) : |g_j x| ≤ B₀ :=
      abs_mehlerAvg_le_of_bounded (by fun_prop) (hdf_j_bd j) θ x
    have hprod_cd : ContDiff ℝ 1 (fun x ↦ Pθ x * g_j x) := hPθ_cd.mul hg_j_cd
    have hprod_fd (x : E) :
        fderiv ℝ (fun z ↦ Pθ z * g_j z) x (b j) =
          Real.cos θ * (g_j x) ^ 2 +
            Pθ x * (Real.cos θ * mehlerAvg
              (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x) := by
      have h1 := ((hPθ_cd.differentiable one_ne_zero x).hasFDerivAt.mul
        (hg_j_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      change fderiv ℝ (Pθ * g_j) x (b j) = _
      rw [h1]
      simp only [add_apply, smul_apply, smul_eq_mul, hPθ_fderiv x (b j), hg_j_fd x (b j)]
      simp only [g_j, mehlerAvg_def]
      ring
    have hint_b1 (x : E) :
        |mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x| ≤ B₁ :=
      abs_mehlerAvg_le_of_bounded (by fun_prop) (hddf_jj_bd j) θ x
    have hxh : Integrable (fun x ↦ ⟪x, b j⟫_ℝ * (Pθ x * g_j x)) γ := by
      have hcont : Continuous (fun x ↦ ⟪x, b j⟫_ℝ * (Pθ x * g_j x)) :=
        (continuous_id.inner continuous_const).mul ((hP_cont θ).mul hg_j_cd.continuous)
      refine integrable_of_poly_bound_stdGaussian (C := (A₀' + A₁' * M₁ + A₁') * B₀ + 1) (k := 2)
        hcont.aestronglyMeasurable fun x ↦ ?_
      have hx_j := abs_inner_unit_le x (b.orthonormal.1 j)
      have h1 := hP_bd θ x
      have h2 := hg_j_bd x
      have hx := norm_nonneg x
      have hpoly : ‖x‖ * (A₀' + A₁' * ‖x‖ + A₁' * M₁) ≤
          (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 2) := by
        nlinarith [hA₀'_nn, hA₁'_nn, hM₁_nn, sq_nonneg (‖x‖ - 1)]
      rw [abs_mul, abs_mul]
      calc |⟪x, b j⟫_ℝ| * (|Pθ x| * |g_j x|)
          ≤ ‖x‖ * ((A₀' + A₁' * ‖x‖ + A₁' * M₁) * B₀) := by gcongr
        _ = (‖x‖ * (A₀' + A₁' * ‖x‖ + A₁' * M₁)) * B₀ := by ring
        _ ≤ ((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 2)) * B₀ :=
            mul_le_mul_of_nonneg_right hpoly hB0
        _ ≤ ((A₀' + A₁' * M₁ + A₁') * B₀ + 1) * (1 + ‖x‖ ^ 2) := by
            nlinarith [sq_nonneg ‖x‖]
    have hdh : Integrable (fun x ↦ fderiv ℝ (fun z ↦ Pθ z * g_j z) x (b j)) γ := by
      refine integrable_of_poly_bound_stdGaussian
        (C := B₀ ^ 2 + (A₀' + A₁' * M₁ + A₁') * B₁ + 1) (k := 1)
        (((hprod_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
        fun x ↦ ?_
      rw [hprod_fd]
      have h2 := hg_j_bd x
      have h1 := hP_bd θ x
      have h3 := hint_b1 x
      have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hx := norm_nonneg x
      have hx1 : ‖x‖ ^ 1 = ‖x‖ := pow_one ‖x‖
      have hpoly1 : A₀' + A₁' * ‖x‖ + A₁' * M₁ ≤
          (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 1) := by
        nlinarith [hA₀'_nn, hA₁'_nn, hM₁_nn]
      calc |Real.cos θ * (g_j x) ^ 2 + Pθ x * (Real.cos θ *
              mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)|
          ≤ |Real.cos θ| * |g_j x| ^ 2 + |Pθ x| * (|Real.cos θ| *
              |mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x|) := by
            calc _ ≤ |Real.cos θ * (g_j x) ^ 2| +
                    |Pθ x * (Real.cos θ *
                      mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)| :=
                  abs_add_le _ _
              _ = _ := by simp only [abs_mul, abs_pow]
        _ ≤ 1 * B₀ ^ 2 + (A₀' + A₁' * ‖x‖ + A₁' * M₁) * (1 * B₁) := by gcongr
        _ ≤ B₀ ^ 2 + ((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 1)) * B₁ := by
            nlinarith [mul_le_mul_of_nonneg_right hpoly1 hB1]
        _ ≤ (B₀ ^ 2 + (A₀' + A₁' * M₁ + A₁') * B₁ + 1) * (1 + ‖x‖ ^ 1) := by
            nlinarith [sq_nonneg B₀]
    have hibp := integral_inner_mul_eq_integral_fderiv_stdGaussian hprod_cd j hxh hdh
    dsimp only [b] at hprod_fd hibp ⊢
    simp_rw [hprod_fd, mehlerAvg_def] at hibp
    exact hibp
  have hg_cont (j : Fin (Module.finrank ℝ E)) :
      Continuous (mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ) :=
    continuous_mehlerAvg_of_bounded (by fun_prop) (hdf_j_bd j) θ
  have hg_bd (j : Fin (Module.finrank ℝ E)) (x : E) :
      |mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x| ≤ B₀ :=
    abs_mehlerAvg_le_of_bounded (by fun_prop) (hdf_j_bd j) θ x
  have hint_b1_cont (j : Fin (Module.finrank ℝ E)) :
      Continuous (mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ) :=
    continuous_mehlerAvg_of_bounded (by fun_prop) (hddf_jj_bd j) θ
  have hint_b1_bd (j : Fin (Module.finrank ℝ E)) (x : E) :
      |mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x| ≤ B₁ :=
    abs_mehlerAvg_le_of_bounded (by fun_prop) (hddf_jj_bd j) θ x
  have hsum_x :
      ∫ x, 2 * Pθ x * P' θ x ∂γ =
        ∑ j : Fin (Module.finrank ℝ E),
          (-2 * Real.sin θ * ∫ x, ⟪x, b j⟫_ℝ *
              (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x) ∂γ +
            2 * Real.cos θ * Real.sin θ * ∫ x, Pθ x *
              mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x ∂γ) := by
    have hpt_x (x : E) :
        2 * Pθ x * P' θ x =
          ∑ j : Fin (Module.finrank ℝ E),
            (-2 * Real.sin θ * (⟪x, b j⟫_ℝ *
                (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x)) +
              2 * Real.cos θ * Real.sin θ * (Pθ x *
                mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)) := by
      rw [hP'_expand x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hy_ibp x j]
      simp_rw [mehlerAvg_def]
      dsimp only [γ]
      ring
    have hint1 (j : Fin (Module.finrank ℝ E)) :
        Integrable (fun x ↦
          -2 * Real.sin θ * (⟪x, b j⟫_ℝ *
            (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x))) γ := by
      have hcont : Continuous (fun x ↦
          -2 * Real.sin θ * (⟪x, b j⟫_ℝ *
            (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x))) :=
        continuous_const.mul ((continuous_id.inner continuous_const).mul
          ((hP_cont θ).mul (hg_cont j)))
      refine integrable_of_poly_bound_stdGaussian (C := 2 * (A₀' + A₁' * M₁ + A₁') * B₀ + 1)
        (k := 2) hcont.aestronglyMeasurable fun x ↦ ?_
      have hx_j := abs_inner_unit_le x (b.orthonormal.1 j)
      have h1 := hP_bd θ x; have h2 := hg_bd j x; have hx := norm_nonneg x
      have hsin : |-2 * Real.sin θ| ≤ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]; linarith [Real.abs_sin_le_one θ]
      have hpoly : ‖x‖ * (A₀' + A₁' * ‖x‖ + A₁' * M₁) ≤
          (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 2) := by
        nlinarith [hA₀'_nn, hA₁'_nn, hM₁_nn, sq_nonneg (‖x‖ - 1)]
      rw [abs_mul]
      conv_lhs => arg 2; rw [abs_mul, abs_mul]
      calc |-2 * Real.sin θ| *
              (|⟪x, b j⟫_ℝ| * (|Pθ x| * |mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x|))
          ≤ 2 * (‖x‖ * ((A₀' + A₁' * ‖x‖ + A₁' * M₁) * B₀)) := by gcongr
        _ = 2 * (‖x‖ * (A₀' + A₁' * ‖x‖ + A₁' * M₁)) * B₀ := by ring
        _ ≤ 2 * ((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 2)) * B₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly zero_le_two) hB0
        _ ≤ (2 * (A₀' + A₁' * M₁ + A₁') * B₀ + 1) * (1 + ‖x‖ ^ 2) := by
            nlinarith [sq_nonneg ‖x‖]
    have hint2 (j : Fin (Module.finrank ℝ E)) :
        Integrable (fun x ↦
          2 * Real.cos θ * Real.sin θ * (Pθ x *
            mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)) γ := by
      have hcont : Continuous (fun x ↦
          2 * Real.cos θ * Real.sin θ * (Pθ x *
            mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)) :=
        continuous_const.mul ((hP_cont θ).mul (hint_b1_cont j))
      refine integrable_of_poly_bound_stdGaussian (C := 2 * (A₀' + A₁' * M₁ + A₁') * B₁ + 1)
        (k := 1) hcont.aestronglyMeasurable fun x ↦ ?_
      have h1 := hP_bd θ x; have h3 := hint_b1_bd j x
      have hx := norm_nonneg x; have hx1 : ‖x‖ ^ 1 = ‖x‖ := pow_one ‖x‖
      have hcs : |2 * Real.cos θ * Real.sin θ| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ,
          abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
      have hpoly : A₀' + A₁' * ‖x‖ + A₁' * M₁ ≤ (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 1) := by
        nlinarith [hA₀'_nn, hA₁'_nn, hM₁_nn]
      rw [abs_mul]; conv_lhs => arg 2; rw [abs_mul]
      calc |2 * Real.cos θ * Real.sin θ| *
              (|Pθ x| * |mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x|)
          ≤ 2 * ((A₀' + A₁' * ‖x‖ + A₁' * M₁) * B₁) := by gcongr
        _ ≤ 2 * (((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 1)) * B₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hB1) zero_le_two
        _ ≤ (2 * (A₀' + A₁' * M₁ + A₁') * B₁ + 1) * (1 + ‖x‖ ^ 1) := by nlinarith
    have hint_sum (j : Fin (Module.finrank ℝ E)) :
        Integrable (fun x ↦
          -2 * Real.sin θ *
              (⟪x, b j⟫_ℝ * (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x)) +
            2 * Real.cos θ * Real.sin θ *
              (Pθ x * mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)) γ :=
      (hint1 j).add (hint2 j)
    simp_rw [hpt_x]
    rw [integral_finsetSum _ fun j _ ↦ hint_sum j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add (hint1 j) (hint2 j), integral_const_mul, integral_const_mul]
  rw [hsum_x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hibp_j := hx_ibp j
  simp_rw [mehlerAvg_def] at hibp_j ⊢
  rw [hibp_j]
  have hint_a : Integrable (fun x ↦
      Real.cos θ * (mehlerAvg (fun z ↦ fderiv ℝ h z (b j)) θ x) ^ 2) γ := by
    refine Integrable.of_bound
      (continuous_const.mul ((hg_cont j).pow 2)).aestronglyMeasurable (B₀ ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h2 := hg_bd j x
    calc |Real.cos θ| * |mehlerAvg _ θ x| ^ 2 ≤ 1 * B₀ ^ 2 := by
          gcongr; exact Real.abs_cos_le_one θ
      _ = B₀ ^ 2 := one_mul _
  have hint_b : Integrable (fun x ↦
      Pθ x * (Real.cos θ *
        mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x)) γ := by
    refine integrable_of_poly_bound_stdGaussian (C := (A₀' + A₁' * M₁ + A₁') * B₁ + 1) (k := 1)
      ((hP_cont θ).mul (continuous_const.mul (hint_b1_cont j))).aestronglyMeasurable fun x ↦ ?_
    have h1 := hP_bd θ x; have h3 := hint_b1_bd j x
    have hx := norm_nonneg x; have hx1 : ‖x‖ ^ 1 = ‖x‖ := pow_one ‖x‖
    have hpoly : A₀' + A₁' * ‖x‖ + A₁' * M₁ ≤ (A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 1) := by
      nlinarith [hA₀'_nn, hA₁'_nn, hM₁_nn]
    rw [abs_mul]; conv_lhs => arg 2; rw [abs_mul]
    calc |Pθ x| * (|Real.cos θ| * |mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x|)
        ≤ (A₀' + A₁' * ‖x‖ + A₁' * M₁) * (1 * B₁) := by gcongr; exact Real.abs_cos_le_one θ
      _ ≤ ((A₀' + A₁' * M₁ + A₁') * (1 + ‖x‖ ^ 1)) * B₁ := by
          simpa using mul_le_mul_of_nonneg_right hpoly hB1
      _ ≤ ((A₀' + A₁' * M₁ + A₁') * B₁ + 1) * (1 + ‖x‖ ^ 1) := by nlinarith
  have h_add := integral_add hint_a hint_b
  have h_cos_pull :
      (∫ x, Pθ x * (Real.cos θ *
        mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x) ∂γ) =
      Real.cos θ * ∫ x, Pθ x *
        mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ h) z (b j) (b j)) θ x ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  simp_rw [mehlerAvg_def] at h_add h_cos_pull
  rw [h_add, integral_const_mul, h_cos_pull]
  ring

/-- Derivative of $\theta \mapsto \int (P_\theta h)^2\,d\gamma$ expressed directly in terms of the
gradient Mehler averages. -/
theorem hasDerivAt_mehlerSq {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {A₀ A₁ B₀ B₁ : ℝ} (hA : ∀ x : E, |h x| ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ h x‖ ≤ B₀)
    (hB₁ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ B₁) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, (mehlerAvg h t x) ^ 2 ∂stdGaussian E)
      (-2 * Real.sin θ * Real.cos θ *
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ h z (stdOrthonormalBasis ℝ E j)) θ x) ^ 2
            ∂stdGaussian E) θ := by
  have h1 := mehlerSq_outer_deriv hh hA hB₀ θ
  have h2 := mehlerSq_inner_ibp hh hA hB₀ hB₁ θ
  simpa only [h2] using h1

/-- **Second-order Gaussian Poincaré inequality**: for any $f \in C^3(E, \mathbb{R})$ with linear
growth, bounded first, second, and third derivatives, $\int f\,d\gamma = 0$, and
$\int Df(x)(e_j)\,d\gamma = 0$ for all basis directions $e_j$,
$2\int f^2\,d\gamma \le \sum_j \int (Df(x)e_j)^2\,d\gamma$. -/
theorem second_order_gaussian_poincare
    {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {A₀ A₁ B₀ B₁ B₂ : ℝ} (hA : ∀ x : E, |f x| ≤ A₀ + A₁ * ‖x‖)
    (hB₀ : ∀ x : E, ‖fderiv ℝ f x‖ ≤ B₀)
    (hB₁ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₁)
    (hB₂ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B₂)
    (hmean : ∫ x, f x ∂stdGaussian E = 0)
    (hgrad_mean : ∀ j : Fin (Module.finrank ℝ E),
      ∫ x, fderiv ℝ f x (stdOrthonormalBasis ℝ E j) ∂stdGaussian E = 0) :
    2 * ∫ x, (f x) ^ 2 ∂stdGaussian E ≤
      ∑ j : Fin (Module.finrank ℝ E),
        ∫ x, (fderiv ℝ f x (stdOrthonormalBasis ℝ E j)) ^ 2 ∂stdGaussian E := by
  let γ := stdGaussian E; let b := stdOrthonormalBasis ℝ E
  have hB0 : 0 ≤ B₀ := (norm_nonneg (fderiv ℝ f 0)).trans (hB₀ 0)
  have hB1 : 0 ≤ B₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hB₁ 0)
  have hB2 : 0 ≤ B₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0)).trans (hB₂ 0)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hdf_cd2 : ContDiff ℝ 2 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hdf_cd1 : ContDiff ℝ 1 (fderiv ℝ f) := hdf_cd2.of_le one_le_two
  have hddf_cd1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (contDiff_succ_iff_fderiv.mp hdf_cd2).2.2
  let F : ℝ → ℝ := fun θ ↦ ∫ x, (mehlerAvg f θ x) ^ 2 ∂γ
  let G : ℝ → ℝ := fun θ ↦
    ∑ j : Fin (Module.finrank ℝ E),
      ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ f z (b j)) θ x) ^ 2 ∂γ
  let D₂ : ℝ → ℝ := fun θ ↦
    ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
      ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z (b k) (b j)) θ x) ^ 2 ∂γ
  let Ψ : ℝ → ℝ := fun θ ↦ (Real.cos θ) ^ 2 * G θ - 2 * F θ
  have hF_deriv (θ : ℝ) : HasDerivAt F (-2 * Real.sin θ * Real.cos θ * G θ) θ :=
    hasDerivAt_mehlerSq hf2 hA hB₀ hB₁ θ
  have hG_deriv (θ : ℝ) : HasDerivAt G (-2 * Real.sin θ * Real.cos θ * D₂ θ) θ := by
    have hterm (j : Fin (Module.finrank ℝ E)) :
        HasDerivAt (fun t ↦ ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ f z (b j)) t x) ^ 2 ∂γ)
          (-2 * Real.sin θ * Real.cos θ *
            ∑ k : Fin (Module.finrank ℝ E),
              ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z (b k) (b j)) θ x) ^ 2 ∂γ) θ := by
      let fj : E → ℝ := fun z ↦ fderiv ℝ f z (b j)
      have hfj_cd : ContDiff ℝ 2 fj := hdf_cd2.clm_apply contDiff_const
      have hfj_fd (z : E) : fderiv ℝ fj z = (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
          (fderiv ℝ (fderiv ℝ f) z) := by
        ext v; exact fderiv_eval_fderiv hdf_cd1 z v (b j)
      have hfj_fd2 (z : E) : fderiv ℝ (fderiv ℝ fj) z =
          ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ)
            (ContinuousLinearMap.apply ℝ ℝ (b j))).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z) := by
        have heq : fderiv ℝ fj = fun w ↦
            (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (fderiv ℝ (fderiv ℝ f) w) :=
          funext hfj_fd
        rw [heq]
        let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
          (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ) (ContinuousLinearMap.apply ℝ ℝ (b j))
        have hcomp : (fun w ↦ (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
            (fderiv ℝ (fderiv ℝ f) w)) = L ∘ fderiv ℝ (fderiv ℝ f) := rfl
        rw [hcomp, (L.hasFDerivAt.comp z
          (hddf_cd1.differentiable one_ne_zero z).hasFDerivAt).fderiv]
      have hsub := hasDerivAt_mehlerSq (h := fj) hfj_cd
        (A₀ := B₀) (A₁ := 0) (B₀ := B₁) (B₁ := B₂)
        (fun z ↦ by simpa using abs_clm_unit_le (hB₀ z) (b.orthonormal.1 j))
        (fun z ↦ by
          rw [hfj_fd]
          refine ContinuousLinearMap.opNorm_le_bound _ hB1 fun v ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
          exact abs_clm2_apply_unit_le (hB₁ z) v (b.orthonormal.1 j))
        (fun z ↦ by
          rw [hfj_fd2]
          refine ContinuousLinearMap.opNorm_le_bound _ hB2 fun v ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB2 (norm_nonneg v)) fun w ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
            ContinuousLinearMap.apply_apply]
          have hB2v : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z v‖ ≤ B₂ * ‖v‖ :=
            (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z).le_opNorm v |>.trans
              (mul_le_mul_of_nonneg_right (hB₂ z) (norm_nonneg v))
          exact abs_clm2_apply_unit_le hB2v w (b.orthonormal.1 j)) θ
      rwa [show (∑ k : Fin (Module.finrank ℝ E),
            ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ fj z (b k)) θ x) ^ 2 ∂γ) =
          ∑ k : Fin (Module.finrank ℝ E),
            ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z (b k) (b j)) θ x) ^ 2 ∂γ from
        Finset.sum_congr rfl fun k _ ↦ by
          congr 2 with x; congr 1
          simp only [mehlerAvg_def, hfj_fd, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply]] at hsub
    have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j
    have hG_eq : (∑ j : Fin (Module.finrank ℝ E),
        fun t ↦ ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ f z (b j)) t x) ^ 2 ∂γ) = G := by
      ext t; simp [G]
    rw [hG_eq] at hsum
    refine hsum.congr_deriv (by dsimp only [D₂]; rw [Finset.mul_sum])
  have hpoinc_step (θ : ℝ) : G θ ≤ (Real.cos θ) ^ 2 * D₂ θ := by
    have h1 (j : Fin (Module.finrank ℝ E)) :
        ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ f z (b j)) θ x) ^ 2 ∂γ ≤
          (Real.cos θ) ^ 2 * ∑ k : Fin (Module.finrank ℝ E),
            ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z (b k) (b j)) θ x) ^ 2 ∂γ := by
      let fj : E → ℝ := fun z ↦ fderiv ℝ f z (b j)
      have hfj_cd : ContDiff ℝ 1 fj := hdf_cd1.clm_apply contDiff_const
      have hfj_fd (z v : E) : fderiv ℝ fj z v = fderiv ℝ (fderiv ℝ f) z v (b j) :=
        fderiv_eval_fderiv hdf_cd1 z v (b j)
      have hfj_bd (z : E) : |fj z| ≤ B₀ := abs_clm_unit_le (hB₀ z) (b.orthonormal.1 j)
      have hdfj_bd (z : E) : ‖fderiv ℝ fj z‖ ≤ B₁ :=
        ContinuousLinearMap.opNorm_le_bound _ hB1 fun v ↦ by
          rw [hfj_fd]; exact abs_clm2_apply_unit_le (hB₁ z) v (b.orthonormal.1 j)
      let gj : E → ℝ := mehlerAvg fj θ
      have hgj_cd : ContDiff ℝ 1 gj := contDiff_one_mehlerAvg hfj_cd
        (A₀ := B₀) (A₁ := 0) (B₀ := B₁) (fun z ↦ by simpa using hfj_bd z) hdfj_bd θ
      have hgj_bd (x : E) : |gj x| ≤ B₀ :=
        abs_mehlerAvg_le_of_bounded (by fun_prop) hfj_bd θ x
      have hgj_fd (x v : E) :
          fderiv ℝ gj x v =
            Real.cos θ * mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z v (b j)) θ x := by
        rw [(hasFDerivAt_mehlerAvg hfj_cd (A₀ := B₀) (A₁ := 0) (B₀ := B₁)
          (fun z ↦ by simpa using hfj_bd z) hdfj_bd θ x).fderiv,
          smul_apply, smul_eq_mul]
        congr 1
        have hint : Integrable (fun y ↦ fderiv ℝ fj (Real.cos θ • x + Real.sin θ • y)) γ :=
          Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B₁
            (ae_of_all _ fun y ↦ hdfj_bd _)
        rw [ContinuousLinearMap.integral_apply hint v, mehlerAvg_def]
        exact integral_congr_ae (ae_of_all _ fun y ↦ hfj_fd _ v)
      have hdgj_bd (x : E) : ‖fderiv ℝ gj x‖ ≤ B₁ := by
        refine ContinuousLinearMap.opNorm_le_bound _ hB1 fun v ↦ ?_
        rw [hgj_fd]
        have hint_b1 : |mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z v (b j)) θ x| ≤ B₁ * ‖v‖ :=
          abs_mehlerAvg_le_of_bounded (by fun_prop)
            (fun z ↦ abs_clm2_apply_unit_le (hB₁ z) v (b.orthonormal.1 j)) θ x
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.cos θ| * |mehlerAvg _ θ x| ≤ 1 * (B₁ * ‖v‖) :=
              mul_le_mul (Real.abs_cos_le_one θ) hint_b1 (abs_nonneg _) zero_le_one
          _ = B₁ * ‖v‖ := one_mul _
      have hgj_mem : MemLp gj 2 γ :=
        MemLp.of_bound hgj_cd.continuous.aestronglyMeasurable B₀
          (ae_of_all _ fun x ↦ by simpa using hgj_bd x)
      have hgj_mean : ∫ x, gj x ∂γ = 0 := by
        rw [integral_mehlerAvg
          (Integrable.of_bound hfj_cd.continuous.aestronglyMeasurable B₀
            (ae_of_all _ fun z ↦ hfj_bd z)) θ, hgrad_mean j]
      have hpi := variance_le_sum_fderiv_sq_stdGaussian hgj_cd hgj_bd hdgj_bd
      rw [variance_eq_sub hgj_mem, hgj_mean] at hpi
      simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at hpi
      refine hpi.trans (le_of_eq ?_)
      simp_rw [hgj_fd, mul_pow, integral_const_mul]
      rw [← Finset.mul_sum]
    calc G θ ≤ ∑ j : Fin (Module.finrank ℝ E), (Real.cos θ) ^ 2 *
          ∑ k : Fin (Module.finrank ℝ E),
            ∫ x, (mehlerAvg (fun z ↦ fderiv ℝ (fderiv ℝ f) z (b k) (b j)) θ x) ^ 2 ∂γ :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (Real.cos θ) ^ 2 * D₂ θ := by simp only [D₂, Finset.mul_sum]
  have hnegΨ_deriv (θ : ℝ) :
      HasDerivAt (fun t ↦ -Ψ t)
        (2 * Real.sin θ * Real.cos θ * ((Real.cos θ) ^ 2 * D₂ θ - G θ)) θ := by
    have hcos_sq : HasDerivAt (fun t ↦ (Real.cos t) ^ 2)
        (2 * Real.cos θ * (-Real.sin θ)) θ :=
      ((Real.hasDerivAt_cos θ).fun_pow 2).congr_deriv (by ring)
    exact ((hcos_sq.mul (hG_deriv θ)).sub ((hF_deriv θ).const_mul 2)).neg.congr_deriv (by ring)
  have hmono : MonotoneOn (fun t ↦ -Ψ t) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ _ ↦ (hnegΨ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hnegΨ_deriv θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [(hnegΨ_deriv θ).deriv]; rw [interior_Icc] at hθ
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hsin) hcos)
      (sub_nonneg.mpr (hpoinc_step θ))
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hend := hmono ⟨le_rfl, hpi2⟩ ⟨hpi2, le_rfl⟩ hpi2
  have hΨ_pi2 : Ψ (Real.pi / 2) = 0 := by
    simp [Ψ, F, mehlerAvg_pi_div_two, hmean, Real.cos_pi_div_two]
  have hΨ_0 : Ψ 0 =
      (∑ j : Fin (Module.finrank ℝ E),
        ∫ x, (fderiv ℝ f x (b j)) ^ 2 ∂γ) - 2 * ∫ x, (f x) ^ 2 ∂γ := by
    simp [Ψ, G, F, mehlerAvg_zero]
  linarith

end SecondOrderPoincare

end Papers.arxiv_2405_01441
