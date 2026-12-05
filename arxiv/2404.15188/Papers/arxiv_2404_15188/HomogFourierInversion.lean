module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2404_15188.AngularFourier
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Constants

import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.PowerSymbols
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Homogeneous Fourier Inversion, Norm Powers, and Linear Change of Variables

Formalizes distributional and pointwise Fourier inversion, norm-power transforms, and linear
change-of-variables identities for smooth homogeneous functions under standard Lean axioms on
`EuclideanSpace ℝ (Fin n)`:

1. **Distributional identification and pointwise inversion**:
   `angularFourierDist_homogTemperedDist_eq` and `homogFourier_homogFourier_of_even`.
2. **Normalization constant $c_n$ and Euclidean norm powers**:
   `paperConstC`, `paperConstC_pos`, `homogFourierConst_neg_one_eq_paperConstC`,
   `contDiffOn_norm_rpow`, `homogFourier_norm_rpow`, and `homogFourier_inv_norm`.
3. **Linear and orthogonal change of variables**:
   `homogFourier_comp_linearEquiv`, `homogFourier_comp_linearIsometryEquiv`, and
   `homogFourier_inv_norm_comp_linearEquiv`.

## Main declarations

- `Papers.arxiv_2404_15188.angularFourierDist_homogTemperedDist_eq`
- `Papers.arxiv_2404_15188.homogFourier_homogFourier_of_even`
- `Papers.arxiv_2404_15188.paperConstC`
- `Papers.arxiv_2404_15188.paperConstC_pos`
- `Papers.arxiv_2404_15188.homogFourierConst_neg_one_eq_paperConstC`
- `Papers.arxiv_2404_15188.contDiffOn_norm_rpow`
- `Papers.arxiv_2404_15188.homogFourier_norm_rpow`
- `Papers.arxiv_2404_15188.homogFourier_inv_norm`
- `Papers.arxiv_2404_15188.homogFourier_comp_linearEquiv`
- `Papers.arxiv_2404_15188.homogFourier_comp_linearIsometryEquiv`
- `Papers.arxiv_2404_15188.homogFourier_inv_norm_comp_linearEquiv`

## Source correspondence

`main.tex`, Section 2 (`Preliminaries`, lines 135–154):
- Lines 135–136 (distributional identification and inversion):
  `angularFourierDist_homogTemperedDist_eq`, `homogFourier_homogFourier_of_even`.
- Lines 143–154, `\eqref{EuclNorm}`, `\eqref{cn}`, `\eqref{LinTran}` (eqs. (2)–(4)):
  `paperConstC`, `homogFourierConst_neg_one_eq_paperConstC`, `homogFourier_inv_norm`,
  `homogFourier_comp_linearEquiv`, `homogFourier_comp_linearIsometryEquiv`,
  `homogFourier_inv_norm_comp_linearEquiv`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2404_15188

/-! ### Section 1: Distributional identification and pointwise Fourier inversion -/

/-- **Distributional identification of the homogeneous angular Fourier transform**: for a smooth
even function $f$ on $\mathbb{R}^n \setminus \{0\}$ positively homogeneous of degree $-k$
($0 < k < n$), the distributional angular Fourier transform of $T_f$ equals $T_{\widehat{f}}$. -/
theorem angularFourierDist_homogTemperedDist_eq {n : ℕ} {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (hf_even : ∀ x, f (-x) = f x) :
    angularFourierDist (homogTemperedDist hk_pos hk_lt f hf_smooth.continuousOn hf_hom) =
      homogTemperedDist (by linarith : 0 < (n : ℝ) - k) (by linarith : (n : ℝ) - k < (n : ℝ))
        (homogFourier f)
        (by
          have hn_pos : 0 < n := by
            by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
          have : NeZero n := ⟨hn_pos.ne'⟩
          exact (contDiffOn_homogFourier (by linarith) hf_smooth hf_hom).continuousOn)
        (fun t ht ξ hξ ↦ by
          have hn_pos : 0 < n := by
            by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
          have : NeZero n := ⟨hn_pos.ne'⟩
          simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using
            homogFourier_smul_pos hk_lt hf_smooth hf_hom ht hξ) := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hα : -(n : ℝ) < -k := by linarith
  ext φ
  rw [angularFourierDist_apply, homogTemperedDist_apply, homogTemperedDist_apply]
  -- Step 1: cutoff approximation along m ↦ (m + 1 : ℝ) on the LHS
  let χ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun R x ↦ stdBump n (R⁻¹ • x)
  have hχ_le_one : ∀ R x, |χ R x| ≤ 1 := fun R x ↦ by
    rw [abs_of_nonneg (stdBump n).nonneg]
    exact (stdBump n).le_one
  have hLHS_lim : Tendsto (fun m : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
      angularFourierSchwartz φ x * ((χ ((m : ℝ) + 1) x * f x : ℝ) : ℂ)) atTop
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n), angularFourierSchwartz φ x * (f x : ℂ))) := by
    have hint_base := integrable_schwartz_mul_homog hk_pos hk_lt hf_smooth.continuousOn hf_hom
      (angularFourierSchwartz φ)
    have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖angularFourierSchwartz φ x * (f x : ℂ)‖)
      (fun m ↦ ?_) hint_base.norm (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · refine (((Complex.continuous_ofReal.comp ((stdBump n).continuous.comp
          (continuous_id.const_smul (((m : ℝ) + 1)⁻¹)))).aestronglyMeasurable).mul
          hint_base.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, Function.comp_apply, Pi.smul_apply, id_eq, χ]
      push_cast; ring
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      calc ‖angularFourierSchwartz φ x‖ * (|χ ((m : ℝ) + 1) x| * |f x|)
          ≤ ‖angularFourierSchwartz φ x‖ * (1 * |f x|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hχ_le_one _ x) (abs_nonneg _)) (norm_nonneg _)
        _ = ‖angularFourierSchwartz φ x‖ * |f x| := by ring
    · filter_upwards [h0_ae] with x _
      have htend_atTop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      have htend_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp htend_atTop
      have htend0 : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ : ℝ) • x) atTop (𝓝 0) := by
        simpa using htend_inv.smul_const x
      have hχ1 : (fun m : ℕ ↦ χ ((m : ℝ) + 1) x) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
        htend0.eventually (stdBump n).eventuallyEq_one
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ1] with m hm1
      rw [hm1, one_mul]
  -- Step 2: Fubini identity for R > 0
  let I_one : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    ∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ)) • (stdBump n x • (f x : ℂ))
  let I_R : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun R ξ ↦
    ∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (χ R x • (f x : ℂ))
  have hfC_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x : ℂ)) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf_smooth
  have hFubini : ∀ R : ℝ, 0 < R →
      (∫ x : EuclideanSpace ℝ (Fin n),
        angularFourierSchwartz φ x * ((χ R x * f x : ℝ) : ℂ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), φ ξ * I_R R ξ := fun R hR ↦ by
    have hχ_supp : HasCompactSupport (χ R) :=
      (stdBump n).hasCompactSupport.comp_homeomorph
        (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
    have hχ_cont : Continuous (χ R) := (stdBump n).continuous.comp (continuous_id.const_smul R⁻¹)
    have hint_χf := MeasureTheory.integrable_cutoff_smul_homog hα
      hfC_smooth.continuousOn
      (homog_complex_ofReal_comp hf_hom) hχ_supp hχ_cont
    let F_prod : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun p ↦
      φ p.2 * Complex.exp (-Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * ((χ R p.1 * f p.1 : ℝ) : ℂ)
    have hprod_int : Integrable F_prod (volume.prod volume) := by
      have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖χ R p.1 • (f p.1 : ℂ)‖ * ‖φ p.2‖) (volume.prod volume) :=
        hint_χf.norm.mul_prod φ.integrable.norm
      have hmeas_prod : AEStronglyMeasurable F_prod (volume.prod volume) := by
        have h1 : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              φ p.2 * Complex.exp (-Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))) (volume.prod volume) :=
          (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            φ p.2 * Complex.exp (-Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))).aestronglyMeasurable
        have h2 : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              ((χ R p.1 * f p.1 : ℝ) : ℂ)) (volume.prod volume) := by
          refine (hint_χf.aestronglyMeasurable.comp_fst).congr
            (Eventually.of_forall fun p ↦ ?_)
          dsimp only [Complex.real_smul]; push_cast; rfl
        exact h1.mul h2
      refine hdom.mono' hmeas_prod (Eventually.of_forall fun p ↦ ?_)
      dsimp only [F_prod]
      rw [norm_mul, norm_mul, show -Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) =
          ((-⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm ‖φ p.2‖]
      rw [Complex.real_smul]; push_cast; rfl
    calc (∫ x, angularFourierSchwartz φ x * ((χ R x * f x : ℝ) : ℂ))
        = ∫ x, ∫ ξ, F_prod (x, ξ) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only [F_prod]
            rw [angularFourierSchwartz_apply, ← integral_mul_const]
      _ = ∫ ξ, ∫ x, F_prod (x, ξ) := integral_integral_swap hprod_int
      _ = ∫ ξ, φ ξ * I_R R ξ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
            dsimp only [F_prod, I_R]
            simp_rw [mul_assoc (φ ξ)]
            rw [integral_const_mul]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only [Complex.real_smul, smul_eq_mul]
            push_cast; ring
  -- Step 3: uniform domination of I_R R ξ by C_dom * ‖ξ‖^(-(n - k))
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := MeasureTheory.exists_bound_norm_fourier_cutoff_homog hα
    hfC_smooth.continuousOn
    (homog_complex_ofReal_comp hf_hom) (stdBump n).hasCompactSupport (stdBump n).continuous
  let M_deg : ℕ := ⌈(n : ℝ) - k⌉₊ + 1
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    MeasureTheory.exists_bound_norm_fourier_cutoff_sub_homogPrincipalSymbol hα
      hfC_smooth (homog_complex_ofReal_comp hf_hom)
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one M_deg
  obtain ⟨M_sym, hM_sym_nn, hM_sym⟩ := exists_norm_bound_of_homog (k := (n : ℝ) - k)
    (contDiffOn_homogFourier hα hf_smooth hf_hom).continuousOn
    (fun t ht ξ hξ ↦ by
      simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using
        homogFourier_smul_pos hk_lt hf_smooth hf_hom ht hξ)
  let C_dom : ℝ := B₀ + C₁ + M_sym
  have hI_one_bd : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      ‖I_one y‖ ≤ C_dom * ‖y‖ ^ (-(n : ℝ) + k) := fun y hy ↦ by
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    by_cases hy1 : ‖y‖ ≤ 1
    · have hrp_ge : 1 ≤ ‖y‖ ^ (-(n : ℝ) + k) := by
        rw [show (1 : ℝ) = 1 ^ (-(n : ℝ) + k) by rw [Real.one_rpow]]
        exact Real.rpow_le_rpow_of_nonpos hy_pos hy1 (by linarith)
      calc ‖I_one y‖ ≤ B₀ := hB₀ y
        _ ≤ C_dom := by dsimp [C_dom]; linarith
        _ = C_dom * 1 := (mul_one _).symm
        _ ≤ C_dom * ‖y‖ ^ (-(n : ℝ) + k) :=
            mul_le_mul_of_nonneg_left hrp_ge (by dsimp [C_dom]; positivity)
    · push Not at hy1
      have hsub := hC₁ y hy1.le
      have hsym_eq := homogPrincipalSymbol_of_even hα hf_smooth hf_hom hf_even y
      have hsym_bd : ‖MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) y‖ ≤
          M_sym * ‖y‖ ^ (-(n : ℝ) + k) := by
        rw [hsym_eq, Complex.norm_real, Real.norm_eq_abs,
          show -(n : ℝ) + k = -((n : ℝ) - k) by ring]
        exact hM_sym y hy
      have hrp_le : ‖y‖ ^ (-(M_deg : ℝ)) ≤ ‖y‖ ^ (-(n : ℝ) + k) := by
        refine Real.rpow_le_rpow_of_exponent_le hy1.le ?_
        have := Nat.le_ceil ((n : ℝ) - k); push_cast [M_deg]; linarith
      calc ‖I_one y‖
          = ‖(I_one y - MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) y) +
              MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) y‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖I_one y - MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) y‖ +
              ‖MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) y‖ :=
            norm_add_le _ _
        _ ≤ C₁ * ‖y‖ ^ (-(M_deg : ℝ)) + M_sym * ‖y‖ ^ (-(n : ℝ) + k) :=
            add_le_add hsub hsym_bd
        _ ≤ C₁ * ‖y‖ ^ (-(n : ℝ) + k) + M_sym * ‖y‖ ^ (-(n : ℝ) + k) :=
            add_le_add (mul_le_mul_of_nonneg_left hrp_le hC₁_nn) le_rfl
        _ ≤ C_dom * ‖y‖ ^ (-(n : ℝ) + k) := by
            have : 0 ≤ B₀ * ‖y‖ ^ (-(n : ℝ) + k) := mul_nonneg hB₀_nn (by positivity)
            dsimp [C_dom]; linarith
  have hI_R_scale : ∀ R : ℝ, 0 < R → ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ‖I_R R ξ‖ ≤ C_dom * ‖ξ‖ ^ (-(n : ℝ) + k) := fun R hR ξ hξ ↦ by
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let g_sc : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
      Complex.exp (-Complex.I * (⟪y, R • ξ⟫_ℝ : ℂ)) • (stdBump n y • (f y : ℂ))
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume) g_sc R⁻¹
      (hR := (inv_pos.mpr hR).le)
    rw [finrank_euclideanSpace_fin] at hcomp
    have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    have hae : (fun x ↦ g_sc (R⁻¹ • x)) =ᵐ[volume] fun x ↦
        (R⁻¹ ^ (-k)) •
          (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (χ R x • (f x : ℂ))) := by
      filter_upwards [h0_ae] with x hx0
      dsimp only [g_sc, χ]
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hR.ne',
        hf_hom R⁻¹ (inv_pos.mpr hR) x hx0]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [integral_congr_ae hae, integral_smul] at hcomp
    have hsc : I_R R ξ = (R ^ ((n : ℝ) - k)) • I_one (R • ξ) := by
      have hc := congrArg (fun v : ℂ ↦ ((R⁻¹) ^ k) • v) hcomp
      rw [smul_smul, ← Real.rpow_add (inv_pos.mpr hR), add_neg_cancel, Real.rpow_zero,
        one_smul, smul_smul, inv_pow, inv_inv, ← Real.rpow_natCast R n,
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_add hR,
        show -k + (n : ℝ) = (n : ℝ) - k by ring] at hc
      exact hc
    rw [hsc, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc R ^ ((n : ℝ) - k) * ‖I_one (R • ξ)‖
        ≤ R ^ ((n : ℝ) - k) * (C_dom * ‖R • ξ‖ ^ (-(n : ℝ) + k)) :=
          mul_le_mul_of_nonneg_left (hI_one_bd (R • ξ) (smul_ne_zero hR.ne' hξ)) (by positivity)
      _ = C_dom * ‖ξ‖ ^ (-(n : ℝ) + k) := by
          rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le hξ_pos.le,
            show R ^ ((n : ℝ) - k) * (C_dom * (R ^ (-(n : ℝ) + k) * ‖ξ‖ ^ (-(n : ℝ) + k))) =
              C_dom * (R ^ ((n : ℝ) - k) * R ^ (-(n : ℝ) + k)) * ‖ξ‖ ^ (-(n : ℝ) + k) by ring,
            ← Real.rpow_add hR, show (n : ℝ) - k + (-(n : ℝ) + k) = 0 by ring,
            Real.rpow_zero, mul_one]
  -- Step 4: Dominated convergence along m ↦ (m + 1 : ℝ) on the RHS
  have hRHS_lim : Tendsto (fun m : ℕ ↦
        ∫ ξ : EuclideanSpace ℝ (Fin n), φ ξ * I_R ((m : ℝ) + 1) ξ) atTop
      (𝓝 (∫ ξ : EuclideanSpace ℝ (Fin n), φ ξ * (homogFourier f ξ : ℂ))) := by
    let g_dom : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
      if ξ = 0 then 0 else C_dom * ‖ξ‖ ^ (-((n : ℝ) - k))
    have hg_dom_cont : ContinuousOn g_dom {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
      refine ContinuousOn.congr (f := fun ξ ↦ C_dom * ‖ξ‖ ^ (-((n : ℝ) - k))) ?_
        fun ξ hξ ↦ by simp [g_dom, Set.mem_compl_singleton_iff.mp hξ]
      refine continuousOn_const.mul ?_
      exact (continuous_norm.continuousOn.rpow_const fun ξ hξ ↦
        Or.inl (norm_ne_zero_iff.mpr hξ))
    have hg_dom_hom : ∀ t : ℝ, 0 < t → ∀ ξ ≠ (0 : EuclideanSpace ℝ (Fin n)),
        g_dom (t • ξ) = t ^ (-((n : ℝ) - k)) * g_dom ξ := fun t ht ξ hξ ↦ by
      simp only [g_dom, smul_ne_zero ht.ne' hξ, hξ, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_pos_iff.mpr hξ).le]
      ring
    have hint_dom := (integrable_schwartz_mul_homog (by linarith : 0 < (n : ℝ) - k)
      (by linarith : (n : ℝ) - k < (n : ℝ)) hg_dom_cont hg_dom_hom φ).norm
    have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖φ ξ * (g_dom ξ : ℂ)‖) (fun m ↦ ?_) hint_dom (fun m ↦ ?_) ?_
    · have hR_pos : 0 < (m : ℝ) + 1 := by positivity
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (I_R ((m : ℝ) + 1)) := by
        let ζR : EuclideanSpace ℝ (Fin n) → ℝ := χ ((m : ℝ) + 1)
        have hζR_supp : HasCompactSupport ζR :=
          (stdBump n).hasCompactSupport.comp_homeomorph
            (Homeomorph.smul (Units.mk0 ((m : ℝ) + 1)⁻¹ (inv_ne_zero hR_pos.ne')))
        have hζR_cd : ContDiff ℝ (⊤ : ℕ∞) ζR :=
          (stdBump n).contDiff.comp (contDiff_id.const_smul (((m : ℝ) + 1)⁻¹))
        have hζR_one : ζR =ᶠ[𝓝 0] 1 := by
          have hsc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
              (((m : ℝ) + 1)⁻¹ : ℝ) • x) := continuous_id.const_smul (((m : ℝ) + 1)⁻¹)
          have ht : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
              (((m : ℝ) + 1)⁻¹ : ℝ) • x) (𝓝 0) (𝓝 0) := by
            simpa using hsc_cont.tendsto 0
          exact ht.eventually (stdBump n).eventuallyEq_one
        exact MeasureTheory.contDiff_fourier_cutoff_homog hα
          hfC_smooth
          (homog_complex_ofReal_comp hf_hom) hζR_supp hζR_cd hζR_one
      exact (φ.continuous.mul hcd.continuous).aestronglyMeasurable
    · have hR_pos : 0 < (m : ℝ) + 1 := by positivity
      filter_upwards [h0_ae] with ξ hξ0
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hg_nn : 0 ≤ g_dom ξ := by
        simp only [g_dom, Set.mem_compl_singleton_iff.mp hξ0, ↓reduceIte]
        have : 0 ≤ C_dom := by dsimp [C_dom]; positivity
        positivity
      rw [abs_of_nonneg hg_nn]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [g_dom, Set.mem_compl_singleton_iff.mp hξ0, ↓reduceIte,
        show -((n : ℝ) - k) = -(n : ℝ) + k by ring]
      exact hI_R_scale ((m : ℝ) + 1) hR_pos ξ hξ0
    · filter_upwards [h0_ae] with ξ hξ0
      have htend_atTop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      have hlim_I := (MeasureTheory.tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol hα
        hfC_smooth (homog_complex_ofReal_comp hf_hom)
        (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ0).comp
        htend_atTop
      rw [homogPrincipalSymbol_of_even hα hf_smooth hf_hom hf_even ξ] at hlim_I
      exact tendsto_const_nhds.mul hlim_I
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun m ↦
    (hFubini ((m : ℝ) + 1) (by positivity)).symm)

/-- Two continuous functions on $\mathbb{R}^n \setminus \{0\}$ of degree $-k$ ($0 < k < n$) that
define the same homogeneous tempered distribution coincide at every $x \neq 0$. -/
private lemma eq_on_compl_zero_of_homogTemperedDist_eq {n : ℕ} {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁_cont : ContinuousOn f₁ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf₁_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f₁ (t • x) = t ^ (-k) * f₁ x)
    (hf₂_cont : ContinuousOn f₂ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf₂_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f₂ (t • x) = t ^ (-k) * f₂ x)
    (hint_eq : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∫ y : EuclideanSpace ℝ (Fin n), φ y * (f₁ y : ℂ)) =
        ∫ y : EuclideanSpace ℝ (Fin n), φ y * (f₂ y : ℂ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    f₁ x = f₂ x := by
  by_contra hne
  wlog hlt : f₂ x < f₁ x generalizing f₁ f₂
  · exact this hf₂_cont hf₂_hom hf₁_cont hf₁_hom (fun φ ↦ (hint_eq φ).symm)
      (Ne.symm (show f₁ x ≠ f₂ x from hne))
      (lt_of_le_of_ne (not_lt.mp hlt) (show f₁ x ≠ f₂ x from hne))
  let δ : ℝ := (f₁ x - f₂ x) / 2
  have hδ_def : f₁ x - f₂ x = 2 * δ := by dsimp [δ]; ring
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hlt)
  have hcont_at : ContinuousAt (fun y ↦ f₁ y - f₂ y) x :=
    (hf₁_cont.sub hf₂_cont).continuousAt (isOpen_compl_singleton.mem_nhds hx)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_at δ hδ_pos
  let r' : ℝ := min (r / 2) (‖x‖ / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos hr_pos) (half_pos (norm_pos_iff.mpr hx))
  let b : ContDiffBump x := ⟨r' / 2, r', half_pos hr'_pos, half_lt_self hr'_pos⟩
  let bC : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (b y : ℂ)
  have hbC_supp : HasCompactSupport bC := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hbC_cd : ContDiff ℝ (⊤ : ℕ∞) bC := Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hbC_supp.toSchwartzMap hbC_cd
  have hφ_apply : ∀ y, φ y = (b y : ℂ) := fun y ↦
    HasCompactSupport.toSchwartzMap_toFun hbC_supp hbC_cd y
  have hint₁ := integrable_schwartz_mul_homog hk_pos hk_lt hf₁_cont hf₁_hom φ
  have hint₂ := integrable_schwartz_mul_homog hk_pos hk_lt hf₂_cont hf₂_hom φ
  have hfn_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      (φ y * (f₁ y : ℂ) - φ y * (f₂ y : ℂ)).re = b y * (f₁ y - f₂ y) := fun y ↦ by
    rw [hφ_apply, ← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdiff_zero : ∫ y : EuclideanSpace ℝ (Fin n), b y * (f₁ y - f₂ y) = 0 := by
    have hsubC : (∫ y, (φ y * (f₁ y : ℂ) - φ y * (f₂ y : ℂ))) = 0 := by
      rw [integral_sub hint₁ hint₂, hint_eq φ, sub_self]
    have hre : (∫ y, (φ y * (f₁ y : ℂ) - φ y * (f₂ y : ℂ)).re) =
        (∫ y, (φ y * (f₁ y : ℂ) - φ y * (f₂ y : ℂ))).re :=
      Complex.reCLM.integral_comp_comm (hint₁.sub hint₂)
    rw [hsubC, Complex.zero_re] at hre
    exact (integral_congr_ae (Eventually.of_forall fun y ↦ (hfn_eq y).symm)).trans hre
  have hint_real : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ b y * (f₁ y - f₂ y)) :=
    (Complex.reCLM.integrable_comp (hint₁.sub hint₂)).congr
      (Eventually.of_forall fun y ↦ hfn_eq y)
  have hnonneg : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ b y * (f₁ y - f₂ y) := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x r'
    · have hy_r : dist y x < r := hy.trans_le ((min_le_left _ _).trans (half_le_self hr_pos.le))
      have hd := abs_lt.mp (by simpa only [Real.dist_eq] using hr_ball hy_r)
      have hpos_diff : 0 < f₁ y - f₂ y := by linarith [hd.1, hδ_def]
      exact mul_nonneg b.nonneg hpos_diff.le
    · have hnot : y ∉ Function.support b := by rwa [b.support_eq]
      rw [Function.notMem_support.mp hnot, zero_mul]
  have hlower : δ * volume.real (Metric.ball x (r' / 2)) ≤
      ∫ y : EuclideanSpace ℝ (Fin n), b y * (f₁ y - f₂ y) := by
    calc δ * volume.real (Metric.ball x (r' / 2))
        = ∫ _ in Metric.ball x (r' / 2), δ := by simp [mul_comm]
      _ ≤ ∫ y in Metric.ball x (r' / 2), b y * (f₁ y - f₂ y) := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hint_real.integrableOn Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
          have hb1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
          have hy_r : dist y x < r := (hy.trans (half_lt_self hr'_pos)).trans_le
            ((min_le_left _ _).trans (half_le_self hr_pos.le))
          have hd := abs_lt.mp (by simpa only [Real.dist_eq] using hr_ball hy_r)
          rw [hb1, one_mul]
          linarith [hd.1, hδ_def]
      _ ≤ ∫ y, b y * (f₁ y - f₂ y) :=
          setIntegral_le_integral hint_real (Eventually.of_forall hnonneg)
  have hvol_pos : 0 < volume.real (Metric.ball x (r' / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x (half_pos hr'_pos)).ne' measure_ball_lt_top.ne
  linarith [mul_pos hδ_pos hvol_pos]

/-- **Pointwise Fourier inversion for smooth even homogeneous functions**: for every smooth even
function $f$ on $\mathbb{R}^n \setminus \{0\}$ positively homogeneous of degree $-k$ ($0 < k < n$)
and every $x \neq 0$, $\widehat{\widehat{f}}(x) = (2\pi)^n f(x)$. -/
theorem homogFourier_homogFourier_of_even {n : ℕ} {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (hf_even : ∀ x, f (-x) = f x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    homogFourier (homogFourier f) x = (2 * Real.pi) ^ n * f x := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hα : -(n : ℝ) < -k := by linarith
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier f) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier hα hf_smooth hf_hom
  have hF_hom : ∀ t : ℝ, 0 < t → ∀ ξ ≠ (0 : EuclideanSpace ℝ (Fin n)),
      homogFourier f (t • ξ) = t ^ (-((n : ℝ) - k)) * homogFourier f ξ := fun t ht ξ hξ ↦ by
    simpa [show -((n : ℝ) - k) = -(n : ℝ) + k by ring] using
      homogFourier_smul_pos hk_lt hf_smooth hf_hom ht hξ
  have hF_even : ∀ ξ, homogFourier f (-ξ) = homogFourier f ξ :=
    homogFourier_neg_arg_of_even hα hf_smooth hf_hom hf_even
  have hFF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier (homogFourier f))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (by linarith) hF_smooth hF_hom
  have hFF_hom : ∀ t : ℝ, 0 < t → ∀ z ≠ (0 : EuclideanSpace ℝ (Fin n)),
      homogFourier (homogFourier f) (t • z) = t ^ (-k) * homogFourier (homogFourier f) z :=
    fun t ht z hz ↦ by
      simpa [show -(n : ℝ) + ((n : ℝ) - k) = -k by ring] using
        homogFourier_smul_pos (by linarith : (n : ℝ) - k < (n : ℝ)) hF_smooth hF_hom ht hz
  have hdist1 := angularFourierDist_homogTemperedDist_eq hk_pos hk_lt hf_smooth hf_hom hf_even
  have hdist2 := angularFourierDist_homogTemperedDist_eq
    (by linarith : 0 < (n : ℝ) - k) (by linarith : (n : ℝ) - k < (n : ℝ))
    hF_smooth hF_hom hF_even
  have hinv := angularFourierDist_angularFourierDist_of_even
    (isEvenDist_homogTemperedDist hk_pos hk_lt hf_smooth.continuousOn hf_hom hf_even)
  refine eq_on_compl_zero_of_homogTemperedDist_eq (f₁ := homogFourier (homogFourier f))
    (f₂ := fun z ↦ (2 * Real.pi) ^ n * f z) hk_pos hk_lt hFF_smooth.continuousOn hFF_hom
    (continuousOn_const.mul hf_smooth.continuousOn)
    (fun t ht z hz ↦ by rw [hf_hom t ht z hz]; ring) (fun φ ↦ ?_) hx
  have heval := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ↦ T φ) hinv
  rw [hdist1, hdist2] at heval
  have hsmul_eval : (((2 * Real.pi : ℂ) ^ n) •
      homogTemperedDist hk_pos hk_lt f hf_smooth.continuousOn hf_hom) φ =
      ((2 * Real.pi : ℂ) ^ n) *
        homogTemperedDist hk_pos hk_lt f hf_smooth.continuousOn hf_hom φ := rfl
  rw [hsmul_eval, homogTemperedDist_apply, homogTemperedDist_apply] at heval
  rw [heval, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; push_cast; ring

/-! ### Section 2: Normalization constant $c_n$, norm powers, and linear change of variables -/

/-- The positive Fourier normalization constant $c_n = 2^{n-1} \pi^{(n-1)/2} \Gamma((n-1)/2)$ for
the $(-1)$-homogeneous Euclidean norm power $x \mapsto \|x\|^{-1}$ on $\mathbb{R}^n$ ($n \ge 2$). -/
def paperConstC (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n - 1) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2)

/-- Definitional unfolding of `paperConstC`. -/
theorem paperConstC_def (n : ℕ) :
    paperConstC n =
      (2 : ℝ) ^ (n - 1) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) := by
  rfl

/-- Strictly positive sign of `paperConstC n` in dimensions $n \ge 2$. -/
theorem paperConstC_pos {n : ℕ} (hn : 2 ≤ n) : 0 < paperConstC n := by
  rw [paperConstC_def]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΓ : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Identification of `MeasureTheory.homogFourierConst n (-1)` with `paperConstC n` ($n \ge 2$). -/
theorem homogFourierConst_neg_one_eq_paperConstC {n : ℕ} (hn : 2 ≤ n) :
    MeasureTheory.homogFourierConst n (-1) = paperConstC n := by
  rw [MeasureTheory.homogFourierConst_def, paperConstC_def]
  have hn1 : (n : ℝ) + (-1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have h2 : (2 : ℝ) ^ ((n : ℝ) + (-1 : ℝ)) = (2 : ℝ) ^ (n - 1) := by
    rw [hn1, Real.rpow_natCast]
  have hΓhalf : Real.Gamma (-(-1 : ℝ) / 2) = Real.pi ^ ((1 : ℝ) / 2) := by
    rw [show -(-1 : ℝ) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi : Real.pi ^ ((n : ℝ) / 2) / Real.pi ^ ((1 : ℝ) / 2) =
      Real.pi ^ (((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_sub Real.pi_pos, show (n : ℝ) / 2 - 1 / 2 = ((n : ℝ) - 1) / 2 by ring]
  rw [h2, hΓhalf, show ((n : ℝ) + -1) / 2 = ((n : ℝ) - 1) / 2 by ring]
  calc (2 : ℝ) ^ (n - 1) * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          Real.pi ^ ((1 : ℝ) / 2)
      = (2 : ℝ) ^ (n - 1) * (Real.pi ^ ((n : ℝ) / 2) / Real.pi ^ ((1 : ℝ) / 2)) *
          Real.Gamma (((n : ℝ) - 1) / 2) := by ring
    _ = (2 : ℝ) ^ (n - 1) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) := by
        rw [hpi]

/-- Smoothness of $x \mapsto \|x\|^\alpha$ on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiffOn_norm_rpow {n : ℕ} (α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have h := Complex.reCLM.contDiff.comp_contDiffOn
    (MeasureTheory.contDiffOn_norm_rpow_complex (d := n) α)
  exact h.congr fun x _ ↦ by simp

/-- Homogeneous Fourier transform of $x \mapsto \|x\|^\alpha$ ($\alpha > -n$, $\xi \neq 0$). -/
theorem homogFourier_norm_rpow {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    homogFourier (fun x ↦ ‖x‖ ^ α) ξ =
      MeasureTheory.homogFourierConst n α * ‖ξ‖ ^ (-(n : ℝ) - α) := by
  rw [homogFourier_def, MeasureTheory.homogPrincipalSymbol_norm_rpow hα hξ, Complex.ofReal_re]

/-- **Homogeneous Fourier transform of $\|x\|^{-1}$**: for $n \ge 2$ and $\xi \neq 0$,
$(\|\cdot\|^{-1})^\wedge(\xi) = c_n \|\xi\|^{-n + 1}$. -/
theorem homogFourier_inv_norm {n : ℕ} (hn : 2 ≤ n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    homogFourier (fun x ↦ ‖x‖⁻¹) ξ = paperConstC n * ‖ξ‖ ^ (-(n : ℝ) + 1) := by
  have : NeZero n := ⟨by omega⟩
  have hα : -(n : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹) = fun x ↦ ‖x‖ ^ (-1 : ℝ) := by
    ext x; rw [Real.rpow_neg_one]
  rw [heq, homogFourier_norm_rpow hα hξ, homogFourierConst_neg_one_eq_paperConstC hn,
    show -(n : ℝ) - -1 = -(n : ℝ) + 1 by ring]

/-- Change of variables for `homogFourier` under an invertible linear transformation
$T : \mathbb{R}^n \simeq_L \mathbb{R}^n$:
$(f \circ T)^\wedge(\xi) = |\det T|^{-1} \widehat{f}((T^\dagger)^{-1} \xi)$ for $\xi \neq 0$. -/
theorem homogFourier_comp_linearEquiv {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    homogFourier (fun x ↦ f (T x)) ξ =
      |LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹ *
        homogFourier f (ContinuousLinearMap.adjoint
          (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ξ) := by
  have hcomp_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ f (T x))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hf_smooth.comp T.contDiff.contDiffOn fun x hx ↦ by
      simp only [Set.mem_compl_singleton_iff] at hx ⊢
      exact fun h0 ↦ hx (T.injective (by simpa using h0))
  have hcomp_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      f (T (t • x)) = t ^ α * f (T x) := fun t ht x hx ↦ by
    rw [T.map_smul]
    exact hf_hom t ht (T x) fun h0 ↦ hx (T.injective (by simpa using h0))
  have hη_ne : ContinuousLinearMap.adjoint (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) ξ ≠ 0 := by
    intro h0
    apply hξ
    have hall : ∀ y : EuclideanSpace ℝ (Fin n), ⟪y, ξ⟫_ℝ = 0 := fun y ↦ by
      have hy : y = T.symm (T y) := (T.symm_apply_apply y).symm
      calc ⟪y, ξ⟫_ℝ = ⟪T.symm (T y), ξ⟫_ℝ := by rw [← hy]
        _ = ⟪(T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (T y), ξ⟫_ℝ := rfl
        _ = ⟪T y, ContinuousLinearMap.adjoint (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) ξ⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = 0 := by rw [h0, inner_zero_right]
    exact inner_self_eq_zero.mp (hall ξ)
  let ζT : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ stdBump n (T x)
  have hζT_supp : HasCompactSupport ζT :=
    (stdBump n).hasCompactSupport.comp_homeomorph T.toHomeomorph
  have hζT_cd : ContDiff ℝ (⊤ : ℕ∞) ζT := (stdBump n).contDiff.comp T.contDiff
  have hζT_one : ζT =ᶠ[𝓝 0] 1 := by
    have ht0 : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
    exact ht0.eventually (stdBump n).eventuallyEq_one
  have hlim1 := tendsto_homogFourier_cutoff hα hcomp_smooth hcomp_hom hζT_supp hζT_cd hζT_one hξ
  have hlim2 := (tendsto_homogFourier_cutoff hα hf_smooth hf_hom (stdBump n).hasCompactSupport
    (stdBump n).contDiff (stdBump n).eventuallyEq_one hη_ne).const_mul
    |LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp only [ζT]
  let η : EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.adjoint
    (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ξ
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    Complex.exp (-Complex.I * (⟪y, η⟫_ℝ : ℂ)) • (stdBump n (R⁻¹ • y) • (f y : ℂ))
  have hcov := integral_map_equiv (μ := volume) T.toHomeomorph.toMeasurableEquiv g
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin n))) T.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at hcov
  have hfun : (fun x ↦ g (T x)) = fun x ↦
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
        (stdBump n (T (R⁻¹ • x)) • (f (T x) : ℂ)) := by
    ext x
    dsimp only [g, η]
    have hin : ⟪T x, ContinuousLinearMap.adjoint (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) ξ⟫_ℝ =
        ⟪x, ξ⟫_ℝ := by
      simp [ContinuousLinearMap.adjoint_inner_right]
    rw [T.map_smul, hin]
  rw [hfun] at hcov
  rw [← hcov, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Orthogonal invariance of `homogFourier`: for every linear isometry equivalence
$T : \mathbb{R}^n \simeq_{\ell i} \mathbb{R}^n$,
$(f \circ T)^\wedge(\xi) = \widehat{f}(T \xi)$ for all $\xi \in \mathbb{R}^n$. -/
theorem homogFourier_comp_linearIsometryEquiv {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (fun x ↦ f (T x)) ξ = homogFourier f (T ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have h := homogFourier_comp_linearEquiv hα hf_smooth hf_hom T.toContinuousLinearEquiv hξ
    have hadj : ContinuousLinearMap.adjoint
        (T.toContinuousLinearEquiv.symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ξ = T ξ := by
      have hsym : (T.toContinuousLinearEquiv.symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := rfl
      rw [hsym, LinearIsometryEquiv.adjoint_eq_symm T.symm]
      rfl
    have hdet_sq :
        (LinearMap.det (T.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ^ 2 = 1 := by
      have h1 : LinearMap.adjoint T.toLinearMap = T.symm.toLinearMap :=
        LinearIsometryEquiv.adjoint_toLinearMap_eq_symm T
      have h2 : LinearMap.det (LinearMap.adjoint T.toLinearMap) = LinearMap.det T.toLinearMap := by
        simp
      have hcomp : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
        ext x; simp
      calc (LinearMap.det (T.toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ^ 2
          = LinearMap.det T.toLinearMap * LinearMap.det T.toLinearMap := by
            rw [sq]; rfl
        _ = LinearMap.det (LinearMap.adjoint T.toLinearMap) * LinearMap.det T.toLinearMap := by
            rw [h2]
        _ = LinearMap.det (T.symm.toLinearMap.comp T.toLinearMap) := by
            rw [h1, LinearMap.det_comp]
        _ = 1 := by rw [hcomp, LinearMap.det_id]
    have habs :
        |LinearMap.det (T.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = 1 := by
      rcases sq_eq_one_iff.mp hdet_sq with h1 | h1 <;> simp [h1]
    rw [show (fun x ↦ f (T x)) = fun x ↦ f (T.toContinuousLinearEquiv x) from rfl,
      h, habs, inv_one, one_mul, hadj]

/-- **Homogeneous Fourier transform of $\|T x\|^{-1}$** (`\eqref{LinTran}`, eq. (4)):
for $n \ge 2$, any continuous linear equivalence $T$ on $\mathbb{R}^n$, and any $y \neq 0$,
$(\|T(\cdot)\|^{-1})^\wedge(y) = c_n |\det T|^{-1} \|(T^\dagger)^{-1} y\|^{-n + 1}$. -/
theorem homogFourier_inv_norm_comp_linearEquiv {n : ℕ} (hn : 2 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    homogFourier (fun x ↦ ‖T x‖⁻¹) y =
      paperConstC n *
        |LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹ *
        ‖ContinuousLinearMap.adjoint
          (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y‖ ^
            (-(n : ℝ) + 1) := by
  have : NeZero n := ⟨by omega⟩
  have hα : -(n : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
    refine (contDiffOn_norm_rpow (-1 : ℝ)).congr fun x _ ↦ ?_
    rw [Real.rpow_neg_one]
  have hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      ‖t • x‖⁻¹ = t ^ (-1 : ℝ) * ‖x‖⁻¹ := fun t ht x _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, Real.rpow_neg_one]
  have hη_ne : ContinuousLinearMap.adjoint
      (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y ≠ 0 := by
    intro h0
    apply hy
    have hall : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, y⟫_ℝ = 0 := fun z ↦ by
      have hz : z = T.symm (T z) := (T.symm_apply_apply z).symm
      calc ⟪z, y⟫_ℝ = ⟪T.symm (T z), y⟫_ℝ := by rw [← hz]
        _ = ⟪(T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (T z), y⟫_ℝ := rfl
        _ = ⟪T z, ContinuousLinearMap.adjoint (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) y⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = 0 := by rw [h0, inner_zero_right]
    exact inner_self_eq_zero.mp (hall y)
  rw [homogFourier_comp_linearEquiv hα hf_smooth hf_hom T hy, homogFourier_inv_norm hn hη_ne]
  ring

end Papers.arxiv_2404_15188

end
