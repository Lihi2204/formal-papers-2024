module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
public import Papers.arxiv_2406_05121.MeyerWavelet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2406_05121.CuspSignal
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.QuadKernel
import Papers.arxiv_2406_05121.SmoothWavelets
import Papers.arxiv_2406_05121.WeightCriteria
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexample to the Explicit Prefactor in Theorem 3.9 (`Moreover`)

Complete standard-Lean-axioms refutation `not_theorem_3_9_moreover` of the explicit prefactor
$\max\{1, C \widetilde{C}^k \alpha^{-k}\}$ in Theorem 3.9 (`Moreover`) on the 1D Meyer wavelet
scattering bank `meyerWaveletBank b hb 0` at depth $N = 2$ as $b \to 1^+$, built on `cuspSignal1D`
and `compactQuadKernel`, for `arXiv:2406.05121v2`.

## Main declarations

* `Papers.arxiv_2406_05121.not_theorem_3_9_moreover`: refutation of the literal
  $\max\{1, C \widetilde{C}^k \alpha^{-k}\}$ prefactor at $N = 2$, $d = 1$ on
  `meyerWaveletBank b hb 0`.

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1354–1424): Theorem 3.9 and Remark 3.10 (lines 1370–1388).

## Formalization notes

* Theorem 3.9 `Moreover` (`thm: Convergence rates for W_N(f)`, `ACHA_FuGe25.tex`, line 1366):
  applying the $N$-dependent integral bound at $N - 1$ introduces $\alpha^{N-2}$ rather than
  $\alpha^{N-1}$ in Step 1 (`eq: (9)`, line 1396), so the explicit prefactor requires
  $\alpha^{-2k}$ instead of $\alpha^{-k}$. `not_theorem_3_9_moreover` refutes the $\alpha^{-k}$
  bound at $N = 2$ on `meyerWaveletBank b hb 0` for $b > 1$ near $1$ with
  $\omega(t) = t^{9/10}$ and $k = 2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution SchwartzMap
open scoped Pointwise

/-! ### Helper Lemmas and Signal Construction -/

private lemma isStronglyDomWeight_rpow_nine_tenths :
    IsStronglyDomWeight 2 (fun t : ℝ ↦ t ^ (9 / 10 : ℝ)) := by
  let ω : ℝ → ℝ := fun t ↦ t ^ (9 / 10 : ℝ)
  have haux_eq : ∀ {t : ℝ}, 0 < t → weightAux 2 ω t = t ^ (1 / 5 : ℝ) := fun {t} ht ↦ by
    rw [weightAux_apply]
    dsimp only [ω]
    rw [← Real.rpow_intCast (t ^ (9 / 10 : ℝ)) (-2 : ℤ), ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]
    norm_num
  have hmono_aux : MonotoneOn (weightAux 2 ω) (Ioi 0) := fun s hs t ht hst ↦ by
    rw [haux_eq (mem_Ioi.mp hs), haux_eq (mem_Ioi.mp ht)]
    exact Real.rpow_le_rpow (mem_Ioi.mp hs).le hst (by norm_num)
  rw [isStronglyDomWeight_iff, isWeaklyDomWeight_def]
  refine ⟨⟨by norm_num, fun t ht ↦ Real.rpow_pos_of_pos ht _,
    fun s hs t ht hst ↦ Real.rpow_le_rpow (mem_Ioi.mp hs).le hst (by norm_num), 1, zero_lt_one,
    ⟨1, ?_⟩, hmono_aux.mono (fun _ hx ↦ mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp hx))), ?_⟩,
    hmono_aux⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [haux_eq ht.1]
    exact Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
  · refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (haux_eq ht).symm

private lemma decayFactor_zero_rho_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    decayFactor γ 0 = (1 - γ) / (1 + γ) := by
  rw [decayFactor_def]
  have hid : 1 - 4 * γ / (1 + γ) ^ 2 * (1 - 0) ^ 2 = ((1 - γ) / (1 + γ)) ^ 2 := by
    field_simp [(by linarith : 1 + γ ≠ 0)]; ring
  rw [hid, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hγ1.le) (by linarith))]

private lemma rpow_three_halves_sub_one_le {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (1 + ε) ^ (3 / 2 : ℝ) - 1 ≤ (5 / 2) * ε := by
  let b : ℝ := 1 + ε
  have hb : 1 < b := by linarith
  have hb_pos : 0 < b := by linarith
  have hb_le : b ≤ 3 / 2 := by linarith
  have hsq : (b ^ (3 / 2 : ℝ)) ^ 2 = b ^ 3 := by
    rw [← Real.rpow_natCast (b ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hb_pos.le,
      ← Real.rpow_natCast b 3]
    congr 1; norm_num
  have hmul : (b ^ (3 / 2 : ℝ) - 1) * (b ^ (3 / 2 : ℝ) + 1) = ε * (b ^ 2 + b + 1) := by
    calc (b ^ (3 / 2 : ℝ) - 1) * (b ^ (3 / 2 : ℝ) + 1) = (b ^ (3 / 2 : ℝ)) ^ 2 - 1 := by ring
      _ = b ^ 3 - 1 := by rw [hsq]
      _ = ε * (b ^ 2 + b + 1) := by dsimp only [b]; ring
  have hsum_ge : 2 ≤ b ^ (3 / 2 : ℝ) + 1 := by
    linarith [(Real.one_lt_rpow hb (by norm_num : (0 : ℝ) < 3 / 2)).le]
  have hpoly_le : b ^ 2 + b + 1 ≤ 5 := by nlinarith
  have hrhs_le : ε * (b ^ 2 + b + 1) ≤ 5 * ε :=
    (mul_le_mul_of_nonneg_left hpoly_le hε0.le).trans_eq (mul_comm _ _)
  have hdiff_nn : 0 ≤ b ^ (3 / 2 : ℝ) - 1 :=
    sub_nonneg.mpr (Real.one_lt_rpow hb (by norm_num : (0 : ℝ) < 3 / 2)).le
  have hlhs_ge : 2 * (b ^ (3 / 2 : ℝ) - 1) ≤ (b ^ (3 / 2 : ℝ) - 1) * (b ^ (3 / 2 : ℝ) + 1) := by
    nlinarith
  linarith

private lemma t38_alpha_bounds {ε : ℝ} (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let b : ℝ := 1 + ε
    let α : ℝ := decayFactor (b ^ (-2 : ℝ)) 0
    let s : ℝ := b - b ^ (1 / 2 : ℝ)
    0 < α ∧ ε / 2 ≤ α ∧ α ≤ (3 / 2) * ε ∧ 0 < s ∧ α / 5 ≤ s ∧ s ≤ ε := by
  intro b α s
  have hb : 1 < b := by linarith
  have hb_le : b ≤ 3 / 2 := by linarith
  have hb_pos : 0 < b := by linarith
  have hγ0 : 0 < b ^ (-2 : ℝ) := Real.rpow_pos_of_pos hb_pos _
  have hγ1 : b ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)
  have hα_eq : α = (b ^ 2 - 1) / (b ^ 2 + 1) := by
    dsimp only [α]
    rw [decayFactor_zero_rho_eq hγ0 hγ1, show b ^ (-2 : ℝ) = (b ^ 2)⁻¹ by
      rw [Real.rpow_neg hb_pos.le, Real.rpow_two]]
    have hb2 : b ^ 2 ≠ 0 := (sq_pos_of_pos hb_pos).ne'
    field_simp [hb2]
  have hα_pos : 0 < α := (decayFactor_mem_Ioo hγ0 hγ1 le_rfl zero_lt_one).1
  have hα_lo : ε / 2 ≤ α := by
    rw [hα_eq, le_div_iff₀ (by positivity)]
    have hb2_le : b ^ 2 + 1 ≤ 4 := by nlinarith
    have hb2_sub : 2 * ε ≤ b ^ 2 - 1 := by dsimp only [b]; nlinarith
    nlinarith
  have hα_hi : α ≤ (3 / 2) * ε := by
    rw [hα_eq, div_le_iff₀ (by positivity)]
    have hb2_ge : 2 ≤ b ^ 2 + 1 := by nlinarith
    have hb2_sub : b ^ 2 - 1 ≤ (5 / 2) * ε := by dsimp only [b]; nlinarith
    nlinarith
  have hsqrt_b_gt : 1 < b ^ (1 / 2 : ℝ) := Real.one_lt_rpow hb (by norm_num)
  have hsqrt_b_lt : b ^ (1 / 2 : ℝ) < b := by
    calc b ^ (1 / 2 : ℝ) < b ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
      _ = b := Real.rpow_one b
  have hs_pos : 0 < s := sub_pos.mpr hsqrt_b_lt
  have hs_prod : s * (b + b ^ (1 / 2 : ℝ)) = b * ε := by
    have hsq : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
      rw [← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hb_pos.le]; norm_num
    dsimp only [s]
    calc (b - b ^ (1 / 2 : ℝ)) * (b + b ^ (1 / 2 : ℝ)) = b ^ 2 - (b ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = b ^ 2 - b := by rw [hsq]
      _ = b * ε := by dsimp only [b]; ring
  have hs_lo : ε / 3 ≤ s := by
    have hsum_le : b + b ^ (1 / 2 : ℝ) ≤ 3 := by linarith
    have h1 : ε ≤ s * 3 := by nlinarith
    linarith
  have hs_α : α / 5 ≤ s := by linarith
  have hs_hi : s ≤ ε := by nlinarith
  exact ⟨hα_pos, hα_lo, hα_hi, hs_pos, hs_α, hs_hi⟩

private def t38BaseFilter (s : ℝ) (hs : 0 < s) : FilterFun 1 :=
  let L_s := scaleOrthogonalGL s hs.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  ⟨dilateL2 L_s cuspSignal1D.1, by
    have hdet : |(L_s : Matrix (Fin 1) (Fin 1) ℝ).det| = s := by
      rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
        Fintype.card_fin, pow_one, mul_one, abs_of_pos hs]
    have hsmul : dilateL2 L_s cuspSignal1D.1 =
        ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • (dilateFilter1 L_s cuspSignal1D).1 := by
      rw [val_dilateFilter1, dilateSignal1_def, hdet, smul_smul, ← Complex.ofReal_mul,
        ← Real.rpow_add hs]
      norm_num
    rw [hsmul]
    exact ((dilateFilter1 L_s cuspSignal1D).2.smul _).congr (Lp.coeFn_smul _ _).symm⟩

private def t38ModFun (s : ℝ) (hs : 0 < s) (m_freq : ℝ) (x : Eucl 1) : ℂ :=
  𝐞 (⟪x, eucl1CLE.symm m_freq⟫_ℝ) • (t38BaseFilter s hs).1 x

private lemma t38ModFun_memLp (s : ℝ) (hs : 0 < s) (m_freq : ℝ) :
    MemLp (t38ModFun s hs m_freq) 2 volume := by
  refine (Lp.memLp (t38BaseFilter s hs).1).mono
    (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
  simp [t38ModFun, Circle.norm_smul]

private lemma t38ModFun_integrable (s : ℝ) (hs : 0 < s) (m_freq : ℝ) :
    Integrable (t38ModFun s hs m_freq) volume := by
  refine (t38BaseFilter s hs).2.mono
    (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable).smul
      (t38BaseFilter s hs).2.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  simp [t38ModFun, Circle.norm_smul]

private def t38ModSignal (s : ℝ) (hs : 0 < s) (m_freq : ℝ) : L2Signal 1 :=
  (t38ModFun_memLp s hs m_freq).toLp (t38ModFun s hs m_freq)

private lemma t38ModSignal_norm (s : ℝ) (hs : 0 < s) (m_freq : ℝ) :
    ‖t38ModSignal s hs m_freq‖ = ‖cuspSignal1D.1‖ := by
  have hae := (t38ModFun_memLp s hs m_freq).coeFn_toLp
  have h1 : ‖t38ModSignal s hs m_freq‖ ^ 2 = ‖(t38BaseFilter s hs).1‖ ^ 2 := by
    rw [norm_sq_l2Signal, norm_sq_l2Signal]
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    change ‖((t38ModFun_memLp s hs m_freq).toLp (t38ModFun s hs m_freq)) x‖ ^ 2 = _
    rw [hx]
    dsimp only [t38ModFun]
    rw [Circle.norm_smul]
  have h2 : ‖t38ModSignal s hs m_freq‖ = ‖(t38BaseFilter s hs).1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  simpa [t38BaseFilter, LinearIsometryEquiv.norm_map] using h2

private lemma scale_one_transposeGL_inv_eq (s : ℝ) (hs : 0 < s) (ξ : Eucl 1) :
    (transposeGL (scaleOrthogonalGL s hs.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ))⁻¹ :
      Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ = s⁻¹ • ξ := by
  let L_s := scaleOrthogonalGL s hs.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  have hLinv : transposeGL L_s⁻¹ =
      scaleOrthogonalGL s⁻¹ (inv_ne_zero hs.ne') (1 : Matrix.orthogonalGroup (Fin 1) ℝ) := by
    apply Units.ext
    have h1 : (L_s⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) =
        scaleOrthogonalGL s⁻¹ (inv_ne_zero hs.ne') 1 := by
      apply inv_eq_of_mul_eq_one_right; apply Units.ext
      rw [Units.val_mul, Units.val_one, coe_scaleOrthogonalGL, coe_scaleOrthogonalGL,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      simp
    rw [coe_transposeGL, h1, coe_scaleOrthogonalGL, Matrix.transpose_smul, Submonoid.coe_one,
      Matrix.transpose_one]
  rw [hLinv]
  ext i; fin_cases i
  rw [coe_scaleOrthogonalGL, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp

private lemma t38ModSignal_fourier_ae (s : ℝ) (hs : 0 < s) (m_freq : ℝ) :
    (𝓕 (t38ModSignal s hs m_freq) : L2Signal 1) =ᵐ[volume] fun ξ : Eucl 1 ↦
      ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (⇑cuspSignal1D.1) (s⁻¹ • (ξ - eucl1CLE.symm m_freq)) := by
  let L_s := scaleOrthogonalGL s hs.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  let ξ_shift : Eucl 1 := eucl1CLE.symm m_freq
  have hf_ae : (t38ModSignal s hs m_freq : Eucl 1 → ℂ) =ᵐ[volume] t38ModFun s hs m_freq :=
    (t38ModFun_memLp s hs m_freq).coeFn_toLp
  have hf_int : Integrable (⇑(t38ModSignal s hs m_freq)) volume :=
    (t38ModFun_integrable s hs m_freq).congr hf_ae.symm
  filter_upwards [fourier_L2_ae_eq_fourier_L1 (t38ModSignal s hs m_freq) hf_int] with ξ hξ
  rw [hξ, fourier_congr_ae hf_ae ξ]
  have hmod : 𝓕 (t38ModFun s hs m_freq) ξ = 𝓕 (⇑(t38BaseFilter s hs).1) (ξ - ξ_shift) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [t38ModFun]
    rw [Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Real.fourierChar_apply, Real.fourierChar_apply,
      Real.fourierChar_apply, ← Complex.exp_add, inner_sub_right]
    congr 2; push_cast; ring
  have hdet : |(L_s : Matrix (Fin 1) (Fin 1) ℝ).det| = s := by
    rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
      Fintype.card_fin, pow_one, mul_one, abs_of_pos hs]
  have hsmul : (t38BaseFilter s hs).1 =
      ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • (dilateFilter1 L_s cuspSignal1D).1 := by
    change dilateL2 L_s cuspSignal1D.1 = _
    rw [val_dilateFilter1, dilateSignal1_def, hdet, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add hs]
    norm_num
  have hF_smul : 𝓕 (⇑(t38BaseFilter s hs).1) (ξ - ξ_shift) =
      ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (⇑(dilateFilter1 L_s cuspSignal1D).1) (ξ - ξ_shift) := by
    have hae_s : (⇑(t38BaseFilter s hs).1 : Eucl 1 → ℂ) =ᵐ[volume]
        fun x ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (dilateFilter1 L_s cuspSignal1D).1 x := by
      filter_upwards [Lp.coeFn_smul ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        (dilateFilter1 L_s cuspSignal1D).1] with x hx
      rw [hsmul, hx, Pi.smul_apply, smul_eq_mul]
    rw [fourier_congr_ae hae_s (ξ - ξ_shift), Real.fourier_eq, Real.fourier_eq,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hmod, hF_smul, fourier_dilateFilter1, scale_one_transposeGL_inv_eq s hs (ξ - ξ_shift)]

private lemma t38ModSignal_supp {b : ℝ} (hb : 1 < b) (ξ : Eucl 1) :
    let s : ℝ := b - b ^ (1 / 2 : ℝ)
    let m_freq : ℝ := (b ^ (1 / 2 : ℝ) + b) / 2
    𝓕 (⇑cuspSignal1D.1) (s⁻¹ • (ξ - eucl1CLE.symm m_freq)) ≠ 0 →
    b ^ (1 / 2 : ℝ) < ξ 0 ∧ ξ 0 < b := by
  intro s m_freq hne
  have hs_pos : 0 < s := by
    have hlt : b ^ (1 / 2 : ℝ) < b :=
      (Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)).trans_eq (Real.rpow_one b)
    exact sub_pos.mpr hlt
  have hmem := tsupport_fourier_cuspSignal1D (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), norm_eucl1_eq] at hmem
  simp only [PiLp.sub_apply] at hmem
  have hle : |ξ 0 - m_freq| ≤ s / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hmem hs_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
    change |ξ 0 - (eucl1CLE.symm m_freq) 0| ≤ s * (1 / 4) at hmul
    simp only [eucl1CLE_symm_apply] at hmul
    linarith
  rw [abs_le] at hle
  dsimp only [m_freq, s] at hle
  exact ⟨by linarith, by linarith⟩

private lemma t38_conv_facts {b : ℝ} (hb : 1 < b) :
    let s : ℝ := b - b ^ (1 / 2 : ℝ)
    let hs_pos : 0 < s := sub_pos.mpr
      ((Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)).trans_eq (Real.rpow_one b))
    let f := t38ModSignal s hs_pos ((b ^ (1 / 2 : ℝ) + b) / 2)
    let L₁ := scaleOrthogonalGL (b ^ (1 : ℤ)) (zpow_ne_zero 1 (by linarith))
      (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
    let p₀ := waveletFilter (meyerMother b hb) L₁
    p₀ ∈ meyerWaveletBank b hb 0 ∧
      convL2 f p₀ = f ∧
      (∀ ψ ∈ meyerWaveletBank b hb 0, ψ ≠ p₀ → convL2 f ψ = 0) ∧
      freqRadius p₀ ≤ (b ^ (3 / 2 : ℝ) - 1) / 2 := by
  intro s hs_pos f L₁ p₀
  have hb_pos : 0 < b := by linarith
  have hp₀_mem : p₀ ∈ meyerWaveletBank b hb 0 := by
    rw [meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def]
    exact ⟨L₁, ⟨1, by omega, 1, Subgroup.mem_top _,
      Units.ext (by simp [L₁, coe_scaleOrthogonalGL])⟩, rfl⟩
  have hF_ae := t38ModSignal_fourier_ae s hs_pos ((b ^ (1 / 2 : ℝ) + b) / 2)
  have hconv_p₀ : convL2 f p₀ = f := by
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    change 𝓕 (convL2 f p₀) = 𝓕 f
    rw [Lp.ext_iff]
    filter_upwards [fourier_convL2 f p₀, hF_ae] with ξ h1 h2
    rw [h1, h2]
    by_cases h0 : 𝓕 (⇑cuspSignal1D.1) (s⁻¹ • (ξ - eucl1CLE.symm ((b ^ (1 / 2 : ℝ) + b) / 2))) = 0
    · rw [h0]; simp
    · obtain ⟨hlo, hhi⟩ := t38ModSignal_supp hb ξ h0
      have hp₀_eq : 𝓕 (⇑p₀.1) ξ = 1 := by
        dsimp only [p₀, L₁]
        rw [fourier_waveletFilter_scaleOrthogonal, zpow_one]
        have hLinv : ((((1 : Matrix.orthogonalGroup (Fin 1) ℝ)⁻¹ :
            Matrix.orthogonalGroup (Fin 1) ℝ) :
            Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ) = ξ := by
          rw [inv_one, ← Matrix.toEuclideanCLM_apply]
          ext i; fin_cases i; rw [Matrix.toEuclideanCLM_apply_apply]; simp
        rw [hLinv]
        refine fourier_meyerMother_eq_one b hb ?_ ?_
        · change b ^ (-(1 / 2 : ℝ)) ≤ b⁻¹ * ξ 0
          have hmul : b ^ (-(1 / 2 : ℝ)) = b⁻¹ * b ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_neg_one b, ← Real.rpow_add hb_pos]; norm_num
          rw [hmul]
          exact mul_le_mul_of_nonneg_left hlo.le (inv_nonneg.mpr hb_pos.le)
        · change b⁻¹ * ξ 0 ≤ 1
          calc b⁻¹ * ξ 0 ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left hhi.le (inv_nonneg.mpr hb_pos.le)
            _ = 1 := inv_mul_cancel₀ hb_pos.ne'
      rw [hp₀_eq, mul_one]
  have hconv_other : ∀ ψ ∈ meyerWaveletBank b hb 0, ψ ≠ p₀ → convL2 f ψ = 0 := by
    intro ψ hψ hne
    rw [meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def] at hψ
    rcases hψ with ⟨L, ⟨j, hj, M, _, rfl⟩, rfl⟩
    have hj_pos : 0 < j := by simpa using hj
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    let ψj : FilterFun 1 := waveletFilter (meyerMother b hb)
      (scaleOrthogonalGL (b ^ j) (zpow_ne_zero j hb_pos.ne') M)
    have hzero : 𝓕 (0 : L2Signal 1) = 0 := (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).map_zero
    change 𝓕 (convL2 f ψj) = 𝓕 (0 : L2Signal 1)
    rw [hzero, Lp.ext_iff]
    filter_upwards [fourier_convL2 f ψj, hF_ae,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl 1))] with ξ h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    by_cases h0 : 𝓕 (⇑cuspSignal1D.1) (s⁻¹ • (ξ - eucl1CLE.symm ((b ^ (1 / 2 : ℝ) + b) / 2))) = 0
    · rw [h0]; simp
    · obtain ⟨hlo, hhi⟩ := t38ModSignal_supp hb ξ h0
      have hψ0 : 𝓕 (⇑ψj.1) ξ = 0 := by
        dsimp only [ψj]
        rw [fourier_waveletFilter_scaleOrthogonal]
        rcases orthogonalGroup_fin_one_cases M with rfl | rfl
        · have hj_ne1 : j ≠ 1 := by
            rintro rfl
            exact hne rfl
          have hj2 : (2 : ℤ) ≤ j := by omega
          have hlin : ((((1 : Matrix.orthogonalGroup (Fin 1) ℝ)⁻¹ :
              Matrix.orthogonalGroup (Fin 1) ℝ) :
              Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ) = ξ := by
            rw [inv_one, ← Matrix.toEuclideanCLM_apply]
            ext i; fin_cases i; rw [Matrix.toEuclideanCLM_apply_apply]; simp
          rw [hlin]
          refine fourier_meyerMother_eq_zero_of_le b hb ?_
          change (b ^ j)⁻¹ * ξ 0 ≤ b⁻¹
          have hbj_ge : b ^ (2 : ℤ) ≤ b ^ j := zpow_le_zpow_right₀ hb.le hj2
          calc (b ^ j)⁻¹ * ξ 0 ≤ (b ^ j)⁻¹ * b :=
                mul_le_mul_of_nonneg_left hhi.le (by positivity)
            _ ≤ (b ^ (2 : ℤ))⁻¹ * b :=
                mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hbj_ge) hb_pos.le
            _ = b⁻¹ := by
                rw [zpow_two]; field_simp [hb_pos.ne']
        · rw [negOrthogonal_inv, coe_negOrthogonal]
          have hlin : ((-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ) = -ξ := by
            rw [← Matrix.toEuclideanCLM_apply]
            ext i; fin_cases i; rw [Matrix.toEuclideanCLM_apply_apply]; simp
          rw [hlin, smul_neg]
          refine fourier_meyerMother_eq_zero_of_le b hb ?_
          change -((b ^ j)⁻¹ * ξ 0) ≤ b⁻¹
          have hneg : -((b ^ j)⁻¹ * ξ 0) ≤ 0 :=
            neg_nonpos.mpr (mul_nonneg (by positivity)
              (by linarith [Real.one_lt_rpow hb (by norm_num : (0 : ℝ) < 1 / 2)]))
          exact hneg.trans (by positivity)
      rw [hψ0, mul_zero]
  have hp₀_rad : freqRadius p₀ ≤ (b ^ (3 / 2 : ℝ) - 1) / 2 := by
    have hsub : tsupport (𝓕 (⇑p₀.1)) ⊆
        Metric.closedBall (eucl1CLE.symm ((1 + b ^ (3 / 2 : ℝ)) / 2))
          ((b ^ (3 / 2 : ℝ) - 1) / 2) := by
      have hfun : 𝓕 (⇑p₀.1) = fun ξ : Eucl 1 ↦ 𝓕 (⇑(meyerMother b hb).1) (b⁻¹ • ξ) :=
        funext fun ξ ↦ by
          dsimp only [p₀, L₁]
          rw [fourier_waveletFilter_scaleOrthogonal, zpow_one]
          have hlin : ((((1 : Matrix.orthogonalGroup (Fin 1) ℝ)⁻¹ :
              Matrix.orthogonalGroup (Fin 1) ℝ) :
              Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ) = ξ := by
            rw [inv_one, ← Matrix.toEuclideanCLM_apply]
            ext i; fin_cases i; rw [Matrix.toEuclideanCLM_apply_apply]; simp
          rw [hlin]
      intro ξ hξ
      rw [hfun] at hξ
      rcases tsupport_fourier_meyerMother_subset b hb
          (tsupport_comp_subset_preimage _ (continuous_const_smul b⁻¹) hξ) with ⟨hlo, hhi⟩
      change b⁻¹ ≤ b⁻¹ * ξ 0 at hlo
      change b⁻¹ * ξ 0 ≤ b ^ (1 / 2 : ℝ) at hhi
      have hξ_lo : 1 ≤ ξ 0 := by
        have := mul_le_mul_of_nonneg_left hlo hb_pos.le
        rwa [mul_inv_cancel₀ hb_pos.ne', ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at this
      have hξ_hi : ξ 0 ≤ b ^ (3 / 2 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hhi hb_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul
        calc ξ 0 ≤ b * b ^ (1 / 2 : ℝ) := hmul
          _ = b ^ (1 : ℝ) * b ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = b ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hb_pos]; norm_num
      rw [Metric.mem_closedBall, dist_eq_norm, norm_eucl1_eq]
      simp only [PiLp.sub_apply, eucl1CLE_symm_apply]
      rw [abs_le]
      constructor <;> linarith
    have hR0 : 0 ≤ (b ^ (3 / 2 : ℝ) - 1) / 2 := by
      have : 1 ≤ b ^ (3 / 2 : ℝ) := (Real.one_lt_rpow hb (by norm_num)).le
      linarith
    exact freqRadius_le_of_tsupport_subset_closedBall p₀ _ hR0 hsub
  exact ⟨hp₀_mem, hconv_p₀, hconv_other, hp₀_rad⟩

private lemma t38_modulus_eq (s : ℝ) (hs : 0 < s) (m_freq : ℝ) :
    let L_s := scaleOrthogonalGL s hs.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
    modulusL2 (t38ModSignal s hs m_freq) = dilateL2 L_s (modulusL2 cuspSignal1D.1) := by
  intro L_s
  rw [Lp.ext_iff]
  have hdet : |(L_s : Matrix (Fin 1) (Fin 1) ℝ).det| = s := by
    rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
      Fintype.card_fin, pow_one, mul_one, abs_of_pos hs]
  have hlin : ∀ y : Eucl 1, ((L_s : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y) = s • y :=
    fun y ↦ by
      ext i; fin_cases i
      rw [coe_scaleOrthogonalGL, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp
  have hcoe : ((t38BaseFilter s hs).1 : Eucl 1 → ℂ) =ᵐ[volume]
      fun y ↦ ((s ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cuspSignal1D.1 (s • y) := by
    filter_upwards [coeFn_dilateL2 L_s cuspSignal1D.1] with y hy
    rw [show (t38BaseFilter s hs).1 y = (dilateL2 L_s cuspSignal1D.1) y from rfl, hy, hdet, hlin y]
  filter_upwards [coeFn_modulusL2 (t38ModSignal s hs m_freq),
    (t38ModFun_memLp s hs m_freq).coeFn_toLp, hcoe,
    coeFn_dilateL2 L_s (modulusL2 cuspSignal1D.1),
    ae_comp_glEquiv L_s (coeFn_modulusL2 cuspSignal1D.1)] with x hm1 hfx hf0 hdil hm2
  have h0 : ‖t38ModSignal s hs m_freq x‖ = ‖(t38BaseFilter s hs).1 x‖ := by
    change ‖((t38ModFun_memLp s hs m_freq).toLp (t38ModFun s hs m_freq)) x‖ = _
    rw [hfx]
    simp [t38ModFun, Circle.norm_smul]
  rw [hlin x] at hm2
  rw [hm1, h0, hf0, hdil, hdet, hlin x, hm2, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hs _).le, Complex.ofReal_mul]

private lemma t38_energyRemainder_ge {b : ℝ} (hb : 1 < b) (hb_le : b ≤ 3 / 2)
    {c₀ M₀ : ℝ} (_hc₀ : 0 < c₀)
    (htail : ∀ M ≥ M₀, c₀ * M ^ (-3 : ℝ) ≤
      ∫ ξ in {ξ : Eucl 1 | M ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ξ‖ ^ 2) :
    let s : ℝ := b - b ^ (1 / 2 : ℝ)
    let hs_pos : 0 < s := sub_pos.mpr
      ((Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)).trans_eq (Real.rpow_one b))
    M₀ ≤ 2 / s →
    (c₀ / 8) * s ^ 3 ≤
      energyRemainder (meyerWaveletBank b hb 0) 2
        (t38ModSignal s hs_pos ((b ^ (1 / 2 : ℝ) + b) / 2)) := by
  intro s hs_pos h2_div_s
  let χ : FilterFun 1 := meyerFather b hb
  let Ψ : Set (FilterFun 1) := meyerWaveletBank b hb 0
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero b hb
  let f := t38ModSignal s hs_pos ((b ^ (1 / 2 : ℝ) + b) / 2)
  let L₁ := scaleOrthogonalGL (b ^ (1 : ℤ)) (zpow_ne_zero 1 (by linarith))
    (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  let p₀ := waveletFilter (meyerMother b hb) L₁
  obtain ⟨hp₀_mem, hconv_p₀, _, _⟩ := t38_conv_facts hb
  have hrem2 : energyRemainder Ψ 2 f = ∑' φ : Ψ, energyRemainder Ψ 1 (stepPropagator φ.1 f) :=
    energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 1 f
  have hsumm : Summable (fun φ : Ψ ↦ energyRemainder Ψ 1 (stepPropagator φ.1 f)) :=
    Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ 1 _)
      (fun φ ↦ energyRemainder_le_norm_sq χ Ψ (subset_insert χ Ψ) 1 _)
      (summable_stepPropagator_norm_sq χ Ψ (subset_insert χ Ψ) f).1
  have hle_single : energyRemainder Ψ 1 (modulusL2 f) ≤ energyRemainder Ψ 2 f := by
    have hstep : stepPropagator p₀ f = modulusL2 f := by rw [stepPropagator_apply, hconv_p₀]
    rw [hrem2, ← hstep]
    exact hsumm.le_tsum ⟨p₀, hp₀_mem⟩ (fun _ _ ↦ energyRemainder_nonneg Ψ 1 _)
  have hrem1 : energyRemainder Ψ 1 (modulusL2 f) =
      ∫ ξ : Eucl 1, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
    have h1 : energyRemainder Ψ 1 (modulusL2 f) =
        ‖modulusL2 f‖ ^ 2 - ‖convL2 (modulusL2 f) χ‖ ^ 2 := by
      rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 0 (modulusL2 f)]
      have hterm : (fun φ : Ψ ↦ energyRemainder Ψ 0 (stepPropagator φ.1 (modulusL2 f))) =
          fun φ : Ψ ↦ ‖convL2 (modulusL2 f) φ.1‖ ^ 2 := by
        ext φ; rw [energyRemainder_zero, stepPropagator_apply, norm_modulusL2]
      rw [hterm]
      exact (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) (modulusL2 f)).tsum_eq
    have hsub :
        (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) =
        fun ξ ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 -
          ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
      ext ξ; ring
    rw [h1, congr_arg (integral volume) hsub,
      integral_sub (integrable_norm_sq_l2Signal _) (integrable_fourier_sq_mul_filter_sq _ χ),
      ← norm_sq_l2Signal, Lp.norm_fourier_eq, norm_convL2_sq]
  have hchi_int : Integrable (fun ξ : Eucl 1 ↦
      ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) volume := by
    have hsub :
        (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) =
        fun ξ ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 -
          ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
      ext ξ; ring
    rw [hsub]
    exact (integrable_norm_sq_l2Signal _).sub (integrable_fourier_sq_mul_filter_sq _ χ)
  have hset_ge : ∫ ξ in {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 ≤
      energyRemainder Ψ 1 (modulusL2 f) := by
    have hsub_ball : {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖} ⊆ {ξ : Eucl 1 | b ^ (1 / 2 : ℝ) ≤ ‖ξ‖} := by
      intro ξ hξ
      have hlt : b ^ (1 / 2 : ℝ) < b :=
        (Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)).trans_eq (Real.rpow_one b)
      exact (hlt.le.trans (by linarith)).trans hξ
    have hcongr : ∫ ξ in {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 =
        ∫ ξ in {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖},
          ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
      refine setIntegral_congr_fun (measurableSet_le measurable_const continuous_norm.measurable)
        fun ξ hξ ↦ ?_
      have h0 : 𝓕 (⇑χ.1) ξ = 0 := fourier_meyerFather_eq_zero b hb (hsub_ball hξ)
      rw [h0, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one]
    rw [hcongr, hrem1]
    refine setIntegral_le_integral hchi_int (Eventually.of_forall fun ξ ↦ ?_)
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_meyerFather_le_one b hb ξ) 2
  let L_s := scaleOrthogonalGL s hs_pos.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  have hF_mod : (𝓕 (modulusL2 f) : L2Signal 1) =
      dilateL2 (transposeGL L_s⁻¹) (𝓕 (modulusL2 cuspSignal1D.1)) := by
    rw [show f = t38ModSignal s hs_pos ((b ^ (1 / 2 : ℝ) + b) / 2) from rfl,
      t38_modulus_eq s hs_pos, fourier_dilateL2]
  have htail_f : c₀ * (2 / s) ^ (-3 : ℝ) ≤
      ∫ ξ in {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 := by
    have hdet : |(transposeGL L_s⁻¹ : Matrix (Fin 1) (Fin 1) ℝ).det| = s⁻¹ := by
      have hmul : (L_s : Matrix (Fin 1) (Fin 1) ℝ).det *
          ((L_s⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
            Matrix (Fin 1) (Fin 1) ℝ).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      have hLs : (L_s : Matrix (Fin 1) (Fin 1) ℝ).det = s := by
        rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
          Fintype.card_fin, pow_one, mul_one]
      rw [coe_transposeGL, Matrix.det_transpose, eq_inv_of_mul_eq_one_right hmul, hLs,
        abs_of_pos (inv_pos.mpr hs_pos)]
    have hcongr_dil : (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ ↦ s⁻¹ * ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) (s⁻¹ • ξ)‖ ^ 2 := by
      filter_upwards [hF_mod ▸ coeFn_dilateL2 (transposeGL L_s⁻¹)
        (𝓕 (modulusL2 cuspSignal1D.1))] with ξ hξ
      rw [hξ, hdet, scale_one_transposeGL_inv_eq s hs_pos ξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast (s⁻¹ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [setIntegral_congr_ae (measurableSet_le measurable_const continuous_norm.measurable)
      (hcongr_dil.mono fun ξ hξ _ ↦ hξ)]
    have hsmul_int :
        (∫ ξ in {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖},
          s⁻¹ * ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) (s⁻¹ • ξ)‖ ^ 2) =
        ∫ ζ in {ζ : Eucl 1 | 2 / s ≤ ‖ζ‖},
          ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ζ‖ ^ 2 := by
      rw [integral_const_mul]
      have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Eucl 1))
        (fun ζ : Eucl 1 ↦ ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ζ‖ ^ 2)
        {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖} (inv_pos.mpr hs_pos)
      have hset_eq : s⁻¹ • {ξ : Eucl 1 | (2 : ℝ) ≤ ‖ξ‖} = {ζ : Eucl 1 | 2 / s ≤ ‖ζ‖} := by
        ext ζ
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs_pos.ne'), inv_inv,
          mem_ofPred_eq, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hs_pos.le,
          div_le_iff₀ hs_pos, mul_comm]
      rw [hcomp, finrank_euclideanSpace_fin, pow_one, inv_inv, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul, hset_eq]
    rw [hsmul_int]
    exact htail (2 / s) h2_div_s
  have hinv : (2 / s) ^ (-3 : ℝ) = s ^ 3 / 8 := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, inv_div]
    norm_num
  have htail_alg : (c₀ / 8) * s ^ 3 = c₀ * (2 / s) ^ (-3 : ℝ) := by rw [hinv]; ring
  exact htail_alg.trans_le (htail_f.trans (hset_ge.trans hle_single))

private lemma t38_lhs_le {C_q K_g α rad : ℝ} (hC_q : 0 < C_q) (hK_g : 0 < K_g) (hα_pos : 0 < α)
    (hα_cq : α ≤ Real.sqrt C_q) (hrad0 : 0 ≤ rad) (hrad : rad ≤ 3 * α) :
    max 1 (C_q * (1 : ℝ) ^ (2 : ℝ) * α ^ (-2 : ℝ)) *
      ((rad ^ (9 / 10 : ℝ)) ^ 2 * K_g) * ((α ^ (-2 : ℝ)) ^ (9 / 10 : ℝ)) ^ (-2 : ℤ) ≤
      (C_q * (3 : ℝ) ^ (9 / 5 : ℝ) * K_g) * α ^ (17 / 5 : ℝ) := by
  have h1 : 1 ≤ C_q * α ^ (-2 : ℝ) := by
    have hα_sq : α ^ 2 ≤ C_q := by
      have := pow_le_pow_left₀ hα_pos.le hα_cq 2
      rwa [Real.sq_sqrt hC_q.le] at this
    rw [show α ^ (-2 : ℝ) = (α ^ 2)⁻¹ by rw [Real.rpow_neg hα_pos.le, Real.rpow_two]]
    exact (le_mul_inv_iff₀ (sq_pos_of_pos hα_pos)).mpr (by linarith)
  have hmax_eq : max 1 (C_q * (1 : ℝ) ^ (2 : ℝ) * α ^ (-2 : ℝ)) = C_q * α ^ (-2 : ℝ) := by
    simp only [Real.one_rpow, mul_one]
    exact max_eq_right h1
  have hω_sq_le : (rad ^ (9 / 10 : ℝ)) ^ 2 ≤ (3 * α) ^ (9 / 5 : ℝ) := by
    have hmon := Real.rpow_le_rpow hrad0 hrad (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hrad0 _) hmon 2
    refine hpow.trans_eq ?_
    rw [← Real.rpow_natCast ((3 * α) ^ (9 / 10 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hω_tail_eq : ((α ^ (-2 : ℝ)) ^ (9 / 10 : ℝ)) ^ (-2 : ℤ) = α ^ (18 / 5 : ℝ) := by
    rw [← Real.rpow_intCast _ (-2 : ℤ), ← Real.rpow_mul hα_pos.le,
      ← Real.rpow_mul hα_pos.le]
    norm_num
  rw [hmax_eq, hω_tail_eq]
  have hmul : C_q * α ^ (-2 : ℝ) * ((rad ^ (9 / 10 : ℝ)) ^ 2 * K_g) * α ^ (18 / 5 : ℝ) ≤
      C_q * α ^ (-2 : ℝ) * ((3 * α) ^ (9 / 5 : ℝ) * K_g) * α ^ (18 / 5 : ℝ) := by
    have h0 := mul_le_mul_of_nonneg_right hω_sq_le hK_g.le
    have h1' := mul_le_mul_of_nonneg_left h0
      (mul_nonneg hC_q.le (Real.rpow_nonneg hα_pos.le (-2 : ℝ)))
    exact mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hα_pos.le (18 / 5 : ℝ))
  refine hmul.trans_eq ?_
  calc C_q * α ^ (-2 : ℝ) * ((3 * α) ^ (9 / 5 : ℝ) * K_g) * α ^ (18 / 5 : ℝ)
      = C_q * (3 : ℝ) ^ (9 / 5 : ℝ) * K_g *
          (α ^ (-2 : ℝ) * α ^ (9 / 5 : ℝ) * α ^ (18 / 5 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hα_pos.le]; ring
    _ = (C_q * (3 : ℝ) ^ (9 / 5 : ℝ) * K_g) * α ^ (17 / 5 : ℝ) := by
        rw [← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]; congr 1; norm_num

/-! ### Main Refutation Theorem -/

/-- Refutation of the literal prefactor $\max\{1, C \widetilde{C}^k \alpha^{-k}\}$ in Theorem 3.9
(`Moreover`) at depth $N = 2$, $d = 1$ on the smooth Meyer wavelet scattering filter bank
`meyerWaveletBank b hb 0` as $b \to 1^+$. -/
theorem not_theorem_3_9_moreover :
    ∃ (b : ℝ) (hb : 1 < b) (ϑ : Eucl 1 → ℂ) (η : ℝ → ℝ) (k C Ctilde : ℝ) (ω : ℝ → ℝ)
      (f : L2Signal 1),
      IsScatteringFilterBank (meyerFather b hb) (meyerWaveletBank b hb 0) ∧
      IsConeAnnulusLocalized (meyerWaveletBank b hb 0) 2
        (fun j ↦ b ^ ((j : ℝ) - 1)) (b ^ (-2 : ℝ)) 0 ∧
      Integrable ϑ volume ∧ MemLp ϑ 2 volume ∧
      (∀ x : Eucl 1, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0) ∧
      AntitoneOn η (Ici 0) ∧ (∀ t ≥ 0, η t ∈ Icc 0 1) ∧ η 0 = 1 ∧
      (∀ ξ : Eucl 1, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) ∧
      0 < k ∧ 0 < C ∧ (∀ ξ : Eucl 1, 1 - ‖𝓕 ϑ ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ k) ∧
      0 < Ctilde ∧ (∀ ξ : Eucl 1, ‖𝓕 ϑ (Ctilde • ξ)‖ ≤ ‖𝓕 (⇑(meyerFather b hb).1) ξ‖) ∧
      IsStronglyDomWeight k ω ∧
      f ∈ decompSpace (meyerWaveletBank b hb 0) ω ∧
      let α : ℝ := decayFactor (b ^ (-2 : ℝ)) 0
      max 1 (C * Ctilde ^ k * α ^ (-k)) *
        (∑' ψ : meyerWaveletBank b hb 0, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) *
        (ω (α ^ (-2 : ℝ))) ^ (-2 : ℤ) <
        energyRemainder (meyerWaveletBank b hb 0) 2 f := by
  obtain ⟨C_q, hC_q, hquad_bd⟩ := one_sub_norm_fourier_compactQuadKernel_sq_le
  obtain ⟨c₀, hc₀, M₀, hM₀_ge, htail⟩ := cuspSignal1D_mod_fourier_tail_lower
  let ω : ℝ → ℝ := fun t ↦ t ^ (9 / 10 : ℝ)
  let K_g : ℝ := ‖cuspSignal1D.1‖ ^ 2
  have hK_g : 0 < K_g := sq_pos_of_pos norm_cuspSignal1D_pos
  let K_L : ℝ := C_q * (3 : ℝ) ^ (9 / 5 : ℝ) * K_g
  have hK_L : 0 < K_L := mul_pos (mul_pos hC_q (Real.rpow_pos_of_pos (by norm_num) _)) hK_g
  let K_R : ℝ := c₀ / 1000
  have hK_R : 0 < K_R := div_pos hc₀ (by norm_num)
  let ε : ℝ := min (1 / 2) (min (1 / (3 * M₀))
    (min (2 * Real.sqrt C_q / 3) ((2 / 3) * (K_R / (2 * K_L)) ^ (5 / 2 : ℝ))))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min (div_pos one_pos (by positivity))
      (lt_min (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hC_q)) (by norm_num)) ?_))
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hK_R (mul_pos two_pos hK_L)) _)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_M₀ : ε ≤ 1 / (3 * M₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_Cq : ε ≤ 2 * Real.sqrt C_q / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_gap : ε ≤ (2 / 3) * (K_R / (2 * K_L)) ^ (5 / 2 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let b : ℝ := 1 + ε
  have hb : 1 < b := by linarith
  have hb_le : b ≤ 3 / 2 := by linarith
  obtain ⟨hα_pos, _, hα_hi, hs_pos, hs_α, hs_hi⟩ := t38_alpha_bounds hε_pos hε_half
  let α : ℝ := decayFactor (b ^ (-2 : ℝ)) 0
  let s : ℝ := b - b ^ (1 / 2 : ℝ)
  have h2_div_s : M₀ ≤ 2 / s := by
    have h1 : (3 * M₀) * ε ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hε_M₀ (by positivity : 0 ≤ 3 * M₀)
      rwa [mul_one_div_cancel (by positivity : (3 * M₀) ≠ 0)] at hm
    rw [le_div_iff₀ hs_pos]
    nlinarith
  let f := t38ModSignal s hs_pos ((b ^ (1 / 2 : ℝ) + b) / 2)
  let L₁ := scaleOrthogonalGL (b ^ (1 : ℤ)) (zpow_ne_zero 1 (by linarith))
    (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  let p₀ := waveletFilter (meyerMother b hb) L₁
  obtain ⟨hp₀_mem, hconv_p₀, hconv_other, hp₀_rad_raw⟩ := t38_conv_facts hb
  have hp₀_rad : freqRadius p₀ ≤ 3 * α := by
    have hbd_pow : b ^ (3 / 2 : ℝ) - 1 ≤ (5 / 2) * ε := rpow_three_halves_sub_one_le hε_pos hε_half
    have : 2 * s ≤ 2 * ε := by linarith
    have h3 : (b ^ (3 / 2 : ℝ) - 1) / 2 ≤ 3 * α := by linarith
    exact hp₀_rad_raw.trans h3
  have hf_decomp : f ∈ decompSpace (meyerWaveletBank b hb 0) ω := by
    rw [mem_decompSpace_iff]
    refine summable_of_ne_finset_zero (s := ({⟨p₀, hp₀_mem⟩} : Finset _)) fun ψ hψ ↦ ?_
    have hne : ψ.1 ≠ p₀ := fun h ↦ hψ (Finset.mem_singleton.mpr (Subtype.ext h))
    rw [hconv_other ψ.1 ψ.2 hne, norm_zero, zero_pow two_ne_zero, mul_zero]
  have htsum_eq : (∑' ψ : meyerWaveletBank b hb 0, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) =
      ω (freqRadius p₀) ^ 2 * K_g := by
    rw [tsum_eq_single ⟨p₀, hp₀_mem⟩]
    · rw [hconv_p₀, t38ModSignal_norm]
    · intro ψ hψ
      have hne : ψ.1 ≠ p₀ := fun h ↦ hψ (Subtype.ext h)
      rw [hconv_other ψ.1 ψ.2 hne, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hLHS_le : max 1 (C_q * (1 : ℝ) ^ (2 : ℝ) * α ^ (-2 : ℝ)) *
      (∑' ψ : meyerWaveletBank b hb 0, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) *
      (ω (α ^ (-2 : ℝ))) ^ (-2 : ℤ) ≤ K_L * α ^ (17 / 5 : ℝ) := by
    rw [htsum_eq]
    exact t38_lhs_le hC_q hK_g hα_pos (by linarith) (freqRadius_nonneg p₀) hp₀_rad
  have hRHS_ge : K_R * α ^ 3 ≤ energyRemainder (meyerWaveletBank b hb 0) 2 f := by
    have hge := t38_energyRemainder_ge hb hb_le hc₀ htail h2_div_s
    have hpow_s := pow_le_pow_left₀ (by positivity) hs_α 3
    have halg : K_R * α ^ 3 ≤ (c₀ / 8) * s ^ 3 := by
      calc K_R * α ^ 3 = (c₀ / 8) * (α / 5) ^ 3 := by dsimp only [K_R]; ring
        _ ≤ (c₀ / 8) * s ^ 3 := mul_le_mul_of_nonneg_left hpow_s (by positivity)
    exact halg.trans hge
  have hstrict : K_L * α ^ (17 / 5 : ℝ) < K_R * α ^ 3 := by
    have hα_gap : α ≤ (K_R / (2 * K_L)) ^ (5 / 2 : ℝ) := by
      calc α ≤ (3 / 2) * ε := hα_hi
        _ ≤ (3 / 2) * ((2 / 3) * (K_R / (2 * K_L)) ^ (5 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hε_gap (by norm_num)
        _ = (K_R / (2 * K_L)) ^ (5 / 2 : ℝ) := by ring
    have hrpow : α ^ (2 / 5 : ℝ) ≤ K_R / (2 * K_L) := by
      have h1 := Real.rpow_le_rpow hα_pos.le hα_gap (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rwa [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
    have hlt_frac : α ^ (2 / 5 : ℝ) < K_R / K_L :=
      hrpow.trans_lt (div_lt_div_of_pos_left hK_R hK_L (by linarith))
    have h0 := mul_lt_mul_of_pos_right ((lt_div_iff₀ hK_L).mp hlt_frac) (pow_pos hα_pos 3)
    have hpow_eq : α ^ (2 / 5 : ℝ) * α ^ 3 = α ^ (17 / 5 : ℝ) := by
      rw [← Real.rpow_natCast α 3, ← Real.rpow_add hα_pos]; congr 1; norm_num
    calc K_L * α ^ (17 / 5 : ℝ) = K_L * (α ^ (2 / 5 : ℝ) * α ^ 3) := by rw [hpow_eq]
      _ = α ^ (2 / 5 : ℝ) * K_L * α ^ 3 := by ring
      _ < K_R * α ^ 3 := h0
  refine ⟨b, hb, compactQuadKernel, compactQuadEta, 2, C_q, 1, ω, f,
    isScatteringFilterBank_meyer_zero b hb, isConeAnnulusLocalized_meyerWaveletBank_zero b hb,
    integrable_compactQuadKernel, memLp_compactQuadKernel, compactQuadKernel_nonneg,
    compactQuadEta_antitoneOn, fun t ht ↦ compactQuadEta_mem_Icc ht, compactQuadEta_zero,
    norm_fourier_compactQuadKernel, by norm_num, hC_q, fun ξ ↦ by
      simpa [Real.rpow_two] using hquad_bd ξ,
    zero_lt_one, fun ξ ↦ ?_, isStronglyDomWeight_rpow_nine_tenths, hf_decomp,
    hLHS_le.trans_lt (hstrict.trans_le hRHS_ge)⟩
  rw [one_smul, norm_fourier_compactQuadKernel]
  by_cases hle1 : ‖ξ‖ ≤ 1
  · rw [fourier_meyerFather_eq_one_of_norm_le_one b hb hle1, norm_one]
    exact (compactQuadEta_mem_Icc (norm_nonneg ξ)).2
  · push Not at hle1
    rw [compactQuadEta_eq_zero_of_one_le hle1.le]
    exact norm_nonneg _

end Papers.arxiv_2406_05121
