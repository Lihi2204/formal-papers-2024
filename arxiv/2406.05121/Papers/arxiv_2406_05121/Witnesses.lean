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

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2406_05121.CuspSignal
public import Papers.arxiv_2406_05121.Defs
public import Papers.arxiv_2406_05121.EnergyDecomposition
public import Papers.arxiv_2406_05121.MeyerWavelet
public import Papers.arxiv_2406_05121.QuadKernel
public import Papers.arxiv_2406_05121.SlowPropagation
public import Papers.arxiv_2406_05121.UfcBank
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Papers.arxiv_2406_05121.Applications
import Papers.arxiv_2406_05121.ConvergenceRates
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.MatrixDilations
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.ScatteringStability
import Papers.arxiv_2406_05121.WaveletFrame
import Papers.arxiv_2406_05121.WeightCriteria

/-!
# Bandlimited Regularity and Unconditional Non-Vacuity Witnesses

Formalization of the `arXiv:2406.05121v2` remark following Corollary 3.12 (`ACHA_FuGe25.tex`,
lines 1506–1516) on bandlimited Sobolev/log-Sobolev inclusion and exponential energy decay,
together with unconditional non-degenerate joint-hypothesis witness theorems for every headline
theorem and custom predicate in `Papers.arxiv_2406_05121` under standard Lean axioms.

## Source correspondence

* Remark after Corollary 3.12 (`ACHA_FuGe25.tex`, lines 1506–1516): bandlimited inclusion in
  $H^s(\mathbb{R}^d)$ and $H^s_{\log}(\mathbb{R}^d)$ and exponential energy decay.
* Sections 1–4 (`ACHA_FuGe25.tex`): non-vacuity witnesses on Meyer, UFC, and cusp filters.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Matrix.Norms.L2Operator

/-! ### Bandlimited Sobolev, Log-Sobolev, and Exponential Decay (`ACHA_FuGe25.tex:1506-1516`) -/

/-- Every bandlimited filter $g \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with
$\mathrm{supp}(\widehat{g}) \subseteq \overline{B_R(0)}$ ($R \ge 0$) belongs to
$\mathcal{F}L_\omega^2(\mathbb{R}^d)$ whenever $\omega$ is nonnegative and nondecreasing on
$[0, R]$. -/
theorem bandlimited_mem_fourierWeightedL2 {d : ℕ} (g : FilterFun d) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport (𝓕 (⇑g.1)) ⊆ Metric.closedBall 0 R) {ω : ℝ → ℝ}
    (hω_nn : ∀ t ∈ Icc 0 R, 0 ≤ ω t) (hω_mono : MonotoneOn ω (Icc 0 R)) :
    g.1 ∈ fourierWeightedL2 d ω := by
  rw [mem_fourierWeightedL2_iff]
  let ωtilde : ℝ → ℝ := fun t ↦ if t < 0 then ω 0 else if t ≤ R then ω t else ω R
  have hωtilde_mono : Monotone ωtilde := fun x y hxy ↦ by
    dsimp only [ωtilde]; have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
    have hRmem : R ∈ Icc 0 R := ⟨hR, le_rfl⟩
    by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0
    · simp [hx0, hy0]
    · simp only [hx0, hy0, ↓reduceIte]; split_ifs with hyR
      exacts [hω_mono h0 ⟨not_lt.mp hy0, hyR⟩ (not_lt.mp hy0), hω_mono h0 hRmem hR]
    · linarith
    · by_cases hxR : x ≤ R <;> by_cases hyR : y ≤ R
      · simp only [hx0, hy0, hxR, hyR, ↓reduceIte]
        exact hω_mono ⟨not_lt.mp hx0, hxR⟩ ⟨not_lt.mp hy0, hyR⟩ hxy
      · simp only [hx0, hy0, hxR, hyR, ↓reduceIte]
        exact hω_mono ⟨not_lt.mp hx0, hxR⟩ hRmem hxR
      · exact absurd (hxy.trans hyR) hxR
      · simp [hx0, hy0, hxR, hyR]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Eucl d ↦ ((ωtilde ‖ξ‖ : ℝ) : ℂ) * (𝓕 g.1 : L2Signal d) ξ) volume :=
    ((Complex.continuous_ofReal.measurable.comp
      (hωtilde_mono.measurable.comp continuous_norm.measurable)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable _)
  have hmem_tilde : MemLp
      (fun ξ : Eucl d ↦ ((ωtilde ‖ξ‖ : ℝ) : ℂ) * (𝓕 g.1 : L2Signal d) ξ) 2 volume := by
    refine ((Lp.memLp (𝓕 g.1)).const_mul ((ω R : ℝ) : ℂ)).mono hmeas
      (Eventually.of_forall fun ξ ↦ ?_)
    have hnot : ¬ ‖ξ‖ < 0 := not_lt.mpr (norm_nonneg ξ)
    have hωt_nn : 0 ≤ ωtilde ‖ξ‖ := by
      dsimp only [ωtilde]; simp only [hnot, ↓reduceIte]
      split_ifs with hle
      · exact hω_nn _ ⟨norm_nonneg ξ, hle⟩
      · exact hω_nn R ⟨hR, le_rfl⟩
    have hωt_le : ωtilde ‖ξ‖ ≤ ω R := by
      dsimp only [ωtilde]; simp only [hnot, ↓reduceIte]
      split_ifs with hle
      · exact hω_mono ⟨norm_nonneg ξ, hle⟩ ⟨hR, le_rfl⟩ hle
      · exact le_rfl
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hωt_nn, Real.norm_of_nonneg (hω_nn R ⟨hR, le_rfl⟩)]
    exact mul_le_mul_of_nonneg_right hωt_le (norm_nonneg _)
  refine hmem_tilde.ae_eq ?_
  filter_upwards [fourier_L2_ae_eq_fourier_L1 g.1 g.2] with ξ hξ
  by_cases hball : ‖ξ‖ ≤ R
  · simp [ωtilde, not_lt.mpr (norm_nonneg ξ), hball]
  · have hF0 : 𝓕 (⇑g.1) ξ = 0 := by
      by_contra hne
      have hmem := hsupp (subset_tsupport _ (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem; exact hball hmem
    rw [hξ, hF0, mul_zero, mul_zero]

/-- Every bandlimited filter $g \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with
$\mathrm{supp}(\widehat{g}) \subseteq \overline{B_R(0)}$ belongs to $H^s(\mathbb{R}^d)$ for all
$s \ge 0$. -/
theorem bandlimited_mem_sobolevH {d : ℕ} (g : FilterFun d) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hsupp : tsupport (𝓕 (⇑g.1)) ⊆ Metric.closedBall 0 R) :
    g.1 ∈ sobolevH d s := by
  rw [sobolevH_def]
  refine bandlimited_mem_fourierWeightedL2 g hR hsupp
    (fun t _ ↦ (sobolevWeight_pos_and_monotone hs).1 t |>.le) fun x hx y hy hxy ↦ ?_
  rw [sobolevWeight_apply, sobolevWeight_apply]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [hx.1, hy.1]) (by positivity)

/-- Every bandlimited filter $g \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with
$\mathrm{supp}(\widehat{g}) \subseteq \overline{B_R(0)}$ belongs to $H^s_{\log}(\mathbb{R}^d)$
for all $s \ge 0$. -/
theorem bandlimited_mem_logSobolevH {d : ℕ} (g : FilterFun d) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hsupp : tsupport (𝓕 (⇑g.1)) ⊆ Metric.closedBall 0 R) :
    g.1 ∈ logSobolevH d s := by
  rw [logSobolevH_def]
  refine bandlimited_mem_fourierWeightedL2 g hR hsupp ?_ ?_
  · intro t ht; rw [logSobolevWeight_apply]
    exact Real.rpow_nonneg (Real.log_nonneg (by linarith [ht.1, Real.one_le_exp zero_le_one])) s
  · intro x hx y hy hxy; rw [logSobolevWeight_apply, logSobolevWeight_apply]
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith [hx.1, Real.one_le_exp zero_le_one]))
      (Real.log_le_log (by linarith [hx.1, Real.exp_pos 1]) (by linarith)) hs

/-- Exponential energy decay $W_N[\Psi](g) \in \mathcal{O}(\alpha(\gamma, \rho)^{2N})$ for every
bandlimited signal $g \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ under cone-annulus localization
(`Remark` following `Corollary 3.12`, `ACHA_FuGe25.tex`, lines 1506–1516). -/
theorem energyRemainder_order_bandlimited {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (g : FilterFun d) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport (𝓕 (⇑g.1)) ⊆ Metric.closedBall 0 R) :
    IsOrderSeq (fun N ↦ energyRemainder Ψ N g.1) (fun N : ℕ ↦ decayFactor γ ρ ^ (2 * N)) := by
  have hord := energyRemainder_order_sobolevH χ Ψ hloc zero_lt_one
    (bandlimited_mem_sobolevH g hR zero_le_one hsupp)
  have hfn : (fun N : ℕ ↦ decayFactor γ ρ ^ (2 * min (1 : ℝ) 1 * (N : ℝ))) =
      fun N : ℕ ↦ decayFactor γ ρ ^ (2 * N) := funext fun N ↦ by
    rw [min_self, mul_one, show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  simpa only [hfn] using hord

/-! ### Non-Triviality of Meyer and UFC Scaling Filters -/

private lemma norm_pos_of_fourier_one_ball {d : ℕ} (g : FilterFun d)
    (h1 : ∀ ξ ∈ Metric.closedBall (0 : Eucl d) 1, 𝓕 (⇑g.1) ξ = 1) : 0 < ‖g.1‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hFg0 : (𝓕 g.1 : L2Signal d) = 0 := by rw [h0]; exact map_zero _
  have hae0 : (𝓕 g.1 : L2Signal d) =ᵐ[volume] 0 := by
    rw [hFg0]; exact Lp.coeFn_zero ℂ 2 volume
  have hnull : volume (Metric.ball (0 : Eucl d) 1) = 0 := by
    refine measure_mono_null (fun ξ hξ ↦ ?_)
      (mem_ae_iff.mp ((fourier_L2_ae_eq_fourier_L1 g.1 g.2).symm.trans hae0))
    simp [h1 ξ (Metric.ball_subset_closedBall hξ)]
  exact (Metric.measure_ball_pos volume (0 : Eucl d) zero_lt_one).ne' hnull

/-- Non-triviality of the Meyer father wavelet `meyerFather b hb` in $L^2(\mathbb{R})$. -/
theorem norm_meyerFather_pos (b : ℝ) (hb : 1 < b) : 0 < ‖(meyerFather b hb).1‖ :=
  norm_pos_of_fourier_one_ball (meyerFather b hb) fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    exact fourier_meyerFather_eq_one_of_norm_le_one b hb hξ

/-- Non-triviality of the UFC father filter `ufcFather s hs` in $L^2(\mathbb{R})$. -/
theorem norm_ufcFather_pos (s : ℝ) (hs : 0 < s) : 0 < ‖(ufcFather s hs).1‖ :=
  norm_pos_of_fourier_one_ball (ufcFather s hs) fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    exact fourier_ufcFather_eq_one s hs hξ

/-! ### Non-Vacuity Witnesses for Sections 1–2 -/

/-- Unconditional non-degenerate witness for Section 1 (`energy_decomposition`,
`energyRemainder_fullFrame`, `nonexpansive_windowedPathSetPropagator`,
`energyRemainder_dilateL2`, `windowed_modulus_ne_zero_of_fourier_zero_ne_zero`) and bandlimited
`cuspSignal1D` regularity on the Meyer filter bank. -/
theorem witness_scattering_stability_meyer :
    let χ := meyerFather 2 one_lt_two
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1
    let g := χ.1
    let h := cuspSignal1D.1
    g ≠ 0 ∧ h ≠ 0 ∧ h ∈ sobolevH 1 2 ∧ h ∈ logSobolevH 1 2 ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N h)
        (fun N : ℕ ↦ decayFactor ((2 : ℝ) ^ (-2 : ℝ)) 0 ^ (2 * N)) ∧
      IsSemiDiscreteParsevalFrame (insert χ Ψ) ∧ convL2 (modulusL2 h) χ ≠ 0 ∧
      ‖@scatteringTransform 1 χ Ψ (isScatteringFilterBank_meyer_zero 2 one_lt_two) h‖ ≤ ‖h‖ ∧
        energyRemainder (insert χ Ψ) 2 h = ‖h‖ ^ 2 ∧
      (∑ n ∈ Finset.range 2, ‖windowedPathSetPropagator (pathSet Ψ n) χ h
          (@memℓp_windowedPathPropagator_of_subset_pathSet 1 χ Ψ
            (isScatteringFilterBank_meyer_zero 2 one_lt_two) (pathSet Ψ n) n Subset.rfl h)‖ ^ 2) +
        energyRemainder Ψ 2 h = ‖h‖ ^ 2 ∧
      ‖windowedPathSetPropagator (pathSet Ψ 1) χ g
          (@memℓp_windowedPathPropagator_of_subset_pathSet 1 χ Ψ
            (isScatteringFilterBank_meyer_zero 2 one_lt_two) (pathSet Ψ 1) 1 Subset.rfl g) -
        windowedPathSetPropagator (pathSet Ψ 1) χ h
          (@memℓp_windowedPathPropagator_of_subset_pathSet 1 χ Ψ
            (isScatteringFilterBank_meyer_zero 2 one_lt_two) (pathSet Ψ 1) 1 Subset.rfl h)‖ ≤
        ‖pathSetPropagator (pathSet Ψ 1) g
            (@memℓp_pathPropagator 1 χ Ψ
              (isScatteringFilterBank_meyer_zero 2 one_lt_two) (pathSet Ψ 1) 1 Subset.rfl g) -
          pathSetPropagator (pathSet Ψ 1) h
            (@memℓp_pathPropagator 1 χ Ψ
              (isScatteringFilterBank_meyer_zero 2 one_lt_two) (pathSet Ψ 1) 1 Subset.rfl h)‖ ∧
      energyRemainder (dilateFilter1 A⁻¹ '' Ψ) 1 (dilateL2 A⁻¹ h) = energyRemainder Ψ 1 h := by
  dsimp only; let χ := meyerFather 2 one_lt_two; let Ψ := meyerWaveletBank 2 one_lt_two 0
  let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  have hg : χ.1 ≠ 0 := norm_pos_iff.mp (norm_meyerFather_pos 2 one_lt_two)
  have hh : cuspSignal1D.1 ≠ 0 := norm_pos_iff.mp norm_cuspSignal1D_pos
  have hχ0 : 𝓕 (⇑χ.1) 0 ≠ 0 := by
    rw [fourier_meyerFather_eq_one_of_norm_le_one 2 one_lt_two (by simp)]; exact one_ne_zero
  exact ⟨hg, hh,
    bandlimited_mem_sobolevH cuspSignal1D (by norm_num) (by norm_num) tsupport_fourier_cuspSignal1D,
    bandlimited_mem_logSobolevH cuspSignal1D (by norm_num) (by norm_num)
      tsupport_fourier_cuspSignal1D,
    energyRemainder_order_bandlimited χ Ψ
      (isConeAnnulusLocalized_meyerWaveletBank_zero 2 one_lt_two)
      cuspSignal1D (by norm_num) tsupport_fourier_cuspSignal1D,
    isSemiDiscreteParsevalFrame_insert χ Ψ, windowed_modulus_ne_zero_of_fourier_zero_ne_zero hh hχ0,
    norm_scatteringTransform_le χ Ψ cuspSignal1D.1, energyRemainder_fullFrame χ Ψ 2 cuspSignal1D.1,
    energy_decomposition χ Ψ 2 cuspSignal1D.1,
    nonexpansive_windowedPathSetPropagator χ Ψ Subset.rfl χ.1 cuspSignal1D.1,
    by
      have hd : dilateL2 A (dilateL2 A⁻¹ cuspSignal1D.1) = cuspSignal1D.1 := by
        rw [← dilateL2_mul, inv_mul_cancel, dilateL2_one]
      exact ((energyRemainder_dilateL2 Ψ 1 A (dilateL2 A⁻¹ cuspSignal1D.1)).symm).trans
        (congrArg (energyRemainder Ψ 1) hd)⟩

private lemma minSingularValue_scaleTwo_pow (k : ℕ) :
    Matrix.minSingularValue ((scaleOrthogonalGL (d := 1) (2 : ℝ) two_ne_zero 1 ^ k :
        Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) ^ k := by
  let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL (2 : ℝ) two_ne_zero 1
  have hm_eq : (A ^ k : Matrix.GeneralLinearGroup (Fin 1) ℝ) =
      scaleOrthogonalGL ((2 : ℝ) ^ k) (pow_ne_zero k two_ne_zero) 1 := by
    induction k with
    | zero => exact Units.ext (by simp)
    | succ k ih =>
      apply Units.ext; rw [pow_succ, Units.val_mul, ih, coe_scaleOrthogonalGL,
        coe_scaleOrthogonalGL, coe_scaleOrthogonalGL, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, OneMemClass.coe_one, Matrix.mul_one, pow_succ]
  rw [hm_eq]
  let B : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
    scaleOrthogonalGL ((2 : ℝ) ^ k) (pow_ne_zero k two_ne_zero) 1
  have hB_unit : IsUnit (B : Matrix (Fin 1) (Fin 1) ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ B.det_ne_zero)
  have hinv_coe : ((B⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ ((2 : ℝ) ^ k)⁻¹) := by
    have hmul : (B : Matrix (Fin 1) (Fin 1) ℝ) *
        Matrix.diagonal (fun _ : Fin 1 ↦ ((2 : ℝ) ^ k)⁻¹) = 1 := by
      rw [coe_scaleOrthogonalGL, Matrix.smul_mul]; ext i j; fin_cases i; fin_cases j
      simp
    rw [← Matrix.inv_eq_right_inv hmul]; exact Matrix.GeneralLinearGroup.coe_inv B
  have hinv_norm : ‖((B⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ)‖ = ((2 : ℝ) ^ k)⁻¹ := by
    rw [hinv_coe, Matrix.l2_opNorm_diagonal, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    exact Real.norm_of_nonneg (by positivity)
  rw [Matrix.minSingularValue_def, Fintype.card_fin,
    ← inv_inv ((Matrix.toEuclideanLin (B : Matrix (Fin 1) (Fin 1) ℝ)).singularValues (1 - 1)),
    ← Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB_unit,
    ← Matrix.GeneralLinearGroup.coe_inv B, hinv_norm, inv_inv]

private lemma dilateFilter1_meyer_mono (m : ℕ) (_hm : 1 ≤ m) :
    let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL (2 : ℝ) two_ne_zero 1
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    dilateFilter1 (A ^ m)⁻¹ '' Ψ ⊆ dilateFilter1 (A ^ (m + 1))⁻¹ '' Ψ := by
  intro A Ψ; rintro _ ⟨_, hψ, rfl⟩
  dsimp only [Ψ] at hψ ⊢
  rw [meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def] at hψ
  rcases hψ with ⟨L, ⟨j, hj, M, hM, rfl⟩, rfl⟩
  have hL_eq : transposeGL (scaleOrthogonalGL ((2 : ℝ) ^ (j + 1))
      (zpow_ne_zero _ two_ne_zero) M) =
      transposeGL (scaleOrthogonalGL ((2 : ℝ) ^ j) (zpow_ne_zero _ two_ne_zero) M) * A := by
    apply Units.ext; rw [Units.val_mul, coe_transposeGL, coe_transposeGL, coe_scaleOrthogonalGL,
      coe_scaleOrthogonalGL, coe_scaleOrthogonalGL, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, OneMemClass.coe_one, Matrix.mul_one,
      ← zpow_add_one₀ two_ne_zero j]
  rw [meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def]
  refine ⟨waveletFilter (meyerMother 2 one_lt_two)
      (scaleOrthogonalGL ((2 : ℝ) ^ (j + 1)) (zpow_ne_zero _ two_ne_zero) M),
    ⟨_, ⟨j + 1, by omega, M, hM, rfl⟩, rfl⟩, ?_⟩
  rw [waveletFilter_def, waveletFilter_def, hL_eq, dilateFilter1_mul, ← dilateFilter1_mul]
  congr 1
  group

/-- Unconditional non-degenerate witness for `approx_additivity` (Lemma 2.1) on
`(meyerFather 2 one_lt_two, meyerWaveletBank 2 one_lt_two 0)`. -/
theorem witness_approx_additivity_meyer :
    let χ := meyerFather 2 one_lt_two
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1
    let g := χ.1
    let η : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
    let a : ℕ → ℂ := fun k ↦ (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
    g ≠ 0 ∧ IsScatteringFilterBank χ Ψ ∧ Summable η ∧ Summable (approxAdditivityEps η) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ fLim : L2Signal 1,
        HasSum (fun k : ℕ ↦ a k • dilateL2 (A ^ m k) g) fLim ∧
        ∀ N ≥ 1,
          (∑' k : ℕ, (‖a (1 + k)‖ ^ 2 / 2 * energyRemainder Ψ N (dilateL2 (A ^ m (1 + k)) g) -
            2 * (∑' r : ℕ, ‖a r‖ ^ 2) * approxAdditivityEps η (1 + k))) ≤
            energyRemainder Ψ N fLim := by
  dsimp only; let χ := meyerFather 2 one_lt_two; let Ψ := meyerWaveletBank 2 one_lt_two 0
  let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1; let g := χ.1
  let η : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
  let a : ℕ → ℂ := fun k ↦ (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  have hg : g ≠ 0 := norm_pos_iff.mp (norm_meyerFather_pos 2 one_lt_two)
  have hη_pos : ∀ k, 0 < η k := fun _ ↦ by positivity
  have hη_summ : Summable η :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
      Nat.succ_injective
  have hpow_le : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); push_cast
                   rw [pow_succ']; linarith
  have heps_summ : Summable (approxAdditivityEps η) := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * η k) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        dsimp only [η]
        calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ (k + 1)
            ≤ (2 : ℝ) ^ k * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) :=
              mul_le_mul (hpow_le k) (by rw [pow_succ']) (by positivity) (by positivity)
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
              rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _)
    have h2 : Summable (fun k : ℕ ↦ ∑' j : ℕ, η (k + 1 + j)) := by
      have hts : ∀ k : ℕ, (∑' j : ℕ, η (k + 1 + j)) = (1 / 3 : ℝ) * η k := fun k ↦ by
        have hshift : (fun j : ℕ ↦ η (k + 1 + j)) =
            fun j : ℕ ↦ (1 / 4 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ j := funext fun j ↦ by
          dsimp only [η]; rw [show k + 1 + j + 1 = (k + 2) + j by omega, pow_add]
        rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          pow_succ _ (k + 1)]; dsimp only [η]; norm_num; ring
      simp_rw [hts]; exact hη_summ.mul_left _
    have heq : approxAdditivityEps η =
        fun k : ℕ ↦ ((k : ℝ) + 1) * η k + ∑' j : ℕ, η (k + 1 + j) :=
      funext fun k ↦ approxAdditivityEps_apply η k
    rw [heq]; exact h1.add h2
  have ha_norm : ∀ k : ℕ, ‖a k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [a]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      zpow_neg, zpow_natCast, ← inv_pow, one_div]
  have ha_l2 : Summable (fun k : ℕ ↦ ‖a k‖ ^ 2) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).congr fun k ↦ by
      rw [ha_norm, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hAm_tend : Tendsto (fun m : ℕ ↦
      Matrix.minSingularValue ((A ^ m : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
        Matrix (Fin 1) (Fin 1) ℝ)) atTop atTop := by
    have hsv : ∀ k : ℕ, Matrix.minSingularValue ((A ^ k : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
        Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) ^ k := fun k ↦ by
      dsimp only [A]; exact minSingularValue_scaleTwo_pow k
    simp_rw [hsv]; exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨_, hsep⟩ := matrix_dilations_satisfy_slowPropagation χ Ψ (fun m ↦ A ^ m) hAm_tend g g
    (Or.inr rfl)
  obtain ⟨Ψsub, m, hm0, hm_strict, _, hsub, hdisj, hiv, hv⟩ := hsep η hη_pos
  let fseq : ℕ → L2Signal 1 := fun k ↦ if m k = 0 then g else dilateL2 (A ^ m k) g
  have hfseq_eq : ∀ k : ℕ, fseq k = dilateL2 (A ^ m k) g := fun k ↦ by
    by_cases hk : m k = 0 <;> simp [fseq, hk, dilateL2_one]
  have hi : Summable (fun p : ℕ × ℕ ↦ ‖a p.1‖ * ‖a p.2‖ * ‖⟪fseq p.1, fseq p.2⟫_ℂ‖) := by
    have hgeom2 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      ((hgeom2.mul_of_nonneg hgeom2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right
        (‖g‖ ^ 2))
    have hcs : ‖⟪fseq p.1, fseq p.2⟫_ℂ‖ ≤ ‖g‖ ^ 2 := (norm_inner_le_norm _ _).trans_eq (by
      rw [hfseq_eq, hfseq_eq, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, sq])
    rw [ha_norm, ha_norm]; exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
  obtain ⟨fLim, hfLim, _, htech⟩ := approx_additivity χ Ψ fseq η hη_pos hη_summ a ha_l2 Ψsub hi
    heps_summ hsub hdisj hiv hv
  exact ⟨hg, ‹_›, hη_summ, heps_summ, m, hm_strict, fLim, by simpa only [hfseq_eq] using hfLim,
    fun N hN ↦ by simpa only [hfseq_eq] using (htech N hN 1).2⟩

/-- Unconditional non-degenerate witness for `approx_additivity_simplified` (`v2` Lemma 2.1
`Moreover` with an explicit zero entry `a 1 = 0`). -/
theorem witness_approx_additivity_simplified_meyer :
    let χ := meyerFather 2 one_lt_two
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1
    let g := χ.1
    let δ : ℝ := ‖g‖ ^ 2 / 8
    let a : ℕ → ℂ := fun k ↦ if k = 1 then 0 else (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
    let η : ℕ → ℝ := fun k ↦ min 1 (‖g‖ ^ 2 / 128) * (1 / 8 : ℝ) ^ (k + 1)
    g ≠ 0 ∧ IsScatteringFilterBank χ Ψ ∧ 0 < δ ∧ Summable η ∧ Summable (approxAdditivityEps η) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧
        (∀ k ≥ 1, 4 * δ ≤ energyRemainder Ψ k (dilateL2 (A ^ m k) g)) ∧
        (∀ k ≥ 1, a k = 0 ∨ approxAdditivityEps η k ≤ δ * ‖a k‖ ^ 2 / (2 * ∑' r : ℕ, ‖a r‖ ^ 2)) ∧
        ∃ fLim : L2Signal 1,
          HasSum (fun k : ℕ ↦ a k • dilateL2 (A ^ m k) g) fLim ∧
          ∀ N ≥ 1, δ * (∑' k : ℕ, ‖a (N + k)‖ ^ 2) ≤ energyRemainder Ψ N fLim := by
  dsimp only; let χ := meyerFather 2 one_lt_two; let Ψ := meyerWaveletBank 2 one_lt_two 0
  let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1; let g := χ.1
  let δ : ℝ := ‖g‖ ^ 2 / 8
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 0 else (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)
  let c : ℝ := min 1 (‖g‖ ^ 2 / 128)
  let η : ℕ → ℝ := fun k ↦ c * (1 / 8 : ℝ) ^ (k + 1)
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  have hg_pos : 0 < ‖g‖ := norm_meyerFather_pos 2 one_lt_two
  have hg : g ≠ 0 := norm_pos_iff.mp hg_pos
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hη_pos : ∀ k, 0 < η k := fun _ ↦ by positivity
  have hη_summ : Summable η :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).comp_injective
      Nat.succ_injective).mul_left c
  have hpow_le : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); push_cast
                   rw [pow_succ']; linarith
  have heps_le : ∀ k : ℕ, approxAdditivityEps η k ≤ (c / 7) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hts : (∑' j : ℕ, η (k + 1 + j)) = (1 / 7 : ℝ) * η k := by
      have hshift : (fun j : ℕ ↦ η (k + 1 + j)) =
          fun j : ℕ ↦ (c * (1 / 8 : ℝ) ^ (k + 2)) * (1 / 8 : ℝ) ^ j := funext fun j ↦ by
        dsimp only [η]; rw [show k + 1 + j + 1 = (k + 2) + j by omega, pow_add, mul_assoc]
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        pow_succ _ (k + 1)]; dsimp only [η]; norm_num; ring
    rw [approxAdditivityEps_apply, hts]
    have h1 : ((k : ℝ) + 1) * η k ≤ (c / 8) * (1 / 4 : ℝ) ^ k := by
      dsimp only [η]
      calc ((k : ℝ) + 1) * (c * (1 / 8 : ℝ) ^ (k + 1))
          = (c / 8) * (((k : ℝ) + 1) * (1 / 8 : ℝ) ^ k) := by rw [pow_succ']; ring
        _ ≤ (c / 8) * ((2 : ℝ) ^ k * (1 / 8 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow_le k) (by positivity))
              (by positivity)
        _ = (c / 8) * (1 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (1 / 7 : ℝ) * η k ≤ (c / 56) * (1 / 4 : ℝ) ^ k := by
      dsimp only [η]
      have hpow4 : (1 / 8 : ℝ) ^ (k + 1) ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) k) (by norm_num)
      calc (1 / 7 : ℝ) * (c * (1 / 8 : ℝ) ^ (k + 1))
          = (c / 7) * (1 / 8 : ℝ) ^ (k + 1) := by ring
        _ ≤ (c / 7) * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = (c / 56) * (1 / 4 : ℝ) ^ k := by ring
    linarith
  have heps_summ : Summable (approxAdditivityEps η) := by
    have hnonneg : ∀ k : ℕ, 0 ≤ approxAdditivityEps η k := fun k ↦ by
      rw [approxAdditivityEps_apply]
      exact add_nonneg (mul_nonneg (by positivity) (hη_pos k).le)
        (tsum_nonneg fun _ ↦ (hη_pos _).le)
    exact Summable.of_nonneg_of_le hnonneg heps_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _)
  have ha_norm_le : ∀ k : ℕ, ‖a k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [a]; split_ifs
    · simp
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
        ← inv_pow, one_div]
  have ha_l2 : Summable (fun k : ℕ ↦ ‖a k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      calc ‖a k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ha_norm_le k) 2
        _ = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  have ha_sum_le : ∑' r : ℕ, ‖a r‖ ^ 2 ≤ 4 / 3 := by
    have hgeom4 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    have hts := ha_l2.tsum_le_tsum (fun k ↦ by
      calc ‖a k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha_norm_le k) 2
        _ = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num) hgeom4
    exact hts.trans_eq (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have ha_sum_pos : 0 < ∑' r : ℕ, ‖a r‖ ^ 2 := by
    have h0 : 0 < ‖a 0‖ ^ 2 := by simp [a]
    exact lt_of_lt_of_le h0 (ha_l2.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  have hvii : ∀ k ≥ 1,
      a k = 0 ∨ approxAdditivityEps η k ≤ δ * ‖a k‖ ^ 2 / (2 * ∑' r : ℕ, ‖a r‖ ^ 2) := by
    intro k hk
    by_cases hk1 : k = 1
    · exact Or.inl (by simp [a, hk1])
    · refine Or.inr ?_
      have hak_sq : ‖a k‖ ^ 2 = (1 / 4 : ℝ) ^ k := by
        have ha_eq : a k = (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) := by dsimp only [a]; simp [hk1]
        rw [ha_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
          ← inv_pow, ← pow_mul, mul_comm k 2, pow_mul, inv_pow, ← inv_pow]
        norm_num
      have h1 : approxAdditivityEps η k ≤ (‖g‖ ^ 2 / 128) * (1 / 4 : ℝ) ^ k :=
        (heps_le k).trans (mul_le_mul_of_nonneg_right
          ((div_le_self hc_pos.le (by norm_num)).trans (min_le_right _ _)) (by positivity))
      have h2 : (‖g‖ ^ 2 / 128) * (1 / 4 : ℝ) ^ k ≤
          δ * ‖a k‖ ^ 2 / (2 * ∑' r : ℕ, ‖a r‖ ^ 2) := by
        rw [hak_sq, le_div_iff₀ (by positivity)]
        have hS2 : 2 * ∑' r : ℕ, ‖a r‖ ^ 2 ≤ 8 / 3 := by linarith
        have h_prod : ((‖g‖ ^ 2 / 128) * (1 / 4 : ℝ) ^ k) * (2 * ∑' r : ℕ, ‖a r‖ ^ 2) ≤
            ((‖g‖ ^ 2 / 128) * (1 / 4 : ℝ) ^ k) * (8 / 3) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
        refine h_prod.trans ?_
        have hpos4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
        dsimp only [δ]
        nlinarith [mul_nonneg (sq_nonneg ‖g‖) hpos4]
      exact h1.trans h2
  have hA_min : 1 < Matrix.minSingularValue (A : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h1 := minSingularValue_scaleTwo_pow 1; rw [pow_one] at h1
    change 1 < Matrix.minSingularValue ((scaleOrthogonalGL (d := 1) (2 : ℝ) two_ne_zero 1 :
      Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ)
    rw [h1]; norm_num
  have hsp := slow_propagation_single_expansive χ Ψ A hA_min dilateFilter1_meyer_mono
  have hfreq : ∀ k ≥ 1, ∀ M : ℕ, ∃ m ≥ M,
      ‖g‖ ^ 2 / 2 < energyRemainder Ψ k (dilateL2 (A ^ m) g) := fun k _ M ↦ by
    have hev := (hsp.2.1 g k).eventually (Ioi_mem_nhds (by nlinarith : ‖g‖ ^ 2 / 2 < ‖g‖ ^ 2))
    let ⟨m, hm⟩ := Filter.eventually_atTop.mp (hev.and (eventually_ge_atTop M))
    exact ⟨m, (hm m le_rfl).2, (hm m le_rfl).1⟩
  let n : ℕ → ℕ := Nat.rec 0 fun k prev ↦ (hfreq (k + 1) (by omega) (prev + 1)).choose
  have hn_strict : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ (hfreq (k + 1) (by omega) (n k + 1)).choose_spec.1
  have hn_gt : ∀ k ≥ 1, ‖g‖ ^ 2 / 2 < energyRemainder Ψ k (dilateL2 (A ^ n k) g) := fun k hk ↦ by
    cases k with | zero => omega | succ k =>
      exact (hfreq (k + 1) (by omega) (n k + 1)).choose_spec.2
  have hAn_tend : Tendsto (fun m : ℕ ↦
      Matrix.minSingularValue ((A ^ n m : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
        Matrix (Fin 1) (Fin 1) ℝ)) atTop atTop := by
    have hsv : ∀ k : ℕ, Matrix.minSingularValue ((A ^ k : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
        Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) ^ k := fun k ↦ by
      dsimp only [A]; exact minSingularValue_scaleTwo_pow k
    simp_rw [hsv]
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hn_strict.tendsto_atTop
  obtain ⟨_, hsep⟩ := matrix_dilations_satisfy_slowPropagation χ Ψ (fun m ↦ A ^ n m)
    hAn_tend g g (Or.inr rfl)
  obtain ⟨Ψsub, p, hp0, hp_strict, _, hsub, hdisj, hiv, hv⟩ := hsep η hη_pos
  let m : ℕ → ℕ := fun k ↦ n (p k)
  have hm_strict : StrictMono m := hn_strict.comp hp_strict
  let fseq : ℕ → L2Signal 1 := fun k ↦ if p k = 0 then g else dilateL2 (A ^ n (p k)) g
  have hfseq_eq : ∀ k : ℕ, fseq k = dilateL2 (A ^ m k) g := fun k ↦ by
    by_cases hk : p k = 0 <;> simp [fseq, m, hk, show n 0 = 0 from rfl, dilateL2_one]
  have hvi : ∀ k ≥ 1, 4 * δ ≤ energyRemainder Ψ k (fseq k) := fun k hk ↦ by
    have hk_le : k ≤ p k := hp_strict.id_le k
    rw [hfseq_eq]
    simpa [m, show 4 * δ = ‖g‖ ^ 2 / 2 by dsimp only [δ]; ring] using
      (hn_gt (p k) (hk.trans hk_le)).le.trans
        (antitone_energyRemainder χ Ψ (dilateL2 (A ^ n (p k)) g) hk_le)
  have hi : Summable (fun q : ℕ × ℕ ↦ ‖a q.1‖ * ‖a q.2‖ * ‖⟪fseq q.1, fseq q.2⟫_ℂ‖) := by
    have hgeom2 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
      ((hgeom2.mul_of_nonneg hgeom2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right
        (‖g‖ ^ 2))
    have hcs : ‖⟪fseq q.1, fseq q.2⟫_ℂ‖ ≤ ‖g‖ ^ 2 := (norm_inner_le_norm _ _).trans_eq (by
      rw [hfseq_eq, hfseq_eq, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, sq])
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (ha_norm_le q.1) (ha_norm_le q.2) (norm_nonneg _)
        (by positivity)) (sq_nonneg _))
  obtain ⟨fLim, hfLim, _, hrem⟩ := approx_additivity_simplified χ Ψ fseq η hη_pos hη_summ a ha_l2
    Ψsub hi heps_summ hsub hdisj hiv hv hδ hvi hvii
  exact ⟨hg, ‹_›, hδ, hη_summ, heps_summ, m, hm_strict,
    fun k hk ↦ by simpa [hfseq_eq] using hvi k hk,
    hvii, fLim, by simpa only [hfseq_eq] using hfLim, hrem⟩

/-- Unconditional non-degenerate joint-hypothesis witness for slow energy propagation
(Theorem 2.2, Proposition 2.3, Lemma 2.5, Corollary 2.6, Theorem 2.7, Corollary 2.8,
Corollary 4.6) on the 1D Meyer wavelet filter bank with dilation matrix $A = 2 I_1$. -/
theorem witness_slow_propagation_meyer :
    let χ := meyerFather 2 one_lt_two
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1
    let g := χ.1
    let E : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹ ^ 2
    g ≠ 0 ∧ IsScatteringFilterBank χ Ψ ∧ IsWaveletGenerated Ψ ∧
      1 < Matrix.minSingularValue (A : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (∀ m ≥ 1, dilateFilter1 (A ^ m)⁻¹ '' Ψ ⊆ dilateFilter1 (A ^ (m + 1))⁻¹ '' Ψ) ∧
      asympDilationFloor Ψ (fun m ↦ A ^ m) = 1 ∧ IsPosAntitoneNullSeq E ∧
      ∃ f : L2Signal 1,
        ‖f‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 * (1 + E 1) ∧ ‖f - g‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 * E 1 ∧
        ∀ N ≥ 1, (‖g‖ ^ 2 / 8) * E N ≤ energyRemainder Ψ N f := by
  dsimp only; let χ := meyerFather 2 one_lt_two; let Ψ := meyerWaveletBank 2 one_lt_two 0
  let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := scaleOrthogonalGL 2 two_ne_zero 1; let g := χ.1
  let E : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹ ^ 2
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  have hg : g ≠ 0 := norm_pos_iff.mp (norm_meyerFather_pos 2 one_lt_two)
  have hA_min : 1 < Matrix.minSingularValue (A : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h1 := minSingularValue_scaleTwo_pow 1; rw [pow_one] at h1
    change 1 < Matrix.minSingularValue ((scaleOrthogonalGL (d := 1) (2 : ℝ) two_ne_zero 1 :
      Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ)
    rw [h1]; norm_num
  have hsp := slow_propagation_single_expansive χ Ψ A hA_min dilateFilter1_meyer_mono
  have hE : IsPosAntitoneNullSeq E := isPosAntitoneNullSeq_iff.mpr
    ⟨fun _ _ ↦ by positivity,
     fun m _ n _ hmn ↦ pow_le_pow_left₀ (by positivity)
       (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 1))) 2,
     by
       have ht : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
         (tendsto_inv_atTop_zero.comp
           (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
       simpa [E] using ht⟩
  have hfreq : ∀ k ≥ 1, ∀ M : ℕ, ∃ m ≥ M,
      ‖g‖ ^ 2 / 2 < energyRemainder Ψ k (dilateL2 (A ^ m) g) := fun k _ M ↦ by
    have hg_pos : 0 < ‖g‖ := norm_meyerFather_pos 2 one_lt_two
    have hev := (hsp.2.1 g k).eventually (Ioi_mem_nhds (by nlinarith : ‖g‖ ^ 2 / 2 < ‖g‖ ^ 2))
    let ⟨m, hm⟩ := Filter.eventually_atTop.mp (hev.and (eventually_ge_atTop M))
    exact ⟨m, (hm m le_rfl).2, (hm m le_rfl).1⟩
  let n : ℕ → ℕ := Nat.rec 0 fun k prev ↦ (hfreq (k + 1) (by omega) (prev + 1)).choose
  have hn_strict : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ (hfreq (k + 1) (by omega) (n k + 1)).choose_spec.1
  have hn_gt : ∀ k ≥ 1, ‖g‖ ^ 2 / 2 < energyRemainder Ψ k (dilateL2 (A ^ n k) g) := fun k hk ↦ by
    cases k with | zero => omega | succ k =>
      exact (hfreq (k + 1) (by omega) (n k + 1)).choose_spec.2
  have hAn_tend : Tendsto (fun m ↦
      Matrix.minSingularValue ((A ^ n m : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
        Matrix (Fin 1) (Fin 1) ℝ)) atTop atTop := by
    have hsv : ∀ k : ℕ, Matrix.minSingularValue ((A ^ k : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
        Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) ^ k := fun k ↦ by
      dsimp only [A]; exact minSingularValue_scaleTwo_pow k
    simp_rw [hsv]
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hn_strict.tendsto_atTop
  obtain ⟨hbdd, hsep⟩ := matrix_dilations_satisfy_slowPropagation χ Ψ (fun m ↦ A ^ n m)
    hAn_tend g g (Or.inr rfl)
  let F : ℕ → L2Signal 1 := fun m ↦ if m = 0 then g else dilateL2 (A ^ n m) g
  have hCF_eq : sSup (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2) = ‖g‖ ^ 2 := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup hbdd ⟨0, by simp [F]⟩)
    rintro _ ⟨m, rfl⟩; by_cases hm : m = 0 <;> simp [F, hm]
  let δ : ℝ := ‖g‖ ^ 2 / 8
  have hsep_full : ∀ η : ℕ → ℝ, (∀ k, 0 < η k) →
      ∃ (Ψsub : ℕ → Set (FilterFun 1)) (m : ℕ → ℕ), m 0 = 0 ∧ StrictMono m ∧
        (∀ j k, j < k → ‖⟪F (m k), F (m j)⟫_ℂ‖ ≤ η k) ∧ (∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ) ∧
        Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)) ∧
        (∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (F (m k)) ψ.1‖ ^ 2 ≤ η k) ∧
        (∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (F (m j)) ψ.1‖ ^ 2 ≤ η k) ∧
        ∀ k ≥ 1, 4 * δ ≤ energyRemainder Ψ k (F (m k)) := fun η hη ↦ by
    obtain ⟨Ψsub, m, hm0, hm_strict, h1, h2, h3, h4, h5⟩ := hsep η hη
    refine ⟨Ψsub, m, hm0, hm_strict, h1, h2, h3, h4, h5, fun k hk ↦ ?_⟩
    have hm_ge : k ≤ m k := hm_strict.id_le k
    simpa [F, show m k ≠ 0 by omega, show 4 * δ = ‖g‖ ^ 2 / 2 by dsimp only [δ]; ring] using
      (hn_gt (m k) (hk.trans hm_ge)).le.trans
        (antitone_energyRemainder χ Ψ (dilateL2 (A ^ n (m k)) g) hm_ge)
  obtain ⟨f, hf1, hf2, hf3⟩ := arbitrarily_slow_energyRemainder χ Ψ F hbdd δ (by positivity)
    hsep_full E hE
  rw [hCF_eq] at hf1 hf2
  exact ⟨hg, ‹_›, isWaveletGenerated_meyerWaveletBank 2 one_lt_two 0, hA_min,
    dilateFilter1_meyer_mono, hsp.2.2.1, hE, f, hf1, by simpa [F, E] using hf2, hf3⟩

/-! ### Non-Vacuity Witnesses for Sections 3–4 -/

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3 (Theorems 3.5 and 3.9,
Lemma 3.11, Corollary 3.12, and Remark 3.13) on `(meyerFather 2 one_lt_two,
meyerWaveletBank 2 one_lt_two 0)` with `compactQuadKernel`, `sobolevWeight (1/2)`, and
`logSobolevWeight 2`. -/
theorem witness_integral_and_convergence_meyer :
    let χ := meyerFather 2 one_lt_two
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    let g := χ.1
    let α := decayFactor ((2 : ℝ) ^ (-2 : ℝ)) 0
    g ≠ 0 ∧ IsScatteringFilterBank χ Ψ ∧
      IsConeAnnulusLocalized Ψ 2 (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) - 1)) ((2 : ℝ) ^ (-2 : ℝ)) 0 ∧
      IsStronglyDomWeight 2 (sobolevWeight (1 / 2)) ∧ IsWeaklyDomWeight 2 (logSobolevWeight 2) ∧
      g ∈ decompSpace Ψ (sobolevWeight (1 / 2)) ∧ g ∈ decompSpace Ψ (logSobolevWeight 2) ∧
      (∃ C₀ > 0, ∀ N ≥ 2, energyRemainder Ψ N g ≤
        ∫ ξ : Eucl 1, ‖(𝓕 g : L2Signal 1) ξ‖ ^ 2 *
          (1 - ‖𝓕 compactQuadKernel ((C₀ * α ^ (N - 1)) • ξ)‖ ^ 2)) ∧
      (∀ N ≥ 1, energyRemainder Ψ N g ≤
        ∫ ξ : Eucl 1, ‖(𝓕 g : L2Signal 1) ξ‖ ^ 2 *
          (1 - ‖𝓕 compactQuadKernel ((1 * α ^ (N - 1)) • ξ)‖ ^ 2)) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g)
        (fun N ↦ (logSobolevWeight 2 (α ^ (-(N : ℤ)))) ^ (-2 : ℤ)) ∧
      (∃ C_q > 0, ∀ N ≥ 2, energyRemainder Ψ N g ≤
        max 1 (C_q * (1 : ℝ) ^ (2 : ℝ) * α ^ (-2 * (2 : ℝ))) *
          (∑' ψ : Ψ, sobolevWeight (1 / 2) (freqRadius ψ.1) ^ 2 * ‖convL2 g ψ.1‖ ^ 2) *
          (sobolevWeight (1 / 2) (α ^ (-(N : ℤ)))) ^ (-2 : ℤ)) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g) (fun N ↦ α ^ (2 * min (2 : ℝ) 1 * (N : ℝ))) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g) (fun N : ℕ ↦ (N : ℝ) ^ (-2 * (2 : ℝ))) ∧
      (∀ N : ℕ, energyRemainder Ψ N g ≤
        max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * ((2 : ℝ) ^ (((1 : ℕ) : ℝ) - 1)))) *
          sobolevNormSq 2 g * α ^ (min (2 * (2 : ℝ)) 1 * (N : ℝ))) ∧
      (∀ N ≥ 1, energyRemainder Ψ N g ≤
        max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * ((2 : ℝ) ^ (((1 : ℕ) : ℝ) - 1)))) *
          (Real.log α⁻¹) ^ (-min (2 * (2 : ℝ)) 1) *
          logSobolevNormSq 2 g * (N : ℝ) ^ (-min (2 * (2 : ℝ)) 1)) := by
  dsimp only; let χ := meyerFather 2 one_lt_two; let Ψ := meyerWaveletBank 2 one_lt_two 0
  let g := χ.1; let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  have hg : g ≠ 0 := norm_pos_iff.mp (norm_meyerFather_pos 2 one_lt_two)
  have hloc := isConeAnnulusLocalized_meyerWaveletBank_zero 2 one_lt_two
  have hR_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hsupp := tsupport_fourier_meyerFather_subset 2 one_lt_two
  have hg_sob_half := bandlimited_mem_sobolevH (s := 1 / 2) χ hR_nn (by norm_num) hsupp
  have hg_sob_two := bandlimited_mem_sobolevH (s := 2) χ hR_nn (by norm_num) hsupp
  have hg_log_two := bandlimited_mem_logSobolevH (s := 2) χ hR_nn (by norm_num) hsupp
  have hstrong := isStronglyDomWeight_sobolevWeight two_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hweak_log := isWeaklyDomWeight_logSobolevWeight two_pos (by norm_num : (0 : ℝ) < 2)
  have hdec_sob := fourierWeightedL2_subset_decompSpace χ Ψ hloc two_pos
    ((isStronglyDomWeight_iff.mp hstrong).1) (by rw [← sobolevH_def]; exact hg_sob_half)
  have hdec_log := fourierWeightedL2_subset_decompSpace χ Ψ hloc two_pos hweak_log
    (by rw [← logSobolevH_def]; exact hg_log_two)
  have hη : ∀ t ≥ 0, compactQuadEta t ∈ Icc 0 1 := fun _ ht ↦ compactQuadEta_mem_Icc ht
  obtain ⟨C₀, hC₀, hthm35⟩ := energyRemainder_le_integral χ Ψ hloc compactQuadKernel
    integrable_compactQuadKernel memLp_compactQuadKernel compactQuadKernel_nonneg compactQuadEta
    compactQuadEta_antitoneOn hη compactQuadEta_zero norm_fourier_compactQuadKernel
  have hle_chi : ∀ ξ : Eucl 1, ‖𝓕 compactQuadKernel ((1 : ℝ) • ξ)‖ ≤ ‖𝓕 (⇑χ.1) ξ‖ := fun ξ ↦ by
    rw [one_smul, norm_fourier_compactQuadKernel]
    by_cases hle1 : ‖ξ‖ ≤ 1
    · rw [fourier_meyerFather_eq_one_of_norm_le_one 2 one_lt_two hle1, norm_one]
      exact (compactQuadEta_mem_Icc (norm_nonneg ξ)).2
    · rw [compactQuadEta_eq_zero_of_one_le (le_of_not_ge hle1)]; exact norm_nonneg _
  obtain ⟨C_q, hC_q, hquad_bd⟩ := one_sub_norm_fourier_compactQuadKernel_sq_le
  have hquad_rpow : ∀ ξ : Eucl 1, 1 - ‖𝓕 compactQuadKernel ξ‖ ^ 2 ≤ C_q * ‖ξ‖ ^ (2 : ℝ) :=
    fun ξ ↦ by simpa [Real.rpow_two] using hquad_bd ξ
  refine ⟨hg, ‹_›, hloc, hstrong, hweak_log, hdec_sob, hdec_log,
    ⟨C₀, hC₀, fun N hN ↦ (hthm35 g N hN).2⟩,
    fun N hN ↦ (energyRemainder_le_integral_of_le χ Ψ hloc compactQuadKernel
      integrable_compactQuadKernel compactQuadKernel_nonneg compactQuadEta
      compactQuadEta_antitoneOn hη compactQuadEta_zero norm_fourier_compactQuadKernel
      zero_lt_one hle_chi g hN).2,
    energyRemainder_order_of_isWeaklyDomWeight χ Ψ hloc compactQuadKernel
      integrable_compactQuadKernel memLp_compactQuadKernel compactQuadKernel_nonneg compactQuadEta
      compactQuadEta_antitoneOn hη compactQuadEta_zero norm_fourier_compactQuadKernel two_pos
      hC_q hquad_rpow hweak_log hdec_log,
    ⟨C_q, hC_q, fun N hN ↦ energyRemainder_le_of_isStronglyDomWeight χ Ψ hloc compactQuadKernel
      integrable_compactQuadKernel compactQuadKernel_nonneg compactQuadEta
      compactQuadEta_antitoneOn hη compactQuadEta_zero norm_fourier_compactQuadKernel two_pos
      hC_q hquad_rpow zero_lt_one hle_chi hstrong hdec_sob hN⟩,
    energyRemainder_order_sobolevH χ Ψ hloc (by norm_num) hg_sob_two,
    energyRemainder_order_logSobolevH χ Ψ hloc (by norm_num) hg_log_two,
    fun N ↦ by
      simpa only [Nat.cast_one] using
        energyRemainder_le_sobolev_explicit χ Ψ hloc (by norm_num) hg_sob_two N,
    fun N hN ↦ by
      simpa only [Nat.cast_one] using
        energyRemainder_le_logSobolev_explicit χ Ψ hloc (by norm_num) hg_log_two hN⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 4.1 (`Corollary 4.2` and
`Remark 4.3`) on `(ufcFather 1 zero_lt_one, ufcBank 1 zero_lt_one)`. -/
theorem witness_ufc_bank :
    let χ := ufcFather 1 zero_lt_one
    let Ψ := ufcBank 1 zero_lt_one
    let g := χ.1
    let α := decayFactor (1 / (1 + 2 * (1 : ℝ))) 0
    g ≠ 0 ∧ IsScatteringFilterBank χ Ψ ∧ IsSemiDiscreteParsevalFrame (insert χ Ψ) ∧
      HasUniformFreqConcentration Ψ 2 (ufcScale 1) (1 / (1 + 2 * (1 : ℝ))) 0 ∧ ufcBound Ψ ≤ 1 ∧
      energyRemainder Ψ 1 g = ‖g‖ ^ 2 - ‖convL2 g χ‖ ^ 2 ∧
      (∀ N ≥ 2, energyRemainder Ψ N g ≤
        max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α ^ 2 * ufcScale 1 1)) *
          ufcBound Ψ * (‖g‖ ^ 2 - ‖convL2 g χ‖ ^ 2) * α ^ N) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g) (fun N : ℕ ↦ α ^ (2 * N)) ∧
      (fourierWeightedL2 1 Real.sqrt ⊂ decompSpace Ψ Real.sqrt ∧
        decompSpace Ψ Real.sqrt = Set.univ) ∧
      (fourierWeightedL2 1 id ⊂ decompSpace Ψ id ∧ decompSpace Ψ id = Set.univ) := by
  dsimp only; let χ := ufcFather 1 zero_lt_one; let Ψ := ufcBank 1 zero_lt_one
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_ufc 1 zero_lt_one
  have hg : χ.1 ≠ 0 := norm_pos_iff.mp (norm_ufcFather_pos 1 zero_lt_one)
  have hufc := hasUniformFreqConcentration_ufcBank 1 zero_lt_one
  exact ⟨hg, ‹_›, isSemiDiscreteParsevalFrame_ufc 1 zero_lt_one, hufc,
    ufcBound_ufcBank_le 1 zero_lt_one, energyRemainder_one_eq_norm_sq_sub_conv χ Ψ χ.1,
    fun _ hN ↦ by simpa only [Nat.cast_one] using energyRemainder_le_ufc χ Ψ hufc χ.1 hN,
    energyRemainder_order_ufc χ Ψ hufc χ.1,
    fourierWeightedL2_ssubset_decompSpace_sqrt χ Ψ hufc,
    fourierWeightedL2_ssubset_decompSpace_id χ Ψ hufc⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 4.2 (`Corollary 4.7`,
`Remark 4.8`, `Remark 4.9`, `isScatteringFilterBank_wavelet_iff`) on
`(meyerMother 2 one_lt_two, meyerFather 2 one_lt_two)` with `M_ψ = 1`, `ρ = 0`, `κ = 2`,
and `s = 2`. -/
theorem witness_wavelet_decay_meyer :
    let ψ := meyerMother 2 one_lt_two
    let φ := meyerFather 2 one_lt_two
    let Ψ := meyerWaveletBank 2 one_lt_two 0
    let g := φ.1
    let α := Real.sqrt (1 - 4 * (2 : ℝ) ^ ((2 : ℕ) : ℝ) / (1 + (2 : ℝ) ^ ((2 : ℕ) : ℝ)) ^ 2 *
      (1 - (0 : ℝ)) ^ 2)
    g ≠ 0 ∧ IsWaveletAdmissible 2 ⊤ ψ φ ∧ IsWaveletGenerated Ψ ∧
      IsScatteringFilterBank (waveletLowPass 2 one_lt_two 0 φ) Ψ ∧
      Set.InjOn (waveletFilter ψ) (waveletIndexSet 2 one_lt_two ⊤ 0) ∧
      IsConeAnnulusLocalized Ψ 2 (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℤ) - (0 : ℤ) - 1))
        ((2 : ℝ) ^ (-(2 : ℝ))) 0 ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g)
        (fun N ↦ (logSobolevWeight 2 (α ^ (-(N : ℤ)))) ^ (-2 : ℤ)) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g) (fun N ↦ α ^ (2 * min (2 : ℝ) 1 * (N : ℝ))) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g) (fun N : ℕ ↦ (N : ℝ) ^ (-2 * (2 : ℝ))) ∧
      IsOrderSeq (fun N ↦ energyRemainder Ψ N g)
        (fun N : ℕ ↦ (((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 + 1)) ^ (2 * min (2 : ℝ) 1 * (N : ℝ))) ∧
      Dense {f : L2Signal 1 | ¬ HasFiniteMixedScatteringNorm Ψ f} ∧
      HasFiniteMixedScatteringNorm Ψ g := by
  dsimp only; let ψ := meyerMother 2 one_lt_two; let φ := meyerFather 2 one_lt_two
  let Ψ := meyerWaveletBank 2 one_lt_two 0
  let _ : IsScatteringFilterBank (waveletLowPass 2 one_lt_two 0 φ) Ψ :=
    isScatteringFilterBank_meyer 2 one_lt_two 0
  have hg : φ.1 ≠ 0 := norm_pos_iff.mp (norm_meyerFather_pos 2 one_lt_two)
  have hadm := isWaveletAdmissible_meyer 2 one_lt_two
  have hbank_w : IsScatteringFilterBank (waveletLowPass 2 one_lt_two 0 φ)
      (waveletSet ψ 2 one_lt_two ⊤ 0) := by
    rw [← meyerWaveletBank_def 2 one_lt_two 0]; exact inferInstance
  have hinj := (isScatteringFilterBank_wavelet_iff (J := 0) hadm
    (waveletLowPass_not_mem_waveletSet (J := 0) hadm)).mp hbank_w
  have hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone 1 0 ∩ sphericalShell 0 (2 : ℝ)⁻¹ ((2 : ℝ) ^ ((2 : ℤ) - 1)) := by
    intro ξ hξ
    rcases tsupport_fourier_meyerMother_subset_cone_shell 2 one_lt_two hξ with ⟨hcone, hshell⟩
    rw [mem_sphericalShell_zero_iff] at hshell
    refine ⟨by rw [rotatedOrthantCone_def]; exact ⟨ξ, hcone, by simp⟩, ?_⟩
    rw [mem_sphericalShell_zero_iff]
    have hexp_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℤ) - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact ⟨hshell.1, hshell.2.trans hexp_le⟩
  have hloc := isConeAnnulusLocalized_wavelet (ha := one_lt_two) (J := 0) hadm 1 le_rfl zero_lt_one
    le_rfl hsupp
  have hR_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hg_sob := bandlimited_mem_sobolevH (s := 2) φ hR_nn (by norm_num)
    (tsupport_fourier_meyerFather_subset 2 one_lt_two)
  have hg_log := bandlimited_mem_logSobolevH (s := 2) φ hR_nn (by norm_num)
    (tsupport_fourier_meyerFather_subset 2 one_lt_two)
  have hweak := isWeaklyDomWeight_logSobolevWeight two_pos (by norm_num : (0 : ℝ) < 2)
  have hg_dec := fourierWeightedL2_subset_decompSpace (waveletLowPass 2 one_lt_two 0 φ)
    (waveletSet ψ 2 one_lt_two ⊤ 0) hloc two_pos hweak (by rw [← logSobolevH_def]; exact hg_log)
  exact ⟨hg, hadm, isWaveletGenerated_meyerWaveletBank 2 one_lt_two 0, ‹_›, hinj,
    by rw [meyerWaveletBank_def]; exact hloc,
    by
      rw [meyerWaveletBank_def]
      exact wavelet_energyRemainder_order_of_isWeaklyDomWeight (ha := one_lt_two) (J := 0) hadm 1
        le_rfl zero_lt_one le_rfl hsupp hweak hg_dec,
    by
      rw [meyerWaveletBank_def]
      exact wavelet_energyRemainder_order_sobolevH (ha := one_lt_two) (J := 0) hadm 1 le_rfl
        zero_lt_one le_rfl hsupp (by norm_num) hg_sob,
    by
      rw [meyerWaveletBank_def]
      exact wavelet_energyRemainder_order_logSobolevH (ha := one_lt_two) (J := 0) hadm 1 le_rfl
        zero_lt_one le_rfl hsupp (by norm_num) hg_log,
    by
      rw [meyerWaveletBank_def]
      exact wavelet_sobolev_decay_one_dim (ha := one_lt_two) (J := 0) hadm 1 hsupp (by norm_num)
        hg_sob,
    dense_not_hasFiniteMixedScatteringNorm_of_isWaveletGenerated (waveletLowPass 2 one_lt_two 0 φ) Ψ
      (isWaveletGenerated_meyerWaveletBank 2 one_lt_two 0),
    by
      rw [meyerWaveletBank_def]
      exact wavelet_hasFiniteMixedScatteringNorm_of_logSobolevH (ha := one_lt_two) (J := 0) hadm 1
        le_rfl zero_lt_one le_rfl hsupp (by norm_num) hg_log⟩

end Papers.arxiv_2406_05121
