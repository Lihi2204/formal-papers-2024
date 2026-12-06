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
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.SmoothWavelets

/-!
# Smooth Meyer Wavelet Filter Bank in Dimension 1

Concrete $C_c^\infty$-bandlimited Schwartz construction of a general-base smooth Meyer
father/mother wavelet family (`meyerFather`, `meyerMother`, `meyerWaveletBank`) for arbitrary
dilation base $b > 1$ in dimension $d = 1$ with a flat unit plateau in frequency, witnessing
Example 1.2 at $b = 2$, directional wavelet admissibility (`IsWaveletAdmissible`), wavelet
generation (`IsWaveletGenerated`), scattering filter-bank structure (`IsScatteringFilterBank`),
and cone-annulus localization (`IsConeAnnulusLocalized`) for `arXiv:2406.05121v2` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.meyerFather`, `Papers.arxiv_2406_05121.meyerMother`,
  `Papers.arxiv_2406_05121.meyerWaveletBank`: smooth Meyer father/mother wavelets and
  directional wavelet filter bank for base $b > 1$.
* `Papers.arxiv_2406_05121.injOn_waveletFilter_meyerMother`,
  `Papers.arxiv_2406_05121.isWaveletAdmissible_meyer`,
  `Papers.arxiv_2406_05121.isWaveletGenerated_meyerWaveletBank`: injectivity, admissibility,
  and wavelet-generation theorems.
* `Papers.arxiv_2406_05121.meyer_two_satisfies_example_1_2`,
  `Papers.arxiv_2406_05121.isScatteringFilterBank_meyer`,
  `Papers.arxiv_2406_05121.isSemiDiscreteParsevalFrame_meyer`,
  `Papers.arxiv_2406_05121.isConeAnnulusLocalized_meyerWaveletBank_zero`: Example 1.2 witness,
  Parseval frame, and cone-annulus localization.

## Source correspondence

* Example 1.2 (`\label{ex: wavelet filters in dimension 1}`, `ACHA_FuGe25.tex`,
  lines 371–385)
* Section 4.2 (`\label{sec: Scattering with wavelets}`, `ACHA_FuGe25.tex`,
  lines 1603–1641, 1672–1693)

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal

/-! ### General-Base Smooth Meyer Wavelet Family (`b > 1`) in Dimension `d = 1` -/

private lemma meyer_inv_lt_rpow_neg_half {b : ℝ} (hb : 1 < b) :
    b⁻¹ < b ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one b]
  exact Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)

private lemma meyer_rpow_neg_half_le_one {b : ℝ} (hb : 1 < b) :
    b ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  simpa using (Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num : -(1 / 2 : ℝ) < 0)).le

private lemma meyer_one_lt_rpow_half {b : ℝ} (hb : 1 < b) :
    1 < b ^ (1 / 2 : ℝ) :=
  Real.one_lt_rpow hb (by norm_num)

private def meyerFatherProfile (b : ℝ) (hb : 1 < b) : ℝ → ℝ :=
  bumpSin 1 (b ^ (1 / 2 : ℝ)) zero_lt_one (meyer_one_lt_rpow_half hb)

private def meyerMotherProfile (b : ℝ) (hb : 1 < b) : ℝ → ℝ :=
  windowCosSin (b⁻¹) (b ^ (-(1 / 2 : ℝ))) 1 (b ^ (1 / 2 : ℝ))
    (inv_pos.mpr (by linarith)) (meyer_inv_lt_rpow_neg_half hb)
    (meyer_one_lt_rpow_half hb) (meyer_rpow_neg_half_le_one hb)

private lemma meyerFatherProfile_mul (b : ℝ) (hb : 1 < b) (t : ℝ) :
    bumpSin (b⁻¹) (b ^ (-(1 / 2 : ℝ))) (inv_pos.mpr (by linarith))
      (meyer_inv_lt_rpow_neg_half hb) t = meyerFatherProfile b hb (b * t) := by
  have hb_pos : 0 < b := by linarith
  have h1 : b⁻¹ * 1 = b⁻¹ := mul_one _
  have h2 : b⁻¹ * b ^ (1 / 2 : ℝ) = b ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one b, ← Real.rpow_add hb_pos]
    norm_num
  unfold meyerFatherProfile
  have hmul := bumpSin_mul hb_pos zero_lt_one (meyer_one_lt_rpow_half hb) t
  simpa only [h1, h2] using hmul

/-- Smooth ($C_c^\infty$-bandlimited Schwartz) Meyer father wavelet / scaling filter
$\phi_b \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for dilation base $b > 1$, satisfying
$\widehat{\phi_b}(\xi) = 1$ on $\|\xi\| \le 1$ and
$\mathrm{supp}(\widehat{\phi_b}) \subseteq \overline{B_{b^{1/2}}(0)}$. -/
def meyerFather (b : ℝ) (hb : 1 < b) : FilterFun 1 :=
  smoothRealFreqFilter1D (meyerFatherProfile b hb)
    (contDiff_bumpSin 1 (b ^ (1 / 2 : ℝ)) zero_lt_one (meyer_one_lt_rpow_half hb))
    (hasCompactSupport_bumpSin 1 (b ^ (1 / 2 : ℝ)) zero_lt_one (meyer_one_lt_rpow_half hb))

/-- Smooth ($C_c^\infty$-bandlimited Schwartz) Meyer mother wavelet
$\psi_b \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for dilation base $b > 1$, supported in
frequency on $[b^{-1}, b^{1/2}] \subseteq [b^{-1}, b]$ and identically equal to $1$ on the flat
plateau $[b^{-1/2}, 1]$. -/
def meyerMother (b : ℝ) (hb : 1 < b) : FilterFun 1 :=
  smoothRealFreqFilter1D (meyerMotherProfile b hb)
    (contDiff_windowCosSin _ _ _ _ _ _ _ _) (hasCompactSupport_windowCosSin _ _ _ _ _ _ _ _)

/-- High-pass directional Meyer wavelet filter bank
$\mathrm{Wav}(\psi_b, b, O_1(\mathbb{R}), J) \subseteq L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for
dilation base $b > 1$ and coarse scale $J \in \mathbb{Z}$. -/
def meyerWaveletBank (b : ℝ) (hb : 1 < b) (J : ℤ) : Set (FilterFun 1) :=
  waveletSet (meyerMother b hb) b hb ⊤ J

/-- Definitional unfolding of `meyerWaveletBank`. -/
theorem meyerWaveletBank_def (b : ℝ) (hb : 1 < b) (J : ℤ) :
    meyerWaveletBank b hb J = waveletSet (meyerMother b hb) b hb ⊤ J := by
  rfl

private lemma fourier_meyerFather_apply (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    𝓕 (⇑(meyerFather b hb).1) ξ = ((meyerFatherProfile b hb (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ξ

private lemma fourier_meyerMother_apply (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    𝓕 (⇑(meyerMother b hb).1) ξ = ((meyerMotherProfile b hb (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ξ

/-- The Fourier transform of `meyerFather b hb` is real and nonnegative everywhere. -/
theorem fourier_meyerFather_nonneg (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    0 ≤ (𝓕 (⇑(meyerFather b hb).1) ξ).re ∧ (𝓕 (⇑(meyerFather b hb).1) ξ).im = 0 := by
  rw [fourier_meyerFather_apply, meyerFatherProfile]
  exact ⟨bumpSin_nonneg _ _ _ _ _, Complex.ofReal_im _⟩

/-- The Fourier transform of `meyerFather b hb` is bounded in modulus by $1$ everywhere. -/
theorem norm_fourier_meyerFather_le_one (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    ‖𝓕 (⇑(meyerFather b hb).1) ξ‖ ≤ 1 := by
  rw [fourier_meyerFather_apply, meyerFatherProfile, Complex.norm_real,
    Real.norm_of_nonneg (bumpSin_nonneg _ _ _ _ _)]
  exact bumpSin_le_one _ _ _ _ _

/-- The Fourier transform of `meyerFather b hb` equals $1$ on the unit ball $\|\xi\| \le 1$. -/
theorem fourier_meyerFather_eq_one_of_norm_le_one (b : ℝ) (hb : 1 < b) {ξ : Eucl 1}
    (hξ : ‖ξ‖ ≤ 1) : 𝓕 (⇑(meyerFather b hb).1) ξ = 1 := by
  rw [fourier_meyerFather_apply, meyerFatherProfile,
    bumpSin_eq_one _ _ _ _ (norm_eucl1_eq ξ ▸ hξ), Complex.ofReal_one]

/-- The Fourier transform of `meyerFather b hb` equals $1$ on $\|\xi\| \le b^{-1}$. -/
theorem fourier_meyerFather_eq_one (b : ℝ) (hb : 1 < b) {ξ : Eucl 1} (hξ : ‖ξ‖ ≤ b⁻¹) :
    𝓕 (⇑(meyerFather b hb).1) ξ = 1 :=
  fourier_meyerFather_eq_one_of_norm_le_one b hb
    (hξ.trans (inv_le_one_of_one_le₀ hb.le))

/-- The Fourier transform of `meyerFather b hb` vanishes outside $B_{b^{1/2}}(0)$. -/
theorem fourier_meyerFather_eq_zero (b : ℝ) (hb : 1 < b) {ξ : Eucl 1}
    (hξ : b ^ (1 / 2 : ℝ) ≤ ‖ξ‖) : 𝓕 (⇑(meyerFather b hb).1) ξ = 0 := by
  rw [fourier_meyerFather_apply, meyerFatherProfile,
    bumpSin_eq_zero _ _ _ _ (norm_eucl1_eq ξ ▸ hξ), Complex.ofReal_zero]

/-- The frequency topological support of `meyerFather b hb` is contained in
$\overline{B_{b^{1/2}}(0)}$. -/
theorem tsupport_fourier_meyerFather_subset (b : ℝ) (hb : 1 < b) :
    tsupport (𝓕 (⇑(meyerFather b hb).1)) ⊆ Metric.closedBall 0 (b ^ (1 / 2 : ℝ)) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hξ (fourier_meyerFather_eq_zero b hb (le_of_not_ge hlt))

/-- The Fourier transform of `meyerMother b hb` is real and nonnegative everywhere. -/
theorem fourier_meyerMother_nonneg (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    0 ≤ (𝓕 (⇑(meyerMother b hb).1) ξ).re ∧ (𝓕 (⇑(meyerMother b hb).1) ξ).im = 0 := by
  rw [fourier_meyerMother_apply, meyerMotherProfile]
  exact ⟨windowCosSin_nonneg _ _ _ _ _ _ _ _ _, Complex.ofReal_im _⟩

/-- The Fourier transform of `meyerMother b hb` is bounded in modulus by $1$ everywhere. -/
theorem norm_fourier_meyerMother_le_one (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    ‖𝓕 (⇑(meyerMother b hb).1) ξ‖ ≤ 1 := by
  rw [fourier_meyerMother_apply, meyerMotherProfile, Complex.norm_real,
    Real.norm_of_nonneg (windowCosSin_nonneg _ _ _ _ _ _ _ _ _)]
  exact windowCosSin_le_one _ _ _ _ _ _ _ _ _

/-- Flat-plateau property: $\widehat{\psi_b}(\xi) = 1$ for all $\xi_0 \in [b^{-1/2}, 1]$. -/
theorem fourier_meyerMother_eq_one (b : ℝ) (hb : 1 < b) {ξ : Eucl 1}
    (hlo : b ^ (-(1 / 2 : ℝ)) ≤ ξ 0) (hhi : ξ 0 ≤ 1) :
    𝓕 (⇑(meyerMother b hb).1) ξ = 1 := by
  rw [fourier_meyerMother_apply, meyerMotherProfile,
    windowCosSin_eq_one _ _ _ _ _ _ _ _ hlo hhi, Complex.ofReal_one]

/-- Low-frequency vanishing: $\widehat{\psi_b}(\xi) = 0$ whenever $\xi_0 \le b^{-1}$. -/
theorem fourier_meyerMother_eq_zero_of_le (b : ℝ) (hb : 1 < b) {ξ : Eucl 1} (hξ : ξ 0 ≤ b⁻¹) :
    𝓕 (⇑(meyerMother b hb).1) ξ = 0 := by
  rw [fourier_meyerMother_apply, meyerMotherProfile,
    windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hξ, Complex.ofReal_zero]

/-- High-frequency vanishing: $\widehat{\psi_b}(\xi) = 0$ whenever $b^{1/2} \le \xi_0$. -/
theorem fourier_meyerMother_eq_zero_of_ge (b : ℝ) (hb : 1 < b) {ξ : Eucl 1}
    (hξ : b ^ (1 / 2 : ℝ) ≤ ξ 0) :
    𝓕 (⇑(meyerMother b hb).1) ξ = 0 := by
  rw [fourier_meyerMother_apply, meyerMotherProfile,
    windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ hξ, Complex.ofReal_zero]

/-- The frequency topological support of `meyerMother b hb` lies in $[b^{-1}, b^{1/2}]$. -/
theorem tsupport_fourier_meyerMother_subset (b : ℝ) (hb : 1 < b) :
    tsupport (𝓕 (⇑(meyerMother b hb).1)) ⊆
      {ξ : Eucl 1 | b⁻¹ ≤ ξ 0 ∧ ξ 0 ≤ b ^ (1 / 2 : ℝ)} := by
  have hcont : Continuous fun ξ : Eucl 1 ↦ ξ 0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  refine closure_minimal (fun ξ hξ ↦ ?_)
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
  rw [Function.mem_support] at hξ
  refine ⟨?_, ?_⟩
  · by_contra h; exact hξ (fourier_meyerMother_eq_zero_of_le b hb (le_of_not_ge h))
  · by_contra h; exact hξ (fourier_meyerMother_eq_zero_of_ge b hb (le_of_not_ge h))

/-- The frequency topological support of `meyerMother b hb` is contained in
$H^0 \cap \mathcal{S}_{b^{-1}, b^{1/2}}(0)$. -/
theorem tsupport_fourier_meyerMother_subset_cone_shell (b : ℝ) (hb : 1 < b) :
    tsupport (𝓕 (⇑(meyerMother b hb).1)) ⊆
      orthantCone 1 0 ∩ sphericalShell 0 (b⁻¹) (b ^ (1 / 2 : ℝ)) := by
  intro ξ hξ
  rcases tsupport_fourier_meyerMother_subset b hb hξ with ⟨hlo, hhi⟩
  have hb_inv_pos : 0 < b⁻¹ := inv_pos.mpr (by linarith)
  have hnn : 0 ≤ ξ 0 := le_trans hb_inv_pos.le hlo
  refine ⟨mem_orthantCone_one_zero hnn, ?_⟩
  rw [mem_sphericalShell_zero_iff, norm_eucl1_eq, abs_of_nonneg hnn]
  exact ⟨hlo, hhi⟩

private lemma hasSum_meyer_littlewoodPaley (b : ℝ) (hb : 1 < b) (ξ : Eucl 1) :
    HasSum (fun j : ℕ ↦
      ‖𝓕 (⇑(meyerMother b hb).1) ((b ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 +
        ‖𝓕 (⇑(meyerMother b hb).1) (-((b ^ (-(j + 1 : ℤ))) • ξ))‖ ^ 2)
      (1 - ‖𝓕 (⇑(meyerFather b hb).1) ξ‖ ^ 2) := by
  have hb_pos : 0 < b := by linarith
  let α : ℕ → ℝ → ℝ := fun k t ↦ meyerFatherProfile b hb (b ^ (-(k : ℤ)) * t)
  let w : ℕ → ℝ → ℝ := fun k t ↦ meyerMotherProfile b hb (b ^ (-(k + 1 : ℤ)) * t)
  have htele := hasSum_telescoping_profiles α w
    (fun k t ↦ by simp [α, meyerFatherProfile, mul_neg, bumpSin_neg])
    (by simp [α, meyerFatherProfile, bumpSin_eq_one])
    (fun t ↦ by
      rcases Filter.eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop |t|) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : |b ^ (-(n : ℤ)) * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos (zpow_pos hb_pos _)]
        calc b ^ (-(n : ℤ)) * |t| ≤ b ^ (-(n : ℤ)) * b ^ n :=
              mul_le_mul_of_nonneg_left (hN n hn) (by positivity)
          _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ hb_pos.ne', neg_add_cancel, zpow_zero]
      exact bumpSin_eq_one _ _ _ _ hle)
    (fun k {t} ht ↦ windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht) (by positivity)))
    (fun k {t} ht ↦ by
      have hu : 0 < b ^ (-(k + 1 : ℤ)) * t := mul_pos (by positivity) ht
      have hmul : b * (b ^ (-(k + 1 : ℤ)) * t) = b ^ (-(k : ℤ)) * t := by
        calc b * (b ^ (-(k + 1 : ℤ)) * t) = (b ^ (1 : ℤ) * b ^ (-(k + 1 : ℤ))) * t := by
              rw [zpow_one, mul_assoc]
          _ = b ^ (-(k : ℤ)) * t := by
              rw [← zpow_add₀ hb_pos.ne']; congr 2; omega
      dsimp only [w, α, meyerMotherProfile]
      rw [windowCosSin_sq_of_pos _ _ _ _ _ _ _ _ hu, meyerFatherProfile_mul b hb, hmul]
      rfl)
    (ξ 0)
  have hrhs : 1 - α 0 (ξ 0) ^ 2 = 1 - ‖𝓕 (⇑(meyerFather b hb).1) ξ‖ ^ 2 := by
    rw [fourier_meyerFather_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [α]
  rw [hrhs] at htele
  refine htele.congr_fun fun j ↦ ?_
  rw [fourier_meyerMother_apply, fourier_meyerMother_apply, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [w, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, mul_neg]

private lemma fourier_waveletFilter_meyer_pos (b : ℝ) (hb : 1 < b) (j : ℤ) (ξ : Eucl 1) :
    𝓕 (⇑(waveletFilter (meyerMother b hb)
      (scaleOrthogonalGL (b ^ j) (zpow_ne_zero j (by linarith)) 1)).1) ξ =
      𝓕 (⇑(meyerMother b hb).1) ((b ^ (-j)) • ξ) := by
  rw [fourier_waveletFilter_scaleOrthogonal]
  simp [zpow_neg]

private lemma fourier_waveletFilter_meyer_neg (b : ℝ) (hb : 1 < b) (j : ℤ) (ξ : Eucl 1) :
    𝓕 (⇑(waveletFilter (meyerMother b hb)
      (scaleOrthogonalGL (b ^ j) (zpow_ne_zero j (by linarith)) (negOrthogonal 1))).1) ξ =
      𝓕 (⇑(meyerMother b hb).1) (-((b ^ (-j)) • ξ)) := by
  rw [fourier_waveletFilter_scaleOrthogonal, negOrthogonal_inv, coe_negOrthogonal]
  simp [zpow_neg, smul_neg]

private lemma meyer_scale_inj {b : ℝ} (hb : 1 < b) {j₁ j₂ : ℤ}
    {M₁ M₂ : Matrix.orthogonalGroup (Fin 1) ℝ}
    (heq : waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ j₁) (zpow_ne_zero j₁ (by linarith)) M₁) =
      waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ j₂) (zpow_ne_zero j₂ (by linarith)) M₂)) :
    j₁ = j₂ ∧ M₁ = M₂ := by
  have hb_pos : 0 < b := by linarith
  have hpos_eq_one : ∀ k : ℤ,
      𝓕 (⇑(meyerMother b hb).1) ((b ^ (-k)) • eucl1CLE.symm (b ^ k)) = 1 := fun k ↦ by
    refine fourier_meyerMother_eq_one b hb ?_ ?_
    · simp only [PiLp.smul_apply, smul_eq_mul, eucl1CLE_symm_apply, ← zpow_add₀ hb_pos.ne',
        neg_add_cancel, zpow_zero]
      exact meyer_rpow_neg_half_le_one hb
    · simp only [PiLp.smul_apply, smul_eq_mul, eucl1CLE_symm_apply, ← zpow_add₀ hb_pos.ne',
        neg_add_cancel, zpow_zero, le_rfl]
  have hpos_lt : ∀ {k₁ k₂ : ℤ}, k₁ < k₂ →
      waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ k₁) (zpow_ne_zero k₁ (by linarith)) 1) ≠
      waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ k₂) (zpow_ne_zero k₂ (by linarith)) 1) := by
    intro k₁ k₂ hk h
    let ξ := eucl1CLE.symm (b ^ k₁)
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) h) ξ
    rw [fourier_waveletFilter_meyer_pos b hb k₁ ξ, fourier_waveletFilter_meyer_pos b hb k₂ ξ,
      hpos_eq_one k₁] at hf
    have h0 : 𝓕 (⇑(meyerMother b hb).1) ((b ^ (-k₂)) • ξ) = 0 := by
      refine fourier_meyerMother_eq_zero_of_le b hb ?_
      simp only [ξ, PiLp.smul_apply, smul_eq_mul, eucl1CLE_symm_apply, ← zpow_add₀ hb_pos.ne',
        ← zpow_neg_one]
      exact zpow_le_zpow_right₀ hb.le (by omega)
    rw [h0] at hf
    exact one_ne_zero hf
  have hpos_ne_neg : ∀ {k₁ k₂ : ℤ},
      waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ k₁) (zpow_ne_zero k₁ (by linarith)) 1) ≠
      waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ k₂) (zpow_ne_zero k₂ (by linarith)) (negOrthogonal 1)) := by
    intro k₁ k₂ h
    let ξ := eucl1CLE.symm (b ^ k₁)
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) h) ξ
    rw [fourier_waveletFilter_meyer_pos b hb k₁ ξ, fourier_waveletFilter_meyer_neg b hb k₂ ξ,
      hpos_eq_one k₁] at hf
    have h0 : 𝓕 (⇑(meyerMother b hb).1) (-((b ^ (-k₂)) • ξ)) = 0 := by
      refine fourier_meyerMother_eq_zero_of_le b hb ?_
      simp only [ξ, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, eucl1CLE_symm_apply]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    rw [h0] at hf
    exact one_ne_zero hf
  rcases orthogonalGroup_fin_one_cases M₁ with rfl | rfl <;>
    rcases orthogonalGroup_fin_one_cases M₂ with rfl | rfl
  · refine ⟨?_, rfl⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (hpos_lt hlt)
    · rfl
    · exact absurd heq.symm (hpos_lt hgt)
  · exact absurd heq hpos_ne_neg
  · exact absurd heq.symm hpos_ne_neg
  · refine ⟨?_, rfl⟩
    have hpos_eq : waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ j₁) (zpow_ne_zero j₁ (by linarith)) 1) =
        waveletFilter (meyerMother b hb)
        (scaleOrthogonalGL (b ^ j₂) (zpow_ne_zero j₂ (by linarith)) 1) := by
      apply filterFun_ext_of_fourier_eq; ext ξ
      have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) (-ξ)
      rw [fourier_waveletFilter_meyer_neg b hb j₁ (-ξ),
        fourier_waveletFilter_meyer_neg b hb j₂ (-ξ), smul_neg, neg_neg, smul_neg, neg_neg] at hf
      rwa [fourier_waveletFilter_meyer_pos b hb j₁ ξ, fourier_waveletFilter_meyer_pos b hb j₂ ξ]
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd hpos_eq (hpos_lt hlt)
    · rfl
    · exact absurd hpos_eq.symm (hpos_lt hgt)

/-- Distinctness of wavelet filters: `waveletFilter (meyerMother b hb)` is injective on the
wavelet index set $\Lambda(b, O_1(\mathbb{R}), J)$. -/
theorem injOn_waveletFilter_meyerMother (b : ℝ) (hb : 1 < b) (J : ℤ) :
    Set.InjOn (waveletFilter (meyerMother b hb)) (waveletIndexSet b hb ⊤ J) := by
  rintro L₁ hL₁ L₂ hL₂ heq
  rw [waveletIndexSet_def] at hL₁ hL₂
  rcases hL₁ with ⟨j₁, _, M₁, _, rfl⟩
  rcases hL₂ with ⟨j₂, _, M₂, _, rfl⟩
  rcases meyer_scale_inj hb heq with ⟨rfl, rfl⟩
  rfl

/-- Wavelet admissibility: $(\psi_b, \phi_b)$ is $(b, O_1(\mathbb{R}))$-admissible in the sense
of Section 4.2 (`IsWaveletAdmissible`). -/
theorem isWaveletAdmissible_meyer (b : ℝ) (hb : 1 < b) :
    IsWaveletAdmissible b ⊤ (meyerMother b hb) (meyerFather b hb) := by
  rw [isWaveletAdmissible_def]
  have hfin : ((⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)) :
      Set (Matrix.orthogonalGroup (Fin 1) ℝ)).Finite :=
    ((Set.finite_singleton 1).insert (negOrthogonal 1)).subset fun M _ ↦ by
      rcases orthogonalGroup_fin_one_cases M with rfl | rfl <;> simp
  refine ⟨hb, hfin, Subgroup.mem_top _, Eventually.of_forall fun ξ ↦ ?_⟩
  let m₁ : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)) := ⟨1, Subgroup.mem_top _⟩
  let m₂ : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)) :=
    ⟨negOrthogonal 1, Subgroup.mem_top _⟩
  have hm_ne : m₁ ≠ m₂ := fun h ↦ one_ne_negOrthogonal_one (congr_arg Subtype.val h)
  refine (hasSum_meyer_littlewoodPaley b hb ξ).congr_fun fun j ↦ ?_
  have htsum : (∑' M : (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)),
      ‖𝓕 (⇑(meyerMother b hb).1) ((b ^ (-(j + 1 : ℤ))) •
        (((M.1⁻¹ : Matrix.orthogonalGroup (Fin 1) ℝ) :
          Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ))‖ ^ 2) =
      ∑ M ∈ ({m₁, m₂} : Finset _),
        ‖𝓕 (⇑(meyerMother b hb).1) ((b ^ (-(j + 1 : ℤ))) •
          (((M.1⁻¹ : Matrix.orthogonalGroup (Fin 1) ℝ) :
            Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ))‖ ^ 2 := by
    refine tsum_eq_sum fun M hM ↦ False.elim (hM ?_)
    rcases orthogonalGroup_fin_one_cases M.1 with h | h
    · have : M = m₁ := Subtype.ext h; simp [this]
    · have : M = m₂ := Subtype.ext h; simp [this]
  rw [htsum, Finset.sum_pair hm_ne]
  simp [m₁, m₂, negOrthogonal_inv, coe_negOrthogonal, smul_neg]

/-- `meyerWaveletBank b hb J` is wavelet-generated (`IsWaveletGenerated`). -/
theorem isWaveletGenerated_meyerWaveletBank (b : ℝ) (hb : 1 < b) (J : ℤ) :
    IsWaveletGenerated (meyerWaveletBank b hb J) := by
  rw [isWaveletGenerated_def]
  exact ⟨b, hb, ⊤, J, meyerMother b hb, meyerFather b hb, isWaveletAdmissible_meyer b hb, rfl⟩

/-- At base $b = 2$, `(meyerMother 2 one_lt_two, meyerFather 2 one_lt_two)` satisfies all
hypotheses of Example 1.2 everywhere on $\mathbb{R}$. -/
theorem meyer_two_satisfies_example_1_2 :
    tsupport (𝓕 (⇑(meyerMother 2 one_lt_two).1)) ⊆
      {ξ : Eucl 1 | (1 / 2 : ℝ) ≤ ξ 0 ∧ ξ 0 ≤ 2} ∧
    ∀ ξ : Eucl 1, HasSum (fun j : ℕ ↦
      ‖𝓕 (⇑(meyerMother 2 one_lt_two).1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 +
        ‖𝓕 (⇑(meyerMother 2 one_lt_two).1) (-(((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ))‖ ^ 2)
      (1 - ‖𝓕 (⇑(meyerFather 2 one_lt_two).1) ξ‖ ^ 2) := by
  refine ⟨fun ξ hξ ↦ ?_, hasSum_meyer_littlewoodPaley 2 one_lt_two⟩
  rcases tsupport_fourier_meyerMother_subset 2 one_lt_two hξ with ⟨hlo, hhi⟩
  have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
  exact ⟨by norm_num at hlo; exact hlo, hhi.trans hsqrt⟩

/-- Scattering filter-bank instance for the general-base Meyer wavelet bank at any coarse scale
$J \in \mathbb{Z}$. -/
theorem isScatteringFilterBank_meyer (b : ℝ) (hb : 1 < b) (J : ℤ) :
    IsScatteringFilterBank (waveletLowPass b hb J (meyerFather b hb))
      (meyerWaveletBank b hb J) := by
  have hb_pos : 0 < b := by linarith
  let p : ℕ → FilterFun 1 := fun n ↦ waveletFilter (meyerMother b hb)
    (scaleOrthogonalGL (b ^ (-J + (n : ℤ) + 1))
      (zpow_ne_zero (-J + (n : ℤ) + 1) hb_pos.ne') 1)
  let q : ℕ → FilterFun 1 := fun n ↦ waveletFilter (meyerMother b hb)
    (scaleOrthogonalGL (b ^ (-J + (n : ℤ) + 1))
      (zpow_ne_zero (-J + (n : ℤ) + 1) hb_pos.ne') (negOrthogonal 1))
  have hΨ_eq : meyerWaveletBank b hb J = Set.range p ∪ Set.range q := by
    rw [meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def]
    ext ψ'; constructor
    · rintro ⟨L, ⟨j, hj, M, _, rfl⟩, rfl⟩
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + J - 1 by omega)
      have hj_eq : -J + (n : ℤ) + 1 = j := by omega
      rcases orthogonalGroup_fin_one_cases M with rfl | rfl
      · left; exact ⟨n, by simp only [p, hj_eq]⟩
      · right; exact ⟨n, by simp only [q, hj_eq]⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨_, ⟨-J + (n : ℤ) + 1, by omega, 1, Subgroup.mem_top _, rfl⟩, rfl⟩
      · exact ⟨_, ⟨-J + (n : ℤ) + 1, by omega, negOrthogonal 1, Subgroup.mem_top _, rfl⟩, rfl⟩
  have hinj : Function.Injective (Sum.elim p q) := by
    rintro (n₁ | n₁) (n₂ | n₂) heq
    · congr 1; have h := (meyer_scale_inj hb heq).1; omega
    · exact absurd (meyer_scale_inj hb heq).2 one_ne_negOrthogonal_one
    · exact absurd (meyer_scale_inj hb heq).2.symm one_ne_negOrthogonal_one
    · congr 1; have h := (meyer_scale_inj hb heq).1; omega
  have hnotmem : waveletLowPass b hb J (meyerFather b hb) ∉ meyerWaveletBank b hb J := by
    rw [hΨ_eq]
    rintro (⟨n, heq⟩ | ⟨n, heq⟩)
    · have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) 0
      rw [fourier_waveletFilter_meyer_pos b hb _ 0, smul_zero,
        fourier_meyerMother_eq_zero_of_le b hb (by change (0 : ℝ) ≤ b⁻¹; positivity),
        fourier_waveletLowPass b hb J _ 0, smul_zero,
        fourier_meyerFather_eq_one_of_norm_le_one b hb (by simp)] at hf
      exact zero_ne_one hf
    · have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) 0
      rw [fourier_waveletFilter_meyer_neg b hb _ 0, smul_zero, neg_zero,
        fourier_meyerMother_eq_zero_of_le b hb (by change (0 : ℝ) ≤ b⁻¹; positivity),
        fourier_waveletLowPass b hb J _ 0, smul_zero,
        fourier_meyerFather_eq_one_of_norm_le_one b hb (by simp)] at hf
      exact zero_ne_one hf
  refine isScatteringFilterBank_range_union _ p q _ hΨ_eq hinj hnotmem
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [fourier_waveletLowPass b hb J (meyerFather b hb) ξ]
  refine (hasSum_meyer_littlewoodPaley b hb ((b ^ J) • ξ)).congr_fun fun n ↦ ?_
  have hscale : (b ^ (-(-J + (n : ℤ) + 1))) • ξ =
      (b ^ (-(n + 1 : ℤ))) • ((b ^ J) • ξ) := by
    rw [smul_smul, ← zpow_add₀ hb_pos.ne']
    congr 2; omega
  rw [show 𝓕 (⇑(p n).1) ξ = 𝓕 (⇑(meyerMother b hb).1) ((b ^ (-(n + 1 : ℤ))) • ((b ^ J) • ξ)) by
        rw [fourier_waveletFilter_meyer_pos b hb _ ξ, hscale],
      show 𝓕 (⇑(q n).1) ξ =
        𝓕 (⇑(meyerMother b hb).1) (-((b ^ (-(n + 1 : ℤ))) • ((b ^ J) • ξ))) by
        rw [fourier_waveletFilter_meyer_neg b hb _ ξ, hscale]]

/-- Scattering filter-bank theorem for `(meyerFather b hb, meyerWaveletBank b hb 0)`. -/
theorem isScatteringFilterBank_meyer_zero (b : ℝ) (hb : 1 < b) :
    IsScatteringFilterBank (meyerFather b hb) (meyerWaveletBank b hb 0) := by
  simpa only [waveletLowPass_zero] using isScatteringFilterBank_meyer b hb 0

/-- Semi-discrete Parseval-frame theorem for the Meyer wavelet system at coarse scale $J$. -/
theorem isSemiDiscreteParsevalFrame_meyer (b : ℝ) (hb : 1 < b) (J : ℤ) :
    IsSemiDiscreteParsevalFrame
      (insert (waveletLowPass b hb J (meyerFather b hb)) (meyerWaveletBank b hb J)) := by
  let _ := isScatteringFilterBank_meyer b hb J
  exact isSemiDiscreteParsevalFrame_insert _ _

/-- Cone-annulus localization (`IsConeAnnulusLocalized`) for `meyerWaveletBank b hb 0` with
$\kappa = 2$, geometric scale sequence $r_j = b^{j - 1}$, $\gamma = b^{-2}$, and $\rho = 0$. -/
theorem isConeAnnulusLocalized_meyerWaveletBank_zero (b : ℝ) (hb : 1 < b) :
    IsConeAnnulusLocalized (meyerWaveletBank b hb 0) 2
      (fun j : ℕ ↦ b ^ ((j : ℝ) - 1)) (b ^ (-2 : ℝ)) 0 := by
  have hb_pos : 0 < b := by linarith
  let p : ℕ → FilterFun 1 := fun k ↦ waveletFilter (meyerMother b hb)
    (scaleOrthogonalGL (b ^ ((k : ℤ) + 1)) (zpow_ne_zero ((k : ℤ) + 1) hb_pos.ne') 1)
  have hrefl : ∀ k : ℕ, reflectFilter (p k) = waveletFilter (meyerMother b hb)
      (scaleOrthogonalGL (b ^ ((k : ℤ) + 1))
        (zpow_ne_zero ((k : ℤ) + 1) hb_pos.ne') (negOrthogonal 1)) := fun k ↦ by
    apply filterFun_ext_of_fourier_eq; ext ξ
    rw [fourier_reflectFilter, fourier_waveletFilter_meyer_pos b hb _ (-ξ),
      fourier_waveletFilter_meyer_neg b hb _ ξ, smul_neg]
  have hΨ_eq : meyerWaveletBank b hb 0 =
      Set.range p ∪ Set.range (fun k ↦ reflectFilter (p k)) := by
    rw [meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def]
    ext ψ'; constructor
    · rintro ⟨L, ⟨j, hj, M, _, rfl⟩, rfl⟩
      have hj' : 0 < j := by simpa using hj
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - 1 by omega)
      have hj_eq : (n : ℤ) + 1 = j := by omega
      rcases orthogonalGroup_fin_one_cases M with rfl | rfl
      · left; exact ⟨n, by simp only [p, hj_eq]⟩
      · right; exact ⟨n, by dsimp only; rw [hrefl]; simp only [hj_eq]⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨_, ⟨(k : ℤ) + 1, by omega, 1, Subgroup.mem_top _, rfl⟩, rfl⟩
      · dsimp only; rw [hrefl]
        exact ⟨_, ⟨(k : ℤ) + 1, by omega, negOrthogonal 1, Subgroup.mem_top _, rfl⟩, rfl⟩
  have hinj : Function.Injective (Sum.elim p (fun k ↦ reflectFilter (p k))) := by
    rintro (k₁ | k₁) (k₂ | k₂) heq
    · congr 1; have h := (meyer_scale_inj hb heq).1; omega
    · rw [Sum.elim_inl, Sum.elim_inr, hrefl] at heq
      exact absurd (meyer_scale_inj hb heq).2 one_ne_negOrthogonal_one
    · rw [Sum.elim_inr, Sum.elim_inl, hrefl] at heq
      exact absurd (meyer_scale_inj hb heq).2.symm one_ne_negOrthogonal_one
    · congr 1
      rw [Sum.elim_inr, Sum.elim_inr, hrefl, hrefl] at heq
      have h := (meyer_scale_inj hb heq).1; omega
  let r : ℕ → ℝ := fun j ↦ b ^ ((j : ℝ) - 1)
  have hr_pos : ∀ j ≥ 1, 0 < r j := fun j _ ↦ Real.rpow_pos_of_pos hb_pos _
  have hr_mono : StrictMonoOn r (Ici 1) := fun i _ j _ hij ↦
    Real.rpow_lt_rpow_of_exponent_lt hb (sub_lt_sub_right (Nat.cast_lt.mpr hij) 1)
  have hγ_eq : b ^ (-2 : ℝ) = sInf ((fun j : ℕ ↦ r j / r (j + 2)) '' Ici 1) := by
    have hconst : ∀ j : ℕ, r j / r (j + 2) = b ^ (-2 : ℝ) := fun j ↦ by
      dsimp only [r]
      rw [← Real.rpow_sub hb_pos]
      congr 1; push_cast; ring
    have himg : (fun j : ℕ ↦ r j / r (j + 2)) '' Ici 1 = {b ^ (-2 : ℝ)} := by
      ext y; simp [hconst]
    rw [himg, csInf_singleton]
  refine isConeAnnulusLocalized_of_pos_neg_range p _ r (b ^ (-2 : ℝ)) hΨ_eq hinj hr_pos hr_mono
    hγ_eq (Real.rpow_pos_of_pos hb_pos _) fun k ξ hξ ↦ ?_
  have hfun : 𝓕 (⇑(p k).1) = fun ζ : Eucl 1 ↦
      𝓕 (⇑(meyerMother b hb).1) ((b ^ (-((k : ℤ) + 1))) • ζ) :=
    funext (fourier_waveletFilter_meyer_pos b hb ((k : ℤ) + 1))
  rw [hfun] at hξ
  rcases tsupport_fourier_meyerMother_subset b hb
    (tsupport_comp_subset_preimage _ (continuous_const_smul _) hξ) with ⟨hlo, hhi⟩
  change b⁻¹ ≤ b ^ (-((k : ℤ) + 1)) * ξ 0 at hlo
  change b ^ (-((k : ℤ) + 1)) * ξ 0 ≤ b ^ (1 / 2 : ℝ) at hhi
  have hmul_lo := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ b ^ ((k : ℤ) + 1))
  have hmul_hi := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ b ^ ((k : ℤ) + 1))
  rw [← mul_assoc, ← zpow_add₀ hb_pos.ne', add_neg_cancel, zpow_zero, one_mul] at hmul_lo hmul_hi
  refine ⟨?_, ?_⟩
  · calc r (k + 1) = b ^ (k : ℝ) := by dsimp [r]; push_cast; ring_nf
      _ = b ^ ((k : ℤ) + 1) * b⁻¹ := by
          rw [Real.rpow_natCast b k, ← zpow_natCast b k, ← zpow_neg_one, ← zpow_add₀ hb_pos.ne']
          exact congr_arg (b ^ ·) (by omega)
      _ ≤ ξ 0 := hmul_lo
  · calc ξ 0 ≤ b ^ ((k : ℤ) + 1) * b ^ (1 / 2 : ℝ) := hmul_hi
      _ = b ^ ((k : ℝ) + 3 / 2) := by
          rw [← Real.rpow_intCast b ((k : ℤ) + 1), ← Real.rpow_add hb_pos]
          congr 1; push_cast; ring
      _ ≤ r (k + 3) := by
          dsimp only [r]
          exact Real.rpow_le_rpow_of_exponent_le hb.le (by push_cast; linarith)

end Papers.arxiv_2406_05121
