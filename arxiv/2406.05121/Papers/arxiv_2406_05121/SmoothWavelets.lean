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
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.ParsevalFrame

/-!
# Smooth 1D Wavelet Infrastructure and Example 1.2

1D Euclidean helpers, Schwartz bandlimited filter synthesis (`smoothFreqFilter1D`,
`smoothRealFreqFilter1D`), wavelet Fourier identities, Example 1.2 dyadic wavelet filter banks
(`dyadicWavelet1D`), and smooth flat-plateau cutoff/window/cone-annulus APIs for
`arXiv:2406.05121v2` under standard Lean axioms.

## Source correspondence

* Example 1.2 (`\label{ex: wavelet filters in dimension 1}`, `ACHA_FuGe25.tex`,
  lines 371–385) and Sections 4.1–4.2 (lines 1547–1550, 1603–1641).

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution SchwartzMap

/-! ### 1D Coordinate Equivalence and Smooth Bandlimited Filter Synthesis -/

/-- Continuous linear equivalence between $\mathbb{R}^1$ (`Eucl 1`) and $\mathbb{R}$. -/
def eucl1CLE : Eucl 1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- Coordinate evaluation `(eucl1CLE.symm t) 0 = t`. -/
@[simp] theorem eucl1CLE_symm_apply (t : ℝ) : (eucl1CLE.symm t) 0 = t := by rfl

/-- Norm formula $\|\xi\|_2 = |\xi_0|$ on $\mathbb{R}^1$. -/
theorem norm_eucl1_eq (ξ : Eucl 1) : ‖ξ‖ = |ξ 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Extensionality on $\mathbb{R}^1$ (`Eucl 1`) via the zero coordinate. -/
theorem eucl1_ext {x y : Eucl 1} (h : x 0 = y 0) : x = y := by ext i; fin_cases i; exact h

/-- Synthesize a filter $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ via inverse Schwartz
Fourier transform from a profile $g \in C_c^\infty(\mathbb{R}; \mathbb{C})$. -/
def smoothFreqFilter1D (g : ℝ → ℂ) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) : FilterFun 1 :=
  let S : 𝓢(Eucl 1, ℂ) := 𝓕⁻ ((hg_supp.comp_homeomorph eucl1CLE.toHomeomorph).toSchwartzMap
    (hg_smooth.comp eucl1CLE.contDiff))
  ⟨S.toLp 2 volume,
    (memLp_one_iff_integrable.mp (S.memLp 1 volume)).congr (S.coeFn_toLp 2 volume).symm⟩

/-- Pointwise $L^1$ Fourier transform of `smoothFreqFilter1D g` equals $g(\xi_0)$. -/
@[simp] theorem fourier_smoothFreqFilter1D (g : ℝ → ℂ) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) (ξ : Eucl 1) :
    𝓕 (⇑(smoothFreqFilter1D g hg_smooth hg_supp).1) ξ = g (ξ 0) := by
  let S : 𝓢(Eucl 1, ℂ) := 𝓕⁻ ((hg_supp.comp_homeomorph eucl1CLE.toHomeomorph).toSchwartzMap
    (hg_smooth.comp eucl1CLE.contDiff))
  have hcoe : (smoothFreqFilter1D g hg_smooth hg_supp).1 = S.toLp 2 volume := rfl
  rw [hcoe, fourier_congr_ae (S.coeFn_toLp 2 volume) ξ, ← SchwartzMap.fourier_coe]
  change (𝓕 S : 𝓢(Eucl 1, ℂ)) ξ = g (ξ 0)
  dsimp only [S]; rw [FourierTransform.fourier_fourierInv_eq]; rfl

/-- Unitary $L^2$ Fourier transform of `smoothFreqFilter1D g` agrees a.e. with
$\xi \mapsto g(\xi_0)$. -/
theorem fourierL2_smoothFreqFilter1D_ae (g : ℝ → ℂ) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) :
    (𝓕 (smoothFreqFilter1D g hg_smooth hg_supp).1 : L2Signal 1) =ᵐ[volume]
      fun ξ : Eucl 1 ↦ g (ξ 0) :=
  (fourier_L2_ae_eq_fourier_L1 _ (smoothFreqFilter1D g hg_smooth hg_supp).2).trans
    (Eventually.of_forall (fourier_smoothFreqFilter1D g hg_smooth hg_supp))

/-- Synthesize a filter $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ via inverse Schwartz
Fourier transform from a real-valued $C_c^\infty(\mathbb{R}; \mathbb{R})$ profile. -/
def smoothRealFreqFilter1D (g : ℝ → ℝ) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) : FilterFun 1 :=
  smoothFreqFilter1D (fun t ↦ ((g t : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp hg_smooth) (hg_supp.comp_left Complex.ofReal_zero)

/-- Pointwise $L^1$ Fourier transform of `smoothRealFreqFilter1D g` equals
$(g(\xi_0) : \mathbb{C})$. -/
@[simp] theorem fourier_smoothRealFreqFilter1D (g : ℝ → ℝ) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) (ξ : Eucl 1) :
    𝓕 (⇑(smoothRealFreqFilter1D g hg_smooth hg_supp).1) ξ = ((g (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothFreqFilter1D _ _ _ ξ

/-! ### Wavelet Fourier Identities and Reflection Filter -/

/-- Fourier transform of $\psi_L = D_{L^T}^1 \psi$ for $L = s M \in \mathrm{GL}_d(\mathbb{R})$
with $s \ne 0$ and $M \in O_d(\mathbb{R})$. -/
theorem fourier_waveletFilter_scaleOrthogonal {d : ℕ} (ψ : FilterFun d) (s : ℝ) (hs : s ≠ 0)
    (M : Matrix.orthogonalGroup (Fin d) ℝ) (ξ : Eucl d) :
    𝓕 (⇑(waveletFilter ψ (scaleOrthogonalGL s hs M)).1) ξ =
      𝓕 (⇑ψ.1) (s⁻¹ • (((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)) := by
  rw [waveletFilter_def, fourier_dilateFilter1, coe_transposeGL]
  have hM : (M : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      (((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))ᵀ = 1 := by
    rw [← Matrix.transpose_mul]; simp
  have hmul : ((transposeGL (scaleOrthogonalGL s hs M) :
      Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
      (s⁻¹ • ((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))ᵀ = 1 := by
    rw [coe_transposeGL, coe_scaleOrthogonalGL, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul, hM]
  have hinv_coe : (((transposeGL (scaleOrthogonalGL s hs M))⁻¹ :
      Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (s⁻¹ • ((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))ᵀ :=
    Matrix.inv_eq_right_inv hmul ▸ (Matrix.GeneralLinearGroup.coe_inv _).trans rfl
  rw [hinv_coe, Matrix.transpose_transpose, map_smul, LinearMap.smul_apply]

/-- Fourier transform of the coarse-scale low-pass filter $\phi_J = D_{a^{-J} I_d}^1 \phi$. -/
theorem fourier_waveletLowPass {d : ℕ} (a : ℝ) (ha : 1 < a) (J : ℤ) (φ : FilterFun d)
    (ξ : Eucl d) : 𝓕 (⇑(waveletLowPass a ha J φ).1) ξ = 𝓕 (⇑φ.1) ((a ^ J) • ξ) := by
  have h1 : transposeGL (scaleOrthogonalGL (a ^ (-J)) (zpow_ne_zero (-J) (by linarith))
      (1 : Matrix.orthogonalGroup (Fin d) ℝ)) =
      scaleOrthogonalGL (a ^ (-J)) (zpow_ne_zero (-J) (by linarith)) 1 :=
    Units.ext (by simp [coe_transposeGL, coe_scaleOrthogonalGL, Matrix.transpose_smul])
  rw [waveletLowPass_def, ← h1, ← waveletFilter_def, fourier_waveletFilter_scaleOrthogonal]
  simp [zpow_neg]

/-- At scale $J = 0$, `waveletLowPass a ha 0 φ` coincides with $\phi$. -/
@[simp] theorem waveletLowPass_zero {d : ℕ} (a : ℝ) (ha : 1 < a) (φ : FilterFun d) :
    waveletLowPass a ha 0 φ = φ := by
  rw [waveletLowPass_def]; apply Subtype.ext; rw [val_dilateFilter1, Lp.ext_iff]
  filter_upwards [coeFn_dilateSignal1
    (scaleOrthogonalGL (a ^ (-0 : ℤ)) (zpow_ne_zero (-0 : ℤ) (by linarith)) 1) φ.1] with x hx
  rw [hx, coe_scaleOrthogonalGL]; simp

/-- The orthogonal reflection $-I_d \in O_d(\mathbb{R})$ is its own inverse. -/
theorem negOrthogonal_inv (d : ℕ) : (negOrthogonal d)⁻¹ = negOrthogonal d :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (by rw [Submonoid.coe_mul, coe_negOrthogonal]; simp))

/-- Spatial reflection filter $\psi^-(x) = \psi(-x)$ on
$L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
def reflectFilter {d : ℕ} (ψ : FilterFun d) : FilterFun d :=
  waveletFilter ψ (scaleOrthogonalGL 1 one_ne_zero (negOrthogonal d))

/-- Fourier transform of the reflected filter: $\widehat{\psi^-}(\xi) = \widehat{\psi}(-\xi)$. -/
theorem fourier_reflectFilter {d : ℕ} (ψ : FilterFun d) (ξ : Eucl d) :
    𝓕 (⇑(reflectFilter ψ).1) ξ = 𝓕 (⇑ψ.1) (-ξ) := by
  rw [reflectFilter, fourier_waveletFilter_scaleOrthogonal, inv_one, one_smul, negOrthogonal_inv,
    coe_negOrthogonal]; simp

/-- Frequency topological support of the reflected filter $\psi^-$. -/
theorem tsupport_fourier_reflectFilter {d : ℕ} (ψ : FilterFun d) :
    tsupport (𝓕 (⇑(reflectFilter ψ).1)) = Neg.neg ⁻¹' tsupport (𝓕 (⇑ψ.1)) := by
  rw [show 𝓕 (⇑(reflectFilter ψ).1) = 𝓕 (⇑ψ.1) ∘ ⇑(Homeomorph.neg (Eucl d)) from
    funext (fourier_reflectFilter ψ), tsupport_comp_eq_preimage _ (Homeomorph.neg (Eucl d))]; rfl

/-! ### Example 1.2: Bandlimited One-Dimensional Dyadic Wavelet Filter Banks -/

/-- The 1D dyadic wavelet family $(\psi_j)_{j \in \mathbb{Z}}$ of Example 1.2, equal to
$D_{2^j}^1 \psi(x) = 2^j \psi(2^j x)$ for $j \ge 0$ and
$D_{2^{|j|}}^1 (\psi \circ (-\mathrm{id}))(x) = 2^{|j|} \psi(-2^{|j|} x)$ for $j < 0$. -/
def dyadicWavelet1D (ψ : FilterFun 1) (j : ℤ) : FilterFun 1 :=
  if 0 ≤ j then dilateFilter1 (scaleOrthogonalGL ((2 : ℝ) ^ j) (zpow_ne_zero j two_ne_zero) 1) ψ
  else dilateFilter1
    (scaleOrthogonalGL ((2 : ℝ) ^ |j|) (zpow_ne_zero |j| two_ne_zero) (negOrthogonal 1)) ψ

/-- Definitional unfolding of `dyadicWavelet1D`. -/
theorem dyadicWavelet1D_def (ψ : FilterFun 1) (j : ℤ) :
    dyadicWavelet1D ψ j = if 0 ≤ j then
      dilateFilter1 (scaleOrthogonalGL ((2 : ℝ) ^ j) (zpow_ne_zero j two_ne_zero) 1) ψ
    else dilateFilter1 (scaleOrthogonalGL ((2 : ℝ) ^ |j|)
      (zpow_ne_zero |j| two_ne_zero) (negOrthogonal 1)) ψ := by rfl

private lemma transposeGL_fin_one (L : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
    transposeGL L = L := Units.ext (by rw [coe_transposeGL]; ext i j; fin_cases i; fin_cases j; rfl)

/-- Almost-everywhere spatial formula $\psi_j(x) = 2^j \psi(2^j x)$ for $j > 0$. -/
theorem coeFn_dyadicWavelet1D_pos (ψ : FilterFun 1) {j : ℤ} (hj : 0 < j) :
    (dyadicWavelet1D ψ j : FilterFun 1).1 =ᵐ[volume]
      fun x : Eucl 1 ↦ (((2 : ℝ) ^ j : ℝ) : ℂ) * ψ.1 (((2 : ℝ) ^ j) • x) := by
  rw [dyadicWavelet1D_def, ite_eq_left_iff.mpr fun h ↦ absurd hj.le h, val_dilateFilter1]
  filter_upwards [coeFn_dilateSignal1
    (scaleOrthogonalGL ((2 : ℝ) ^ j) (zpow_ne_zero j two_ne_zero) 1) ψ.1] with x hx
  rw [hx, coe_scaleOrthogonalGL]; simp [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]

/-- Almost-everywhere spatial formula $\psi_j(x) = 2^{|j|} \psi(-2^{|j|} x)$ for $j < 0$. -/
theorem coeFn_dyadicWavelet1D_neg (ψ : FilterFun 1) {j : ℤ} (hj : j < 0) :
    (dyadicWavelet1D ψ j : FilterFun 1).1 =ᵐ[volume]
      fun x : Eucl 1 ↦ (((2 : ℝ) ^ |j| : ℝ) : ℂ) * ψ.1 (-(((2 : ℝ) ^ |j|) • x)) := by
  rw [dyadicWavelet1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj), val_dilateFilter1]
  filter_upwards [coeFn_dilateSignal1 (scaleOrthogonalGL ((2 : ℝ) ^ |j|)
    (zpow_ne_zero |j| two_ne_zero) (negOrthogonal 1)) ψ.1] with x hx
  rw [hx, coe_scaleOrthogonalGL, coe_negOrthogonal]
  simp [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ |j|), smul_neg]

/-- Classification of elements of $O_1(\mathbb{R})$ as either $1$ or $-1$. -/
theorem orthogonalGroup_fin_one_cases (M : Matrix.orthogonalGroup (Fin 1) ℝ) :
    M = 1 ∨ M = negOrthogonal 1 := by
  have hmem := M.2; rw [Matrix.mem_orthogonalGroup_iff] at hmem
  have h00 : (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using congr_fun (congr_fun hmem 0) 0
  rcases mul_self_eq_one_iff.mp h00 with h1 | hm1
  · left; ext i j; fin_cases i; fin_cases j; exact h1
  · right; ext i j; fin_cases i; fin_cases j; simpa [coe_negOrthogonal] using hm1

/-- Distinctness of the two elements $1$ and $-1$ of $O_1(\mathbb{R})$. -/
theorem one_ne_negOrthogonal_one : (1 : Matrix.orthogonalGroup (Fin 1) ℝ) ≠ negOrthogonal 1 := by
  intro h; have h00 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
  norm_num [coe_negOrthogonal] at h00

private lemma fourier_dyadicWavelet1D_pos (ψ : FilterFun 1) {j : ℤ} (hj : 0 < j) (ξ : Eucl 1) :
    𝓕 (⇑(dyadicWavelet1D ψ j).1) ξ = 𝓕 (⇑ψ.1) (((2 : ℝ) ^ (-j)) • ξ) := by
  rw [dyadicWavelet1D_def, ite_eq_left_iff.mpr fun h ↦ absurd hj.le h,
    ← transposeGL_fin_one (scaleOrthogonalGL ((2 : ℝ) ^ j) (zpow_ne_zero j two_ne_zero) 1),
    ← waveletFilter_def, fourier_waveletFilter_scaleOrthogonal]; simp [zpow_neg]

private lemma fourier_dyadicWavelet1D_neg (ψ : FilterFun 1) {j : ℤ} (hj : j < 0) (ξ : Eucl 1) :
    𝓕 (⇑(dyadicWavelet1D ψ j).1) ξ = 𝓕 (⇑ψ.1) (-(((2 : ℝ) ^ j) • ξ)) := by
  rw [dyadicWavelet1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj),
    ← transposeGL_fin_one (scaleOrthogonalGL ((2 : ℝ) ^ |j|) (zpow_ne_zero |j| two_ne_zero)
      (negOrthogonal 1)), ← waveletFilter_def, fourier_waveletFilter_scaleOrthogonal,
    negOrthogonal_inv, coe_negOrthogonal]; simp [smul_neg, abs_of_neg hj, ← zpow_neg]

/-- The 1D dyadic wavelet set $\{\psi_j \mid j \in \mathbb{Z} \setminus \{0\}\}$ coincides with
the directional wavelet set $\mathrm{Wav}(\psi, 2, O_1(\mathbb{R}), 0)$. -/
theorem image_dyadicWavelet1D_eq_waveletSet (ψ : FilterFun 1) :
    dyadicWavelet1D ψ '' {j : ℤ | j ≠ 0} = waveletSet ψ 2 one_lt_two ⊤ 0 := by
  rw [waveletSet_def, waveletIndexSet_def]; ext χ'; constructor
  · rintro ⟨j, hj, rfl⟩; rcases lt_or_gt_of_ne hj with hneg | hpos
    · exact ⟨_, ⟨|j|, by simpa using abs_pos.mpr hj, negOrthogonal 1, Subgroup.mem_top _, rfl⟩,
        by rw [waveletFilter_def, transposeGL_fin_one, dyadicWavelet1D_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)]⟩
    · exact ⟨_, ⟨j, by simpa using hpos, 1, Subgroup.mem_top _, rfl⟩, by rw [waveletFilter_def,
        transposeGL_fin_one, dyadicWavelet1D_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h]⟩
  · rintro ⟨L, ⟨k, hk, M, _, rfl⟩, rfl⟩; have hk' : 0 < k := by simpa using hk
    rcases orthogonalGroup_fin_one_cases M with rfl | rfl
    · exact ⟨k, hk'.ne', by rw [dyadicWavelet1D_def, ite_eq_left_iff.mpr fun h ↦ absurd hk'.le h,
        waveletFilter_def, transposeGL_fin_one]⟩
    · exact ⟨-k, neg_ne_zero.mpr hk'.ne', by rw [dyadicWavelet1D_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by omega)),
        abs_neg, abs_of_pos hk', waveletFilter_def, transposeGL_fin_one]⟩

/-- Topological support propagation under nonzero scalar rescaling `ξ ↦ g (c⁻¹ • ξ)`. -/
theorem smul_mem_tsupport_comp_inv {d : ℕ} {g : Eucl d → ℂ} {c : ℝ} (hc : c ≠ 0)
    {η : Eucl d} (hη : η ∈ tsupport g) :
    (c • η) ∈ tsupport (fun ξ : Eucl d ↦ g (c⁻¹ • ξ)) := by
  rw [tsupport, mem_closure_iff] at hη ⊢; intro U hU hcη
  rcases hη _ (hU.preimage (continuous_const_smul c)) hcη with ⟨y, hyU, hyg⟩
  refine ⟨c • y, hyU, ?_⟩
  rw [Function.mem_support] at hyg ⊢; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Extensionality for filters $\psi_1, \psi_2 \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$
via pointwise equality of their $L^1$ Fourier transforms. -/
theorem filterFun_ext_of_fourier_eq {d : ℕ} {ψ₁ ψ₂ : FilterFun d}
    (h : 𝓕 (⇑ψ₁.1) = 𝓕 (⇑ψ₂.1)) : ψ₁ = ψ₂ := by
  apply Subtype.ext; apply (Lp.fourierTransformₗᵢ (Eucl d) ℂ).injective
  change 𝓕 ψ₁.1 = 𝓕 ψ₂.1; rw [Lp.ext_iff]
  filter_upwards [fourier_L2_ae_eq_fourier_L1 ψ₁.1 ψ₁.2,
    fourier_L2_ae_eq_fourier_L1 ψ₂.1 ψ₂.2] with ξ h₁ h₂
  rw [h₁, h₂, h]

/-- Example 1.2 (`IsScatteringFilterBank` form): for $\psi, \phi \in L^1(\mathbb{R}) \cap
L^2(\mathbb{R})$ with $\mathrm{supp}(\widehat{\psi}) \subseteq [1/2, 2]$ satisfying the
dyadic Littlewood–Paley identity a.e. on $\mathbb{R}$,
$(\phi, \{\psi_j \mid j \in \mathbb{Z} \setminus \{0\}\})$ is a scattering filter bank. -/
theorem example_1_2_isScatteringFilterBank (ψ φ : FilterFun 1)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆ {ξ : Eucl 1 | (1 / 2 : ℝ) ≤ ξ 0 ∧ ξ 0 ≤ 2})
    (hlp : ∀ᵐ ξ : Eucl 1 ∂volume,
      HasSum (fun j : ℕ ↦
        ‖𝓕 (⇑ψ.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 +
          ‖𝓕 (⇑ψ.1) (-(((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ))‖ ^ 2)
        (1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2)) :
    IsScatteringFilterBank φ (dyadicWavelet1D ψ '' {j : ℤ | j ≠ 0}) := by
  have hzero_lt : ∀ η : Eucl 1, η 0 < (1 / 2 : ℝ) → 𝓕 (⇑ψ.1) η = 0 := fun η hη ↦ by
    by_contra hne; linarith [(hsupp (subset_tsupport _ (Function.mem_support.mpr hne))).1]
  have hφ_zero : ‖𝓕 (⇑φ.1) 0‖ ^ 2 = 1 := by
    have hae_ball : ∀ᵐ ξ : Eucl 1 ∂volume, ξ ∈ Metric.ball (0 : Eucl 1) 1 →
        1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2 = 0 := by
      filter_upwards [hlp] with ξ hξ hmem
      rw [Metric.mem_ball, dist_zero_right, norm_eucl1_eq] at hmem
      have hterm : (fun j : ℕ ↦ ‖𝓕 (⇑ψ.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 +
          ‖𝓕 (⇑ψ.1) (-(((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ))‖ ^ 2) = fun _ ↦ 0 := by
        ext j
        have hp : (2 : ℝ) ^ (-(j + 1 : ℤ)) ≤ 1 / 2 := by
          simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (show -(j + 1 : ℤ) ≤ -1 by omega)
        have habs : |(2 : ℝ) ^ (-(j + 1 : ℤ)) * ξ 0| < 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg (ξ 0)]
        rw [hzero_lt _ (abs_lt.mp habs).2, hzero_lt _ (neg_lt.mp (abs_lt.mp habs).1)]; simp
      rw [hterm] at hξ; exact (hasSum_zero.unique hξ).symm
    by_contra hne
    have hcont : Continuous fun η : Eucl 1 ↦ 1 - ‖𝓕 (⇑φ.1) η‖ ^ 2 :=
      continuous_const.sub ((continuous_fourier_L1 φ.2).norm.pow 2)
    have hU_pos : 0 < volume (Metric.ball (0 : Eucl 1) 1 ∩ {η | 1 - ‖𝓕 (⇑φ.1) η‖ ^ 2 ≠ 0}) :=
      (Metric.isOpen_ball.inter (isOpen_ne_fun hcont continuous_const)).measure_pos volume
        ⟨0, Metric.mem_ball_self zero_lt_one, fun h ↦ hne (by linarith)⟩
    have hnull : volume {η : Eucl 1 | ¬(η ∈ Metric.ball (0 : Eucl 1) 1 →
        1 - ‖𝓕 (⇑φ.1) η‖ ^ 2 = 0)} = 0 := ae_iff.mp hae_ball
    have hsub : Metric.ball (0 : Eucl 1) 1 ∩ {η | 1 - ‖𝓕 (⇑φ.1) η‖ ^ 2 ≠ 0} ⊆
        {η | ¬(η ∈ Metric.ball (0 : Eucl 1) 1 → 1 - ‖𝓕 (⇑φ.1) η‖ ^ 2 = 0)} :=
      fun _ hη h ↦ hη.2 (h hη.1)
    exact hU_pos.ne' (measure_mono_null hsub hnull)
  have hψ_exists : ∃ η₀ : Eucl 1, 𝓕 (⇑ψ.1) η₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hae_one : ∀ᵐ ξ : Eucl 1 ∂volume, ‖(𝓕 φ.1 : L2Signal 1) ξ‖ ^ 2 = 1 := by
      filter_upwards [hlp, fourier_L2_ae_eq_fourier_L1 φ.1 φ.2] with ξ hξ hφ_ae
      have hterm : (fun j : ℕ ↦ ‖𝓕 (⇑ψ.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 +
          ‖𝓕 (⇑ψ.1) (-(((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ))‖ ^ 2) = fun _ ↦ 0 := by ext j; simp [hnone]
      rw [hterm] at hξ; have h1 : 1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2 = 0 := (hasSum_zero.unique hξ).symm
      rw [hφ_ae]; linarith
    have hint_one := (integrable_norm_sq_l2Signal (𝓕 φ.1)).congr hae_one
    have hsmul := Measure.integral_comp_smul (μ := (volume : Measure (Eucl 1)))
      (fun _ : Eucl 1 ↦ (1 : ℝ)) 2
    rw [finrank_euclideanSpace_fin] at hsmul; norm_num at hsmul
    have hnull : volume {a : Eucl 1 | ¬(1 : ℝ) = (0 : Eucl 1 → ℝ) a} = 0 := ae_iff.mp <|
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ zero_le_one) hint_one).mp
        (by rw [integral_const, show volume.real (univ : Set (Eucl 1)) = 0 by linarith, zero_smul])
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      (measure_mono_null (fun _ _ ↦ one_ne_zero) hnull)
  have htsupp_ne : (tsupport (𝓕 (⇑ψ.1))).Nonempty :=
    let ⟨η₀, hη₀⟩ := hψ_exists; ⟨η₀, subset_tsupport _ (Function.mem_support.mpr hη₀)⟩
  have htsupp_comp : IsCompact (tsupport (𝓕 (⇑ψ.1))) :=
    (eucl1CLE.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)))
      |>.of_isClosed_subset (isClosed_tsupport _) hsupp
  rcases htsupp_comp.exists_isMaxOn htsupp_ne eucl1CLE.continuous.continuousOn with
    ⟨η_max, hη_max_mem, hη_max⟩
  have hη_max_pos : 0 < η_max 0 := by linarith [(hsupp hη_max_mem).1]
  have hmem_pos : ∀ {j : ℤ}, 0 < j →
      (((2 : ℝ) ^ j) • η_max) ∈ tsupport (𝓕 (⇑(dyadicWavelet1D ψ j).1)) := fun {j} hj ↦ by
    rw [show 𝓕 (⇑(dyadicWavelet1D ψ j).1) = fun ξ ↦ 𝓕 (⇑ψ.1) ((((2 : ℝ) ^ j)⁻¹) • ξ) from
      funext fun ξ ↦ by rw [fourier_dyadicWavelet1D_pos ψ hj ξ, zpow_neg]]
    exact smul_mem_tsupport_comp_inv (zpow_ne_zero j two_ne_zero) hη_max_mem
  have hinj_pos : ∀ {j₁ j₂ : ℤ}, 0 < j₁ → 0 < j₂ →
      dyadicWavelet1D ψ j₁ = dyadicWavelet1D ψ j₂ → j₁ = j₂ := fun {j₁ j₂} hj₁ hj₂ heq ↦ by
    have hbound : ∀ {j : ℤ}, 0 < j →
        ∀ ξ ∈ tsupport (𝓕 (⇑(dyadicWavelet1D ψ j).1)), ξ 0 ≤ (2 : ℝ) ^ j * η_max 0 := by
      intro j hj ξ hξ; rw [funext (fourier_dyadicWavelet1D_pos ψ hj)] at hξ
      have hle : (((2 : ℝ) ^ (-j)) • ξ) 0 ≤ η_max 0 := hη_max (tsupport_comp_subset_preimage
        (𝓕 (⇑ψ.1)) (continuous_const_smul ((2 : ℝ) ^ (-j))) hξ)
      change (2 : ℝ) ^ (-j) * ξ 0 ≤ η_max 0 at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 : ℝ) ^ j)
      rwa [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul] at hmul
    exact zpow_right_injective₀ (by norm_num) (by norm_num) (mul_right_cancel₀ hη_max_pos.ne'
      (le_antisymm (hbound hj₂ _ (heq ▸ hmem_pos hj₁)) (hbound hj₁ _ (heq.symm ▸ hmem_pos hj₂))))
  let p : ℕ → FilterFun 1 := fun n ↦ dyadicWavelet1D ψ ((n : ℤ) + 1)
  let q : ℕ → FilterFun 1 := fun n ↦ dyadicWavelet1D ψ (-((n : ℤ) + 1))
  have hΨ_eq : dyadicWavelet1D ψ '' {j : ℤ | j ≠ 0} = Set.range p ∪ Set.range q := by
    ext χ'; constructor
    · rintro ⟨j, hj, rfl⟩; rcases lt_or_gt_of_ne hj with hneg | hpos
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j - 1 by omega)
        exact Or.inr ⟨n, by dsimp only [q]; congr 1; omega⟩
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - 1 by omega)
        exact Or.inl ⟨n, by dsimp only [p]; congr 1; omega⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨(n : ℤ) + 1, show ((n : ℤ) + 1) ≠ 0 by omega, rfl⟩
      · exact ⟨-((n : ℤ) + 1), show (-((n : ℤ) + 1)) ≠ 0 by omega, rfl⟩
  have hneg_nonpos : ∀ (n : ℕ), ∀ ξ ∈ tsupport (𝓕 (⇑(q n).1)), ξ 0 ≤ 0 := fun n ξ hξ ↦ by
    rw [show 𝓕 (⇑(q n).1) = fun ζ ↦ 𝓕 (⇑ψ.1) ((-((2 : ℝ) ^ (-((n : ℤ) + 1)))) • ζ) from
      funext fun ζ ↦ by rw [fourier_dyadicWavelet1D_neg ψ (by omega) ζ, neg_smul]] at hξ
    have hge := (hsupp (tsupport_comp_subset_preimage (𝓕 (⇑ψ.1))
      (continuous_const_smul _) hξ)).1
    change (-((2 : ℝ) ^ (-((n : ℤ) + 1)))) * ξ 0 ≥ 1 / 2 at hge
    by_contra hpos; push Not at hpos
    linarith [mul_neg_of_neg_of_pos (neg_neg_of_pos (zpow_pos two_pos (-((n : ℤ) + 1)))) hpos]
  have hdisj : ∀ {n₁ n₂ : ℕ}, p n₁ ≠ q n₂ := fun {n₁ n₂} heq ↦ by
    have hm : (((2 : ℝ) ^ ((n₁ : ℤ) + 1)) • η_max) ∈ tsupport (𝓕 (⇑(p n₁).1)) :=
      hmem_pos (by omega)
    rw [heq] at hm; linarith [hneg_nonpos n₂ _ hm,
      show 0 < (((2 : ℝ) ^ ((n₁ : ℤ) + 1)) • η_max) 0 from mul_pos (by positivity) hη_max_pos]
  have hinj_pq : Function.Injective (Sum.elim p q) := by
    rintro (n₁ | n₁) (n₂ | n₂) heq
    · have h := hinj_pos (by omega : 0 < (n₁ : ℤ) + 1) (by omega : 0 < (n₂ : ℤ) + 1) heq
      congr 1; omega
    · exact absurd heq hdisj
    · exact absurd heq.symm hdisj
    · suffices p n₁ = p n₂ from congr_arg Sum.inr <| by
        have h := hinj_pos (by omega : 0 < (n₁ : ℤ) + 1) (by omega : 0 < (n₂ : ℤ) + 1) this; omega
      apply filterFun_ext_of_fourier_eq; ext ξ
      have hq_f := congr_fun (congr_arg (fun φ' : FilterFun 1 ↦ 𝓕 (⇑φ'.1)) heq) (-ξ)
      dsimp only [Sum.elim_inr, q] at hq_f
      rw [fourier_dyadicWavelet1D_neg ψ (by omega) (-ξ),
        fourier_dyadicWavelet1D_neg ψ (by omega) (-ξ), smul_neg, neg_neg, smul_neg, neg_neg]
        at hq_f
      rwa [fourier_dyadicWavelet1D_pos ψ (by omega) ξ, fourier_dyadicWavelet1D_pos ψ (by omega) ξ]
  have hnotmem : φ ∉ dyadicWavelet1D ψ '' {j : ℤ | j ≠ 0} := by
    rintro ⟨j, hj, hφeq⟩
    have hf0 : 𝓕 (⇑(dyadicWavelet1D ψ j).1) 0 = 0 := by
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · rw [fourier_dyadicWavelet1D_neg ψ hneg 0, smul_zero, neg_zero]
        exact hzero_lt 0 (by norm_num)
      · rw [fourier_dyadicWavelet1D_pos ψ hpos 0, smul_zero]; exact hzero_lt 0 (by norm_num)
    rw [hφeq] at hf0; rw [hf0] at hφ_zero; norm_num at hφ_zero
  refine isScatteringFilterBank_range_union φ p q _ hΨ_eq hinj_pq hnotmem ?_
  filter_upwards [hlp] with ξ hξ; refine hξ.congr_fun fun n ↦ ?_
  change ‖𝓕 (⇑(dyadicWavelet1D ψ ((n : ℤ) + 1)).1) ξ‖ ^ 2 +
      ‖𝓕 (⇑(dyadicWavelet1D ψ (-((n : ℤ) + 1))).1) ξ‖ ^ 2 = _
  rw [fourier_dyadicWavelet1D_pos ψ (by omega) ξ, fourier_dyadicWavelet1D_neg ψ (by omega) ξ]

/-- Example 1.2 (`IsSemiDiscreteParsevalFrame` form): under the hypotheses of Example 1.2,
$\mathfrak{F} = \{\phi\} \cup \{\psi_j \mid j \in \mathbb{Z} \setminus \{0\}\}$ is a
semi-discrete Parseval frame on $L^2(\mathbb{R})$. -/
theorem example_1_2_isSemiDiscreteParsevalFrame (ψ φ : FilterFun 1)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆ {ξ : Eucl 1 | (1 / 2 : ℝ) ≤ ξ 0 ∧ ξ 0 ≤ 2})
    (hlp : ∀ᵐ ξ : Eucl 1 ∂volume,
      HasSum (fun j : ℕ ↦
        ‖𝓕 (⇑ψ.1) (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ)‖ ^ 2 +
          ‖𝓕 (⇑ψ.1) (-(((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ))‖ ^ 2)
        (1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2)) :
    IsSemiDiscreteParsevalFrame (insert φ (dyadicWavelet1D ψ '' {j : ℤ | j ≠ 0})) := by
  let _ := example_1_2_isScatteringFilterBank ψ φ hsupp hlp
  exact isSemiDiscreteParsevalFrame_insert φ _

/-! ### Shared Smooth Cutoff, Flat-Plateau Window, and Cone-Annulus Infrastructure -/

private def rawBump (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) : ContDiffBump (0 : ℝ) :=
  { rIn := rIn, rOut := rOut, rIn_pos := hpos, rIn_lt_rOut := hlt }

private lemma rawBump_one (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) {t : ℝ}
    (ht : |t| ≤ rIn) : rawBump rIn rOut hpos hlt t = 1 :=
  (rawBump rIn rOut hpos hlt).one_of_mem_closedBall (by simpa [Real.dist_eq, rawBump] using ht)

private lemma rawBump_zero (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) {t : ℝ}
    (ht : rOut ≤ |t|) : rawBump rIn rOut hpos hlt t = 0 :=
  (rawBump rIn rOut hpos hlt).zero_of_le_dist (by simpa [Real.dist_eq, rawBump] using ht)

/-- Smooth ($C^\infty$) symmetric cutoff
$\sin(\frac{\pi}{2} \rho_{r_{\mathrm{in}}, r_{\mathrm{out}}}(t))$ equal to $1$ on
$|t| \le r_{\mathrm{in}}$ and $0$ on $|t| \ge r_{\mathrm{out}}$. -/
def bumpSin (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) (t : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * rawBump rIn rOut hpos hlt t)

private def bumpCos (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) (t : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * rawBump rIn rOut hpos hlt t)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `bumpSin`. -/
theorem contDiff_bumpSin (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpSin rIn rOut hpos hlt) :=
  Real.contDiff_sin.comp (contDiff_const.mul (rawBump rIn rOut hpos hlt).contDiff)

/-- Compact support of `bumpSin`. -/
theorem hasCompactSupport_bumpSin (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) :
    HasCompactSupport (bumpSin rIn rOut hpos hlt) :=
  (rawBump rIn rOut hpos hlt).hasCompactSupport.comp_left
    (g := fun y : ℝ ↦ Real.sin ((Real.pi / 2) * y)) (by simp)

/-- Evenness of `bumpSin`: `bumpSin (-t) = bumpSin t`. -/
theorem bumpSin_neg (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) (t : ℝ) :
    bumpSin rIn rOut hpos hlt (-t) = bumpSin rIn rOut hpos hlt t := by
  simp [bumpSin, (rawBump rIn rOut hpos hlt).neg]

/-- Nonnegativity of `bumpSin`. -/
theorem bumpSin_nonneg (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) (t : ℝ) :
    0 ≤ bumpSin rIn rOut hpos hlt t :=
  Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) ((rawBump rIn rOut hpos hlt).nonneg' t))
    (le_trans (mul_le_of_le_one_right (by positivity) (rawBump rIn rOut hpos hlt).le_one)
      (by linarith [Real.pi_pos]))

/-- Upper bound `bumpSin ≤ 1`. -/
theorem bumpSin_le_one (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) (t : ℝ) :
    bumpSin rIn rOut hpos hlt t ≤ 1 := Real.sin_le_one _

/-- Unit plateau `bumpSin t = 1` for `|t| ≤ rIn`. -/
theorem bumpSin_eq_one (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) {t : ℝ}
    (ht : |t| ≤ rIn) : bumpSin rIn rOut hpos hlt t = 1 := by
  rw [bumpSin, rawBump_one rIn rOut hpos hlt ht, mul_one, Real.sin_pi_div_two]

/-- Vanishing `bumpSin t = 0` for `rOut ≤ |t|`. -/
theorem bumpSin_eq_zero (rIn rOut : ℝ) (hpos : 0 < rIn) (hlt : rIn < rOut) {t : ℝ}
    (ht : rOut ≤ |t|) : bumpSin rIn rOut hpos hlt t = 0 := by
  rw [bumpSin, rawBump_zero rIn rOut hpos hlt ht, mul_zero, Real.sin_zero]

/-- Scaling identity for `bumpSin` under positive dilation `c * t`. -/
theorem bumpSin_mul {c rIn rOut : ℝ} (hc : 0 < c) (hpos : 0 < rIn) (hlt : rIn < rOut) (t : ℝ) :
    bumpSin (c⁻¹ * rIn) (c⁻¹ * rOut) (mul_pos (inv_pos.mpr hc) hpos)
      (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)) t = bumpSin rIn rOut hpos hlt (c * t) := by
  unfold bumpSin; congr 2; rw [ContDiffBump.apply, ContDiffBump.apply]; dsimp only [rawBump]
  congr 1; exacts [mul_div_mul_left rOut rIn (inv_ne_zero hc.ne'), by simp [sub_zero]; ring]

/-- Smooth ($C_c^\infty$) positive-frequency window supported on $[a_1, b_2]$ with flat unit
plateau $[a_2, b_1]$, formed as the product of a rising `bumpCos` and a falling `bumpSin`. -/
def windowCosSin (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hab : a₂ ≤ b₁) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else bumpCos a₁ a₂ ha₁ ha t * bumpSin b₁ b₂ (ha₁.trans (ha.trans_le hab)) hb t

/-- Low-frequency vanishing `windowCosSin t = 0` for `t ≤ a₁`. -/
theorem windowCosSin_eq_zero_of_le (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) {t : ℝ} (ht : t ≤ a₁) :
    windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab t = 0 := by
  by_cases h0 : t ≤ 0
  · simp [windowCosSin, h0]
  · push Not at h0
    rw [windowCosSin, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h0), bumpCos,
      rawBump_one a₁ a₂ ha₁ ha (by rw [abs_of_pos h0]; exact ht), mul_one,
      Real.cos_pi_div_two, zero_mul]

/-- High-frequency vanishing `windowCosSin t = 0` for `b₂ ≤ t`. -/
theorem windowCosSin_eq_zero_of_ge (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) {t : ℝ} (ht : b₂ ≤ t) :
    windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab t = 0 := by
  have hpos : 0 < t := by linarith
  rw [windowCosSin, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
    bumpSin_eq_zero b₁ b₂ _ hb (by rw [abs_of_pos hpos]; exact ht), mul_zero]

/-- Flat unit plateau `windowCosSin t = 1` on `[a₂, b₁]`. -/
theorem windowCosSin_eq_one (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) {t : ℝ} (hlo : a₂ ≤ t) (hhi : t ≤ b₁) :
    windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab t = 1 := by
  have hpos : 0 < t := by linarith
  rw [windowCosSin, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos), bumpCos,
    rawBump_zero a₁ a₂ ha₁ ha (by rw [abs_of_pos hpos]; exact hlo), mul_zero, Real.cos_zero,
    bumpSin_eq_one b₁ b₂ _ hb (by rw [abs_of_pos hpos]; exact hhi), one_mul]

/-- Nonnegativity of `windowCosSin`. -/
theorem windowCosSin_nonneg (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) (t : ℝ) :
    0 ≤ windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab t := by
  unfold windowCosSin; split_ifs
  · exact le_rfl
  · refine mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) (bumpSin_nonneg _ _ _ _ _)
    · linarith [Real.pi_pos, mul_nonneg (by positivity : 0 ≤ Real.pi / 2)
        ((rawBump a₁ a₂ ha₁ ha).nonneg' t)]
    · exact mul_le_of_le_one_right (by positivity) (rawBump a₁ a₂ ha₁ ha).le_one

/-- Upper bound `windowCosSin ≤ 1`. -/
theorem windowCosSin_le_one (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) (t : ℝ) :
    windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab t ≤ 1 := by
  unfold windowCosSin; split_ifs
  · exact zero_le_one
  · simpa [bumpCos] using mul_le_mul (Real.cos_le_one _) (bumpSin_le_one _ _ _ _ _)
      (bumpSin_nonneg _ _ _ _ _) zero_le_one

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `windowCosSin`. -/
theorem contDiff_windowCosSin (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) :
    ContDiff ℝ (⊤ : ℕ∞) (windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab) := by
  rw [contDiff_iff_contDiffAt]; intro t
  by_cases ht : t < a₁
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun y hy ↦
        windowCosSin_eq_zero_of_le a₁ a₂ b₁ b₂ ha₁ ha hb hab hy.le)
  · refine ((Real.contDiff_cos.comp ((contDiff_const (c := Real.pi / 2)).mul
      (rawBump a₁ a₂ ha₁ ha).contDiff)).mul
      (contDiff_bumpSin b₁ b₂ (ha₁.trans (ha.trans_le hab)) hb)).contDiffAt.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds (by linarith : 0 < t)) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy))

/-- Topological support enclosure `tsupport (windowCosSin ...) ⊆ [a₁, b₂]`. -/
theorem tsupport_windowCosSin_subset (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) :
    tsupport (windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab) ⊆ Icc a₁ b₂ := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc; rw [Function.mem_support] at ht
  exact ⟨by by_contra h; exact ht (windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ (le_of_not_ge h)),
    by by_contra h; exact ht (windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ (le_of_not_ge h))⟩

/-- Compact support of `windowCosSin`. -/
theorem hasCompactSupport_windowCosSin (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) :
    HasCompactSupport (windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_windowCosSin_subset a₁ a₂ b₁ b₂ ha₁ ha hb hab)

/-- Squared telescoping identity `windowCosSin t ^ 2 = bumpSin₂ t ^ 2 - bumpSin₁ t ^ 2` for
`0 < t`. -/
theorem windowCosSin_sq_of_pos (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) (hab : a₂ ≤ b₁) {t : ℝ} (ht : 0 < t) :
    windowCosSin a₁ a₂ b₁ b₂ ha₁ ha hb hab t ^ 2 =
      bumpSin b₁ b₂ (ha₁.trans (ha.trans_le hab)) hb t ^ 2 - bumpSin a₁ a₂ ha₁ ha t ^ 2 := by
  rw [windowCosSin, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht), mul_pow]
  by_cases hle : t ≤ a₂
  · rw [bumpSin_eq_one b₁ b₂ _ hb (by rw [abs_of_pos ht]; exact hle.trans hab), one_pow, mul_one]
    unfold bumpCos bumpSin
    linarith [Real.cos_sq_add_sin_sq ((Real.pi / 2) * rawBump a₁ a₂ ha₁ ha t)]
  · push Not at hle
    rw [bumpCos, rawBump_zero a₁ a₂ ha₁ ha (by rw [abs_of_pos ht]; exact hle.le), mul_zero,
      Real.cos_zero, bumpSin_eq_zero a₁ a₂ ha₁ ha (by rw [abs_of_pos ht]; exact hle.le)]; ring

/-- Pointwise telescoping Littlewood–Paley sum from nested even low-pass cutoffs $\alpha_k$ and
positive-side window profiles $w_k$. -/
theorem hasSum_telescoping_profiles (α w : ℕ → ℝ → ℝ)
    (heven : ∀ k t, α k (-t) = α k t) (hzero : α 0 0 = 1)
    (hev_one : ∀ t : ℝ, ∃ N : ℕ, ∀ n ≥ N, α n t = 1)
    (hnonpos : ∀ k {t : ℝ}, t ≤ 0 → w k t = 0)
    (hsq : ∀ k {t : ℝ}, 0 < t → w k t ^ 2 = α (k + 1) t ^ 2 - α k t ^ 2) (t : ℝ) :
    HasSum (fun k : ℕ ↦ w k t ^ 2 + w k (-t) ^ 2) (1 - α 0 t ^ 2) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      HasSum (fun k : ℕ ↦ w k u ^ 2 + w k (-u) ^ 2) (1 - α 0 u ^ 2) := fun {u} hu ↦ by
    rcases hev_one u with ⟨N, hN⟩
    have hfin : ∀ k ∉ Finset.range N, w k u ^ 2 + w k (-u) ^ 2 = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [hnonpos k (t := -u) (by linarith), hsq k hu, hN (k + 1) (by omega), hN k hk]; ring
    have hsum : ∑ k ∈ Finset.range N, (w k u ^ 2 + w k (-u) ^ 2) = 1 - α 0 u ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ ↦ show w k u ^ 2 + w k (-u) ^ 2 = α (k + 1) u ^ 2 -
          α k u ^ 2 by rw [hnonpos k (t := -u) (by linarith), hsq k hu]; ring,
        Finset.sum_range_sub (fun k ↦ α k u ^ 2), hN N le_rfl, one_pow]
    rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hfin
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have h := hpos_case (neg_pos.mpr hneg); rw [heven 0 t] at h
    exact h.congr_fun fun k ↦ by rw [neg_neg, add_comm]
  · simp [hnonpos _ le_rfl, hzero, hasSum_zero]
  · exact hpos_case hpos

/-- Any nonnegative frequency in $\mathbb{R}^1$ belongs to the canonical orthant cone $H^0$. -/
theorem mem_orthantCone_one_zero {ξ : Eucl 1} (hξ : 0 ≤ ξ 0) : ξ ∈ orthantCone 1 0 := by
  rw [orthantCone_def]; refine ⟨fun k ↦ by fin_cases k; exact hξ, ?_⟩
  rw [norm_eucl1_eq, abs_of_nonneg hξ, PiLp.inner_apply, Fin.sum_univ_one, canonicalAxis_apply]
  simp

/-- Any nonnegative frequency in $\mathbb{R}^1$ belongs to the identity-rotated cone $H_1^0$. -/
theorem mem_rotatedOrthantCone_one_pos {ξ : Eucl 1} (hξ : 0 ≤ ξ 0) :
    ξ ∈ rotatedOrthantCone (1 : Matrix.orthogonalGroup (Fin 1) ℝ) 0 := by
  rw [rotatedOrthantCone_def]; exact ⟨ξ, mem_orthantCone_one_zero hξ, by simp⟩

/-- Any nonpositive frequency in $\mathbb{R}^1$ belongs to the reflected cone $H_{-I_1}^0$. -/
theorem mem_rotatedOrthantCone_one_neg {ξ : Eucl 1} (hξ : ξ 0 ≤ 0) :
    ξ ∈ rotatedOrthantCone (negOrthogonal 1) 0 := by
  rw [rotatedOrthantCone_def]
  exact ⟨-ξ, mem_orthantCone_one_zero (by change 0 ≤ -ξ 0; linarith),
    by rw [coe_negOrthogonal]; simp⟩

/-- Build `IsConeAnnulusLocalized Ψ 2 r γ 0` in dimension $1$ from a symmetric positive/negative
pair of indexed filter families supported in $[r_{k+1}, r_{k+3}]$. -/
theorem isConeAnnulusLocalized_of_pos_neg_range (p : ℕ → FilterFun 1) (Ψ : Set (FilterFun 1))
    (r : ℕ → ℝ) (γ : ℝ)
    (hΨ : Ψ = Set.range p ∪ Set.range (fun k ↦ reflectFilter (p k)))
    (hinj : Function.Injective (Sum.elim p (fun k ↦ reflectFilter (p k))))
    (hr_pos : ∀ j ≥ 1, 0 < r j) (hr_mono : StrictMonoOn r (Ici 1))
    (hγ_eq : γ = sInf ((fun j : ℕ ↦ r j / r (j + 2)) '' Ici 1)) (hγ_pos : 0 < γ)
    (hsupp : ∀ k : ℕ, tsupport (𝓕 (⇑(p k).1)) ⊆
      {ξ : Eucl 1 | r (k + 1) ≤ ξ 0 ∧ ξ 0 ≤ r (k + 3)}) :
    IsConeAnnulusLocalized Ψ 2 r γ 0 := by
  let q : ℕ → FilterFun 1 := fun k ↦ reflectFilter (p k)
  let Ψpart : ℕ → Set (FilterFun 1) := fun j ↦ if 1 ≤ j then {p (j - 1), q (j - 1)} else ∅
  rw [isConeAnnulusLocalized_def]
  refine ⟨le_rfl, le_rfl, zero_lt_one, hr_pos, hr_mono, hγ_eq, hγ_pos, Ψpart, ?_, ?_, ?_⟩
  · intro i hi j hj hij; rw [Set.disjoint_left]; intro ψ hψi hψj
    simp only [Ψpart, hi, hj, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hψi hψj
    have hij' : i - 1 ≠ j - 1 := by omega
    rcases hψi with rfl | rfl <;> rcases hψj with heq | heq
    · exact hij' (Sum.inl.inj (hinj (by simpa using heq)))
    · exact Sum.inl_ne_inr (hinj (by simpa using heq))
    · exact Sum.inr_ne_inl (hinj (by simpa using heq))
    · exact hij' (Sum.inr.inj (hinj (by simpa using heq)))
  · rw [hΨ]; ext ψ; constructor
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact mem_biUnion (by omega : 1 ≤ k + 1) (by simp [Ψpart, q])
    · intro hψ; rcases mem_iUnion₂.mp hψ with ⟨j, hj, hmem⟩
      simp only [Ψpart, mem_Ici.mp hj, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> [exact Or.inl ⟨j - 1, rfl⟩; exact Or.inr ⟨j - 1, rfl⟩]
  · intro j hj ψ hψ
    simp only [Ψpart, hj, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl
    · refine ⟨1, fun ξ hξ ↦ ?_⟩
      rcases hsupp (j - 1) hξ with ⟨hlo, hhi⟩
      rw [show j - 1 + 1 = j by omega] at hlo; rw [show j - 1 + 3 = j + 2 by omega] at hhi
      have hnn : 0 ≤ ξ 0 := by linarith [hr_pos j hj]
      exact ⟨mem_rotatedOrthantCone_one_pos hnn,
        by rw [mem_sphericalShell_zero_iff, norm_eucl1_eq, abs_of_nonneg hnn]; exact ⟨hlo, hhi⟩⟩
    · refine ⟨negOrthogonal 1, fun ξ hξ ↦ ?_⟩; rw [tsupport_fourier_reflectFilter] at hξ
      rcases hsupp (j - 1) hξ with ⟨hlo, hhi⟩
      rw [show j - 1 + 1 = j by omega] at hlo; rw [show j - 1 + 3 = j + 2 by omega] at hhi
      change r j ≤ -ξ 0 at hlo; change -ξ 0 ≤ r (j + 2) at hhi
      have hnp : ξ 0 ≤ 0 := by linarith [hr_pos j hj]
      exact ⟨mem_rotatedOrthantCone_one_neg hnp,
        by rw [mem_sphericalShell_zero_iff, norm_eucl1_eq, abs_of_nonpos hnp]; exact ⟨hlo, hhi⟩⟩

/-- Upper bound on the Chebyshev circumradius `freqRadius ψ` from a closed-ball enclosure of
$\mathrm{supp}(\widehat{\psi})$. -/
theorem freqRadius_le_of_tsupport_subset_closedBall {d : ℕ} (ψ : FilterFun d) (ξ₀ : Eucl d)
    {R : ℝ} (hR : 0 ≤ R) (hsub : tsupport (𝓕 (⇑ψ.1)) ⊆ Metric.closedBall ξ₀ R) :
    freqRadius ψ ≤ R := by
  rw [freqRadius_def]; let S := tsupport (𝓕 (⇑ψ.1))
  let f : Eucl d → ℝ := fun ξ' ↦ sSup ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S)
  have hbdd_S : ∀ ξ' : Eucl d, BddAbove ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' S) := fun ξ' ↦
    ⟨R + ‖ξ₀ - ξ'‖, by rintro _ ⟨ξ, hξ, rfl⟩; calc
      ‖ξ - ξ'‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀ - ξ'‖ := norm_sub_le_norm_sub_add_norm_sub ξ ξ₀ ξ'
      _ ≤ R + ‖ξ₀ - ξ'‖ := add_le_add_left (mem_closedBall_iff_norm.mp (hsub hξ)) _⟩
  have hbdd_below : BddBelow (f '' univ) := by
    refine ⟨0, ?_⟩; rintro _ ⟨ξ', -, rfl⟩
    rcases S.eq_empty_or_nonempty with hS | ⟨η, hη⟩
    · simp [f, hS]
    · exact le_trans (norm_nonneg _) (le_csSup (hbdd_S ξ') ⟨η, hη, rfl⟩)
  have hf₀ : f ξ₀ ≤ R := by
    dsimp only [f]; rcases S.eq_empty_or_nonempty with hS | hS
    · simpa [hS] using hR
    · exact csSup_le (hS.image _)
        (by rintro _ ⟨ξ, hξ, rfl⟩; exact mem_closedBall_iff_norm.mp (hsub hξ))
  exact le_trans (csInf_le hbdd_below ⟨ξ₀, mem_univ ξ₀, rfl⟩) hf₀

end Papers.arxiv_2406_05121
