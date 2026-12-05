module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
L. Yashvanth and Chandra R. Murthy, "Distributed IRSs Always Benefit Every Mobile Operator",
arXiv:2401.08434 (v1), https://arxiv.org/abs/2401.08434, published in IEEE Wireless
Communications Letters (DOI: 10.1109/LWC.2024.3429201). Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform Linear Array Beamforming and Optimal IRS Phase Alignment

This module formalizes the uniform linear array (ULA) angle-book, array response vectors,
Saleh--Valenzuela multipath millimeter-wave channels, multi-IRS cascaded downlink effective
channels, optimal unit-modulus IRS phase configurations, and Discrete Fourier Transform (DFT)
angle-book orthogonality and Parseval identities for distributed intelligent reflecting surfaces
(IRSs).

## Main declarations

- `DistributedIRS.angleBook`: the $M$-element ULA discrete angle-book
  $\Phi_M(i) = -1 + 2i / M$ (`DistributedIRS.angleBook_def`, `DistributedIRS.angleBook_apply`,
  `DistributedIRS.angleBook_mem_Ico`, `DistributedIRS.injective_angleBook`).
- `DistributedIRS.arrayVec`, `DistributedIRS.normArrayVec`: the unit-norm ULA array response vector
  $\mathbf{a}_M(\phi)_m = M^{-1/2} e^{-j m \pi \phi}$ and the $M$-normalized array vector
  $\dot{\mathbf{a}}_M(\phi)_m = M^{-1} e^{-j m \pi \phi}$ (`DistributedIRS.arrayVec_def`,
  `DistributedIRS.arrayVec_apply`, `DistributedIRS.sum_norm_sq_arrayVec`,
  `DistributedIRS.normArrayVec_def`, `DistributedIRS.normArrayVec_apply`,
  `DistributedIRS.normArrayVec_eq_smul_arrayVec`).
- `DistributedIRS.svChannel`, `DistributedIRS.effectiveChannel`: the $L$-path Saleh--Valenzuela
  channel vector and the $S$-IRS cascaded downlink effective channel
  (`DistributedIRS.svChannel_def`, `DistributedIRS.svChannel_apply`,
  `DistributedIRS.effectiveChannel_def`, `DistributedIRS.effectiveChannel_apply`).
- `DistributedIRS.hadamard_star_arrayVec`, `DistributedIRS.effectiveChannel_singlePath`,
  `DistributedIRS.effectiveChannel_multipath`: the conjugate Hadamard product identity
  $\mathbf{a}_M^*(\phi) \odot \mathbf{a}_M^*(\psi) = \dot{\mathbf{a}}_M^*(\phi + \psi)$ and the
  single-path and multipath cascaded effective channel reductions.
- `DistributedIRS.IsUnitModulus`, `DistributedIRS.unitPhase`, `DistributedIRS.optIRSPhase`,
  `DistributedIRS.spectralEfficiency`: unit-modulus phase shift vectors, complex unit phase factor,
  optimal IRS phase configuration, and instantaneous spectral efficiency
  $\log_2(1 + |h|^2 \cdot \mathrm{snr})$.
- `DistributedIRS.isUnitModulus_optIRSPhase`, `DistributedIRS.optIRSPhase_eq_div`,
  `DistributedIRS.star_normArrayVec_dotProduct_optIRSPhase`,
  `DistributedIRS.norm_effectiveChannel_le`, `DistributedIRS.norm_effectiveChannel_optIRSPhase`,
  `DistributedIRS.spectralEfficiency_le_optIRSPhase`: feasibility and coherent-combining optimality
  of `DistributedIRS.optIRSPhase`.
- `DistributedIRS.dotProduct_star_normArrayVec_angleBook`,
  `DistributedIRS.sum_norm_sq_dotProduct_normArrayVec_angleBook`: exact DFT orthogonality on
  sum-angles from the angle-book and Parseval energy conservation over an angle-book sweep.
- `DistributedIRS.erratum_eq6_arcsin_ne_add`,
  `DistributedIRS.erratum_eq6_abs_sin_add_sin_gt_one`: formal counterexamples showing that for
  directional cosines $\phi, \psi \in \Phi_M$, $\arcsin(\sin \phi + \sin \psi)$ need not equal the
  exponent sum $\phi + \psi$ and $|\sin \phi + \sin \psi|$ can exceed $1$.

## Source correspondence

- Specification file: `Yashvanth_WCL2024_1108.tex`
- Eqs. `(1)`--`(3)` (`\label{eq:airtel_downlink}`, `\label{eq:jio_downlink}`):
  `DistributedIRS.effectiveChannel`, `DistributedIRS.IsUnitModulus`.
- Eq. `(4)` (`\label{eq:ch_model_mmwave_single_IRS}`): `DistributedIRS.svChannel`.
- Eq. `(5)` (`\label{eq:array_vector_template}`): `DistributedIRS.angleBook`,
  `DistributedIRS.arrayVec`, `DistributedIRS.normArrayVec`,
  `DistributedIRS.sum_norm_sq_arrayVec`, `DistributedIRS.normArrayVec_eq_smul_arrayVec`.
- Eq. `(6)` (`\label{eq:ch_model_IB_UE}`): `DistributedIRS.hadamard_star_arrayVec`,
  `DistributedIRS.star_arrayVec_dotProduct_diagonal_mulVec`,
  `DistributedIRS.effectiveChannel_singlePath`.
- Eq. `(7)` (`\label{eq_OOB_channel}`): `DistributedIRS.effectiveChannel_multipath`.
- Problem `(P1)` / Eq. `(8)` (`\label{eq_opt_prob}`) and Eq. `(9)`
  (`\label{eq:opt_IB_mmwave_airtel_multiple_IRS}`): `DistributedIRS.unitPhase`,
  `DistributedIRS.optIRSPhase`, `DistributedIRS.spectralEfficiency`,
  `DistributedIRS.isUnitModulus_optIRSPhase`, `DistributedIRS.optIRSPhase_eq_div`,
  `DistributedIRS.star_normArrayVec_dotProduct_optIRSPhase`,
  `DistributedIRS.norm_effectiveChannel_le`,
  `DistributedIRS.spectralEfficiency_le_optIRSPhase`.
- Eq. `(12)` (`\label{eq:optimal_ch_UE_k}`):
  `DistributedIRS.norm_effectiveChannel_optIRSPhase`,
  `DistributedIRS.norm_sq_effectiveChannel_optIRSPhase`.
- Flat-top / DFT angle-book alignment
  (`\label{thm:rate_characterization_mmwave_single_path_IB_multiple_IRS}`):
  `DistributedIRS.dotProduct_star_normArrayVec_angleBook`,
  `DistributedIRS.sum_norm_sq_dotProduct_normArrayVec_angleBook`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_08434

namespace DistributedIRS

/-! ### Angle-Book and Uniform Linear Array Response Vectors -/

/-- The $M$-point uniform linear array angle-book $\Phi_M(i) = -1 + 2i / M$ for
$i \in \mathrm{Fin}\ M$. -/
noncomputable def angleBook (M : ℕ) (i : Fin M) : ℝ :=
  -1 + 2 * (i : ℝ) / M

/-- Definitional unfolding of `DistributedIRS.angleBook`. -/
theorem angleBook_def (M : ℕ) :
    angleBook M = fun i : Fin M ↦ -1 + 2 * (i : ℝ) / M := rfl

@[simp]
theorem angleBook_apply (M : ℕ) (i : Fin M) :
    angleBook M i = -1 + 2 * (i : ℝ) / M := rfl

/-- Every entry of the $M$-element angle-book lies in the half-open interval $[-1, 1)$ when
$0 < M$. -/
theorem angleBook_mem_Ico {M : ℕ} (hM : 0 < M) (i : Fin M) :
    angleBook M i ∈ Set.Ico (-1 : ℝ) 1 := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hi : (i : ℝ) < M := Nat.cast_lt.mpr i.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [Set.mem_Ico, angleBook_apply]
  constructor
  · linarith [div_nonneg (mul_nonneg zero_le_two hi0) (le_of_lt hMR)]
  · have hdiv : 2 * (i : ℝ) / M < 2 := by rw [div_lt_iff₀ hMR]; linarith
    linarith

/-- The angle-book map `DistributedIRS.angleBook M` is injective for $0 < M$. -/
theorem injective_angleBook {M : ℕ} (hM : 0 < M) :
    Function.Injective (angleBook M) := by
  intro i j hij
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  simp only [angleBook_apply] at hij
  have h1 : 2 * (i : ℝ) / M = 2 * (j : ℝ) / M := by linarith
  have h2 : 2 * (i : ℝ) = 2 * (j : ℝ) := (div_left_inj₀ hMR).mp h1
  have h3 : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h3)

/-- The unit-norm $M$-element uniform linear array response vector
$\mathbf{a}_M(\phi)_m = M^{-1/2} \exp(-j m \pi \phi)$. -/
noncomputable def arrayVec (M : ℕ) (φ : ℝ) : Fin M → ℂ :=
  fun m ↦ (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ)

/-- Definitional unfolding of `DistributedIRS.arrayVec`. -/
theorem arrayVec_def (M : ℕ) (φ : ℝ) :
    arrayVec M φ = fun m : Fin M ↦
      (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ) := rfl

@[simp]
theorem arrayVec_apply (M : ℕ) (φ : ℝ) (m : Fin M) :
    arrayVec M φ m =
      (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ) := rfl

private lemma norm_exp_neg_I_mul_pi (m : ℕ) (φ : ℝ) :
    ‖Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ)‖ = 1 := by
  have h : -Complex.I * (m : ℂ) * Real.pi * φ =
      ((-(m : ℝ) * Real.pi * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The norm of each component of `DistributedIRS.arrayVec M φ` is $(\sqrt{M})^{-1}$. -/
theorem norm_arrayVec (M : ℕ) (φ : ℝ) (m : Fin M) :
    ‖arrayVec M φ m‖ = (Real.sqrt M)⁻¹ := by
  rw [arrayVec_apply, norm_mul, norm_exp_neg_I_mul_pi, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg M))]

/-- The squared Euclidean norm $\sum_{m=0}^{M-1} \|\mathbf{a}_M(\phi)_m\|^2$ of the array response
vector equals $1$ when $0 < M$. -/
theorem sum_norm_sq_arrayVec {M : ℕ} (hM : 0 < M) (φ : ℝ) :
    ∑ m : Fin M, ‖arrayVec M φ m‖ ^ 2 = 1 := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  simp only [norm_arrayVec, inv_pow, Real.sq_sqrt (le_of_lt hMR), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (ne_of_gt hMR)

/-- The $M$-normalized uniform linear array response vector
$\dot{\mathbf{a}}_M(\phi)_m = M^{-1} \exp(-j m \pi \phi)$. -/
noncomputable def normArrayVec (M : ℕ) (φ : ℝ) : Fin M → ℂ :=
  fun m ↦ (M : ℂ)⁻¹ * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ)

/-- Definitional unfolding of `DistributedIRS.normArrayVec`. -/
theorem normArrayVec_def (M : ℕ) (φ : ℝ) :
    normArrayVec M φ =
      fun m : Fin M ↦ (M : ℂ)⁻¹ * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ) := rfl

@[simp]
theorem normArrayVec_apply (M : ℕ) (φ : ℝ) (m : Fin M) :
    normArrayVec M φ m =
      (M : ℂ)⁻¹ * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ) := rfl

/-- The norm of each component of `DistributedIRS.normArrayVec M φ` is $M^{-1}$. -/
theorem norm_normArrayVec (M : ℕ) (φ : ℝ) (m : Fin M) :
    ‖normArrayVec M φ m‖ = (M : ℝ)⁻¹ := by
  rw [normArrayVec_apply, norm_mul, norm_exp_neg_I_mul_pi, mul_one, norm_inv, Complex.norm_natCast]

/-- The $M$-normalized array vector satisfies
$\dot{\mathbf{a}}_M(\phi) = M^{-1/2} \mathbf{a}_M(\phi)$ for $0 < M$. -/
theorem normArrayVec_eq_smul_arrayVec {M : ℕ} (hM : 0 < M) (φ : ℝ) :
    normArrayVec M φ = (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) • arrayVec M φ := by
  have hMR : (0 : ℝ) ≤ M := le_of_lt (Nat.cast_pos.mpr hM)
  ext m
  simp only [normArrayVec_apply, Pi.smul_apply, arrayVec_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hMR, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-! ### Saleh--Valenzuela Channel and Cascaded Multi-IRS Effective Channel -/

/-- The $L$-path Saleh--Valenzuela millimeter-wave channel vector
$\sqrt{M / L} \sum_{i=0}^{L-1} \gamma_i \mathbf{a}_M^*(\phi_i) \in \mathbb{C}^M$. -/
noncomputable def svChannel (M L : ℕ) (γ : Fin L → ℂ) (φ : Fin L → ℝ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt ((M : ℝ) / L) : ℂ) * ∑ i : Fin L, γ i * star (arrayVec M (φ i) m)

/-- Definitional unfolding of `DistributedIRS.svChannel`. -/
theorem svChannel_def (M L : ℕ) (γ : Fin L → ℂ) (φ : Fin L → ℝ) :
    svChannel M L γ φ =
      fun m ↦ (Real.sqrt ((M : ℝ) / L) : ℂ) * ∑ i : Fin L, γ i * star (arrayVec M (φ i) m) := rfl

@[simp]
theorem svChannel_apply (M L : ℕ) (γ : Fin L → ℂ) (φ : Fin L → ℝ) (m : Fin M) :
    svChannel M L γ φ m =
      (Real.sqrt ((M : ℝ) / L) : ℂ) * ∑ i : Fin L, γ i * star (arrayVec M (φ i) m) := rfl

/-- The cascaded multi-IRS downlink effective channel
$h_d + \sum_{s=0}^{S-1} \mathbf{g}_s^T \mathrm{diag}(\boldsymbol{\theta}_s) \mathbf{f}_s$. -/
def effectiveChannel (hd : ℂ) {S M : ℕ}
    (f g : Fin S → Fin M → ℂ) (θ : Fin S → Fin M → ℂ) : ℂ :=
  hd + ∑ s : Fin S, g s ⬝ᵥ (Matrix.diagonal (θ s) *ᵥ f s)

/-- Definitional unfolding of `DistributedIRS.effectiveChannel`. -/
theorem effectiveChannel_def (hd : ℂ) {S M : ℕ}
    (f g : Fin S → Fin M → ℂ) (θ : Fin S → Fin M → ℂ) :
    effectiveChannel hd f g θ =
      hd + ∑ s : Fin S, g s ⬝ᵥ (Matrix.diagonal (θ s) *ᵥ f s) := rfl

@[simp]
theorem effectiveChannel_apply (hd : ℂ) {S M : ℕ}
    (f g : Fin S → Fin M → ℂ) (θ : Fin S → Fin M → ℂ) :
    effectiveChannel hd f g θ =
      hd + ∑ s : Fin S, g s ⬝ᵥ (Matrix.diagonal (θ s) *ᵥ f s) := rfl

/-- Pointwise (Hadamard) product of two array response vectors with angles $\phi$ and $\psi$ equals
the $M$-normalized array vector at the sum angle $\phi + \psi$ when $0 < M$. -/
theorem arrayVec_mul_arrayVec {M : ℕ} (hM : 0 < M) (φ ψ : ℝ) :
    arrayVec M φ * arrayVec M ψ = normArrayVec M (φ + ψ) := by
  have hMR : (0 : ℝ) ≤ M := le_of_lt (Nat.cast_pos.mpr hM)
  ext m
  simp only [Pi.mul_apply, arrayVec_apply, normArrayVec_apply]
  have hsq : (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) = (M : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hMR, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hexp :
      Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ) *
        Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ψ) =
      Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ↑(φ + ψ)) := by
    rw [← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  calc
    ((((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ)) *
        ((((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ψ))
      = ((((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M : ℝ)⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ) *
            Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ψ)) := by ring
    _ = (M : ℂ)⁻¹ * Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ↑(φ + ψ)) := by
          rw [hsq, hexp]

/-- The Hadamard product of the conjugated array response vectors $\mathbf{a}_M^*(\phi)$ and
$\mathbf{a}_M^*(\psi)$ equals the conjugated $M$-normalized array vector
$\dot{\mathbf{a}}_M^*(\phi + \psi)$ when $0 < M$. -/
theorem hadamard_star_arrayVec {M : ℕ} (hM : 0 < M) (φ ψ : ℝ) :
    star (arrayVec M φ) * star (arrayVec M ψ) = star (normArrayVec M (φ + ψ)) := by
  rw [← star_mul', arrayVec_mul_arrayVec hM]

/-- For any vectors $\mathbf{g}, \boldsymbol{\theta}, \mathbf{f} \in \mathbb{C}^M$, the quadratic
form $\mathbf{g}^T \mathrm{diag}(\boldsymbol{\theta}) \mathbf{f}$ reduces to the dot product
$(\mathbf{f} \odot \mathbf{g})^T \boldsymbol{\theta}$ of their Hadamard product with
$\boldsymbol{\theta}$. -/
theorem dotProduct_diagonal_mulVec {M : ℕ} (g θ f : Fin M → ℂ) :
    g ⬝ᵥ (Matrix.diagonal θ *ᵥ f) = (f * g) ⬝ᵥ θ := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.mul_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The single-IRS bilinear reflection form
$\mathbf{a}_M^H(\psi) \mathrm{diag}(\boldsymbol{\theta}) \mathbf{a}_M^*(\phi)$ simplifies to
$\dot{\mathbf{a}}_M^H(\phi + \psi) \boldsymbol{\theta}$ when $0 < M$. -/
theorem star_arrayVec_dotProduct_diagonal_mulVec {M : ℕ} (hM : 0 < M)
    (φ ψ : ℝ) (θ : Fin M → ℂ) :
    star (arrayVec M ψ) ⬝ᵥ (Matrix.diagonal θ *ᵥ star (arrayVec M φ)) =
      star (normArrayVec M (φ + ψ)) ⬝ᵥ θ := by
  rw [dotProduct_diagonal_mulVec, hadamard_star_arrayVec hM]

/-- Single-path ($L_1 = L_2 = 1$) simplification of the multi-IRS cascaded effective channel:
each IRS $s$ contributes $M \gamma_{1,s} \gamma_{2,s} \dot{\mathbf{a}}_M^H(\phi_s + \psi_s)
\boldsymbol{\theta}_s$. -/
theorem effectiveChannel_singlePath (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ₁ γ₂ : Fin S → ℂ) (φ ψ : Fin S → ℝ) (θ : Fin S → Fin M → ℂ) :
    effectiveChannel hd
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s)) θ =
      hd + (M : ℂ) * ∑ s : Fin S,
        γ₁ s * γ₂ s * (star (normArrayVec M (φ s + ψ s)) ⬝ᵥ θ s) := by
  have hMR : (0 : ℝ) ≤ M := le_of_lt (Nat.cast_pos.mpr hM)
  have hsqrt : (Real.sqrt ((M : ℝ) / ((1 : ℕ) : ℝ)) : ℂ) *
      (Real.sqrt ((M : ℝ) / ((1 : ℕ) : ℝ)) : ℂ) = (M : ℂ) := by
    have hR : Real.sqrt ((M : ℝ) / ((1 : ℕ) : ℝ)) *
        Real.sqrt ((M : ℝ) / ((1 : ℕ) : ℝ)) = (M : ℝ) := by
      rw [Nat.cast_one, div_one, Real.mul_self_sqrt hMR]
    exact_mod_cast hR
  rw [effectiveChannel_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm :
      svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s) ⬝ᵥ
        (Matrix.diagonal (θ s) *ᵥ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s)) =
      (M : ℂ) * (γ₁ s * γ₂ s *
        (star (arrayVec M (ψ s)) ⬝ᵥ (Matrix.diagonal (θ s) *ᵥ star (arrayVec M (φ s))))) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, svChannel_apply, Fin.sum_univ_one,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc
      (Real.sqrt ((M : ℝ) / (1 : ℕ)) : ℂ) * (γ₂ s * star (arrayVec M (ψ s) m)) *
          (θ s m * ((Real.sqrt ((M : ℝ) / (1 : ℕ)) : ℂ) * (γ₁ s * star (arrayVec M (φ s) m))))
        = ((Real.sqrt ((M : ℝ) / (1 : ℕ)) : ℂ) * (Real.sqrt ((M : ℝ) / (1 : ℕ)) : ℂ)) *
            (γ₁ s * γ₂ s * (star (arrayVec M (ψ s) m) * (θ s m * star (arrayVec M (φ s) m)))) := by
          ring
      _ = (M : ℂ) *
            (γ₁ s * γ₂ s * (star (arrayVec M (ψ s) m) * (θ s m * star (arrayVec M (φ s) m)))) := by
          rw [hsqrt]
  rw [hterm, star_arrayVec_dotProduct_diagonal_mulVec hM]

/-- Multipath ($L_1, L_2 > 0$) simplification of the multi-IRS cascaded effective channel into a
sum over the $L_1 \times L_2$ cascaded spatial paths per IRS. -/
theorem effectiveChannel_multipath (hd : ℂ) {S M L₁ L₂ : ℕ}
    (hM : 0 < M) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (γ₁ : Fin S → Fin L₁ → ℂ) (γ₂ : Fin S → Fin L₂ → ℂ)
    (φ : Fin S → Fin L₁ → ℝ) (ψ : Fin S → Fin L₂ → ℝ)
    (θ : Fin S → Fin M → ℂ) :
    effectiveChannel hd
      (fun s ↦ svChannel M L₁ (γ₁ s) (φ s))
      (fun s ↦ svChannel M L₂ (γ₂ s) (ψ s)) θ =
      hd + ((M : ℂ) / Real.sqrt (L₁ * L₂ : ℕ)) *
        ∑ s : Fin S, ∑ p : Fin L₁ × Fin L₂,
          γ₁ s p.1 * γ₂ s p.2 * (star (normArrayVec M (φ s p.1 + ψ s p.2)) ⬝ᵥ θ s) := by
  have hMR : (0 : ℝ) ≤ M := le_of_lt (Nat.cast_pos.mpr hM)
  have hL₁R : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have hL₂R : (0 : ℝ) < L₂ := Nat.cast_pos.mpr hL₂
  have hsqrt : (Real.sqrt ((M : ℝ) / L₁) : ℂ) * (Real.sqrt ((M : ℝ) / L₂) : ℂ) =
      (M : ℂ) / (Real.sqrt (L₁ * L₂ : ℕ) : ℂ) := by
    have hR : Real.sqrt ((M : ℝ) / L₁) * Real.sqrt ((M : ℝ) / L₂) =
        (M : ℝ) / Real.sqrt (L₁ * L₂ : ℕ) := by
      rw [Real.sqrt_div hMR, Real.sqrt_div hMR, div_mul_div_comm, Real.mul_self_sqrt hMR,
        ← Real.sqrt_mul (le_of_lt hL₁R), Nat.cast_mul]
    exact_mod_cast hR
  rw [effectiveChannel_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod :
      ∑ p : Fin L₁ × Fin L₂,
        γ₁ s p.1 * γ₂ s p.2 * (star (normArrayVec M (φ s p.1 + ψ s p.2)) ⬝ᵥ θ s) =
      ∑ i : Fin L₁, ∑ j : Fin L₂,
        γ₁ s i * γ₂ s j *
          (star (arrayVec M (ψ s j)) ⬝ᵥ (Matrix.diagonal (θ s) *ᵥ star (arrayVec M (φ s i)))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_arrayVec_dotProduct_diagonal_mulVec hM]
  rw [hprod]
  simp only [dotProduct, Matrix.mulVec_diagonal, svChannel_apply, Pi.star_apply]
  calc
    ∑ m : Fin M,
        ((Real.sqrt ((M : ℝ) / L₂) : ℂ) * ∑ j : Fin L₂, γ₂ s j * star (arrayVec M (ψ s j) m)) *
        (θ s m *
          ((Real.sqrt ((M : ℝ) / L₁) : ℂ) * ∑ i : Fin L₁, γ₁ s i * star (arrayVec M (φ s i) m)))
      = ((Real.sqrt ((M : ℝ) / L₁) : ℂ) * (Real.sqrt ((M : ℝ) / L₂) : ℂ)) *
          ∑ m : Fin M,
            (∑ i : Fin L₁, γ₁ s i * star (arrayVec M (φ s i) m)) *
            (∑ j : Fin L₂, γ₂ s j * star (arrayVec M (ψ s j) m)) * θ s m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = ((M : ℂ) / Real.sqrt (L₁ * L₂ : ℕ)) *
          ∑ i : Fin L₁, ∑ j : Fin L₂,
            γ₁ s i * γ₂ s j *
              ∑ m : Fin M, star (arrayVec M (ψ s j) m) * (θ s m * star (arrayVec M (φ s i) m)) := by
        rw [hsqrt]
        congr 1
        trans ∑ m : Fin M, ∑ i : Fin L₁, ∑ j : Fin L₂,
            γ₁ s i * γ₂ s j * (star (arrayVec M (ψ s j) m) * (θ s m * star (arrayVec M (φ s i) m)))
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]

/-! ### Unit-Modulus IRS Phase Configurations and Coherent Combining Optimality -/

/-- A phase-shift vector $\boldsymbol{\theta} \in \mathbb{C}^M$ has unit modulus if every element
satisfies $\|\theta_m\| = 1$. -/
def IsUnitModulus {M : ℕ} (θ : Fin M → ℂ) : Prop :=
  ∀ m, ‖θ m‖ = 1

/-- Definitional unfolding of `DistributedIRS.IsUnitModulus`. -/
theorem isUnitModulus_def {M : ℕ} (θ : Fin M → ℂ) :
    IsUnitModulus θ = (∀ m, ‖θ m‖ = 1) :=
  rfl

@[simp]
theorem isUnitModulus_apply {M : ℕ} (θ : Fin M → ℂ) :
    IsUnitModulus θ ↔ ∀ m, ‖θ m‖ = 1 :=
  Iff.rfl

/-- The unit-modulus complex phase factor $z / \|z\|$ (taking value $1$ when $z = 0$). -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ‖z‖

/-- Definitional unfolding of `DistributedIRS.unitPhase`. -/
theorem unitPhase_def (z : ℂ) :
    unitPhase z = if z = 0 then 1 else z / ‖z‖ :=
  rfl

/-- For every complex number $z$, `DistributedIRS.unitPhase z` has unit norm. -/
@[simp]
theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  rw [unitPhase_def]
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Multiplying $z$ by the conjugate of its unit phase factor yields $\|z\|$. -/
theorem mul_star_unitPhase (z : ℂ) : z * star (unitPhase z) = (‖z‖ : ℂ) := by
  rw [unitPhase_def]
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc',
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [sq, mul_div_cancel_right₀ _ hnorm]

/-- Multiplying the unit phase factor of $z$ by $\|z\|$ recovers $z$. -/
theorem unitPhase_mul_norm (z : ℂ) : unitPhase z * (‖z‖ : ℂ) = z := by
  rw [unitPhase_def]
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact div_mul_cancel₀ z hnorm

/-- For nonzero complex numbers $z$ and $w$, the product of the unit phase of $z$ and the conjugate
unit phase of $w$ equals $(z \overline{w}) / \|z w\|$. -/
theorem unitPhase_mul_conj_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    unitPhase z * star (unitPhase w) = (z * star w) / ‖z * w‖ := by
  simp only [unitPhase_def, hz, hw, ↓reduceIte, star_div₀]
  have hstar : star (‖w‖ : ℂ) = (‖w‖ : ℂ) := Complex.conj_ofReal ‖w‖
  rw [hstar, div_mul_div_comm, norm_mul, Complex.ofReal_mul]

/-- The optimal unit-modulus IRS phase configuration at IRS $s$ aligning the reflected cascade
with the direct channel $h_d$:
$\boldsymbol{\theta}_s^{\mathrm{opt}} =
  \mathrm{unitPhase}(h_d)\,\overline{\mathrm{unitPhase}(\gamma_s)}\,M\dot{\mathbf{a}}_M(\omega_s)$.
-/
noncomputable def optIRSPhase (hd : ℂ) {S M : ℕ}
    (γ : Fin S → ℂ) (ω : Fin S → ℝ) (s : Fin S) : Fin M → ℂ :=
  fun m ↦ unitPhase hd * star (unitPhase (γ s)) * ((M : ℂ) * normArrayVec M (ω s) m)

/-- Definitional unfolding of `DistributedIRS.optIRSPhase`. -/
theorem optIRSPhase_def (hd : ℂ) {S M : ℕ}
    (γ : Fin S → ℂ) (ω : Fin S → ℝ) (s : Fin S) :
    optIRSPhase hd γ ω s =
      fun m : Fin M ↦ unitPhase hd * star (unitPhase (γ s)) * ((M : ℂ) * normArrayVec M (ω s) m) :=
  rfl

@[simp]
theorem optIRSPhase_apply (hd : ℂ) {S M : ℕ}
    (γ : Fin S → ℂ) (ω : Fin S → ℝ) (s : Fin S) (m : Fin M) :
    optIRSPhase hd γ ω s m =
      unitPhase hd * star (unitPhase (γ s)) * ((M : ℂ) * normArrayVec M (ω s) m) :=
  rfl

/-- The optimal IRS phase vector `DistributedIRS.optIRSPhase` satisfies the unit-modulus constraint
at every element when $0 < M$. -/
theorem isUnitModulus_optIRSPhase (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ : Fin S → ℂ) (ω : Fin S → ℝ) (s : Fin S) :
    IsUnitModulus (optIRSPhase hd γ ω s : Fin M → ℂ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  intro m
  rw [optIRSPhase_apply, norm_mul, norm_mul, norm_mul, norm_unitPhase, norm_star, norm_unitPhase,
    Complex.norm_natCast, norm_normArrayVec, mul_inv_cancel₀ hMR, mul_one, mul_one]

/-- When the direct channel $h_d$ and cascaded path gain $\gamma_s$ are nonzero,
`DistributedIRS.optIRSPhase` coincides with the quotient form
$\frac{h_d \gamma_s^*}{|h_d \gamma_s|} M \dot{\mathbf{a}}_M(\omega_s)$. -/
theorem optIRSPhase_eq_div {hd : ℂ} {S M : ℕ}
    (γ : Fin S → ℂ) (ω : Fin S → ℝ) (s : Fin S)
    (hhd : hd ≠ 0) (hγ : γ s ≠ 0) (m : Fin M) :
    optIRSPhase hd γ ω s m =
      ((hd * star (γ s)) / ‖hd * γ s‖) * ((M : ℂ) * normArrayVec M (ω s) m) := by
  rw [optIRSPhase_apply, unitPhase_mul_conj_eq hhd hγ]

/-- The inner product $\dot{\mathbf{a}}_M^H(\omega_s)\boldsymbol{\theta}_s^{\mathrm{opt}}$ aligns
exactly along $\mathrm{unitPhase}(h_d)\,\overline{\mathrm{unitPhase}(\gamma_s)}$ when $0 < M$. -/
theorem star_normArrayVec_dotProduct_optIRSPhase (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ : Fin S → ℂ) (ω : Fin S → ℝ) (s : Fin S) :
    star (normArrayVec M (ω s)) ⬝ᵥ optIRSPhase hd γ ω s =
      unitPhase hd * star (unitPhase (γ s)) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  simp only [dotProduct, Pi.star_apply, optIRSPhase_apply]
  have hterm : ∀ m : Fin M,
      star (normArrayVec M (ω s) m) *
        (unitPhase hd * star (unitPhase (γ s)) * ((M : ℂ) * normArrayVec M (ω s) m)) =
      (unitPhase hd * star (unitPhase (γ s))) * (M : ℂ)⁻¹ := by
    intro m
    have hmul : star (normArrayVec M (ω s) m) * normArrayVec M (ω s) m = ((M : ℂ)⁻¹) ^ 2 := by
      rw [star_mul_self_eq_norm_sq, norm_normArrayVec]; push_cast; ring
    calc
      star (normArrayVec M (ω s) m) *
          (unitPhase hd * star (unitPhase (γ s)) * ((M : ℂ) * normArrayVec M (ω s) m))
        = (unitPhase hd * star (unitPhase (γ s))) *
            ((M : ℂ) * (star (normArrayVec M (ω s) m) * normArrayVec M (ω s) m)) := by ring
      _ = (unitPhase hd * star (unitPhase (γ s))) * ((M : ℂ) * ((M : ℂ)⁻¹) ^ 2) := by rw [hmul]
      _ = (unitPhase hd * star (unitPhase (γ s))) * (M : ℂ)⁻¹ := by
            congr 1; rw [sq, ← mul_assoc, mul_inv_cancel₀ hMC, one_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (M : ℂ), mul_assoc, mul_inv_cancel₀ hMC, mul_one]

/-- For any unit-modulus IRS phase vector $\boldsymbol{\theta} \in \mathbb{C}^M$ and angle $\omega$,
the beamforming gain magnitude $|\dot{\mathbf{a}}_M^H(\omega)\boldsymbol{\theta}|$ is at most $1$
when $0 < M$. -/
theorem norm_star_normArrayVec_dotProduct_le {M : ℕ} (hM : 0 < M) (ω : ℝ)
    {θ : Fin M → ℂ} (hθ : IsUnitModulus θ) :
    ‖star (normArrayVec M ω) ⬝ᵥ θ‖ ≤ 1 := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  rw [dotProduct]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ m : Fin M, ‖star (normArrayVec M ω) m * θ m‖ = (M : ℝ)⁻¹ := by
    intro m
    rw [Pi.star_apply, norm_mul, norm_star, norm_normArrayVec, hθ m, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (mul_inv_cancel₀ hMR)

/-- Under arbitrary unit-modulus IRS phase configurations $\boldsymbol{\theta}_s$, the magnitude of
the single-path multi-IRS effective channel is bounded above by
$\|h_d\| + M \sum_{s=0}^{S-1} \|\gamma_{1,s} \gamma_{2,s}\|$. -/
theorem norm_effectiveChannel_le (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ₁ γ₂ : Fin S → ℂ) (φ ψ : Fin S → ℝ)
    {θ : Fin S → Fin M → ℂ} (hθ : ∀ s, IsUnitModulus (θ s)) :
    ‖effectiveChannel hd
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s)) θ‖ ≤
      ‖hd‖ + (M : ℝ) * ∑ s : Fin S, ‖γ₁ s * γ₂ s‖ := by
  rw [effectiveChannel_singlePath hd hM]
  refine (norm_add_le _ _).trans ?_
  gcongr
  rw [norm_mul, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le Finset.univ _).trans ?_
  gcongr with s _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_star_normArrayVec_dotProduct_le hM (φ s + ψ s) (hθ s))

/-- Under the optimal IRS phase configuration `DistributedIRS.optIRSPhase`, the single-path
multi-IRS effective channel achieves the coherent-combining upper bound
$\|h_d\| + M \sum_{s=0}^{S-1} \|\gamma_{1,s} \gamma_{2,s}\|$. -/
theorem norm_effectiveChannel_optIRSPhase (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ₁ γ₂ : Fin S → ℂ) (φ ψ : Fin S → ℝ) :
    ‖effectiveChannel hd
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s))
      (optIRSPhase hd (fun s ↦ γ₁ s * γ₂ s) (fun s ↦ φ s + ψ s))‖ =
      ‖hd‖ + (M : ℝ) * ∑ s : Fin S, ‖γ₁ s * γ₂ s‖ := by
  rw [effectiveChannel_singlePath hd hM]
  have hsum :
      ∑ s : Fin S,
        γ₁ s * γ₂ s *
          (star (normArrayVec M (φ s + ψ s)) ⬝ᵥ
            optIRSPhase hd (fun s ↦ γ₁ s * γ₂ s) (fun s ↦ φ s + ψ s) s) =
      unitPhase hd * ∑ s : Fin S, (‖γ₁ s * γ₂ s‖ : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hdot :=
      star_normArrayVec_dotProduct_optIRSPhase hd hM
        (fun s ↦ γ₁ s * γ₂ s) (fun s ↦ φ s + ψ s) s
    rw [hdot]
    calc
      γ₁ s * γ₂ s * (unitPhase hd * star (unitPhase (γ₁ s * γ₂ s)))
        = unitPhase hd * ((γ₁ s * γ₂ s) * star (unitPhase (γ₁ s * γ₂ s))) := by ring
      _ = unitPhase hd * (‖γ₁ s * γ₂ s‖ : ℂ) := by rw [mul_star_unitPhase]
  rw [hsum]
  have hfactor :
      hd + (M : ℂ) * (unitPhase hd * ∑ s : Fin S, (‖γ₁ s * γ₂ s‖ : ℂ)) =
      unitPhase hd * (((‖hd‖ + (M : ℝ) * ∑ s : Fin S, ‖γ₁ s * γ₂ s‖ : ℝ) : ℂ)) := by
    push_cast
    calc
      hd + (M : ℂ) * (unitPhase hd * ∑ s : Fin S, (‖γ₁ s * γ₂ s‖ : ℂ))
        = unitPhase hd * (‖hd‖ : ℂ) +
            unitPhase hd * ((M : ℂ) * ∑ s : Fin S, (‖γ₁ s * γ₂ s‖ : ℂ)) := by
          rw [unitPhase_mul_norm]
          ring
      _ = unitPhase hd * ((‖hd‖ : ℂ) + (M : ℂ) * ∑ s : Fin S, (‖γ₁ s * γ₂ s‖ : ℂ)) := by ring
  rw [hfactor, norm_mul, norm_unitPhase, one_mul, Complex.norm_real]
  have hnonneg : 0 ≤ ‖hd‖ + (M : ℝ) * ∑ s : Fin S, ‖γ₁ s * γ₂ s‖ :=
    add_nonneg (norm_nonneg hd)
      (mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun s _ ↦ norm_nonneg _))
  exact Real.norm_of_nonneg hnonneg

/-- Quadratic expansion of the optimal in-band effective channel gain
$\|h_k\|^2 = \|h_d\|^2 + M^2 (\sum_s \|\gamma_s\|)^2 + 2M\|h_d\|\sum_s \|\gamma_s\|$. -/
theorem norm_sq_effectiveChannel_optIRSPhase (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ₁ γ₂ : Fin S → ℂ) (φ ψ : Fin S → ℝ) :
    ‖effectiveChannel hd
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s))
      (optIRSPhase hd (fun s ↦ γ₁ s * γ₂ s) (fun s ↦ φ s + ψ s))‖ ^ 2 =
      ‖hd‖ ^ 2 + (M : ℝ) ^ 2 * (∑ s : Fin S, ‖γ₁ s * γ₂ s‖) ^ 2 +
        2 * (M : ℝ) * ‖hd‖ * ∑ s : Fin S, ‖γ₁ s * γ₂ s‖ := by
  rw [norm_effectiveChannel_optIRSPhase hd hM]
  ring

/-- The instantaneous spectral efficiency $\log_2(1 + \|h\|^2 \cdot \mathrm{snr})$ of a scalar
channel $h \in \mathbb{C}$ at transmit signal-to-noise ratio $\mathrm{snr}$. -/
noncomputable def spectralEfficiency (h : ℂ) (snr : ℝ) : ℝ :=
  Real.logb 2 (1 + ‖h‖ ^ 2 * snr)

/-- Definitional unfolding of `DistributedIRS.spectralEfficiency`. -/
theorem spectralEfficiency_def (h : ℂ) (snr : ℝ) :
    spectralEfficiency h snr = Real.logb 2 (1 + ‖h‖ ^ 2 * snr) :=
  rfl

@[simp]
theorem spectralEfficiency_eq (h : ℂ) (snr : ℝ) :
    spectralEfficiency h snr = Real.logb 2 (1 + ‖h‖ ^ 2 * snr) :=
  rfl

/-- Global optimality of `DistributedIRS.optIRSPhase` for joint IRS phase optimization: among all
unit-modulus IRS phase configurations $\boldsymbol{\theta}$, `DistributedIRS.optIRSPhase` maximizes
the single-path downlink spectral efficiency for any $\mathrm{snr} \ge 0$. -/
theorem spectralEfficiency_le_optIRSPhase (hd : ℂ) {S M : ℕ} (hM : 0 < M)
    (γ₁ γ₂ : Fin S → ℂ) (φ ψ : Fin S → ℝ)
    {θ : Fin S → Fin M → ℂ} (hθ : ∀ s, IsUnitModulus (θ s))
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    spectralEfficiency
      (effectiveChannel hd
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s)) θ) snr ≤
    spectralEfficiency
      (effectiveChannel hd
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s))
        (optIRSPhase hd (fun s ↦ γ₁ s * γ₂ s) (fun s ↦ φ s + ψ s))) snr := by
  simp only [spectralEfficiency_eq]
  have hle :
      ‖effectiveChannel hd
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s)) θ‖ ≤
      ‖effectiveChannel hd
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s))
        (optIRSPhase hd (fun s ↦ γ₁ s * γ₂ s) (fun s ↦ φ s + ψ s))‖ := by
    rw [norm_effectiveChannel_optIRSPhase hd hM]
    exact norm_effectiveChannel_le hd hM γ₁ γ₂ φ ψ hθ
  have hpos :
      0 < 1 + ‖effectiveChannel hd
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s) (fun _ ↦ φ s))
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s) (fun _ ↦ ψ s)) θ‖ ^ 2 * snr :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hsnr)
  refine Real.logb_le_logb_of_le one_lt_two hpos ?_
  gcongr

/-! ### DFT Orthogonality and Parseval Energy Identity over the Angle-Book -/

private lemma sum_exp_two_pi_I_div {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hterm : ∀ m : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) = ζ ^ (m : ℕ) := by
    intro m
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hterm, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ζ ^ n)]
  split_ifs with hdvd
  · obtain ⟨d, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I * (((M : ℤ) * d : ℤ) : ℂ) / (M : ℂ) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        calc
          2 * Real.pi * Complex.I * ((M : ℂ) * (d : ℂ)) / (M : ℂ)
            = ((d : ℂ) * (2 * Real.pi * Complex.I)) * (M : ℂ) / (M : ℂ) := by ring
          _ = (d : ℂ) * (2 * Real.pi * Complex.I) := mul_div_cancel_right₀ _ hMC
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨d, hd⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkd : (k : ℂ) = (M : ℂ) * (d : ℂ) := by
        have hmul : 2 * Real.pi * Complex.I * (k : ℂ) =
            (2 * Real.pi * Complex.I) * ((M : ℂ) * (d : ℂ)) := by
          calc
            2 * Real.pi * Complex.I * (k : ℂ)
              = (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) * (M : ℂ) :=
                (div_mul_cancel₀ _ hMC).symm
            _ = ((d : ℂ) * (2 * Real.pi * Complex.I)) * (M : ℂ) := by rw [hd]
            _ = (2 * Real.pi * Complex.I) * ((M : ℂ) * (d : ℂ)) := by ring
        exact mul_left_cancel₀ h2piI hmul
      have hkdZ : k = (M : ℤ) * d := by exact_mod_cast hkd
      exact hdvd ⟨d, hkdZ⟩
    rw [geom_sum_eq hζ_ne]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
            = (2 * Real.pi * Complex.I * (k : ℂ)) * (M : ℂ) / (M : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := mul_div_cancel_right₀ _ hMC
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζM]

private lemma star_exp_neg_I_mul_pi (m : ℕ) (φ : ℝ) :
    star (Complex.exp (-Complex.I * (m : ℂ) * Real.pi * φ)) =
      Complex.exp (Complex.I * (m : ℂ) * Real.pi * φ) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

/-- Exact Discrete Fourier Transform orthogonality on the $M$-element angle-book: for sum angles
$\Phi_M(i_1) + \Phi_M(j_1)$ and $\Phi_M(i_2) + \Phi_M(j_2)$, the inner product
$\dot{\mathbf{a}}_M^H(\Phi_M(i_1) + \Phi_M(j_1)) (M \dot{\mathbf{a}}_M(\Phi_M(i_2) + \Phi_M(j_2)))$
equals $1$ if $(i_1 + j_1) \equiv (i_2 + j_2) \pmod M$ and $0$ otherwise. -/
theorem dotProduct_star_normArrayVec_angleBook {M : ℕ} (hM : 0 < M)
    (i₁ j₁ i₂ j₂ : Fin M) :
    star (normArrayVec M (angleBook M i₁ + angleBook M j₁)) ⬝ᵥ
      ((M : ℂ) • normArrayVec M (angleBook M i₂ + angleBook M j₂)) =
      if ((i₁ : ℕ) + (j₁ : ℕ)) % M = ((i₂ : ℕ) + (j₂ : ℕ)) % M then 1 else 0 := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  let k : ℤ := ((i₁ : ℕ) + (j₁ : ℕ) : ℤ) - ((i₂ : ℕ) + (j₂ : ℕ) : ℤ)
  have hterm : ∀ m : Fin M,
      star (normArrayVec M (angleBook M i₁ + angleBook M j₁)) m *
        (((M : ℂ) • normArrayVec M (angleBook M i₂ + angleBook M j₂)) m) =
      (M : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) := by
    intro m
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, normArrayVec_apply, star_mul',
      star_inv₀, star_natCast, star_exp_neg_I_mul_pi]
    have hexp :
        Complex.exp (Complex.I * (m : ℂ) * Real.pi * ↑(angleBook M i₁ + angleBook M j₁)) *
          Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ↑(angleBook M i₂ + angleBook M j₂)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [k, angleBook]
      push_cast
      ring
    calc
      (M : ℂ)⁻¹ *
          Complex.exp (Complex.I * (m : ℂ) * Real.pi * ↑(angleBook M i₁ + angleBook M j₁)) *
          ((M : ℂ) * ((M : ℂ)⁻¹ *
            Complex.exp (-Complex.I * (m : ℂ) * Real.pi * ↑(angleBook M i₂ + angleBook M j₂))))
        = (M : ℂ)⁻¹ * ((M : ℂ) * (M : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (m : ℂ) * Real.pi * ↑(angleBook M i₁ + angleBook M j₁)) *
              Complex.exp
                (-Complex.I * (m : ℂ) * Real.pi * ↑(angleBook M i₂ + angleBook M j₂))) := by
          ring
      _ = (M : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) := by
          rw [mul_inv_cancel₀ hMC, mul_one, hexp]
  rw [dotProduct]
  simp only [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_div hM k]
  have hdvd_iff : (M : ℤ) ∣ k ↔ ((i₁ : ℕ) + (j₁ : ℕ)) % M = ((i₂ : ℕ) + (j₂ : ℕ)) % M := by
    have hk : k = (((i₁ : ℕ) + (j₁ : ℕ) : ℕ) : ℤ) - (((i₂ : ℕ) + (j₂ : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hk, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, eq_comm]
  by_cases hmod : ((i₁ : ℕ) + (j₁ : ℕ)) % M = ((i₂ : ℕ) + (j₂ : ℕ)) % M
  · have hdvd : (M : ℤ) ∣ k := hdvd_iff.mpr hmod
    simp [hmod, hdvd, inv_mul_cancel₀ hMC]
  · have hndvd : ¬ (M : ℤ) ∣ k := fun h ↦ hmod (hdvd_iff.mp h)
    simp [hmod, hndvd]

/-- Parseval energy identity over the $M$-element angle-book: for any unit-modulus IRS phase vector
$\boldsymbol{\theta} \in \mathbb{C}^M$ and angle offset $\psi \in \mathbb{R}$, the total squared
beamforming gain $\sum_{i=0}^{M-1} \|\dot{\mathbf{a}}_M^H(\Phi_M(i) + \psi)\boldsymbol{\theta}\|^2$
across the angle-book equals $1$. -/
theorem sum_norm_sq_dotProduct_normArrayVec_angleBook {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℂ} (hθ : IsUnitModulus θ) (ψ : ℝ) :
    ∑ i : Fin M, ‖star (normArrayVec M (angleBook M i + ψ)) ⬝ᵥ θ‖ ^ 2 = 1 := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  suffices hC :
      (∑ i : Fin M, ((‖star (normArrayVec M (angleBook M i + ψ)) ⬝ᵥ θ‖ ^ 2 : ℝ) : ℂ)) = 1 by
    exact_mod_cast hC
  simp only [← star_mul_self_eq_norm_sq]
  have hexpand : ∀ i : Fin M,
      star (star (normArrayVec M (angleBook M i + ψ)) ⬝ᵥ θ) *
        (star (normArrayVec M (angleBook M i + ψ)) ⬝ᵥ θ) =
      ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        ((M : ℂ)⁻¹) ^ 2 * star (θ m₁) * θ m₂ *
          Complex.exp (Complex.I * (((m₂ : ℕ) : ℂ) - ((m₁ : ℕ) : ℂ)) * Real.pi * (-1 + ψ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (i : ℂ) / (M : ℂ)) := by
    intro i
    simp only [dotProduct, Pi.star_apply, normArrayVec_apply, star_sum, star_mul',
      star_inv₀, star_natCast, star_exp_neg_I_mul_pi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hstar_exp :
        star (Complex.exp (Complex.I * (m₁ : ℂ) * Real.pi * ↑(angleBook M i + ψ))) =
          Complex.exp (-Complex.I * (m₁ : ℂ) * Real.pi * ↑(angleBook M i + ψ)) := by
      rw [← star_exp_neg_I_mul_pi, star_star]
    rw [hstar_exp]
    have hexp :
        Complex.exp (-Complex.I * (m₁ : ℂ) * Real.pi * ↑(angleBook M i + ψ)) *
          Complex.exp (Complex.I * (m₂ : ℂ) * Real.pi * ↑(angleBook M i + ψ)) =
        Complex.exp (Complex.I * (((m₂ : ℕ) : ℂ) - ((m₁ : ℕ) : ℂ)) * Real.pi * (-1 + ψ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (i : ℂ) / (M : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp [angleBook]
      push_cast
      ring
    calc
      (M : ℂ)⁻¹ * Complex.exp (-Complex.I * (m₁ : ℂ) * Real.pi * ↑(angleBook M i + ψ)) *
          star (θ m₁) *
          ((M : ℂ)⁻¹ * Complex.exp (Complex.I * (m₂ : ℂ) * Real.pi * ↑(angleBook M i + ψ)) *
            θ m₂)
        = ((M : ℂ)⁻¹) ^ 2 * star (θ m₁) * θ m₂ *
            (Complex.exp (-Complex.I * (m₁ : ℂ) * Real.pi * ↑(angleBook M i + ψ)) *
              Complex.exp (Complex.I * (m₂ : ℂ) * Real.pi * ↑(angleBook M i + ψ))) := by ring
      _ = ((M : ℂ)⁻¹) ^ 2 * star (θ m₁) * θ m₂ *
            Complex.exp (Complex.I * (((m₂ : ℕ) : ℂ) - ((m₁ : ℕ) : ℂ)) * Real.pi * (-1 + ψ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (i : ℂ) / (M : ℂ)) := by
          rw [hexp]
          ring
  simp only [hexpand]
  rw [Finset.sum_comm]
  have houter : ∀ m₁ : Fin M,
      ∑ i : Fin M, ∑ m₂ : Fin M,
        ((M : ℂ)⁻¹) ^ 2 * star (θ m₁) * θ m₂ *
          Complex.exp (Complex.I * (((m₂ : ℕ) : ℂ) - ((m₁ : ℕ) : ℂ)) * Real.pi * (-1 + ψ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (i : ℂ) / (M : ℂ)) =
      (M : ℂ)⁻¹ := by
    intro m₁
    rw [Finset.sum_comm]
    have hinner : ∀ m₂ : Fin M,
        ∑ i : Fin M,
          ((M : ℂ)⁻¹) ^ 2 * star (θ m₁) * θ m₂ *
            Complex.exp (Complex.I * (((m₂ : ℕ) : ℂ) - ((m₁ : ℕ) : ℂ)) * Real.pi * (-1 + ψ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (i : ℂ) / (M : ℂ)) =
        if m₂ = m₁ then (M : ℂ)⁻¹ else 0 := by
      intro m₂
      rw [← Finset.mul_sum, sum_exp_two_pi_I_div hM (((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ))]
      by_cases hm : m₂ = m₁
      · subst hm
        have hθ1 : star (θ m₂) * θ m₂ = 1 := by
          rw [star_mul_self_eq_norm_sq (θ m₂), hθ m₂]
          norm_num
        simp only [sub_self, dvd_zero, ↓reduceIte, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        calc
          ((M : ℂ)⁻¹) ^ 2 * star (θ m₂) * θ m₂ * (M : ℂ)
            = ((M : ℂ)⁻¹ * (M : ℂ)) * (M : ℂ)⁻¹ * (star (θ m₂) * θ m₂) := by ring
          _ = (M : ℂ)⁻¹ := by rw [inv_mul_cancel₀ hMC, hθ1, one_mul, mul_one]
      · have hndvd : ¬ (M : ℤ) ∣ (((m₂ : ℕ) : ℤ) - ((m₁ : ℕ) : ℤ)) := by
          rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq,
            Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt]
          exact fun h ↦ hm (Fin.ext h.symm)
        simp [hm, hndvd]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hMC]

/-! ### Counterexamples to the Literal $\arcsin(\sin \phi + \sin \psi)$ Formula in Eq. (6) -/

/-- For $M = 4$ and $\phi = \psi = \Phi_4(3) = 1/2$, the sum $\sin \phi + \sin \psi = 2\sin(1/2)$
lies inside $[-1, 1]$, yet $\arcsin(\sin \phi + \sin \psi) \ne \phi + \psi$ and the resulting
$M$-normalized array response vectors at $\arcsin(\sin \phi + \sin \psi)$ and $\phi + \psi$ are
distinct. -/
theorem erratum_eq6_arcsin_ne_add :
    let φ := angleBook 4 ⟨3, by decide⟩
    let ψ := angleBook 4 ⟨3, by decide⟩
    |Real.sin φ + Real.sin ψ| ≤ 1 ∧
      Real.arcsin (Real.sin φ + Real.sin ψ) ≠ φ + ψ ∧
      normArrayVec 4 (Real.arcsin (Real.sin φ + Real.sin ψ)) ≠ normArrayVec 4 (φ + ψ) := by
  dsimp only
  have hφ : angleBook 4 ⟨3, by decide⟩ = 1 / 2 := by
    rw [angleBook_apply]
    norm_num
  rw [hφ]
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt_pi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hsin_pos : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt_pi
  have hsin_lt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt hhalf_pos
  have hsum_pos : 0 < Real.sin (1 / 2) + Real.sin (1 / 2) := by linarith
  have hsum_le : Real.sin (1 / 2) + Real.sin (1 / 2) ≤ 1 := by linarith
  have habs : |Real.sin (1 / 2) + Real.sin (1 / 2)| ≤ 1 := by
    rw [abs_of_pos hsum_pos]
    exact hsum_le
  have hne : Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)) ≠ 1 / 2 + 1 / 2 := by
    intro heq
    have hsin_eq : Real.sin (Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2))) =
        Real.sin (1 / 2 + 1 / 2) := congrArg Real.sin heq
    rw [Real.sin_arcsin (by linarith) hsum_le] at hsin_eq
    have h2 : (1 / 2 + 1 / 2 : ℝ) = 2 * (1 / 2) := by ring
    rw [h2, Real.sin_two_mul] at hsin_eq
    have hcos : Real.cos (1 / 2) = 1 := by
      nlinarith
    have hsq := Real.sin_sq_add_cos_sq (1 / 2)
    rw [hcos] at hsq
    nlinarith
  refine ⟨habs, hne, ?_⟩
  intro hvec
  have hm1 := congrFun hvec ⟨1, by decide⟩
  simp only [normArrayVec_apply, Nat.cast_one] at hm1
  have h4 : ((4 : ℕ) : ℂ)⁻¹ ≠ 0 := by norm_num
  have hexp := mul_left_cancel₀ h4 hm1
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hpiI : (-Complex.I * 1 * Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrel : (Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)) : ℂ) =
      ((1 / 2 + 1 / 2 - 2 * (k : ℝ) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hpiI
    push_cast at hk ⊢
    calc
      -Complex.I * 1 * ↑Real.pi * ↑(Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)))
        = -Complex.I * 1 * ↑Real.pi * (1 / 2 + 1 / 2) + ↑k * (2 * ↑Real.pi * Complex.I) := hk
      _ = -Complex.I * 1 * ↑Real.pi * (1 / 2 + 1 / 2 - 2 * ↑k) := by ring
  have hrelR : Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)) = 1 - 2 * (k : ℝ) := by
    have h1 : Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)) = 1 / 2 + 1 / 2 - 2 * (k : ℝ) := by
      exact_mod_cast hrel
    linarith
  have harcsin_nonneg : 0 ≤ Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)) :=
    Real.arcsin_nonneg.mpr (le_of_lt hsum_pos)
  have harcsin_le : Real.arcsin (Real.sin (1 / 2) + Real.sin (1 / 2)) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hk_ge : (-1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
  have hk_le : 2 * (k : ℝ) ≤ 1 := by linarith
  have hkZ_ge : (-1 : ℤ) ≤ 2 * k := by exact_mod_cast hk_ge
  have hkZ_le : 2 * k ≤ 1 := by exact_mod_cast hk_le
  have hk0 : k = 0 := by omega
  subst hk0
  apply hne
  linarith

/-- For $M = 2$ and $\phi = \Phi_2(0) = -1$, $|\sin \phi + \sin \phi| = 2\sin(1) > 1$, so
$\sin \phi + \sin \psi$ lies strictly outside the $[-1, 1]$ domain of the real principal
$\arcsin$. -/
theorem erratum_eq6_abs_sin_add_sin_gt_one :
    let φ := angleBook 2 ⟨0, by decide⟩
    1 < |Real.sin φ + Real.sin φ| := by
  dsimp only
  have hφ : angleBook 2 ⟨0, by decide⟩ = -1 := by rw [angleBook_apply]; norm_num
  rw [hφ, Real.sin_neg]
  have hsin1 : (3 / 4 : ℝ) < Real.sin 1 := by linarith [Real.sin_gt_sub_cube zero_lt_one]
  have habs : |-(Real.sin 1) + -(Real.sin 1)| = 2 * Real.sin 1 := by
    rw [show -(Real.sin 1) + -(Real.sin 1) = -(2 * Real.sin 1) by ring, abs_neg,
      abs_of_pos (by linarith)]
  linarith

end DistributedIRS

end Papers.arxiv_2401_08434
