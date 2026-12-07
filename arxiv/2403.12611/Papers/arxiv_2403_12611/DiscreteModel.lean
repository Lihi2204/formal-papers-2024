module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.CenteredDFT

/-!
# Discrete Parallel MRI Signal Model, Coil Sensitivities, and SOS Condition

Discrete multi-coil parallel MRI signal model, bivariate trigonometric polynomial coil
sensitivities, generalized window/scalar ambiguities, and the sum-of-squares (SOS) condition:

1. **Coil sensitivity synthesis**: trigonometric synthesis matrix `trigSynthesisMatrix`
   ($\mathbf{W}$), spatial sensitivities `coilSensitivity` ($\mathbf{s} = \mathbf{W}\mathbf{c}$),
   zero-extended $k$-space coefficients `zeroExtendCoeff`, and the FFT identities
   $\mathbf{W} \mathbf{c} = N^2 \mathcal{F}^{-1} \tilde{\mathbf{c}}$ and
   $\mathcal{F}(\mathbf{W} \mathbf{c}) = N^2 \tilde{\mathbf{c}}$.
2. **Forward $k$-space model and ambiguities**: `kSpaceData`, generalized window ambiguity
   `kSpaceData_generalized`, and global scalar ambiguity `kSpaceData_smul_inv_smul`.
3. **Complex sign and SOS condition**: `complexSign`, `coilSumSq`, `sosImage`, `sosGamma`,
   `normCoilSensitivity`, SOS image identity `sosImage_kSpaceData`, and generalized SOS relation
   `kSpaceData_sosImage_sosGamma`.

## Main declarations

- `Papers.«arxiv-2403.12611».trigSynthesisMatrix`,
  `Papers.«arxiv-2403.12611».coilSensitivity`,
  `Papers.«arxiv-2403.12611».zeroExtendCoeff`,
  `Papers.«arxiv-2403.12611».coilSensitivity_eq_idft_zeroExtendCoeff`,
  `Papers.«arxiv-2403.12611».centeredDFT2D_coilSensitivity`.
- `Papers.«arxiv-2403.12611».kSpaceData`,
  `Papers.«arxiv-2403.12611».kSpaceData_generalized`,
  `Papers.«arxiv-2403.12611».kSpaceData_smul_inv_smul`.
- `Papers.«arxiv-2403.12611».complexSign`,
  `Papers.«arxiv-2403.12611».coilSumSq`,
  `Papers.«arxiv-2403.12611».sosImage`,
  `Papers.«arxiv-2403.12611».sosGamma`,
  `Papers.«arxiv-2403.12611».normCoilSensitivity`,
  `Papers.«arxiv-2403.12611».sosImage_eq_of_sosGamma`,
  `Papers.«arxiv-2403.12611».kSpaceData_sosImage_sosGamma`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 2 (`\label{sec1}`), equations (`\label{discmodel}`),
  (`\label{sjk}`), (`\label{sj}`).
- `Parallel-MRItrig_new.tex` Sections 2.4–2.5 (`\label{ambi}`, `\label{sec:sos}`), equations
  (`\label{models1}`), (`\label{general}`), (`\label{sos1}`), (`\label{gamma}`).
- `Parallel-MRItrig_new.tex` Section 3.1 (`\label{sec:Mocca}`), equation (`\label{sjn}`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_12611

/-! ### 1. Bivariate Trigonometric Coil Sensitivities and Forward Model -/

section CoilSensitivityModel

/-- Bivariate trigonometric synthesis matrix
$\mathbf{W} = (\omega_N^{-r \cdot n})_{n \in \Lambda_N, r \in \Lambda_L}$. -/
noncomputable def trigSynthesisMatrix (N L : ℕ) : Matrix (Grid2D N) (Grid2D L) ℂ :=
  Matrix.of fun n r ↦ (dftOmega N) ^ (-((r.1 : ℤ) * (n.1 : ℤ) + (r.2 : ℤ) * (n.2 : ℤ)))

lemma trigSynthesisMatrix_def (N L : ℕ) :
    trigSynthesisMatrix N L = Matrix.of fun (n : Grid2D N) (r : Grid2D L) ↦
      (dftOmega N) ^ (-((r.1 : ℤ) * (n.1 : ℤ) + (r.2 : ℤ) * (n.2 : ℤ))) := by rfl

@[simp, grind =] lemma trigSynthesisMatrix_apply (N L : ℕ) (n : Grid2D N) (r : Grid2D L) :
    trigSynthesisMatrix N L n r =
      (dftOmega N) ^ (-((r.1 : ℤ) * (n.1 : ℤ) + (r.2 : ℤ) * (n.2 : ℤ))) := by rfl

/-- Spatial coil sensitivity profile $\mathbf{s} = \mathbf{W} \mathbf{c}$ on `Grid2D N`. -/
noncomputable def coilSensitivity {N L : ℕ} (c : Grid2D L → ℂ) : Grid2D N → ℂ :=
  trigSynthesisMatrix N L *ᵥ c

lemma coilSensitivity_def {N L : ℕ} (c : Grid2D L → ℂ) :
    coilSensitivity (N := N) c = trigSynthesisMatrix N L *ᵥ c := by rfl

@[simp, grind =] lemma coilSensitivity_apply {N L : ℕ} (c : Grid2D L → ℂ) (n : Grid2D N) :
    coilSensitivity (N := N) c n =
      ∑ r : Grid2D L, (dftOmega N) ^ (-((r.1 : ℤ) * (n.1 : ℤ) + (r.2 : ℤ) * (n.2 : ℤ))) * c r := by
  simp [coilSensitivity, Matrix.mulVec, dotProduct]

@[simp] lemma coilSensitivity_zero (N L : ℕ) :
    coilSensitivity (N := N) (0 : Grid2D L → ℂ) = 0 := by simp [coilSensitivity]

lemma coilSensitivity_add {N L : ℕ} (c d : Grid2D L → ℂ) :
    coilSensitivity (N := N) (c + d) = coilSensitivity (N := N) c + coilSensitivity (N := N) d :=
  Matrix.mulVec_add _ _ _

lemma coilSensitivity_smul {N L : ℕ} (μ : ℂ) (c : Grid2D L → ℂ) :
    coilSensitivity (N := N) (μ • c) = μ • coilSensitivity (N := N) c := Matrix.mulVec_smul _ _ _

lemma coilSensitivity_sum {ι : Type*} {N L : ℕ} (s : Finset ι) (c : ι → Grid2D L → ℂ) :
    coilSensitivity (N := N) (∑ i ∈ s, c i) = ∑ i ∈ s, coilSensitivity (N := N) (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coilSensitivity_add, ih, Finset.sum_insert ha]

/-- Zero-extension of a coefficient vector $c$ from `Grid2D L` to `Grid2D N`. -/
def zeroExtendCoeff (N : ℕ) {L : ℕ} (c : Grid2D L → ℂ) : Grid2D N → ℂ :=
  fun n ↦ ∑ r : Grid2D L, if ((r.1 : ℤ), (r.2 : ℤ)) = ((n.1 : ℤ), (n.2 : ℤ)) then c r else 0

lemma zeroExtendCoeff_def (N : ℕ) {L : ℕ} (c : Grid2D L → ℂ) : zeroExtendCoeff N c =
    fun n ↦ ∑ r : Grid2D L, if ((r.1 : ℤ), (r.2 : ℤ)) = ((n.1 : ℤ), (n.2 : ℤ)) then c r else 0 := by
  rfl

@[grind =] lemma zeroExtendCoeff_apply (N : ℕ) {L : ℕ} (c : Grid2D L → ℂ) (n : Grid2D N) :
    zeroExtendCoeff N c n =
      ∑ r : Grid2D L, if ((r.1 : ℤ), (r.2 : ℤ)) = ((n.1 : ℤ), (n.2 : ℤ)) then c r else 0 := by rfl

/-- Evaluating `zeroExtendCoeff N c` at an embedded index `castGrid2D h r` recovers `c r`. -/
@[simp, grind =] theorem zeroExtendCoeff_castGrid2D {L N : ℕ} (h : L ≤ N) (c : Grid2D L → ℂ)
    (r : Grid2D L) : zeroExtendCoeff N c (castGrid2D h r) = c r := by
  rw [zeroExtendCoeff_apply]
  have hiff : ∀ r' : Grid2D L,
      (((r'.1 : ℤ), (r'.2 : ℤ)) = (((castGrid2D h r).1 : ℤ), ((castGrid2D h r).2 : ℤ))) ↔
        r' = r := fun r' ↦ by
    simp only [castGrid2D_fst, castGrid2D_snd, coe_castGrid1D]
    exact ⟨fun heq ↦ Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2),
      fun heq ↦ by subst heq; rfl⟩
  simp_rw [hiff]; simp

/-- Evaluating `zeroExtendCoeff N c` outside `centeredGrid2D L` yields $0$. -/
theorem zeroExtendCoeff_of_notMem {N L : ℕ} (c : Grid2D L → ℂ) {n : Grid2D N}
    (hn : ((n.1 : ℤ), (n.2 : ℤ)) ∉ centeredGrid2D L) : zeroExtendCoeff N c n = 0 := by
  rw [zeroExtendCoeff_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr : ((r.1 : ℤ), (r.2 : ℤ)) ∈ centeredGrid2D L := mem_centeredGrid2D.mpr ⟨r.1.2, r.2.2⟩
  have hne : ((r.1 : ℤ), (r.2 : ℤ)) ≠ ((n.1 : ℤ), (n.2 : ℤ)) := fun heq ↦ hn (heq ▸ hr)
  simp [hne]

/-- For $L \le N$, $\mathbf{W} c = N^2 \mathcal{F}^{-1} \tilde{c}$. -/
theorem coilSensitivity_eq_idft_zeroExtendCoeff {N L : ℕ} [NeZero N] (h : L ≤ N)
    (c : Grid2D L → ℂ) :
    coilSensitivity (N := N) c = ((N : ℂ) ^ 2) • (centeredIDFT2D N *ᵥ zeroExtendCoeff N c) := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  funext n
  simp only [coilSensitivity_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    centeredIDFT2D_apply, zeroExtendCoeff_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hiff : ∀ ν : Grid2D N,
      (((r.1 : ℤ), (r.2 : ℤ)) = ((ν.1 : ℤ), (ν.2 : ℤ))) ↔ ν = castGrid2D h r := fun ν ↦
    ⟨fun heq ↦ Prod.ext (Subtype.ext (by simpa using (Prod.mk.inj heq).1.symm))
      (Subtype.ext (by simpa using (Prod.mk.inj heq).2.symm)),
      fun heq ↦ by subst heq; simp⟩
  simp_rw [hiff, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (castGrid2D h r)]
  simp only [Finset.mem_univ, ↓reduceIte, castGrid2D_fst, castGrid2D_snd, coe_castGrid1D]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hN2, one_mul]; congr 2; ring

/-- For $L \le N$, $\mathcal{F}(\mathbf{W} c) = N^2 \tilde{c}$. -/
theorem centeredDFT2D_coilSensitivity {N L : ℕ} [NeZero N] (h : L ≤ N) (c : Grid2D L → ℂ) :
    centeredDFT2D N *ᵥ coilSensitivity (N := N) c = ((N : ℂ) ^ 2) • zeroExtendCoeff N c := by
  rw [coilSensitivity_eq_idft_zeroExtendCoeff h c, Matrix.mulVec_smul,
    centeredDFT2D_mulVec_centeredIDFT2D]

/-- Discretized $k$-space forward model $\mathbf{y} = \mathcal{F}(m \circ s)$. -/
noncomputable def kSpaceData {N : ℕ} (m s : Grid2D N → ℂ) : Grid2D N → ℂ :=
  centeredDFT2D N *ᵥ (m * s)

lemma kSpaceData_def {N : ℕ} (m s : Grid2D N → ℂ) :
    kSpaceData m s = centeredDFT2D N *ᵥ (m * s) := by rfl

@[simp, grind =] lemma kSpaceData_apply {N : ℕ} (m s : Grid2D N → ℂ) (ν : Grid2D N) :
    kSpaceData m s ν = (centeredDFT2D N *ᵥ (m * s)) ν := by rfl

/-- Applying the inverse 2D DFT to `kSpaceData m s` recovers $m \circ s$. -/
@[simp, grind =] theorem centeredIDFT2D_kSpaceData {N : ℕ} [NeZero N] (m s : Grid2D N → ℂ) :
    centeredIDFT2D N *ᵥ kSpaceData m s = m * s := by
  rw [kSpaceData_def, centeredIDFT2D_mulVec_centeredDFT2D]

/-- Generalized model ambiguity: rescaling $m$ by $\gamma^{-1}$ and $s$ by nonvanishing $\gamma$
leaves `kSpaceData` invariant. -/
theorem kSpaceData_generalized {N : ℕ} (m s γ : Grid2D N → ℂ) (hγ : ∀ n, γ n ≠ 0) :
    kSpaceData (γ⁻¹ * m) (γ * s) = kSpaceData m s := by
  rw [kSpaceData_def, kSpaceData_def]; congr 1; funext n
  simp only [Pi.mul_apply, Pi.inv_apply]; field_simp [hγ n]

/-- Global nonzero scalar ambiguity: rescaling $m$ by $\mu^{-1}$ and $s$ by $\mu \ne 0$ leaves
`kSpaceData` invariant. -/
theorem kSpaceData_smul_inv_smul {N : ℕ} (m s : Grid2D N → ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    kSpaceData (μ⁻¹ • m) (μ • s) = kSpaceData m s := by
  rw [kSpaceData_def, kSpaceData_def]; congr 1; funext n
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hμ]

end CoilSensitivityModel

/-! ### 2. Complex Phase Factor and Sum-of-Squares Condition -/

section SumOfSquaresCondition

/-- Complex unit phase factor $\mathrm{sign}(z) = z / |z|$ for $z \ne 0$, and $0$ for $z = 0$. -/
noncomputable def complexSign (z : ℂ) : ℂ := if z = 0 then 0 else z / (‖z‖ : ℂ)

lemma complexSign_def (z : ℂ) : complexSign z = if z = 0 then 0 else z / (‖z‖ : ℂ) := by rfl

/-- The complex sign of $0$ is $0$. -/
@[simp, grind =] theorem complexSign_zero : complexSign 0 = 0 := by simp [complexSign]

lemma complexSign_of_ne_zero {z : ℂ} (hz : z ≠ 0) : complexSign z = z / (‖z‖ : ℂ) := by
  simp [complexSign, hz]

@[simp, grind =] lemma complexSign_eq_zero_iff {z : ℂ} : complexSign z = 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp [complexSign_of_ne_zero hz, hz, hn]

/-- For $z \ne 0$, `complexSign z` has unit modulus. -/
@[simp, grind =] theorem norm_complexSign_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ‖complexSign z‖ = 1 := by
  rw [complexSign_of_ne_zero hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

/-- Polar factorization $\mathrm{sign}(z) |z| = z$ for every complex number $z$. -/
@[simp, grind =] theorem complexSign_mul_norm (z : ℂ) : complexSign z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [complexSign_of_ne_zero hz, div_mul_cancel₀ _ hn]

/-- The complex sign of a strictly positive real number is $1$. -/
@[simp, grind =] theorem complexSign_ofReal_nonneg {r : ℝ} (hr : 0 < r) :
    complexSign (r : ℂ) = 1 := by
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [complexSign_of_ne_zero hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hz]

/-- Scaling by a strictly positive real scalar leaves `complexSign` invariant. -/
theorem complexSign_smul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    complexSign (r • z) = complexSign z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hrz : r • z ≠ 0 := smul_ne_zero hr.ne' hz
    rw [complexSign_of_ne_zero hrz, complexSign_of_ne_zero hz, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

/-- Equivariance of `complexSign` under multiplication by a unit-modulus complex scalar. -/
theorem complexSign_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    complexSign (u * z) = u * complexSign z := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  by_cases hz : z = 0
  · simp [hz]
  · rw [complexSign_of_ne_zero (mul_ne_zero hu0 hz), complexSign_of_ne_zero hz,
      norm_mul, hu, one_mul, mul_div_assoc]

/-- Phase cancellation identity $\mathrm{sign}(\mu z) (\overline{\mu} w) = \mathrm{sign}(z) w$
whenever $|\mu| = 1$. -/
theorem complexSign_phase_cancel {μ : ℂ} (hμ : ‖μ‖ = 1) (z w : ℂ) :
    complexSign (μ * z) * (star μ * w) = complexSign z * w := by
  have hmul : μ * star μ = 1 := by
    rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hμ]; simp
  calc complexSign (μ * z) * (star μ * w)
    _ = (μ * complexSign z) * (star μ * w) := by rw [complexSign_mul_of_norm_eq_one hμ]
    _ = (μ * star μ) * (complexSign z * w) := by ring
    _ = complexSign z * w := by rw [hmul, one_mul]

/-- Conjugate phase cancellation $\mathrm{sign}(\overline{\mu} z) (\mu w) = \mathrm{sign}(z) w$
whenever $|\mu| = 1$. -/
theorem complexSign_phase_cancel_star {μ : ℂ} (hμ : ‖μ‖ = 1) (z w : ℂ) :
    complexSign (star μ * z) * (μ * w) = complexSign z * w := by
  have hstar : ‖star μ‖ = 1 := by simpa using hμ
  simpa using complexSign_phase_cancel hstar z w

/-- Pointwise sum of squared coil sensitivity magnitudes $\sum_{j=0}^{N_c-1} |s_n^{(j)}|^2$. -/
noncomputable def coilSumSq {N Nc : ℕ} (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) : ℝ :=
  ∑ j : Fin Nc, ‖s j n‖ ^ 2

lemma coilSumSq_def {N Nc : ℕ} (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    coilSumSq s n = ∑ j : Fin Nc, ‖s j n‖ ^ 2 := by rfl

lemma coilSumSq_nonneg {N Nc : ℕ} (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    0 ≤ coilSumSq s n := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma coilSumSq_eq_zero_iff {N Nc : ℕ} (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    coilSumSq s n = 0 ↔ ∀ j : Fin Nc, s j n = 0 := by
  rw [coilSumSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp

lemma coilSumSq_pos_iff {N Nc : ℕ} (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    0 < coilSumSq s n ↔ ∃ j : Fin Nc, s j n ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (coilSumSq_nonneg s n), ne_comm, ne_eq,
    coilSumSq_eq_zero_iff]
  push Not; rfl

/-- Sum-of-squares (SOS) reconstructed image from multi-coil $k$-space data. -/
noncomputable def sosImage {N Nc : ℕ} (y : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) : ℝ :=
  Real.sqrt (∑ j : Fin Nc, ‖(centeredIDFT2D N *ᵥ y j) n‖ ^ 2)

lemma sosImage_def {N Nc : ℕ} (y : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    sosImage y n = Real.sqrt (∑ j : Fin Nc, ‖(centeredIDFT2D N *ᵥ y j) n‖ ^ 2) := by rfl

lemma sosImage_nonneg {N Nc : ℕ} (y : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    0 ≤ sosImage y n := Real.sqrt_nonneg _

/-- Under $y^{(j)} = \mathcal{F}(m \circ s^{(j)})$, the SOS image at pixel $n$ equals
$|m_n| (\sum_j |s_n^{(j)}|^2)^{1/2}$. -/
theorem sosImage_kSpaceData {N Nc : ℕ} [NeZero N] (m : Grid2D N → ℂ)
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    sosImage (fun j ↦ kSpaceData m (s j)) n = ‖m n‖ * Real.sqrt (coilSumSq s n) := by
  rw [sosImage_def]
  have hsum : (∑ j : Fin Nc, ‖(centeredIDFT2D N *ᵥ kSpaceData m (s j)) n‖ ^ 2) =
      ‖m n‖ ^ 2 * coilSumSq s n := by
    simp only [centeredIDFT2D_kSpaceData, Pi.mul_apply, norm_mul, mul_pow,
      ← Finset.mul_sum, coilSumSq_def]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Generalized ambiguity factor $\gamma_n = \mathrm{sign}(m_n) (\sum_j |s_n^{(j)}|^2)^{-1/2}$
realizing the SOS condition. -/
noncomputable def sosGamma {N Nc : ℕ} (m : Grid2D N → ℂ)
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) : ℂ :=
  if 0 < coilSumSq s n then complexSign (m n) * ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹) else 0

lemma sosGamma_def {N Nc : ℕ} (m : Grid2D N → ℂ) (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    sosGamma m s n =
      if 0 < coilSumSq s n then complexSign (m n) * ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹) else 0 := by
  rfl

@[simp, grind =] lemma sosGamma_of_pos {N Nc : ℕ} (m : Grid2D N → ℂ) {s : Fin Nc → Grid2D N → ℂ}
    {n : Grid2D N} (h : 0 < coilSumSq s n) :
    sosGamma m s n = complexSign (m n) * ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹) := by
  simp [sosGamma, h]

@[simp, grind =] lemma sosGamma_of_not_pos {N Nc : ℕ} (m : Grid2D N → ℂ)
    {s : Fin Nc → Grid2D N → ℂ} {n : Grid2D N} (h : ¬ 0 < coilSumSq s n) :
    sosGamma m s n = 0 := by simp [sosGamma, h]

@[simp] lemma sosGamma_ne_zero_iff {N Nc : ℕ} {m : Grid2D N → ℂ}
    {s : Fin Nc → Grid2D N → ℂ} {n : Grid2D N} :
    sosGamma m s n ≠ 0 ↔ 0 < coilSumSq s n ∧ m n ≠ 0 := by
  by_cases h : 0 < coilSumSq s n
  · have hsqrt : (Real.sqrt (coilSumSq s n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
    simp [h, hsqrt]
  · simp [h]

/-- Sum of squared magnitudes of SOS-rescaled sensitivities
$\tilde{s}_n^{(j)} = \gamma_n s_n^{(j)}$. -/
theorem sum_norm_sq_sosGamma_mul {N Nc : ℕ} (m : Grid2D N → ℂ)
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    (∑ j : Fin Nc, ‖sosGamma m s n * s j n‖ ^ 2) = if sosGamma m s n ≠ 0 then 1 else 0 := by
  by_cases hγ : sosGamma m s n = 0
  · simp [hγ]
  · simp only [ne_eq, hγ, not_false_eq_true, ↓reduceIte]
    obtain ⟨hpos, hm⟩ := sosGamma_ne_zero_iff.mp hγ
    have hsqrt_pos : 0 < Real.sqrt (coilSumSq s n) := Real.sqrt_pos.mpr hpos
    have hnorm_γ : ‖sosGamma m s n‖ ^ 2 = (coilSumSq s n)⁻¹ := by
      rw [sosGamma_of_pos m hpos, norm_mul, norm_complexSign_of_ne_zero hm, one_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos, inv_pow,
        Real.sq_sqrt hpos.le]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← coilSumSq_def, hnorm_γ,
      inv_mul_cancel₀ hpos.ne']

/-- Relation between `sosImage y` and $\tilde{m}_n = m_n / \gamma_n$ under
$y^{(j)} = \mathcal{F}(m \circ s^{(j)})$. -/
theorem sosImage_eq_of_sosGamma {N Nc : ℕ} [NeZero N] (m : Grid2D N → ℂ)
    (s : Fin Nc → Grid2D N → ℂ) {y : Fin Nc → Grid2D N → ℂ}
    (hy : ∀ j, y j = kSpaceData m (s j)) (n : Grid2D N) :
    (sosImage y n : ℂ) = if sosGamma m s n = 0 then 0 else m n / sosGamma m s n := by
  rw [funext hy, sosImage_kSpaceData]
  by_cases hγ : sosGamma m s n = 0
  · simp only [hγ, ↓reduceIte]
    have hcases : coilSumSq s n = 0 ∨ m n = 0 := by
      by_contra! hnot
      exact (sosGamma_ne_zero_iff.mpr
        ⟨lt_of_le_of_ne (coilSumSq_nonneg s n) hnot.1.symm, hnot.2⟩) hγ
    rcases hcases with h0 | hm0
    · simp [h0]
    · simp [hm0]
  · simp only [hγ, ↓reduceIte]
    obtain ⟨hpos, hm⟩ := sosGamma_ne_zero_iff.mp hγ
    have hcs : complexSign (m n) ≠ 0 := complexSign_eq_zero_iff.not.mpr hm
    have hsqrt : (Real.sqrt (coilSumSq s n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    rw [sosGamma_of_pos m hpos]
    refine (eq_div_iff (mul_ne_zero hcs (inv_ne_zero hsqrt))).mpr ?_
    push_cast
    calc ((‖m n‖ : ℂ) * (Real.sqrt (coilSumSq s n) : ℂ)) *
          (complexSign (m n) * (Real.sqrt (coilSumSq s n) : ℂ)⁻¹)
      _ = (complexSign (m n) * (‖m n‖ : ℂ)) *
          ((Real.sqrt (coilSumSq s n) : ℂ) * (Real.sqrt (coilSumSq s n) : ℂ)⁻¹) := by ring
      _ = m n := by rw [complexSign_mul_norm, mul_inv_cancel₀ hsqrt, mul_one]

/-- Under $y^{(j)} = \mathcal{F}(m \circ s^{(j)})$, `sosImage y` and $\gamma_n s_n^{(j)}$ satisfy
the generalized $k$-space model. -/
theorem kSpaceData_sosImage_sosGamma {N Nc : ℕ} [NeZero N] (m : Grid2D N → ℂ)
    (s : Fin Nc → Grid2D N → ℂ) {y : Fin Nc → Grid2D N → ℂ}
    (hy : ∀ j, y j = kSpaceData m (s j)) (j : Fin Nc) :
    kSpaceData (fun n ↦ (sosImage y n : ℂ)) (fun n ↦ sosGamma m s n * s j n) = y j := by
  rw [hy j, kSpaceData_def, kSpaceData_def]; congr 1; funext n
  simp only [Pi.mul_apply, sosImage_eq_of_sosGamma m s hy n]
  by_cases hγ : sosGamma m s n = 0
  · simp only [hγ, ↓reduceIte, zero_mul]
    have hcases : coilSumSq s n = 0 ∨ m n = 0 := by
      by_contra! hnot
      exact (sosGamma_ne_zero_iff.mpr
        ⟨lt_of_le_of_ne (coilSumSq_nonneg s n) hnot.1.symm, hnot.2⟩) hγ
    rcases hcases with h0 | hm0
    · simp [(coilSumSq_eq_zero_iff s n).mp h0 j]
    · simp [hm0]
  · simp only [hγ, ↓reduceIte]; rw [← mul_assoc, div_mul_cancel₀ _ hγ]

/-- Threshold-normalized coil sensitivities $\tilde{s}_n^{(j)}$. -/
noncomputable def normCoilSensitivity {N Nc : ℕ} (ε : ℝ)
    (s : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) (n : Grid2D N) : ℂ :=
  if ε < coilSumSq s n then ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹) * s j n else 0

lemma normCoilSensitivity_def {N Nc : ℕ} (ε : ℝ)
    (s : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) (n : Grid2D N) :
    normCoilSensitivity ε s j n =
      if ε < coilSumSq s n then ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹) * s j n else 0 := by rfl

@[simp, grind =] lemma normCoilSensitivity_of_lt {N Nc : ℕ} {ε : ℝ} {s : Fin Nc → Grid2D N → ℂ}
    (j : Fin Nc) {n : Grid2D N} (h : ε < coilSumSq s n) :
    normCoilSensitivity ε s j n = ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹) * s j n := by
  simp [normCoilSensitivity, h]

@[simp, grind =] lemma normCoilSensitivity_of_le {N Nc : ℕ} {ε : ℝ} {s : Fin Nc → Grid2D N → ℂ}
    (j : Fin Nc) {n : Grid2D N} (h : coilSumSq s n ≤ ε) :
    normCoilSensitivity ε s j n = 0 := by simp [normCoilSensitivity, not_lt.mpr h]

/-- Above $\varepsilon \ge 0$, the normalized sensitivities satisfy
$\sum_j |\tilde{s}_n^{(j)}|^2 = 1$. -/
theorem coilSumSq_normCoilSensitivity_of_lt {N Nc : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {s : Fin Nc → Grid2D N → ℂ} {n : Grid2D N} (h : ε < coilSumSq s n) :
    coilSumSq (normCoilSensitivity ε s) n = 1 := by
  have hpos : 0 < coilSumSq s n := lt_of_le_of_lt hε h
  have hsqrt : 0 < Real.sqrt (coilSumSq s n) := Real.sqrt_pos.mpr hpos
  rw [coilSumSq_def]
  simp_rw [normCoilSensitivity_of_lt _ h, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hsqrt, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
    ← Finset.mul_sum, ← coilSumSq_def, inv_mul_cancel₀ hpos.ne']

/-- At or below $\varepsilon$, the normalized sensitivities have zero sum of squares. -/
theorem coilSumSq_normCoilSensitivity_of_le {N Nc : ℕ} {ε : ℝ}
    {s : Fin Nc → Grid2D N → ℂ} {n : Grid2D N} (h : coilSumSq s n ≤ ε) :
    coilSumSq (normCoilSensitivity ε s) n = 0 := by
  rw [coilSumSq_def]; simp [normCoilSensitivity_of_le _ h]

/-- For $\varepsilon \ge 0$, `coilSumSq (normCoilSensitivity ε s) n ≤ 1`. -/
theorem coilSumSq_normCoilSensitivity_le_one {N Nc : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    coilSumSq (normCoilSensitivity ε s) n ≤ 1 := by
  by_cases h : ε < coilSumSq s n
  · rw [coilSumSq_normCoilSensitivity_of_lt hε h]
  · rw [coilSumSq_normCoilSensitivity_of_le (le_of_not_gt h)]; exact zero_le_one

/-- Equivariance of `normCoilSensitivity` under unit-modulus global phase rescaling. -/
theorem normCoilSensitivity_smul_of_norm_eq_one {N Nc : ℕ} (ε : ℝ) {μ : ℂ} (hμ : ‖μ‖ = 1)
    (s : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) (n : Grid2D N) :
    normCoilSensitivity ε (fun l ↦ μ • s l) j n = μ * normCoilSensitivity ε s j n := by
  have hsum : coilSumSq (fun l ↦ μ • s l) n = coilSumSq s n := by simp [coilSumSq_def, hμ]
  rw [normCoilSensitivity_def, normCoilSensitivity_def, hsum]
  split_ifs with h
  · simp [Pi.smul_apply, smul_eq_mul]; ring
  · simp

end SumOfSquaresCondition

end Papers.arxiv_2403_12611
