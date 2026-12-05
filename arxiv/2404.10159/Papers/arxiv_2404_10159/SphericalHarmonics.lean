module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Gaunt
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spherical Harmonics, $P_N$ Basis, and Flux Matrices

Formalizes the real-valued $L^2(\mathbb{S}^2)$-orthonormal spherical harmonics, the
$(N + 1)^2$-dimensional $P_N$ angular basis and mode indexing, the permutation matrix
$\mathbf{P}$ and projection matrix $\mathbf{R}$, the directional flux matrices
$\mathbf{A}^{(i)}$, their block-tridiagonal structure via Gaunt coefficients, their spectral
absolute values $|\mathbf{A}^{(i)}|$, and the key $\mathbf{e}_0$ coercivity positivity
`(Pi.single 0 1) ⬝ᵥ |A^{(i)}| (Pi.single 0 1) > 0` for $N \ge 1$.

## Main declarations

* `E3`, `S2`, `sphereMeas`, `angularAvg`, `angularAvg_const`.
* `pnDim`, `modeEquiv`, `modeDeg`, `modeOrder`, `modeIndex`, `l1Idx`.
* `realHarmonic`, `realHarmonic_colatSpherePoint`, `integral_realHarmonic_mul`, `pnBasis`,
  `integral_pnBasis_mul`, `realHarmonic_zero_zero`, `realHarmonic_one_neg_one`,
  `realHarmonic_one_zero`, `realHarmonic_one_one`.
* `pnExpansion`, `integral_pnExpansion_sq`, `integral_pnExpansion`, `permMatP`,
  `integral_coord_mul_pnExpansion`, `fluxMat`, `isSymm_fluxMat`, `fluxMat_block_tridiag`,
  `fluxMat_zero_l1`, `fluxMat_l1_zero`, `absFluxMat`, `isSymm_absFluxMat`,
  `absFluxMat_posSemidef`, `norm_fluxMat_mul_e0_sq`, `dotProduct_absFluxMat_e0_pos`, `matR`.

## Source correspondence

Formalizes Section 2.4 (`sec:SH_PN`) and the Section 3.1 coordinate/flux identities (`def_P`,
`u2phi_J`, `A_sym`, `matrix_abs`) of `arXiv:2404.10159v1`.
-/

public section

noncomputable section

open MeasureTheory Metric PaperLib Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

/-! ### Section 1: Ambient Space, Unit Sphere Measure, and Angular Average -/

/-- Three-dimensional ambient Euclidean space $\mathbb{R}^3$. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev S2 := Metric.sphere (0 : E3) 1

/-- Standard surface measure $\mathrm{d}\boldsymbol{\omega}$ on $\mathbb{S}^2$ with total area
$4\pi$. -/
def sphereMeas : Measure S2 := (volume : Measure E3).toSphere

lemma sphereMeas_def : sphereMeas = (volume : Measure E3).toSphere := by rfl

/-- Total surface measure of $\mathbb{S}^2$ is $\mathrm{ofReal}(4\pi)$. -/
theorem sphereMeas_univ : sphereMeas Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sphereMeas_def, SphericalHarmonic.toSphere_volume_fin_three_univ]

/-- Total real surface area of $\mathbb{S}^2$ is $4\pi$. -/
theorem sphereMeas_univ_real : sphereMeas.real Set.univ = 4 * Real.pi := by
  rw [sphereMeas_def, SphericalHarmonic.toSphere_volume_fin_three_real_univ]

/-- Finiteness of `sphereMeas` on $\mathbb{S}^2$. -/
theorem isFiniteMeasure_sphereMeas : IsFiniteMeasure sphereMeas :=
  ⟨by rw [sphereMeas_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Every continuous real function on $\mathbb{S}^2$ is integrable with respect to
`sphereMeas`. -/
theorem integrable_of_continuous_sphereMeas {f : S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereMeas := by
  have := isFiniteMeasure_sphereMeas
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Angular average $\langle v \rangle = \frac{1}{4\pi} \int_{\mathbb{S}^2} v(\boldsymbol{\omega})\,
\mathrm{d}\boldsymbol{\omega}$. -/
def angularAvg (v : S2 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ ω : S2, v ω ∂sphereMeas

lemma angularAvg_def (v : S2 → ℝ) :
    angularAvg v = (4 * Real.pi)⁻¹ * ∫ ω : S2, v ω ∂sphereMeas := by rfl

/-- The angular average of a constant function is that constant. -/
theorem angularAvg_const (c : ℝ) : angularAvg (fun _ ↦ c) = c := by
  rw [angularAvg_def, MeasureTheory.integral_const, smul_eq_mul, sphereMeas_univ_real]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-! ### Section 2: $(N + 1)^2$ Mode Indexing and Real Spherical Harmonics -/

/-- Total dimension $L = (N + 1)^2$ of the $P_N$ angular space $\mathbb{P}_N$. -/
def pnDim (N : ℕ) : ℕ := (N + 1) ^ 2

lemma pnDim_def (N : ℕ) : pnDim N = (N + 1) ^ 2 := by rfl

/-- `pnDim N` is strictly positive for every $N \in \mathbb{N}$. -/
theorem pnDim_pos (N : ℕ) : 0 < pnDim N := by
  rw [pnDim_def]
  positivity

instance instNeZeroPnDim (N : ℕ) : NeZero (pnDim N) :=
  ⟨(pnDim_pos N).ne'⟩

/-- For $N \ge 1$, the $P_N$ dimension is at least $4$. -/
theorem four_le_pnDim {N : ℕ} (hN : 1 ≤ N) : 4 ≤ pnDim N := by
  rw [pnDim_def]
  nlinarith

/-- Sum identity $\sum_{\ell=0}^N (2\ell + 1) = \mathrm{pnDim}\ N$. -/
theorem pnDim_eq_sum (N : ℕ) :
    pnDim N = ∑ k ∈ Finset.range (N + 1), (2 * k + 1) := by
  rw [pnDim_def, SphericalHarmonic.sum_two_mul_add_one_eq_sq]

private lemma sum_two_mul_add_one_range (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, (2 * k + 1) = ℓ ^ 2 := by
  cases ℓ with
  | zero => simp
  | succ m => exact SphericalHarmonic.sum_two_mul_add_one_eq_sq m

/-- Lexicographic bijection between `{ p : ℕ × ℤ // p.1 ≤ N ∧ |p.2| ≤ p.1 }` and
`Fin (pnDim N)`, ordered by degree $\ell = 0, \dots, N$ and order $\kappa = -\ell, \dots, \ell$. -/
def modeEquiv (N : ℕ) : { p : ℕ × ℤ // p.1 ≤ N ∧ |p.2| ≤ (p.1 : ℤ) } ≃ Fin (pnDim N) where
  toFun p := ⟨p.1.1 ^ 2 + (p.1.2 + (p.1.1 : ℤ)).toNat, by
    have hℓ : p.1.1 ≤ N := p.2.1
    have hκ := abs_le.mp p.2.2
    have hto : (p.1.2 + (p.1.1 : ℤ)).toNat ≤ 2 * p.1.1 := by omega
    rw [pnDim_def]
    nlinarith⟩
  invFun a := ⟨(Nat.sqrt a.1, (a.1 : ℤ) - (Nat.sqrt a.1 : ℤ) ^ 2 - (Nat.sqrt a.1 : ℤ)), by
    set ℓ := Nat.sqrt a.1
    have hlo : ℓ ^ 2 ≤ a.1 := by simpa [ℓ, sq] using Nat.sqrt_le a.1
    have hhi : a.1 < (ℓ + 1) ^ 2 := by simpa [ℓ, sq] using Nat.lt_succ_sqrt a.1
    have ha : a.1 < (N + 1) ^ 2 := by simpa [pnDim_def] using a.2
    have hℓN : ℓ ≤ N := by nlinarith
    have hloZ : (ℓ : ℤ) ^ 2 ≤ (a.1 : ℤ) := by exact_mod_cast hlo
    have hhiZ : (a.1 : ℤ) < ((ℓ + 1 : ℤ) ^ 2) := by exact_mod_cast hhi
    refine ⟨hℓN, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩
  left_inv p := by
    rcases p with ⟨⟨ℓ, κ⟩, hℓ, hκ⟩
    have hκ' := abs_le.mp hκ
    have hto : (κ + (ℓ : ℤ)).toNat ≤ 2 * ℓ := by omega
    have hlo : ℓ ^ 2 ≤ ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat := Nat.le_add_right _ _
    have hhi : ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat < (ℓ + 1) ^ 2 := by nlinarith
    set ℓ' := Nat.sqrt (ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat)
    have hlo' : ℓ' ^ 2 ≤ ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat := by
      simpa [ℓ', sq] using Nat.sqrt_le _
    have hhi' : ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat < (ℓ' + 1) ^ 2 := by
      simpa [ℓ', sq] using Nat.lt_succ_sqrt _
    have hℓeq : ℓ' = ℓ := by nlinarith
    have hκ0 : 0 ≤ κ + (ℓ : ℤ) := by omega
    apply Subtype.ext
    ext <;> dsimp
    · exact hℓeq
    · have hsqrt : Nat.sqrt (ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat) = ℓ := hℓeq
      rw [hsqrt]
      have hcast : ((ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat : ℕ) : ℤ) = (ℓ : ℤ) ^ 2 + (κ + (ℓ : ℤ)) := by
        push_cast
        rw [Int.toNat_of_nonneg hκ0]
      omega
  right_inv a := by
    set ℓ := Nat.sqrt a.1
    have hlo : ℓ ^ 2 ≤ a.1 := by simpa [ℓ, sq] using Nat.sqrt_le a.1
    refine Fin.ext ?_
    dsimp
    have hsub : (a.1 : ℤ) - (ℓ : ℤ) ^ 2 - (ℓ : ℤ) + (ℓ : ℤ) = ((a.1 - ℓ ^ 2 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hlo]
      push_cast
      ring
    change ℓ ^ 2 + ((a.1 : ℤ) - (ℓ : ℤ) ^ 2 - (ℓ : ℤ) + (ℓ : ℤ)).toNat = a.1
    rw [hsub, Int.toNat_natCast, Nat.add_sub_of_le hlo]

/-- Explicit lexicographic index formula in `Fin (pnDim N)` using
$\sum_{k < \ell} (2k + 1) = \ell^2$. -/
theorem modeEquiv_apply_val (N : ℕ)
    (p : { p : ℕ × ℤ // p.1 ≤ N ∧ |p.2| ≤ (p.1 : ℤ) }) :
    (modeEquiv N p).1 =
      (∑ k ∈ Finset.range p.1.1, (2 * k + 1)) + (p.1.2 + (p.1.1 : ℤ)).toNat := by
  rw [sum_two_mul_add_one_range]
  rfl

/-- Degree $\ell \in \{0, \dots, N\}$ of a $P_N$ mode index `a : Fin (pnDim N)`. -/
def modeDeg {N : ℕ} (a : Fin (pnDim N)) : ℕ := ((modeEquiv N).symm a).1.1

lemma modeDeg_def {N : ℕ} (a : Fin (pnDim N)) :
    modeDeg a = ((modeEquiv N).symm a).1.1 := by rfl

/-- Order $\kappa \in \{-\ell, \dots, \ell\}$ of a $P_N$ mode index `a : Fin (pnDim N)`. -/
def modeOrder {N : ℕ} (a : Fin (pnDim N)) : ℤ := ((modeEquiv N).symm a).1.2

lemma modeOrder_def {N : ℕ} (a : Fin (pnDim N)) :
    modeOrder a = ((modeEquiv N).symm a).1.2 := by rfl

/-- Canonical flat mode index corresponding to degree $\ell \le N$ and order $|\kappa| \le \ell$. -/
def modeIndex (N : ℕ) (ℓ : ℕ) (κ : ℤ) (hℓ : ℓ ≤ N) (hκ : |κ| ≤ (ℓ : ℤ)) :
    Fin (pnDim N) :=
  modeEquiv N ⟨(ℓ, κ), hℓ, hκ⟩

lemma modeIndex_def (N : ℕ) (ℓ : ℕ) (κ : ℤ) (hℓ : ℓ ≤ N) (hκ : |κ| ≤ (ℓ : ℤ)) :
    modeIndex N ℓ κ hℓ hκ = modeEquiv N ⟨(ℓ, κ), hℓ, hκ⟩ := by rfl

theorem modeDeg_le {N : ℕ} (a : Fin (pnDim N)) : modeDeg a ≤ N :=
  ((modeEquiv N).symm a).2.1

theorem abs_modeOrder_le {N : ℕ} (a : Fin (pnDim N)) :
    |modeOrder a| ≤ (modeDeg a : ℤ) :=
  ((modeEquiv N).symm a).2.2

@[simp]
theorem modeDeg_modeIndex (N : ℕ) (ℓ : ℕ) (κ : ℤ) (hℓ : ℓ ≤ N) (hκ : |κ| ≤ (ℓ : ℤ)) :
    modeDeg (modeIndex N ℓ κ hℓ hκ) = ℓ := by
  simp [modeDeg_def, modeIndex_def]

@[simp]
theorem modeOrder_modeIndex (N : ℕ) (ℓ : ℕ) (κ : ℤ) (hℓ : ℓ ≤ N) (hκ : |κ| ≤ (ℓ : ℤ)) :
    modeOrder (modeIndex N ℓ κ hℓ hκ) = κ := by
  simp [modeOrder_def, modeIndex_def]

@[simp]
theorem modeIndex_modeDeg_modeOrder {N : ℕ} (a : Fin (pnDim N)) :
    modeIndex N (modeDeg a) (modeOrder a) (modeDeg_le a) (abs_modeOrder_le a) = a := by
  simp [modeIndex_def, modeDeg_def, modeOrder_def]

theorem modeDeg_eq_and_modeOrder_eq_iff {N : ℕ} (a b : Fin (pnDim N)) :
    modeDeg a = modeDeg b ∧ modeOrder a = modeOrder b ↔ a = b := by
  constructor
  · intro ⟨hd, ho⟩
    rw [← modeIndex_modeDeg_modeOrder a, ← modeIndex_modeDeg_modeOrder b]
    congr 1
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem modeIndex_val {N : ℕ} (ℓ : ℕ) (κ : ℤ) (hℓ : ℓ ≤ N) (hκ : |κ| ≤ (ℓ : ℤ)) :
    (modeIndex N ℓ κ hℓ hκ).1 = ℓ ^ 2 + (κ + (ℓ : ℤ)).toNat := by rfl

@[simp]
theorem modeIndex_zero_zero (N : ℕ) :
    modeIndex N 0 0 (Nat.zero_le N) (by simp) = 0 := by
  ext
  simp [modeIndex_val]

@[simp]
theorem modeDeg_zero (N : ℕ) : modeDeg (0 : Fin (pnDim N)) = 0 := by
  rw [← modeIndex_zero_zero N, modeDeg_modeIndex]

@[simp]
theorem modeOrder_zero (N : ℕ) : modeOrder (0 : Fin (pnDim N)) = 0 := by
  rw [← modeIndex_zero_zero N, modeOrder_modeIndex]

theorem modeDeg_eq_zero_iff {N : ℕ} (a : Fin (pnDim N)) : modeDeg a = 0 ↔ a = 0 := by
  constructor
  · intro ha
    have h0 := abs_modeOrder_le a
    rw [ha] at h0
    rcases abs_le.mp h0 with ⟨h1, h2⟩
    have ho : modeOrder a = 0 := by omega
    exact (modeDeg_eq_and_modeOrder_eq_iff a 0).mp ⟨ha, by simp [ho]⟩
  · intro ha
    rw [ha, modeDeg_zero N]

/-- Indices of the $\ell = 1$ block $\mathbf{m}_1 = [m_1^{-1}, m_1^0, m_1^1]^{\mathsf{T}}$ in
`Fin (pnDim N)` for $N \ge 1$. -/
def l1Idx (N : ℕ) (hN : 1 ≤ N) (m : Fin 3) : Fin (pnDim N) :=
  modeIndex N 1 ((m : ℤ) - 1) hN (by fin_cases m <;> decide)

lemma l1Idx_def (N : ℕ) (hN : 1 ≤ N) (m : Fin 3) :
    l1Idx N hN m = modeIndex N 1 ((m : ℤ) - 1) hN (by fin_cases m <;> decide) := by rfl

theorem l1Idx_val_zero {N : ℕ} (hN : 1 ≤ N) : (l1Idx N hN 0).1 = 1 := by
  simp [l1Idx_def, modeIndex_val]

theorem l1Idx_val_one {N : ℕ} (hN : 1 ≤ N) : (l1Idx N hN 1).1 = 2 := by
  simp [l1Idx_def, modeIndex_val]

theorem l1Idx_val_two {N : ℕ} (hN : 1 ≤ N) : (l1Idx N hN 2).1 = 3 := by
  simp [l1Idx_def, modeIndex_val]

theorem l1Idx_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (l1Idx N hN) := by
  intro m₁ m₂ hm
  have := congrArg modeOrder hm
  simp only [l1Idx_def, modeOrder_modeIndex] at this
  ext
  omega

theorem l1Idx_ne_zero {N : ℕ} (hN : 1 ≤ N) (m : Fin 3) : l1Idx N hN m ≠ 0 := by
  intro h
  have := congrArg modeDeg h
  simp [l1Idx_def] at this

@[simp]
theorem modeDeg_l1Idx {N : ℕ} (hN : 1 ≤ N) (m : Fin 3) :
    modeDeg (l1Idx N hN m) = 1 := by
  simp [l1Idx_def]

@[simp]
theorem modeOrder_l1Idx {N : ℕ} (hN : 1 ≤ N) (m : Fin 3) :
    modeOrder (l1Idx N hN m) = (m : ℤ) - 1 := by
  simp [l1Idx_def]

theorem eq_l1Idx_of_modeDeg_eq_one {N : ℕ} (hN : 1 ≤ N) {a : Fin (pnDim N)}
    (ha : modeDeg a = 1) : ∃ m : Fin 3, a = l1Idx N hN m := by
  have hord : |modeOrder a| ≤ 1 := by simpa [ha] using abs_modeOrder_le a
  rcases abs_le.mp hord with ⟨h1, h2⟩
  have h0 : 0 ≤ modeOrder a + 1 := by omega
  have hlt : (modeOrder a + 1).toNat < 3 := by omega
  refine ⟨⟨(modeOrder a + 1).toNat, hlt⟩, ?_⟩
  apply (modeDeg_eq_and_modeOrder_eq_iff a _).mp
  refine ⟨by simp [ha], ?_⟩
  simp only [modeOrder_l1Idx]
  rw [Int.toNat_of_nonneg h0]
  ring

/-- $L^2(\mathbb{S}^2)$-orthonormal real-valued spherical harmonic
$m_\ell^\kappa \in C(\mathbb{S}^2, \mathbb{R})$ constructed from
`SphericalHarmonic.sphereHarmonic3D`. -/
def realHarmonic (ℓ : ℕ) (κ : ℤ) : C(S2, ℝ) :=
  if κ < 0 then
    (Real.sqrt 2 * (-1 : ℝ) ^ κ) •
      ⟨fun ω ↦ (SphericalHarmonic.sphereHarmonic3D ℓ (-κ) ω).im,
        Complex.continuous_im.comp (SphericalHarmonic.sphereHarmonic3D ℓ (-κ)).continuous⟩
  else if κ = 0 then
    ⟨fun ω ↦ (SphericalHarmonic.sphereHarmonic3D ℓ 0 ω).re,
      Complex.continuous_re.comp (SphericalHarmonic.sphereHarmonic3D ℓ 0).continuous⟩
  else
    (Real.sqrt 2 * (-1 : ℝ) ^ κ) •
      ⟨fun ω ↦ (SphericalHarmonic.sphereHarmonic3D ℓ κ ω).re,
        Complex.continuous_re.comp (SphericalHarmonic.sphereHarmonic3D ℓ κ).continuous⟩

lemma realHarmonic_def (ℓ : ℕ) (κ : ℤ) :
    realHarmonic ℓ κ =
      if κ < 0 then
        (Real.sqrt 2 * (-1 : ℝ) ^ κ) •
          ⟨fun ω ↦ (SphericalHarmonic.sphereHarmonic3D ℓ (-κ) ω).im,
            Complex.continuous_im.comp (SphericalHarmonic.sphereHarmonic3D ℓ (-κ)).continuous⟩
      else if κ = 0 then
        ⟨fun ω ↦ (SphericalHarmonic.sphereHarmonic3D ℓ 0 ω).re,
          Complex.continuous_re.comp (SphericalHarmonic.sphereHarmonic3D ℓ 0).continuous⟩
      else
        (Real.sqrt 2 * (-1 : ℝ) ^ κ) •
          ⟨fun ω ↦ (SphericalHarmonic.sphereHarmonic3D ℓ κ ω).re,
            Complex.continuous_re.comp (SphericalHarmonic.sphereHarmonic3D ℓ κ).continuous⟩ := by
  rfl

/-- Compatibility of `realHarmonic` with `SphericalHarmonic.realTesseralHarmonic` in
colatitude $\theta \in [0, \pi]$ and azimuth $\varphi$. -/
theorem realHarmonic_colatSpherePoint (ℓ : ℕ) (κ : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    realHarmonic ℓ κ (SphericalHarmonic.colatSpherePoint θ φ) =
      SphericalHarmonic.realTesseralHarmonic ℓ κ φ θ := by
  rw [realHarmonic_def, SphericalHarmonic.realTesseralHarmonic]
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · simp only [hκ, ↓reduceIte, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul,
      SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ (-κ) hθ φ,
      SphericalHarmonic.sphericalHarmonicIm_def]
  · simp only [lt_irrefl, ↓reduceIte, ContinuousMap.coe_mk,
      SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ 0 hθ φ,
      SphericalHarmonic.sphericalHarmonicRe_def]
  · simp only [not_lt.mpr hκ.le, hκ.ne', ↓reduceIte, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul,
      SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ κ hθ φ,
      SphericalHarmonic.sphericalHarmonicRe_def]

/-- Full $L^2(\mathbb{S}^2)$-orthonormality of `realHarmonic`. -/
theorem integral_realHarmonic_mul {ℓ₁ ℓ₂ : ℕ} {κ₁ κ₂ : ℤ}
    (hκ₁ : |κ₁| ≤ (ℓ₁ : ℤ)) (hκ₂ : |κ₂| ≤ (ℓ₂ : ℤ)) :
    ∫ ω : S2, realHarmonic ℓ₁ κ₁ ω * realHarmonic ℓ₂ κ₂ ω ∂sphereMeas =
      if (ℓ₁, κ₁) = (ℓ₂, κ₂) then 1 else 0 := by
  have hint : Integrable
      (fun ω : S2 ↦ realHarmonic ℓ₁ κ₁ ω * realHarmonic ℓ₂ κ₂ ω) sphereMeas :=
    integrable_of_continuous_sphereMeas
      ((realHarmonic ℓ₁ κ₁).continuous.mul (realHarmonic ℓ₂ κ₂).continuous)
  rw [sphereMeas_def, SphericalHarmonic.integral_unitSphere3D_real hint]
  have heq :
      (∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          realHarmonic ℓ₁ κ₁ (SphericalHarmonic.colatSpherePoint θ φ) *
            realHarmonic ℓ₂ κ₂ (SphericalHarmonic.colatSpherePoint θ φ)) * Real.sin θ) =
      SphericalHarmonic.sphericalInnerReal
        (SphericalHarmonic.realTesseralHarmonic ℓ₁ κ₁)
        (SphericalHarmonic.realTesseralHarmonic ℓ₂ κ₂) := by
    rw [SphericalHarmonic.sphericalInnerReal_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    exact intervalIntegral.integral_congr fun φ _ ↦ by
      rw [realHarmonic_colatSpherePoint ℓ₁ κ₁ hθ φ,
        realHarmonic_colatSpherePoint ℓ₂ κ₂ hθ φ]
  rw [heq, SphericalHarmonic.sphericalInnerReal_realTesseralHarmonic hκ₁ hκ₂]

/-- Real spherical harmonic $P_N$ basis function indexed by `a : Fin (pnDim N)`. -/
def pnBasis (N : ℕ) (a : Fin (pnDim N)) : C(S2, ℝ) :=
  realHarmonic (modeDeg a) (modeOrder a)

lemma pnBasis_def (N : ℕ) (a : Fin (pnDim N)) :
    pnBasis N a = realHarmonic (modeDeg a) (modeOrder a) := by rfl

@[simp]
theorem pnBasis_apply (N : ℕ) (a : Fin (pnDim N)) (ω : S2) :
    pnBasis N a ω = realHarmonic (modeDeg a) (modeOrder a) ω := by rfl

/-- Exact orthonormality $\int_{\mathbb{S}^2} m_a m_b\,\mathrm{d}\boldsymbol{\omega} =
\delta_{ab}$ of the $P_N$ basis. -/
theorem integral_pnBasis_mul (N : ℕ) (a b : Fin (pnDim N)) :
    ∫ ω : S2, pnBasis N a ω * pnBasis N b ω ∂sphereMeas = if a = b then 1 else 0 := by
  simp only [pnBasis_apply]
  rw [integral_realHarmonic_mul (abs_modeOrder_le a) (abs_modeOrder_le b)]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (modeDeg a, modeOrder a) ≠ (modeDeg b, modeOrder b) := by
      intro h
      exact hab ((modeDeg_eq_and_modeOrder_eq_iff a b).mp (Prod.ext_iff.mp h))
    simp [hab, hne]

private lemma sqrt_two_mul_sqrt_three_div_eight_pi :
    Real.sqrt 2 * Real.sqrt (3 / (8 * Real.pi)) = Real.sqrt (3 / (4 * Real.pi)) := by
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Explicit constant formula $m_0^0(\boldsymbol{\omega}) = 1 / \sqrt{4\pi}$. -/
theorem realHarmonic_zero_zero (ω : S2) :
    realHarmonic 0 0 ω = 1 / Real.sqrt (4 * Real.pi) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  rw [realHarmonic_colatSpherePoint 0 0 hθ φ, SphericalHarmonic.realTesseralHarmonic_zero_right,
    SphericalHarmonic.sphericalHarmonicRe_zero_right]
  simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_zero, Polynomial.eval_one,
    mul_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

/-- Explicit Cartesian formula $m_1^{-1}(\boldsymbol{\omega}) = \sqrt{3 / (4\pi)}\,\omega_1$. -/
theorem realHarmonic_one_neg_one (ω : S2) :
    realHarmonic 1 (-1) ω = Real.sqrt (3 / (4 * Real.pi)) * (ω : E3) 1 := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  rw [realHarmonic_colatSpherePoint 1 (-1) hθ φ,
    SphericalHarmonic.realTesseralHarmonic_of_neg 1 (by norm_num),
    show -(-1 : ℤ) = 1 by norm_num, show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num,
    ← SphericalHarmonic.realBasisN2_one, SphericalHarmonic.realBasisN2_one_apply φ hθ,
    SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_one, one_mul]
  linear_combination Real.sin θ * Real.sin φ * sqrt_two_mul_sqrt_three_div_eight_pi

/-- Explicit Cartesian formula $m_1^0(\boldsymbol{\omega}) = \sqrt{3 / (4\pi)}\,\omega_2$. -/
theorem realHarmonic_one_zero (ω : S2) :
    realHarmonic 1 0 ω = Real.sqrt (3 / (4 * Real.pi)) * (ω : E3) 2 := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  rw [realHarmonic_colatSpherePoint 1 0 hθ φ, SphericalHarmonic.realTesseralHarmonic_zero_right,
    ← SphericalHarmonic.realBasisN2_two, SphericalHarmonic.realBasisN2_two_apply φ θ,
    SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two, one_mul]

/-- Explicit Cartesian formula $m_1^1(\boldsymbol{\omega}) = \sqrt{3 / (4\pi)}\,\omega_0$. -/
theorem realHarmonic_one_one (ω : S2) :
    realHarmonic 1 1 ω = Real.sqrt (3 / (4 * Real.pi)) * (ω : E3) 0 := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  rw [realHarmonic_colatSpherePoint 1 1 hθ φ,
    SphericalHarmonic.realTesseralHarmonic_of_pos 1 (by norm_num),
    show (-1 : ℝ) ^ (1 : ℤ) = -1 by norm_num,
    ← SphericalHarmonic.realBasisN2_three, SphericalHarmonic.realBasisN2_three_apply φ hθ,
    SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_zero, one_mul]
  linear_combination Real.sin θ * Real.cos φ * sqrt_two_mul_sqrt_three_div_eight_pi

/-! ### Section 3: $P_N$ Expansion, Permutation $\mathbf{P}$, $\mathbf{R}$, and Flux Matrices -/

/-- $P_N$ angular expansion $u_{\mathrm{PN}}(\boldsymbol{\omega}) =
\sum_a u_a m_a(\boldsymbol{\omega})$. -/
def pnExpansion (N : ℕ) (u : Fin (pnDim N) → ℝ) (ω : S2) : ℝ :=
  ∑ a, u a * pnBasis N a ω

lemma pnExpansion_def (N : ℕ) (u : Fin (pnDim N) → ℝ) :
    pnExpansion N u = fun ω ↦ ∑ a, u a * pnBasis N a ω := by rfl

@[simp]
theorem pnExpansion_apply (N : ℕ) (u : Fin (pnDim N) → ℝ) (ω : S2) :
    pnExpansion N u ω = ∑ a, u a * pnBasis N a ω := by rfl

theorem continuous_pnExpansion (N : ℕ) (u : Fin (pnDim N) → ℝ) :
    Continuous (pnExpansion N u) := by
  rw [pnExpansion_def]
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (pnBasis N a).continuous

theorem integrable_pnExpansion (N : ℕ) (u : Fin (pnDim N) → ℝ) :
    Integrable (pnExpansion N u) sphereMeas :=
  integrable_of_continuous_sphereMeas (continuous_pnExpansion N u)

/-- Orthonormal inner product of two $P_N$ expansions on $\mathbb{S}^2$. -/
theorem integral_pnExpansion_mul (N : ℕ) (u v : Fin (pnDim N) → ℝ) :
    ∫ ω : S2, pnExpansion N u ω * pnExpansion N v ω ∂sphereMeas = u ⬝ᵥ v := by
  have hint (a b : Fin (pnDim N)) :
      Integrable (fun ω : S2 ↦ (u a * v b) * (pnBasis N a ω * pnBasis N b ω)) sphereMeas :=
    integrable_of_continuous_sphereMeas
      (continuous_const.mul ((pnBasis N a).continuous.mul (pnBasis N b).continuous))
  have hrew (ω : S2) :
      pnExpansion N u ω * pnExpansion N v ω =
        ∑ a, ∑ b, (u a * v b) * (pnBasis N a ω * pnBasis N b ω) := by
    rw [pnExpansion_apply, pnExpansion_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ hint a b]
  simp_rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ hint _ b,
    MeasureTheory.integral_const_mul, integral_pnBasis_mul]
  simp [dotProduct]

/-- Parseval identity $\int_{\mathbb{S}^2} u_{\mathrm{PN}}(\boldsymbol{\omega})^2\,
\mathrm{d}\boldsymbol{\omega} = \sum_a u_a^2$. -/
theorem integral_pnExpansion_sq (N : ℕ) (u : Fin (pnDim N) → ℝ) :
    ∫ ω : S2, (pnExpansion N u ω) ^ 2 ∂sphereMeas = ∑ a, u a ^ 2 := by
  simp_rw [sq]
  rw [integral_pnExpansion_mul]
  simp [dotProduct]

/-- Zeroth moment identity $\int_{\mathbb{S}^2} u_{\mathrm{PN}}(\boldsymbol{\omega})\,
\mathrm{d}\boldsymbol{\omega} = \sqrt{4\pi}\, u_0$. -/
theorem integral_pnExpansion (N : ℕ) (u : Fin (pnDim N) → ℝ) :
    ∫ ω : S2, pnExpansion N u ω ∂sphereMeas = Real.sqrt (4 * Real.pi) * u 0 := by
  have h1 (ω : S2) : pnBasis N 0 ω = 1 / Real.sqrt (4 * Real.pi) := by
    rw [pnBasis_apply, modeDeg_zero, modeOrder_zero, realHarmonic_zero_zero]
  have hrew (ω : S2) :
      pnExpansion N u ω =
        Real.sqrt (4 * Real.pi) *
          (pnExpansion N (Pi.single 0 (1 : ℝ)) ω * pnExpansion N u ω) := by
    simp only [pnExpansion_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h1]
    have hsq : Real.sqrt (4 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hrew),
    MeasureTheory.integral_const_mul, integral_pnExpansion_mul]
  simp [dotProduct, Pi.single_apply]

/-- Scalar flux formula $\langle u_{\mathrm{PN}} \rangle = u_0 / \sqrt{4\pi}$. -/
theorem angularAvg_pnExpansion (N : ℕ) (u : Fin (pnDim N) → ℝ) :
    angularAvg (pnExpansion N u) = u 0 / Real.sqrt (4 * Real.pi) := by
  rw [angularAvg_def, integral_pnExpansion]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi) = 4 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (4 * Real.pi)⁻¹ * (Real.sqrt (4 * Real.pi) * u 0)
      = (Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ *
          (Real.sqrt (4 * Real.pi) * u 0) := by rw [hsq]
    _ = u 0 / Real.sqrt (4 * Real.pi) := by field_simp [hne]

/-- Permutation matrix $\mathbf{P}$ aligning the indexing of $\boldsymbol{\omega}$ and
$\mathbf{m}_1$. -/
def permMatP : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

lemma permMatP_def : permMatP = ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by rfl

private lemma permMatP_apply (i j : Fin 3) :
    permMatP i j = (![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Orthogonality $\mathbf{P}^{\mathsf{T}} \mathbf{P} = \mathbf{I}_3$. -/
theorem permMatP_transpose_mul_self : permMatPᵀ * permMatP = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, permMatP_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Orthogonality $\mathbf{P} \mathbf{P}^{\mathsf{T}} = \mathbf{I}_3$. -/
theorem permMatP_mul_transpose : permMatP * permMatPᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, permMatP_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Action of $\mathbf{P}$ on coordinate vectors: $\mathbf{P}[v_0, v_1, v_2]^{\mathsf{T}} =
[v_2, v_0, v_1]^{\mathsf{T}}$. -/
theorem permMatP_mulVec_coord (v : Fin 3 → ℝ) : permMatP *ᵥ v = ![v 2, v 0, v 1] := by
  ext i
  rw [Matrix.mulVec, dotProduct, permMatP_def, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- Action of $\mathbf{P}^{\mathsf{T}}$ on coordinate vectors:
$\mathbf{P}^{\mathsf{T}}[v_0, v_1, v_2]^{\mathsf{T}} = [v_1, v_2, v_0]^{\mathsf{T}}$. -/
theorem permMatP_transpose_mulVec_coord (v : Fin 3 → ℝ) :
    permMatPᵀ *ᵥ v = ![v 1, v 2, v 0] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, permMatP_apply]
  fin_cases i <;> simp

/-- Exact representation of coordinate directions $\omega_i$ in terms of $\mathbf{P}$ and the
$\ell = 1$ basis modes. -/
theorem coord_eq_sqrt_mul_sum_permMatP {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) (ω : S2) :
    (ω : E3) i =
      Real.sqrt (4 * Real.pi / 3) * ∑ m : Fin 3, permMatP i m * pnBasis N (l1Idx N hN m) ω := by
  have hconst : Real.sqrt (4 * Real.pi / 3) * Real.sqrt (3 / (4 * Real.pi)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show 4 * Real.pi / 3 * (3 / (4 * Real.pi)) = 1 by field_simp [hpi], Real.sqrt_one]
  rw [Fin.sum_univ_three, permMatP_def]
  fin_cases i
  · change (ω : E3) 0 = Real.sqrt (4 * Real.pi / 3) *
      (0 * pnBasis N (l1Idx N hN 0) ω + 0 * pnBasis N (l1Idx N hN 1) ω +
        1 * pnBasis N (l1Idx N hN 2) ω)
    rw [zero_mul, zero_mul, zero_add, zero_add, one_mul, pnBasis_apply, modeDeg_l1Idx,
      modeOrder_l1Idx, show ((2 : Fin 3) : ℤ) - 1 = 1 by decide, realHarmonic_one_one ω,
      ← mul_assoc, hconst, one_mul]
  · change (ω : E3) 1 = Real.sqrt (4 * Real.pi / 3) *
      (1 * pnBasis N (l1Idx N hN 0) ω + 0 * pnBasis N (l1Idx N hN 1) ω +
        0 * pnBasis N (l1Idx N hN 2) ω)
    rw [zero_mul, zero_mul, add_zero, add_zero, one_mul, pnBasis_apply, modeDeg_l1Idx,
      modeOrder_l1Idx, show ((0 : Fin 3) : ℤ) - 1 = -1 by decide, realHarmonic_one_neg_one ω,
      ← mul_assoc, hconst, one_mul]
  · change (ω : E3) 2 = Real.sqrt (4 * Real.pi / 3) *
      (0 * pnBasis N (l1Idx N hN 0) ω + 1 * pnBasis N (l1Idx N hN 1) ω +
        0 * pnBasis N (l1Idx N hN 2) ω)
    rw [zero_mul, zero_mul, zero_add, add_zero, one_mul, pnBasis_apply, modeDeg_l1Idx,
      modeOrder_l1Idx, show ((1 : Fin 3) : ℤ) - 1 = 0 by decide, realHarmonic_one_zero ω,
      ← mul_assoc, hconst, one_mul]

/-- First-moment vector identity $\int_{\mathbb{S}^2} \boldsymbol{\omega}\, u_{\mathrm{PN}}\,
\mathrm{d}\boldsymbol{\omega} = \sqrt{4\pi / 3}\, \mathbf{P}\mathbf{u}_1$. -/
theorem integral_coord_mul_pnExpansion {N : ℕ} (hN : 1 ≤ N) (u : Fin (pnDim N) → ℝ) :
    (fun i : Fin 3 ↦ ∫ ω : S2, (ω : E3) i * pnExpansion N u ω ∂sphereMeas) =
      Real.sqrt (4 * Real.pi / 3) • permMatP.mulVec (fun m : Fin 3 ↦ u (l1Idx N hN m)) := by
  ext i
  have hrew (ω : S2) :
      (ω : E3) i * pnExpansion N u ω =
        Real.sqrt (4 * Real.pi / 3) *
          ∑ m : Fin 3, permMatP i m * (pnBasis N (l1Idx N hN m) ω * pnExpansion N u ω) := by
    rw [coord_eq_sqrt_mul_sum_permMatP hN i ω]
    simp only [mul_assoc, Finset.sum_mul]
  have hint (m : Fin 3) :
      Integrable (fun ω : S2 ↦ permMatP i m * (pnBasis N (l1Idx N hN m) ω * pnExpansion N u ω))
        sphereMeas :=
    integrable_of_continuous_sphereMeas
      (continuous_const.mul ((pnBasis N (l1Idx N hN m)).continuous.mul
        (continuous_pnExpansion N u)))
  have hbasis (m : Fin 3) :
      ∫ ω : S2, pnBasis N (l1Idx N hN m) ω * pnExpansion N u ω ∂sphereMeas =
        u (l1Idx N hN m) := by
    have heq (ω : S2) :
        pnBasis N (l1Idx N hN m) ω = pnExpansion N (Pi.single (l1Idx N hN m) (1 : ℝ)) ω := by
      simp [pnExpansion_apply, Pi.single_apply]
    simp_rw [heq]
    rw [integral_pnExpansion_mul]
    simp [dotProduct, Pi.single_apply]
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun m _ ↦ hint m]
  simp_rw [MeasureTheory.integral_const_mul, hbasis]
  rfl

/-- Directional flux matrix $\mathbf{A}^{(i)}_{ab} = \int_{\mathbb{S}^2} \omega_i\,
m_a(\boldsymbol{\omega})\, m_b(\boldsymbol{\omega})\,\mathrm{d}\boldsymbol{\omega}$. -/
def fluxMat (N : ℕ) (i : Fin 3) : Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ :=
  Matrix.of fun a b ↦ ∫ ω : S2, (ω : E3) i * pnBasis N a ω * pnBasis N b ω ∂sphereMeas

lemma fluxMat_def (N : ℕ) (i : Fin 3) :
    fluxMat N i =
      Matrix.of fun a b ↦ ∫ ω : S2, (ω : E3) i * pnBasis N a ω * pnBasis N b ω ∂sphereMeas := by
  rfl

@[simp]
theorem fluxMat_apply (N : ℕ) (i : Fin 3) (a b : Fin (pnDim N)) :
    fluxMat N i a b =
      ∫ ω : S2, (ω : E3) i * pnBasis N a ω * pnBasis N b ω ∂sphereMeas := by rfl

/-- Every flux matrix $\mathbf{A}^{(i)}$ is real symmetric. -/
theorem isSymm_fluxMat (N : ℕ) (i : Fin 3) : (fluxMat N i).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, fluxMat_apply]
  congr 1
  ext ω
  ring

/-- Every flux matrix $\mathbf{A}^{(i)}$ is Hermitian. -/
theorem isHermitian_fluxMat (N : ℕ) (i : Fin 3) : (fluxMat N i).IsHermitian :=
  isSymm_fluxMat N i

private lemma neg_one_zpow_neg (κ : ℤ) : (-1 : ℂ) ^ (-κ) = (-1 : ℂ) ^ κ := by
  rw [zpow_neg]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
  norm_num

private lemma realTesseralHarmonic_coe_eq_comb (ℓ : ℕ) (κ : ℤ) :
    ∃ c₁ c₂ : ℂ, ∀ φ θ : ℝ,
      (SphericalHarmonic.realTesseralHarmonic ℓ κ φ θ : ℂ) =
        c₁ * SphericalHarmonic.sphericalHarmonic ℓ κ φ θ +
          c₂ * SphericalHarmonic.sphericalHarmonic ℓ (-κ) φ θ := by
  have hstar (m : ℤ) (φ θ : ℝ) :
      star (SphericalHarmonic.sphericalHarmonic ℓ m φ θ) =
        (-1 : ℂ) ^ m * SphericalHarmonic.sphericalHarmonic ℓ (-m) φ θ := by
    have h := SphericalHarmonic.star_sphericalHarmonic_neg ℓ (-m) φ θ
    rw [neg_neg, neg_one_zpow_neg] at h
    exact h
  have hre (m : ℤ) (φ θ : ℝ) :
      ((SphericalHarmonic.sphericalHarmonic ℓ m φ θ).re : ℂ) =
        (1 / 2 : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ +
          ((1 / 2 : ℂ) * (-1 : ℂ) ^ m) * SphericalHarmonic.sphericalHarmonic ℓ (-m) φ θ := by
    have h := Complex.re_eq_add_conj (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)
    rw [starRingEnd_apply, hstar] at h
    linear_combination h
  have him (m : ℤ) (φ θ : ℝ) :
      ((SphericalHarmonic.sphericalHarmonic ℓ m φ θ).im : ℂ) =
        (1 / (2 * Complex.I)) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ +
          (-((-1 : ℂ) ^ m) / (2 * Complex.I)) *
            SphericalHarmonic.sphericalHarmonic ℓ (-m) φ θ := by
    have h := Complex.im_eq_sub_conj (SphericalHarmonic.sphericalHarmonic ℓ m φ θ)
    rw [starRingEnd_apply, hstar] at h
    rw [h]; ring
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · refine ⟨((Real.sqrt 2 * (-1 : ℝ) ^ κ : ℝ) : ℂ) * (-((-1 : ℂ) ^ (-κ)) / (2 * Complex.I)),
      ((Real.sqrt 2 * (-1 : ℝ) ^ κ : ℝ) : ℂ) * (1 / (2 * Complex.I)), fun φ θ ↦ ?_⟩
    rw [SphericalHarmonic.realTesseralHarmonic_of_neg ℓ hκ,
      SphericalHarmonic.sphericalHarmonicIm_def]
    push_cast
    rw [him (-κ) φ θ, neg_neg]
    ring
  · refine ⟨1, 0, fun φ θ ↦ ?_⟩
    rw [SphericalHarmonic.realTesseralHarmonic_zero_right,
      SphericalHarmonic.sphericalHarmonicRe_def]
    have h0 := hstar 0 φ θ
    simp only [zpow_zero, neg_zero, one_mul, ← starRingEnd_apply] at h0
    have him0 : (SphericalHarmonic.sphericalHarmonic ℓ 0 φ θ).im = 0 := by
      have him' := congrArg Complex.im h0
      simp only [Complex.conj_im] at him'
      linarith
    have hre_c := Complex.re_add_im (SphericalHarmonic.sphericalHarmonic ℓ 0 φ θ)
    rw [him0, Complex.ofReal_zero, zero_mul, add_zero] at hre_c
    simp only [one_mul, zero_mul, add_zero, hre_c]
  · refine ⟨((Real.sqrt 2 * (-1 : ℝ) ^ κ : ℝ) : ℂ) * (1 / 2 : ℂ),
      ((Real.sqrt 2 * (-1 : ℝ) ^ κ : ℝ) : ℂ) * ((1 / 2 : ℂ) * (-1 : ℂ) ^ κ), fun φ θ ↦ ?_⟩
    rw [SphericalHarmonic.realTesseralHarmonic_of_pos ℓ hκ,
      SphericalHarmonic.sphericalHarmonicRe_def]
    push_cast
    rw [hre κ φ θ]
    ring

private lemma realTesseralHarmonic_coe_eq_star_comb (ℓ : ℕ) (κ : ℤ) :
    ∃ d₁ d₂ : ℂ, ∀ φ θ : ℝ,
      (SphericalHarmonic.realTesseralHarmonic ℓ κ φ θ : ℂ) =
        d₁ * star (SphericalHarmonic.sphericalHarmonic ℓ κ φ θ) +
          d₂ * star (SphericalHarmonic.sphericalHarmonic ℓ (-κ) φ θ) := by
  obtain ⟨c₁, c₂, hc⟩ := realTesseralHarmonic_coe_eq_comb ℓ κ
  refine ⟨star c₁, star c₂, fun φ θ ↦ ?_⟩
  have hreal : star (SphericalHarmonic.realTesseralHarmonic ℓ κ φ θ : ℂ) =
      (SphericalHarmonic.realTesseralHarmonic ℓ κ φ θ : ℂ) := by
    simp
  rw [← hreal, hc φ θ, star_add, star_mul', star_mul']

private lemma complex_sphericalInner_gaunt_zero {ℓ₁ ℓ₂ : ℕ}
    (h : ℓ₁ + 1 ≠ ℓ₂ ∧ ℓ₂ + 1 ≠ ℓ₁) (m₁ m₂ m₃ : ℤ) :
    SphericalHarmonic.sphericalInner
      (fun φ θ ↦ SphericalHarmonic.sphericalHarmonic ℓ₁ m₁ φ θ *
        SphericalHarmonic.sphericalHarmonic ℓ₂ m₂ φ θ)
      (SphericalHarmonic.sphericalHarmonic 1 m₃) = 0 := by
  rw [SphericalHarmonic.sphericalInner_mul_sphericalHarmonic_eq_gauntCoeff]
  by_cases hΔ : SphericalHarmonic.IsTriangleTriple ℓ₁ ℓ₂ 1
  · rw [SphericalHarmonic.isTriangleTriple_iff_le_add] at hΔ
    have heq : ℓ₁ = ℓ₂ := by omega
    have hodd : Odd (ℓ₁ + ℓ₂ + 1) := ⟨ℓ₁, by omega⟩
    rw [SphericalHarmonic.gauntCoeff_eq_zero_of_odd hodd]
    simp
  · rw [SphericalHarmonic.gauntCoeff_eq_zero_of_not_isTriangleTriple hΔ]
    simp

private lemma sphericalInner_colat_eq_zero {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ + 1 ≠ ℓ₂ ∧ ℓ₂ + 1 ≠ ℓ₁)
    (m₁ m₂ m₃ : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphericalHarmonic.sphereHarmonic3D ℓ₁ m₁ (SphericalHarmonic.colatSpherePoint θ φ) *
          SphericalHarmonic.sphereHarmonic3D ℓ₂ m₂ (SphericalHarmonic.colatSpherePoint θ φ) *
          star (SphericalHarmonic.sphereHarmonic3D 1 m₃
            (SphericalHarmonic.colatSpherePoint θ φ))) *
        (Real.sin θ : ℂ) = 0 := by
  have heq :
      (∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          SphericalHarmonic.sphereHarmonic3D ℓ₁ m₁ (SphericalHarmonic.colatSpherePoint θ φ) *
            SphericalHarmonic.sphereHarmonic3D ℓ₂ m₂ (SphericalHarmonic.colatSpherePoint θ φ) *
            star (SphericalHarmonic.sphereHarmonic3D 1 m₃
              (SphericalHarmonic.colatSpherePoint θ φ))) *
          (Real.sin θ : ℂ)) =
      SphericalHarmonic.sphericalInner
        (fun φ θ ↦ SphericalHarmonic.sphericalHarmonic ℓ₁ m₁ φ θ *
          SphericalHarmonic.sphericalHarmonic ℓ₂ m₂ φ θ)
        (SphericalHarmonic.sphericalHarmonic 1 m₃) := by
    rw [SphericalHarmonic.sphericalInner_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    exact intervalIntegral.integral_congr fun φ _ ↦ by
      rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ₁ m₁ hθ φ,
        SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ₂ m₂ hθ φ,
        SphericalHarmonic.sphereHarmonic3D_colatSpherePoint 1 m₃ hθ φ]
  rw [heq, complex_sphericalInner_gaunt_zero h m₁ m₂ m₃]

private lemma continuous_colatSpherePoint :
    Continuous (fun p : ℝ × ℝ ↦ SphericalHarmonic.colatSpherePoint p.1 p.2) := by
  simp_rw [SphericalHarmonic.colatSpherePoint_def]
  exact SphericalHarmonic.continuous_sphereParamSphere.comp
    (continuous_snd.prodMk (continuous_const.sub continuous_fst))

private lemma integral_coord_mul_realHarmonic_mul_eq_zero {ℓ₁ ℓ₂ : ℕ}
    (h : ℓ₁ + 1 ≠ ℓ₂ ∧ ℓ₂ + 1 ≠ ℓ₁) (κ₁ κ₂ : ℤ) (i : Fin 3) :
    ∫ ω : S2, (ω : E3) i * realHarmonic ℓ₁ κ₁ ω * realHarmonic ℓ₂ κ₂ ω ∂sphereMeas = 0 := by
  have hcont_coord : Continuous (fun ω : S2 ↦ (ω : E3) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  have hint : Integrable
      (fun ω : S2 ↦ (ω : E3) i * realHarmonic ℓ₁ κ₁ ω * realHarmonic ℓ₂ κ₂ ω) sphereMeas :=
    integrable_of_continuous_sphereMeas
      ((hcont_coord.mul (realHarmonic ℓ₁ κ₁).continuous).mul (realHarmonic ℓ₂ κ₂).continuous)
  rw [sphereMeas_def, SphericalHarmonic.integral_unitSphere3D_real hint, ← Complex.ofReal_eq_zero,
    ← intervalIntegral.integral_ofReal]
  let κ₀ : ℤ := match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 0
  have hcoord_real (ω : S2) :
      (ω : E3) i = Real.sqrt (4 * Real.pi / 3) * realHarmonic 1 κ₀ ω := by
    have hconst : Real.sqrt (4 * Real.pi / 3) * Real.sqrt (3 / (4 * Real.pi)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [show 4 * Real.pi / 3 * (3 / (4 * Real.pi)) = 1 by field_simp [hpi], Real.sqrt_one]
    fin_cases i
    · change (ω : E3) 0 = Real.sqrt (4 * Real.pi / 3) * realHarmonic 1 1 ω
      rw [realHarmonic_one_one ω, ← mul_assoc, hconst, one_mul]
    · change (ω : E3) 1 = Real.sqrt (4 * Real.pi / 3) * realHarmonic 1 (-1) ω
      rw [realHarmonic_one_neg_one ω, ← mul_assoc, hconst, one_mul]
    · change (ω : E3) 2 = Real.sqrt (4 * Real.pi / 3) * realHarmonic 1 0 ω
      rw [realHarmonic_one_zero ω, ← mul_assoc, hconst, one_mul]
  obtain ⟨a₁, a₂, ha⟩ := realTesseralHarmonic_coe_eq_comb ℓ₁ κ₁
  obtain ⟨b₁, b₂, hb⟩ := realTesseralHarmonic_coe_eq_comb ℓ₂ κ₂
  obtain ⟨d₁, d₂, hd⟩ := realTesseralHarmonic_coe_eq_star_comb 1 κ₀
  let Y (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
    SphericalHarmonic.sphereHarmonic3D ℓ m (SphericalHarmonic.colatSpherePoint θ φ)
  have hYcont (ℓ : ℕ) (m : ℤ) (θ : ℝ) : Continuous (fun φ ↦ Y ℓ m θ φ) :=
    (SphericalHarmonic.sphereHarmonic3D ℓ m).continuous.comp
      (continuous_colatSpherePoint.comp (continuous_const.prodMk continuous_id))
  have hYint_theta (m₁ m₂ m₃ : ℤ) :
      IntervalIntegrable (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Y ℓ₁ m₁ θ φ * Y ℓ₂ m₂ θ φ * star (Y 1 m₃ θ φ)) * (Real.sin θ : ℂ))
        volume 0 Real.pi := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        Y ℓ₁ m₁ p.1 p.2 * Y ℓ₂ m₂ p.1 p.2 * star (Y 1 m₃ p.1 p.2)) :=
      (((SphericalHarmonic.sphereHarmonic3D ℓ₁ m₁).continuous.comp continuous_colatSpherePoint).mul
        ((SphericalHarmonic.sphereHarmonic3D ℓ₂ m₂).continuous.comp
          continuous_colatSpherePoint)).mul
        (((SphericalHarmonic.sphereHarmonic3D 1 m₃).continuous.comp
          continuous_colatSpherePoint).star)
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc1 0 (2 * Real.pi)).mul
        (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable
      0 Real.pi
  have hYint_phi (m₁ m₂ m₃ : ℤ) (θ : ℝ) :
      IntervalIntegrable (fun φ ↦ Y ℓ₁ m₁ θ φ * Y ℓ₂ m₂ θ φ * star (Y 1 m₃ θ φ))
        volume 0 (2 * Real.pi) :=
    (((hYcont ℓ₁ m₁ θ).mul (hYcont ℓ₂ m₂ θ)).mul (hYcont 1 m₃ θ).star).intervalIntegrable
      0 (2 * Real.pi)
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi,
        (((∫ φ in (0 : ℝ)..(2 * Real.pi),
          (SphericalHarmonic.colatSpherePoint θ φ : E3) i *
            realHarmonic ℓ₁ κ₁ (SphericalHarmonic.colatSpherePoint θ φ) *
            realHarmonic ℓ₂ κ₂ (SphericalHarmonic.colatSpherePoint θ φ)) * Real.sin θ : ℝ) : ℂ)) =
      (Real.sqrt (4 * Real.pi / 3) : ℂ) *
        (∫ θ in (0 : ℝ)..Real.pi,
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (a₁ * Y ℓ₁ κ₁ θ φ + a₂ * Y ℓ₁ (-κ₁) θ φ) *
              (b₁ * Y ℓ₂ κ₂ θ φ + b₂ * Y ℓ₂ (-κ₂) θ φ) *
              (d₁ * star (Y 1 κ₀ θ φ) + d₂ * star (Y 1 (-κ₀) θ φ))) *
            (Real.sin θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hinner :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (((SphericalHarmonic.colatSpherePoint θ φ : E3) i *
            realHarmonic ℓ₁ κ₁ (SphericalHarmonic.colatSpherePoint θ φ) *
            realHarmonic ℓ₂ κ₂ (SphericalHarmonic.colatSpherePoint θ φ) : ℝ) : ℂ)) =
        (Real.sqrt (4 * Real.pi / 3) : ℂ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (a₁ * Y ℓ₁ κ₁ θ φ + a₂ * Y ℓ₁ (-κ₁) θ φ) *
              (b₁ * Y ℓ₂ κ₂ θ φ + b₂ * Y ℓ₂ (-κ₂) θ φ) *
              (d₁ * star (Y 1 κ₀ θ φ) + d₂ * star (Y 1 (-κ₀) θ φ))) := by
      conv_rhs => rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [hcoord_real, realHarmonic_colatSpherePoint 1 κ₀ hθ φ,
        realHarmonic_colatSpherePoint ℓ₁ κ₁ hθ φ, realHarmonic_colatSpherePoint ℓ₂ κ₂ hθ φ]
      push_cast
      rw [ha φ θ, hb φ θ, hd φ θ]
      simp only [Y, SphericalHarmonic.sphereHarmonic3D_colatSpherePoint _ _ hθ φ]
      ring
    rw [hinner]; ring
  rw [hcongr]
  have hsplit (m₁ m₂ m₃ : ℤ) :
      ∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Y ℓ₁ m₁ θ φ * Y ℓ₂ m₂ θ φ * star (Y 1 m₃ θ φ)) *
          (Real.sin θ : ℂ) = 0 :=
    sphericalInner_colat_eq_zero h m₁ m₂ m₃
  have hprod (θ φ : ℝ) :
      (a₁ * Y ℓ₁ κ₁ θ φ + a₂ * Y ℓ₁ (-κ₁) θ φ) *
        (b₁ * Y ℓ₂ κ₂ θ φ + b₂ * Y ℓ₂ (-κ₂) θ φ) *
        (d₁ * star (Y 1 κ₀ θ φ) + d₂ * star (Y 1 (-κ₀) θ φ)) =
      (a₁ * b₁ * d₁) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 κ₀ θ φ)) +
      (a₁ * b₁ * d₂) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 (-κ₀) θ φ)) +
      (a₁ * b₂ * d₁) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 κ₀ θ φ)) +
      (a₁ * b₂ * d₂) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 (-κ₀) θ φ)) +
      (a₂ * b₁ * d₁) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 κ₀ θ φ)) +
      (a₂ * b₁ * d₂) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 (-κ₀) θ φ)) +
      (a₂ * b₂ * d₁) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 κ₀ θ φ)) +
      (a₂ * b₂ * d₂) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 (-κ₀) θ φ)) := by ring
  simp_rw [hprod]
  have h1 (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (a₁ * b₁ * d₁) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 κ₀ θ φ)) +
        (a₁ * b₁ * d₂) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 (-κ₀) θ φ)) +
        (a₁ * b₂ * d₁) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 κ₀ θ φ)) +
        (a₁ * b₂ * d₂) * (Y ℓ₁ κ₁ θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 (-κ₀) θ φ)) +
        (a₂ * b₁ * d₁) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 κ₀ θ φ)) +
        (a₂ * b₁ * d₂) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 (-κ₀) θ φ)) +
        (a₂ * b₂ * d₁) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 κ₀ θ φ)) +
        (a₂ * b₂ * d₂) * (Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 (-κ₀) θ φ))) *
        (Real.sin θ : ℂ) =
      (a₁ * b₁ * d₁) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ κ₁ θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 κ₀ θ φ)) * (Real.sin θ : ℂ)) +
      (a₁ * b₁ * d₂) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ κ₁ θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 (-κ₀) θ φ)) * (Real.sin θ : ℂ)) +
      (a₁ * b₂ * d₁) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ κ₁ θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 κ₀ θ φ)) * (Real.sin θ : ℂ)) +
      (a₁ * b₂ * d₂) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ κ₁ θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 (-κ₀) θ φ)) * (Real.sin θ : ℂ)) +
      (a₂ * b₁ * d₁) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 κ₀ θ φ)) * (Real.sin θ : ℂ)) +
      (a₂ * b₁ * d₂) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ κ₂ θ φ * star (Y 1 (-κ₀) θ φ)) * (Real.sin θ : ℂ)) +
      (a₂ * b₂ * d₁) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 κ₀ θ φ)) * (Real.sin θ : ℂ)) +
      (a₂ * b₂ * d₂) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Y ℓ₁ (-κ₁) θ φ * Y ℓ₂ (-κ₂) θ φ * star (Y 1 (-κ₀) θ φ)) * (Real.sin θ : ℂ)) := by
    repeat rw [intervalIntegral.integral_add (by
      repeat apply IntervalIntegrable.add
      all_goals exact (hYint_phi _ _ _ θ).const_mul _) ((hYint_phi _ _ _ θ).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [h1]
  repeat rw [intervalIntegral.integral_add (by
    repeat apply IntervalIntegrable.add
    all_goals exact (hYint_theta _ _ _).const_mul _) ((hYint_theta _ _ _).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, hsplit, mul_zero, add_zero]
  rw [mul_zero]

/-- Block-tridiagonal sparsity `\eqref{eq:A_struc}` of $\mathbf{A}^{(i)}$: entries between
degrees $\ell$ and $\ell'$ vanish unless $\ell' = \ell \pm 1$. -/
theorem fluxMat_block_tridiag {N : ℕ} (i : Fin 3) {a b : Fin (pnDim N)}
    (h : modeDeg a + 1 ≠ modeDeg b ∧ modeDeg b + 1 ≠ modeDeg a) :
    fluxMat N i a b = 0 := by
  rw [fluxMat_apply]
  exact integral_coord_mul_realHarmonic_mul_eq_zero h (modeOrder a) (modeOrder b) i

/-- Explicit $(0, \ell=1)$ entries $\mathbf{A}^{(i)}_{0, \mathrm{l1Idx}(m)} =
\frac{1}{\sqrt{3}}\,\mathbf{P}_{im}$. -/
theorem fluxMat_zero_l1 {N : ℕ} (hN : 1 ≤ N) (i m : Fin 3) :
    fluxMat N i 0 (l1Idx N hN m) = (Real.sqrt 3)⁻¹ * permMatP i m := by
  rw [fluxMat_apply]
  have h0 (ω : S2) : pnBasis N 0 ω = 1 / Real.sqrt (4 * Real.pi) := by
    rw [pnBasis_apply, modeDeg_zero, modeOrder_zero, realHarmonic_zero_zero]
  have hrew (ω : S2) :
      (ω : E3) i * pnBasis N 0 ω * pnBasis N (l1Idx N hN m) ω =
        (Real.sqrt (4 * Real.pi / 3) * (1 / Real.sqrt (4 * Real.pi))) *
          ∑ k : Fin 3,
            permMatP i k * (pnBasis N (l1Idx N hN k) ω * pnBasis N (l1Idx N hN m) ω) := by
    rw [coord_eq_sqrt_mul_sum_permMatP hN i ω, h0 ω]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint (k : Fin 3) :
      Integrable (fun ω : S2 ↦ permMatP i k *
        (pnBasis N (l1Idx N hN k) ω * pnBasis N (l1Idx N hN m) ω)) sphereMeas :=
    integrable_of_continuous_sphereMeas
      (continuous_const.mul ((pnBasis N (l1Idx N hN k)).continuous.mul
        (pnBasis N (l1Idx N hN m)).continuous))
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [MeasureTheory.integral_const_mul, integral_pnBasis_mul, (l1Idx_injective hN).eq_iff]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hconst :
      Real.sqrt (4 * Real.pi / 3) * (1 / Real.sqrt (4 * Real.pi)) = (Real.sqrt 3)⁻¹ := by
    have h4pi : Real.sqrt (4 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.sqrt_div (by positivity), one_div]
    field_simp [h4pi, h3]
  rw [hconst]

/-- Explicit $(\ell=1, 0)$ entries $\mathbf{A}^{(i)}_{\mathrm{l1Idx}(m), 0} =
\frac{1}{\sqrt{3}}\,\mathbf{P}_{im}$. -/
theorem fluxMat_l1_zero {N : ℕ} (hN : 1 ≤ N) (i m : Fin 3) :
    fluxMat N i (l1Idx N hN m) 0 = (Real.sqrt 3)⁻¹ * permMatP i m := by
  have hsymm := congrArg (fun M ↦ M (l1Idx N hN m) 0) (isSymm_fluxMat N i).eq
  simpa only [Matrix.transpose_apply, fluxMat_zero_l1 hN i m] using hsymm.symm

/-- Spectral absolute value $|\mathbf{A}^{(i)}| = \mathbf{U}_i |\mathbf{\Lambda}^{(i)}|
\mathbf{U}_i^{\mathsf{T}}$ from `\eqref{eq:A_sym}`–`\eqref{eq:matrix_abs}`. -/
def absFluxMat (N : ℕ) (i : Fin 3) : Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ :=
  Unitary.conjStarAlgAut ℝ _ (isHermitian_fluxMat N i).eigenvectorUnitary
    (Matrix.diagonal fun a ↦ |(isHermitian_fluxMat N i).eigenvalues a|)

lemma absFluxMat_def (N : ℕ) (i : Fin 3) :
    absFluxMat N i =
      Unitary.conjStarAlgAut ℝ _ (isHermitian_fluxMat N i).eigenvectorUnitary
        (Matrix.diagonal fun a ↦ |(isHermitian_fluxMat N i).eigenvalues a|) := by rfl

/-- $|\mathbf{A}^{(i)}|$ is positive semidefinite. -/
theorem absFluxMat_posSemidef (N : ℕ) (i : Fin 3) : (absFluxMat N i).PosSemidef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [absFluxMat_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.PosSemidef.diagonal fun a ↦ abs_nonneg _).mul_mul_conjTranspose_same _

/-- $|\mathbf{A}^{(i)}|$ is Hermitian. -/
theorem isHermitian_absFluxMat (N : ℕ) (i : Fin 3) : (absFluxMat N i).IsHermitian :=
  (absFluxMat_posSemidef N i).isHermitian

/-- $|\mathbf{A}^{(i)}|$ is real symmetric. -/
theorem isSymm_absFluxMat (N : ℕ) (i : Fin 3) : (absFluxMat N i).IsSymm :=
  isHermitian_absFluxMat N i

/-- Square identity $|\mathbf{A}^{(i)}|^2 = (\mathbf{A}^{(i)})^2$. -/
theorem absFluxMat_mul_self (N : ℕ) (i : Fin 3) :
    absFluxMat N i * absFluxMat N i = fluxMat N i * fluxMat N i := by
  have hspec := (isHermitian_fluxMat N i).spectral_theorem
  rw [absFluxMat_def]
  conv_rhs => rw [hspec]
  rw [← map_mul, ← map_mul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  simp [RCLike.ofReal_real_eq_id]

/-- Exact norm identity $\|\mathbf{A}^{(i)} \mathbf{e}_0\|_2^2 = \frac{1}{3}$ for $N \ge 1$. -/
theorem norm_fluxMat_mul_e0_sq {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) :
    ∑ a : Fin (pnDim N), (fluxMat N i a 0) ^ 2 = 1 / 3 := by
  have hzero (a : Fin (pnDim N)) (ha : a ∉ Finset.image (l1Idx N hN) Finset.univ) :
      (fluxMat N i a 0) ^ 2 = 0 := by
    have hne : modeDeg a ≠ 1 := by
      intro hdeg
      obtain ⟨m, rfl⟩ := eq_l1Idx_of_modeDeg_eq_one hN hdeg
      exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    rw [fluxMat_block_tridiag i (by rw [modeDeg_zero]; omega), zero_pow (by norm_num)]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (l1Idx N hN) Finset.univ))
    fun a _ ha ↦ hzero a ha,
    Finset.sum_image (fun m₁ _ m₂ _ h ↦ l1Idx_injective hN h)]
  simp_rw [fluxMat_l1_zero hN i, mul_pow, ← Finset.mul_sum,
    show ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have hperm : ∑ m : Fin 3, permMatP i m ^ 2 = 1 := by
    rw [Fin.sum_univ_three, permMatP_def]
    fin_cases i <;> norm_num
  rw [hperm, mul_one]

/-- Strict positivity $\mathbf{e}_0^{\mathsf{T}} |\mathbf{A}^{(i)}| \mathbf{e}_0 > 0$ for
$N \ge 1$, ensuring interface-jump coercivity of the $0$-th angular moment. -/
theorem dotProduct_absFluxMat_e0_pos {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) :
    0 < (Pi.single 0 (1 : ℝ)) ⬝ᵥ (absFluxMat N i).mulVec (Pi.single 0 1) := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let e0 : Fin (pnDim N) → ℝ := Pi.single 0 1
  have hnn : 0 ≤ e0 ⬝ᵥ (absFluxMat N i).mulVec e0 := by
    simpa [e0] using (absFluxMat_posSemidef N i).dotProduct_mulVec_nonneg e0
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hker : (absFluxMat N i).mulVec e0 = 0 :=
    (absFluxMat_posSemidef N i).dotProduct_mulVec_zero_iff.mp (by simpa [e0] using h0.symm)
  have hsq : e0 ⬝ᵥ ((fluxMat N i * fluxMat N i).mulVec e0) = 0 := by
    rw [← absFluxMat_mul_self, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, dotProduct_zero]
  have hnorm :
      e0 ⬝ᵥ ((fluxMat N i * fluxMat N i).mulVec e0) =
        ∑ a : Fin (pnDim N), (fluxMat N i a 0) ^ 2 := by
    have hsym : (fluxMat N i)ᵀ = fluxMat N i := (isSymm_fluxMat N i).eq
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
    have hcol : (fluxMat N i).mulVec e0 = fun a ↦ fluxMat N i a 0 := by
      ext a
      simp [e0, Matrix.col]
    rw [hcol]
    simp [dotProduct, sq]
  rw [hnorm, norm_fluxMat_mul_e0_sq hN i] at hsq
  norm_num at hsq

/-- Coordinate-flux cancellation identity $\mathbf{A}^{(i)}_{0,1} \mathbf{P}^{\mathsf{T}} \mathbf{J}
= \frac{1}{\sqrt{3}}\, J_i$ used in the $\varepsilon \to 0$ asymptotic limit. -/
theorem sum_fluxMat_zero_l1_mul_permMatP_transpose {N : ℕ} (hN : 1 ≤ N) (i : Fin 3)
    (J : Fin 3 → ℝ) :
    ∑ m : Fin 3, fluxMat N i 0 (l1Idx N hN m) * (permMatPᵀ *ᵥ J) m = (Real.sqrt 3)⁻¹ * J i := by
  simp_rw [fluxMat_zero_l1 hN i, mul_assoc, ← Finset.mul_sum]
  have hdot : ∑ m : Fin 3, permMatP i m * (permMatPᵀ *ᵥ J) m = J i := by
    change (permMatP *ᵥ (permMatPᵀ *ᵥ J)) i = J i
    rw [Matrix.mulVec_mulVec, permMatP_mul_transpose, Matrix.one_mulVec]
  rw [hdot]

/-- Gradient-flux alignment identity $\sum_{i=1}^3 \sum_{m=1}^3 \mathbf{P}_{jm}
\mathbf{A}^{(i)}_{1,0,m}\, g_i = \frac{1}{\sqrt{3}}\, g_j$ used in Section 3.1. -/
theorem sum_permMatP_mul_fluxMat_l1_zero {N : ℕ} (hN : 1 ≤ N) (j : Fin 3)
    (g : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ m : Fin 3, permMatP j m * fluxMat N i (l1Idx N hN m) 0 * g i =
      (Real.sqrt 3)⁻¹ * g j := by
  have hterm (i : Fin 3) :
      (∑ m : Fin 3, permMatP j m * fluxMat N i (l1Idx N hN m) 0 * g i) =
        (Real.sqrt 3)⁻¹ * ((permMatP * permMatPᵀ) j i) * g i := by
    rw [← Finset.sum_mul]
    simp_rw [fluxMat_l1_zero hN i, show ∀ m : Fin 3,
      permMatP j m * ((Real.sqrt 3)⁻¹ * permMatP i m) =
        (Real.sqrt 3)⁻¹ * (permMatP j m * permMatPᵀ m i) by intro m; simp; ring,
      ← Finset.mul_sum, ← Matrix.mul_apply]
  simp_rw [hterm, permMatP_mul_transpose, Matrix.one_apply]
  simp

/-- Scattering projection matrix $\mathbf{R} = \mathrm{diag}(0, 1, \dots, 1)$. -/
def matR (N : ℕ) : Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ :=
  Matrix.diagonal fun a ↦ if a.1 = 0 then 0 else 1

lemma matR_def (N : ℕ) :
    matR N = Matrix.diagonal fun a ↦ if a.1 = 0 then 0 else 1 := by rfl

/-- $\mathbf{R}$ is positive semidefinite. -/
theorem matR_posSemidef (N : ℕ) : (matR N).PosSemidef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [matR_def]
  exact Matrix.PosSemidef.diagonal fun a ↦ by split_ifs <;> norm_num

@[simp]
theorem matR_apply_zero (N : ℕ) : matR N 0 0 = 0 := by
  simp [matR_def]

@[simp]
theorem matR_apply_pos (N : ℕ) {a : Fin (pnDim N)} (ha : a ≠ 0) : matR N a a = 1 := by
  simp [matR_def, ha]

@[simp]
theorem matR_apply_ne (N : ℕ) {a b : Fin (pnDim N)} (hab : a ≠ b) : matR N a b = 0 := by
  simp [matR_def, Matrix.diagonal_apply_ne _ hab]

theorem matR_apply (N : ℕ) (a b : Fin (pnDim N)) :
    matR N a b = if a = b then (if a.1 = 0 then 0 else 1) else 0 := by
  simp [matR_def, Matrix.diagonal_apply]

end Papers.arxiv_2404_10159
