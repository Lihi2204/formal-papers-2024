module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao,
   Xingqi Zhang, Yuanwei Liu, "On the Impact of Reactive Region on the Near-Field Channel Gain",
   arXiv:2404.08343 (v1), https://arxiv.org/abs/2404.08343. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Near-Field Channel Gain System Model (arXiv:2404.08343v1, Sections II–IV)

Defines the geometric coordinates, direction cosines, scalar dyadic Green's function (with and
without reactive near-field terms), inverse-distance power kernels `fₙ(x, z)`, rectangular
integration apertures, discrete Riemann sums, and integral/asymptotic near-field channel gains
for spatially-discrete (SPD) uniform planar arrays (UPAs), SPD uniform linear arrays (ULAs),
and continuous-aperture (CAP) arrays.

## Main declarations
* `Papers.arxiv_2404_08343.dirCosX`, `dirCosY`, `dirCosZ`: direction cosines `Φ`, `Ψ`, `Θ`.
* `Papers.arxiv_2404_08343.userPos`, `elementPos`: 3D user and BS array element positions in
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2404_08343.scalarGreen`, `radiatingGreen`: full and radiating-only scalar
  Green's functions.
* `Papers.arxiv_2404_08343.kernelFn`: inverse-distance kernel `fₙ(x, z)`.
* `Papers.arxiv_2404_08343.spdChannelGain`, `capChannelGain`: finite-aperture SPD and CAP
  near-field channel gains `Gₚ` and `G̃ₚ`.
* `Papers.arxiv_2404_08343.spdAsymGainEva`, `spdAsymGainRad`, `spdReactiveRatio`: asymptotic
  UPA channel gains and reactive degeneration ratio `rₛₚ𝒹`.
* `Papers.arxiv_2404_08343.spdUlaFiniteGain`, `spdUlaAsymGainEva`, `spdUlaAsymGainRad`: finite
  and asymptotic SPD ULA channel gains.

## Source correspondence
* `Manuscript.tex`, Sections II–IV, equations (1)–(30).

## Formalization Notes
* See `README.md#formalization-notes` for minor notation discrepancies in the source preprint.
-/

public section

namespace Papers.arxiv_2404_08343

open Real MeasureTheory Set
open scoped BigOperators

/-! ### Direction Cosines and 3D Array Geometry -/

/-- Azimuthal-elevation direction cosine `Φ = cos φ * sin θ`. -/
noncomputable def dirCosX (φ θ : ℝ) : ℝ :=
  Real.cos φ * Real.sin θ

/-- Normal direction cosine `Ψ = sin φ * sin θ` along the array normal `y`-axis. -/
noncomputable def dirCosY (φ θ : ℝ) : ℝ :=
  Real.sin φ * Real.sin θ

/-- Elevation direction cosine `Θ = cos θ` along the `z`-axis. -/
noncomputable def dirCosZ (θ : ℝ) : ℝ :=
  Real.cos θ

/-- Transverse squared distance factor `a_Φ² = 1 - Φ²` for a ULA along the `x`-axis. -/
noncomputable def ulaTransverseSq (φ θ : ℝ) : ℝ :=
  1 - dirCosX φ θ ^ 2

theorem dirCosX_def (φ θ : ℝ) : dirCosX φ θ = Real.cos φ * Real.sin θ := by
  unfold dirCosX; rfl

theorem dirCosY_def (φ θ : ℝ) : dirCosY φ θ = Real.sin φ * Real.sin θ := by
  unfold dirCosY; rfl

theorem dirCosZ_def (θ : ℝ) : dirCosZ θ = Real.cos θ := by
  unfold dirCosZ; rfl

theorem ulaTransverseSq_def (φ θ : ℝ) : ulaTransverseSq φ θ = 1 - dirCosX φ θ ^ 2 := by
  unfold ulaTransverseSq; rfl

/-- The three direction cosines lie on the unit sphere: `Φ² + Ψ² + Θ² = 1`. -/
theorem dirCos_sq_sum (φ θ : ℝ) :
    dirCosX φ θ ^ 2 + dirCosY φ θ ^ 2 + dirCosZ θ ^ 2 = 1 := by
  rw [dirCosX_def, dirCosY_def, dirCosZ_def]
  calc
    (Real.cos φ * Real.sin θ) ^ 2 + (Real.sin φ * Real.sin θ) ^ 2 + Real.cos θ ^ 2
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    _ = 1 * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [one_mul, Real.sin_sq_add_cos_sq]

/-- Equivalence between `a_Φ² = 1 - Φ²` and `Ψ² + Θ²`. -/
theorem ulaTransverseSq_eq_dirCosY_sq_add_dirCosZ_sq (φ θ : ℝ) :
    ulaTransverseSq φ θ = dirCosY φ θ ^ 2 + dirCosZ θ ^ 2 := by
  rw [ulaTransverseSq_def]
  linarith [dirCos_sq_sum φ θ]

/-- For interior azimuth and elevation angles `φ, θ ∈ (0, π)`, the normal direction cosine
`Ψ = sin φ * sin θ` is strictly positive. -/
theorem dirCosY_pos {φ θ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < dirCosY φ θ := by
  rw [dirCosY_def]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

/-- Bound `|Φ| ≤ 1` for all angles. -/
theorem abs_dirCosX_le_one (φ θ : ℝ) : |dirCosX φ θ| ≤ 1 := by
  rw [dirCosX_def, abs_mul]
  calc
    |Real.cos φ| * |Real.sin θ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one φ) (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Bound `|Θ| ≤ 1` for all elevation angles. -/
theorem abs_dirCosZ_le_one (θ : ℝ) : |dirCosZ θ| ≤ 1 := by
  rw [dirCosZ_def]
  exact Real.abs_cos_le_one θ

/-- User's 3D position `sᵤ = [r Φ, r Ψ, r Θ]ᵀ` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def userPos (r φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * dirCosX φ θ, r * dirCosY φ θ, r * dirCosZ θ]

/-- Center position `r_{mₓ, m_z} = [mₓ d, 0, m_z d]ᵀ` of the `(mₓ, m_z)`-th BS antenna element
in the `x`-`z` plane. -/
noncomputable def elementPos (d : ℝ) (mx mz : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(mx : ℝ) * d, 0, (mz : ℝ) * d]

/-- Unit normal vector `e_y = [0, 1, 0]ᵀ` of the BS array on the `x`-`z` plane. -/
noncomputable def unitNormalY : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 0]

@[simp]
theorem userPos_zero (r φ θ : ℝ) : userPos r φ θ 0 = r * dirCosX φ θ := by
  unfold userPos; rfl

@[simp]
theorem userPos_one (r φ θ : ℝ) : userPos r φ θ 1 = r * dirCosY φ θ := by
  unfold userPos; rfl

@[simp]
theorem userPos_two (r φ θ : ℝ) : userPos r φ θ 2 = r * dirCosZ θ := by
  unfold userPos; rfl

@[simp]
theorem elementPos_zero (d : ℝ) (mx mz : ℤ) : elementPos d mx mz 0 = (mx : ℝ) * d := by
  unfold elementPos; rfl

@[simp]
theorem elementPos_one (d : ℝ) (mx mz : ℤ) : elementPos d mx mz 1 = 0 := by
  unfold elementPos; rfl

@[simp]
theorem elementPos_two (d : ℝ) (mx mz : ℤ) : elementPos d mx mz 2 = (mz : ℝ) * d := by
  unfold elementPos; rfl

@[simp]
theorem unitNormalY_zero : unitNormalY 0 = 0 := by
  unfold unitNormalY; rfl

@[simp]
theorem unitNormalY_one : unitNormalY 1 = 1 := by
  unfold unitNormalY; rfl

@[simp]
theorem unitNormalY_two : unitNormalY 2 = 0 := by
  unfold unitNormalY; rfl

/-- Normal projection `e_yᵀ (sᵤ - r_{mₓ, m_z}) = r Ψ` (Section II, eq. (1) and (11)). -/
theorem inner_unitNormalY_userPos_sub_elementPos (r φ θ d : ℝ) (mx mz : ℤ) :
    inner ℝ unitNormalY (userPos r φ θ - elementPos d mx mz) = r * dirCosY φ θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Exact Euclidean distance `‖r_{mₓ, m_z} - sᵤ‖ = r √((mₓ ε - Φ)² + Ψ² + (m_z ε - Θ)²)`
for `r > 0` and `ε = d / r` (Section II.A, eq. (6), `General_Distance_Expression`). -/
theorem norm_elementPos_sub_userPos {r : ℝ} (hr : 0 < r) (φ θ d : ℝ) (mx mz : ℤ) :
    ‖elementPos d mx mz - userPos r φ θ‖ =
      r * Real.sqrt (((mx : ℝ) * (d / r) - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 +
        ((mz : ℝ) * (d / r) - dirCosZ θ) ^ 2) := by
  have hsq :
      ‖elementPos d mx mz - userPos r φ θ‖ ^ 2 =
        (r * Real.sqrt (((mx : ℝ) * (d / r) - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 +
          ((mz : ℝ) * (d / r) - dirCosZ θ) ^ 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt]
    · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, elementPos_zero, userPos_zero,
        elementPos_one, userPos_one, elementPos_two, userPos_two]
      have hmx : (mx : ℝ) * d = r * ((mx : ℝ) * (d / r)) := by
        field_simp [hr.ne']
      have hmz : (mz : ℝ) * d = r * ((mz : ℝ) * (d / r)) := by
        field_simp [hr.ne']
      rw [hmx, hmz]
      ring
    · positivity
  have hpos :
      0 ≤ r * Real.sqrt (((mx : ℝ) * (d / r) - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 +
        ((mz : ℝ) * (d / r) - dirCosZ θ) ^ 2) := by positivity
  nlinarith [norm_nonneg (elementPos d mx mz - userPos r φ θ)]

/-! ### Scalar Dyadic Green's Function -/

/-- Full scalar representation of the free-space dyadic Green's function including both
radiating (`1`) and reactive (`j / (k₀ R) - 1 / (k₀² R²)`) terms (Section II, eq. (2),
`Green_Function_Full_Version`). -/
noncomputable def scalarGreen (k₀ η R : ℝ) : ℂ :=
  ((Complex.I * (k₀ : ℂ) * (η : ℂ) * Complex.exp (-Complex.I * (k₀ : ℂ) * (R : ℂ))) /
      (4 * (Real.pi : ℂ) * (R : ℂ))) *
    (1 + (Complex.I / (k₀ : ℂ)) / (R : ℂ) - (1 / (k₀ : ℂ) ^ 2) / (R : ℂ) ^ 2)

/-- Radiating-only scalar Green's function obtained by omitting the reactive near-field terms. -/
noncomputable def radiatingGreen (k₀ η R : ℝ) : ℂ :=
  (Complex.I * (k₀ : ℂ) * (η : ℂ) * Complex.exp (-Complex.I * (k₀ : ℂ) * (R : ℂ))) /
    (4 * (Real.pi : ℂ) * (R : ℂ))

theorem scalarGreen_def (k₀ η R : ℝ) :
    scalarGreen k₀ η R =
      ((Complex.I * (k₀ : ℂ) * (η : ℂ) * Complex.exp (-Complex.I * (k₀ : ℂ) * (R : ℂ))) /
          (4 * (Real.pi : ℂ) * (R : ℂ))) *
        (1 + (Complex.I / (k₀ : ℂ)) / (R : ℂ) - (1 / (k₀ : ℂ) ^ 2) / (R : ℂ) ^ 2) := by
  unfold scalarGreen; rfl

theorem radiatingGreen_def (k₀ η R : ℝ) :
    radiatingGreen k₀ η R =
      (Complex.I * (k₀ : ℂ) * (η : ℂ) * Complex.exp (-Complex.I * (k₀ : ℂ) * (R : ℂ))) /
        (4 * (Real.pi : ℂ) * (R : ℂ)) := by
  unfold radiatingGreen; rfl

/-- Exact complex modulus squared of the reactive factor
`|1 + (j / k₀) / R - (1 / k₀²) / R²|² = 1 - 1 / (k₀² R²) + 1 / (k₀⁴ R⁴)` (Section III.A,
eq. (11)–(13)). -/
theorem normSq_reactiveFactor (k₀ R : ℝ) :
    ‖(1 : ℂ) + (Complex.I / (k₀ : ℂ)) / (R : ℂ) - (1 / (k₀ : ℂ) ^ 2) / (R : ℂ) ^ 2‖ ^ 2 =
      1 - 1 / (k₀ ^ 2 * R ^ 2) + 1 / (k₀ ^ 4 * R ^ 4) := by
  have hz :
      (1 : ℂ) + (Complex.I / (k₀ : ℂ)) / (R : ℂ) - (1 / (k₀ : ℂ) ^ 2) / (R : ℂ) ^ 2 =
        ((1 - 1 / (k₀ ^ 2 * R ^ 2) : ℝ) : ℂ) + ((1 / (k₀ * R) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  ring

/-- Exact squared modulus of the full scalar Green's function (Section II, eq. (2) and
Section III.A, eq. (11)–(13)). -/
theorem normSq_scalarGreen (k₀ η R : ℝ) :
    ‖scalarGreen k₀ η R‖ ^ 2 =
      (k₀ ^ 2 * η ^ 2 / (16 * Real.pi ^ 2 * R ^ 2)) *
        (1 - 1 / (k₀ ^ 2 * R ^ 2) + 1 / (k₀ ^ 4 * R ^ 4)) := by
  rw [scalarGreen_def, norm_mul, mul_pow, normSq_reactiveFactor]
  congr 1
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-Complex.I * (k₀ : ℂ) * (R : ℂ))‖ = 1 := by
    have harg : -Complex.I * (k₀ : ℂ) * (R : ℂ) = (((-k₀ * R : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [div_pow, mul_pow, sq_abs, sq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-! ### Inverse-Distance Kernels and Channel Gain Definitions -/

/-- Inverse-distance power kernel `fₙ(x, z) = ((x - Φ)² + Ψ² + (z - Θ)²)^(-n / 2)`
(Section III.A, eq. (12)). -/
noncomputable def kernelFn (Φ Ψ Θ : ℝ) (n : ℕ) (x z : ℝ) : ℝ :=
  ((x - Φ) ^ 2 + Ψ ^ 2 + (z - Θ) ^ 2) ^ (-(n : ℝ) / 2)

theorem kernelFn_def (Φ Ψ Θ : ℝ) (n : ℕ) (x z : ℝ) :
    kernelFn Φ Ψ Θ n x z = ((x - Φ) ^ 2 + Ψ ^ 2 + (z - Θ) ^ 2) ^ (-(n : ℝ) / 2) := by
  unfold kernelFn; rfl

/-- Positivity of `fₙ(x, z)` whenever `Ψ ≠ 0`. -/
theorem kernelFn_pos (Φ : ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) (Θ : ℝ) (n : ℕ) (x z : ℝ) :
    0 < kernelFn Φ Ψ Θ n x z := by
  rw [kernelFn_def]
  have hbase : 0 < (x - Φ) ^ 2 + Ψ ^ 2 + (z - Θ) ^ 2 := by
    positivity
  exact Real.rpow_pos_of_pos hbase _

/-- Continuity of `(x, z) ↦ fₙ(x, z)` when `Ψ ≠ 0`. -/
theorem continuous_kernelFn (Φ : ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) (Θ : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n p.1 p.2) := by
  unfold kernelFn
  refine Continuous.rpow (by fun_prop) continuous_const (fun p ↦ Or.inl ?_)
  have hbase : 0 < (p.1 - Φ) ^ 2 + Ψ ^ 2 + (p.2 - Θ) ^ 2 := by positivity
  exact hbase.ne'

/-- Rectangular integration domain `ℋ = [-Mₓ ε / 2, Mₓ ε / 2] × [-M_z ε / 2, M_z ε / 2]`
for an SPD array (Section III.A, eq. (14)). -/
noncomputable def spdBox (Mx Mz : ℕ) (ε : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(Mx : ℝ) * ε / 2) ((Mx : ℝ) * ε / 2) ×ˢ Icc (-(Mz : ℝ) * ε / 2) ((Mz : ℝ) * ε / 2)

/-- Rectangular integration domain `ℋ̃ = [-Lₓ / (2r), Lₓ / (2r)] × [-L_z / (2r), L_z / (2r)]`
for a CAP array (Section IV, eq. (26)). -/
noncomputable def capBox (Lx Lz r : ℝ) : Set (ℝ × ℝ) :=
  Icc (-Lx / (2 * r)) (Lx / (2 * r)) ×ˢ Icc (-Lz / (2 * r)) (Lz / (2 * r))

theorem spdBox_def (Mx Mz : ℕ) (ε : ℝ) :
    spdBox Mx Mz ε =
      Icc (-(Mx : ℝ) * ε / 2) ((Mx : ℝ) * ε / 2) ×ˢ
        Icc (-(Mz : ℝ) * ε / 2) ((Mz : ℝ) * ε / 2) := by
  unfold spdBox; rfl

theorem capBox_def (Lx Lz r : ℝ) :
    capBox Lx Lz r = Icc (-Lx / (2 * r)) (Lx / (2 * r)) ×ˢ Icc (-Lz / (2 * r)) (Lz / (2 * r)) := by
  unfold capBox; rfl

/-- Discrete Riemann sum `∑_{mₓ = -M̃ₓ}^{M̃ₓ} ∑_{m_z = -M̃_z}^{M̃_z} fₙ(mₓ ε, m_z ε) ε²`
(Section III.A, eq. (15), `SPD_Power_Gain_Integral_Fundamental`). -/
noncomputable def spdDiscreteSum (Φ Ψ Θ : ℝ) (n : ℕ) (MtildeX MtildeZ : ℕ) (ε : ℝ) : ℝ :=
  ∑ mx ∈ Finset.Icc (-(MtildeX : ℤ)) (MtildeX : ℤ),
    ∑ mz ∈ Finset.Icc (-(MtildeZ : ℤ)) (MtildeZ : ℤ),
      kernelFn Φ Ψ Θ n ((mx : ℝ) * ε) ((mz : ℝ) * ε) * ε ^ 2

theorem spdDiscreteSum_def (Φ Ψ Θ : ℝ) (n : ℕ) (MtildeX MtildeZ : ℕ) (ε : ℝ) :
    spdDiscreteSum Φ Ψ Θ n MtildeX MtildeZ ε =
      ∑ mx ∈ Finset.Icc (-(MtildeX : ℤ)) (MtildeX : ℤ),
        ∑ mz ∈ Finset.Icc (-(MtildeZ : ℤ)) (MtildeZ : ℤ),
          kernelFn Φ Ψ Θ n ((mx : ℝ) * ε) ((mz : ℝ) * ε) * ε ^ 2 := by
  unfold spdDiscreteSum; rfl

/-- Integral near-field channel gain `Gₚ` of an SPD UPA including radiating and reactive terms
(Section III.A, Theorem 1, eq. (14), `SPD_Power_Gain_Integral`). -/
noncomputable def spdChannelGain
    (η Rrad A d r k₀ φ θ : ℝ) (Mx Mz : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  let ε := d / r
  (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
    ∫ p in spdBox Mx Mz ε,
      (kernelFn Φ Ψ Θ 3 p.1 p.2 -
        (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 +
        (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2)

/-- Radiating-only integral near-field channel gain `Gₚ^{rad}` of an SPD UPA obtained by
omitting the reactive terms (Section III.B, eq. (18)). -/
noncomputable def spdRadiatingChannelGain
    (η Rrad A d r φ θ : ℝ) (Mx Mz : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  let ε := d / r
  (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
    ∫ p in spdBox Mx Mz ε, kernelFn Φ Ψ Θ 3 p.1 p.2

/-- Asymptotic SPD UPA near-field channel gain `G_{eva}^{upa}` with reactive region included
(Section III.B, Theorem 2, eq. (16), `SPD_Power_Gain_Asym_UPA_Final`). -/
noncomputable def spdAsymGainEva (η Rrad μoc lam r φ θ : ℝ) : ℝ :=
  let Ψ := dirCosY φ θ
  (η * μoc / (8 * Rrad)) *
    ((1 / 2 : ℝ) - (lam ^ 2 / (r ^ 2 * Ψ ^ 2)) / (24 * Real.pi ^ 2) +
      (lam ^ 4 / (r ^ 4 * Ψ ^ 4)) / (160 * Real.pi ^ 4))

/-- Asymptotic SPD UPA radiating-only near-field channel gain `G_{rad}^{upa}`
(Section III.B, eq. (18), `SPD_Power_Gain_Asym_UPA_Normal`). -/
noncomputable def spdAsymGainRad (η Rrad μoc : ℝ) : ℝ :=
  (η * μoc / (8 * Rrad)) * (1 / 2 : ℝ)

/-- Far-field planar-wave channel gain `G_{far}^{upa}` scaling linearly with `M`
(Section III.B, eq. (20), `SPD_Power_Gain_Asym_FFC_Final`). -/
noncomputable def spdFarFieldGain (η Rrad A r φ θ : ℝ) (M : ℕ) : ℝ :=
  (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * r ^ 2)) * (M : ℝ)

/-- Asymptotic reactive-to-radiating channel gain ratio `rₛₚ𝒹 = G_{eva}^{upa} / G_{rad}^{upa}`
(Section III.B, eq. (21), `SPD_Array_Power_Gain`). -/
noncomputable def spdReactiveRatio (lam r φ θ : ℝ) : ℝ :=
  let Ψ := dirCosY φ θ
  1 - (1 / (12 * Real.pi ^ 2)) * (lam ^ 2 / (r ^ 2 * Ψ ^ 2)) +
    (1 / (80 * Real.pi ^ 4)) * (lam ^ 4 / (r ^ 4 * Ψ ^ 4))

/-- Closed-form finite-aperture SPD ULA near-field channel gain (Section III.C, Corollary 1,
eq. (23), `SPD_Power_Gain_ULA_Calculation`). -/
noncomputable def spdUlaFiniteGain (η Rrad A d r k₀ φ θ : ℝ) (M : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let aSq := ulaTransverseSq φ θ
  let ε := d / r
  let xPlus := (M : ℝ) * ε / 2 + Φ
  let xMinus := (M : ℝ) * ε / 2 - Φ
  let term (x : ℝ) : ℝ :=
    x / (aSq * Real.sqrt (x ^ 2 + aSq)) -
      ((1 / (k₀ ^ 2 * r ^ 2)) * x * (3 * aSq + 2 * x ^ 2)) /
        (3 * aSq ^ 2 * (aSq + x ^ 2) ^ ((3 : ℝ) / 2)) +
      (x * (15 * aSq ^ 2 + 20 * aSq * x ^ 2 + 8 * x ^ 4)) /
        (15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (aSq + x ^ 2) ^ ((5 : ℝ) / 2))
  (η / (32 * Real.pi * Rrad)) * (A * Ψ / (d * r)) * (term xPlus + term xMinus)

/-- Asymptotic SPD ULA near-field channel gain `G_{eva}^{ula}` as `M → ∞`
(Section III.C, Corollary 1, eq. (24), `SPD_Power_Gain_ULA_Asym_Calculation`). -/
noncomputable def spdUlaAsymGainEva (η Rrad A d r k₀ φ θ : ℝ) : ℝ :=
  let Ψ := dirCosY φ θ
  let aSq := ulaTransverseSq φ θ
  (η * A * Ψ *
      (1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) + (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2))) /
    (16 * Real.pi * Rrad * d * r * aSq)

/-- Asymptotic SPD ULA radiating-only channel gain `G_{rad}^{ula}` (Section III.C, eq. (25),
`SPD_Radiating_Power_Gain_ULA_Asym_Calculation`). -/
noncomputable def spdUlaAsymGainRad (η Rrad A d r φ θ : ℝ) : ℝ :=
  (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * ulaTransverseSq φ θ)

/-- Integral near-field channel gain `G̃ₚ` of a CAP array (Section IV, Theorem 3, eq. (26),
`SPD_Power_Gain_Integral1`). -/
noncomputable def capChannelGain (η Rrad r k₀ φ θ Lx Lz : ℝ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  (η / (8 * Rrad)) * (Ψ / (4 * Real.pi)) *
    ∫ p in capBox Lx Lz r,
      (kernelFn Φ Ψ Θ 3 p.1 p.2 -
        (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 +
        (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2)

/-- Asymptotic CAP near-field channel gain `G̃_{eva}^{upa}` as `Lₓ, L_z → ∞`
(Section IV, Corollary 3, eq. (28), `CAP_Power_Gain_Asym_UPA_Final`). -/
noncomputable def capAsymGainEva (η Rrad lam r φ θ : ℝ) : ℝ :=
  spdAsymGainEva η Rrad 1 lam r φ θ

/-- Asymptotic CAP radiating-only near-field channel gain `G̃_{rad}^{upa}`
(Section IV, Corollary 3, eq. (30), `CAP_Power_Gain_Asym_UPA_Normal`). -/
noncomputable def capAsymGainRad (η Rrad : ℝ) : ℝ :=
  spdAsymGainRad η Rrad 1

theorem spdChannelGain_def (η Rrad A d r k₀ φ θ : ℝ) (Mx Mz : ℕ) :
    spdChannelGain η Rrad A d r k₀ φ θ Mx Mz =
      (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * d ^ 2)) *
        ∫ p in spdBox Mx Mz (d / r),
          (kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 p.1 p.2 -
            (1 / (k₀ ^ 2 * r ^ 2)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 p.1 p.2 +
            (1 / (k₀ ^ 4 * r ^ 4)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 7 p.1 p.2) := by
  unfold spdChannelGain; rfl

theorem spdRadiatingChannelGain_def (η Rrad A d r φ θ : ℝ) (Mx Mz : ℕ) :
    spdRadiatingChannelGain η Rrad A d r φ θ Mx Mz =
      (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * d ^ 2)) *
        ∫ p in spdBox Mx Mz (d / r),
          kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 p.1 p.2 := by
  unfold spdRadiatingChannelGain; rfl

theorem spdAsymGainEva_def (η Rrad μoc lam r φ θ : ℝ) :
    spdAsymGainEva η Rrad μoc lam r φ θ =
      (η * μoc / (8 * Rrad)) *
        ((1 / 2 : ℝ) - (lam ^ 2 / (r ^ 2 * dirCosY φ θ ^ 2)) / (24 * Real.pi ^ 2) +
          (lam ^ 4 / (r ^ 4 * dirCosY φ θ ^ 4)) / (160 * Real.pi ^ 4)) := by
  unfold spdAsymGainEva; rfl

theorem spdAsymGainRad_def (η Rrad μoc : ℝ) :
    spdAsymGainRad η Rrad μoc = (η * μoc / (8 * Rrad)) * (1 / 2 : ℝ) := by
  unfold spdAsymGainRad; rfl

theorem spdFarFieldGain_def (η Rrad A r φ θ : ℝ) (M : ℕ) :
    spdFarFieldGain η Rrad A r φ θ M =
      (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * r ^ 2)) * (M : ℝ) := by
  unfold spdFarFieldGain; rfl

theorem spdReactiveRatio_def (lam r φ θ : ℝ) :
    spdReactiveRatio lam r φ θ =
      1 - (1 / (12 * Real.pi ^ 2)) * (lam ^ 2 / (r ^ 2 * dirCosY φ θ ^ 2)) +
        (1 / (80 * Real.pi ^ 4)) * (lam ^ 4 / (r ^ 4 * dirCosY φ θ ^ 4)) := by
  unfold spdReactiveRatio; rfl

theorem spdUlaFiniteGain_def (η Rrad A d r k₀ φ θ : ℝ) (M : ℕ) :
    spdUlaFiniteGain η Rrad A d r k₀ φ θ M =
      let Φ := dirCosX φ θ
      let Ψ := dirCosY φ θ
      let aSq := ulaTransverseSq φ θ
      let ε := d / r
      let xPlus := (M : ℝ) * ε / 2 + Φ
      let xMinus := (M : ℝ) * ε / 2 - Φ
      let term (x : ℝ) : ℝ :=
        x / (aSq * Real.sqrt (x ^ 2 + aSq)) -
          ((1 / (k₀ ^ 2 * r ^ 2)) * x * (3 * aSq + 2 * x ^ 2)) /
            (3 * aSq ^ 2 * (aSq + x ^ 2) ^ ((3 : ℝ) / 2)) +
          (x * (15 * aSq ^ 2 + 20 * aSq * x ^ 2 + 8 * x ^ 4)) /
            (15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (aSq + x ^ 2) ^ ((5 : ℝ) / 2))
      (η / (32 * Real.pi * Rrad)) * (A * Ψ / (d * r)) * (term xPlus + term xMinus) := by
  unfold spdUlaFiniteGain; rfl

theorem spdUlaAsymGainEva_def (η Rrad A d r k₀ φ θ : ℝ) :
    spdUlaAsymGainEva η Rrad A d r k₀ φ θ =
      let Ψ := dirCosY φ θ
      let aSq := ulaTransverseSq φ θ
      (η * A * Ψ *
          (1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
            (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2))) /
        (16 * Real.pi * Rrad * d * r * aSq) := by
  unfold spdUlaAsymGainEva; rfl

theorem spdUlaAsymGainRad_def (η Rrad A d r φ θ : ℝ) :
    spdUlaAsymGainRad η Rrad A d r φ θ =
      (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * ulaTransverseSq φ θ) := by
  unfold spdUlaAsymGainRad; rfl

theorem capChannelGain_def (η Rrad r k₀ φ θ Lx Lz : ℝ) :
    capChannelGain η Rrad r k₀ φ θ Lx Lz =
      (η / (8 * Rrad)) * (dirCosY φ θ / (4 * Real.pi)) *
        ∫ p in capBox Lx Lz r,
          (kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 p.1 p.2 -
            (1 / (k₀ ^ 2 * r ^ 2)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 p.1 p.2 +
            (1 / (k₀ ^ 4 * r ^ 4)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 7 p.1 p.2) := by
  unfold capChannelGain; rfl

theorem capAsymGainEva_def (η Rrad lam r φ θ : ℝ) :
    capAsymGainEva η Rrad lam r φ θ = spdAsymGainEva η Rrad 1 lam r φ θ := by
  unfold capAsymGainEva; rfl

theorem capAsymGainRad_def (η Rrad : ℝ) :
    capAsymGainRad η Rrad = spdAsymGainRad η Rrad 1 := by
  unfold capAsymGainRad; rfl

end Papers.arxiv_2404_08343
