module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Liang Liu, Boya Di,
   "Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO",
   arXiv:2412.14657 (v1), https://arxiv.org/abs/2412.14657. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14657.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Wavenumber-Domain Channel Representation and Capacity Equivalence

This module formalizes the wavenumber-domain planar-wave channel representation, discrete elliptic
wavenumber index sets, plane-wave Fourier transform matrices, separable coupling model, uniform
wavenumber-domain transmit covariance, exact spatial-to-wavenumber channel capacity equivalence,
sharp rank-based degrees-of-freedom upper bound, and continuum EDoF upper bound $\eta_u$ from
Section II-B of the source paper.

## Main declarations

* `Papers.arxiv_2412_14657.sampledWavenumber`, `Papers.arxiv_2412_14657.wavenumberIndexSet`,
  `Papers.arxiv_2412_14657.wavenumberIndexFinset`: uniformly sampled transverse wavenumbers and
  discrete elliptic lattice index sets
  $\bm{\varepsilon}_T, \bm{\varepsilon}_R \subset \mathbb{Z}^2$.
* `Papers.arxiv_2412_14657.fourierTransformMatrix`,
  `Papers.arxiv_2412_14657.spatialChannelFromWavenumber`,
  `Papers.arxiv_2412_14657.separableCouplingVariance`,
  `Papers.arxiv_2412_14657.separableWavenumberChannel`,
  `Papers.arxiv_2412_14657.uniformWavenumberCovariance`: plane-wave Fourier transform basis
  $\mathbf{\Phi}$, spatial channel synthesis
  $\mathbf{H} = \sqrt{N_T N_R}\,\mathbf{\Phi}_R \mathbf{H}_a \mathbf{\Phi}_T^H$, separable
  coupling factorization, and uniform wavenumber covariance
  $\mathbf{Q} = \frac{1}{n_T}\mathbf{\Phi}_T \mathbf{\Phi}_T^H$.
* `Papers.arxiv_2412_14657.wavenumberCapacityMatrix`,
  `Papers.arxiv_2412_14657.symmetrizedWavenumberMatrix`,
  `Papers.arxiv_2412_14657.instantaneousWavenumberCapacity`,
  `Papers.arxiv_2412_14657.ergodicWavenumberCapacity`: wavenumber-domain capacity matrices and
  instantaneous and ergodic wavenumber-domain channel capacity.
* `Papers.arxiv_2412_14657.det_one_add_spatialCorrelation_eq_wavenumber`,
  `Papers.arxiv_2412_14657.instantaneousChannelCapacity_eq_wavenumber`,
  `Papers.arxiv_2412_14657.ergodicChannelCapacity_eq_wavenumber`,
  `Papers.arxiv_2412_14657.instantaneousWavenumberCapacity_eq_mimoInstCapacity`: exact
  determinant and capacity equivalence between spatial-domain and wavenumber-domain channel
  capacity under semi-unitary plane-wave bases, and bridge to `InformationTheory.mimoInstCapacity`.
* `Papers.arxiv_2412_14657.spatialDoF_spatialChannelFromWavenumber_le_min`,
  `Papers.arxiv_2412_14657.edofUpperBoundSide`, `Papers.arxiv_2412_14657.edofUpperBound`,
  `Papers.arxiv_2412_14657.edofUpperBound_ten_wavelength`: sharp discrete rank bound
  $\eta \le \min(n_T, n_R)$ and continuum EDoF upper bound $\eta_u$.

## Source correspondence

* Section II-B of `main_final_v0.tex`
  (`arXiv:2412.14657v1`):
  - Uniform wavenumber sampling (`\label{equ::wvddefinition}`, Eq. 3) and discrete index sets
    $\bm{\varepsilon}_T, \bm{\varepsilon}_R$ (`\label{equ::wvtx}`, Eqs. 4–5).
  - Spatial-to-wavenumber channel transformation $\mathbf{H} = \sqrt{N_T N_R}\,\mathbf{\Phi}_R
    \mathbf{H}_a \mathbf{\Phi}_T^H$ (Eq. 6), coupling variance (`\label{equ::cc}`, Eq. 7),
    plane-wave Fourier transform matrices $\mathbf{\Phi}_T, \mathbf{\Phi}_R$ (Eqs. 8–9), separable
    coupling $\mathbf{H}_a = \mathrm{diag}(\bm{\sigma}_R)\mathbf{H}_w\mathrm{diag}(\bm{\sigma}_T)$,
    and uniform transmit covariance $\mathbf{Q} = \frac{1}{n_T}\mathbf{\Phi}_T \mathbf{\Phi}_T^H$.
  - Wavenumber-domain ergodic channel capacity (`\label{equ::channelcapwnd}`, Eq. 10) and exact
    equivalence with spatial-domain ergodic capacity (`\label{equ::channel_capacity}`, Eq. 2).
  - Continuum EDoF upper bound $\eta_u$ (`\label{equ::dofub}`, Eq. 11) and sharp discrete rank
    upper bound $\eta \le \min(n_T, n_R)$.

## Formalization Notes

See `README.md#formalization-notes` regarding the discrete lattice cardinality versus the
continuum EDoF upper bound $\eta_u$ in Eq. 11.
-/

public section

open Matrix MeasureTheory PaperLib
open scoped Real ComplexOrder

namespace Papers.arxiv_2412_14657

/-! ### Uniformly sampled wavenumbers and discrete index sets -/

/-- Uniformly sampled transverse wavenumber pair
$(k_x, k_y) = (2\pi m_x / L_x, 2\pi m_y / L_y)$ associated with integer mode index
$m = (m_x, m_y) \in \mathbb{Z}^2$ on a rectangular aperture $(L_x, L_y)$. -/
noncomputable def sampledWavenumber (Lx Ly : ℝ) (m : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi * (m.1 : ℝ) / Lx, 2 * Real.pi * (m.2 : ℝ) / Ly)

theorem sampledWavenumber_def (Lx Ly : ℝ) (m : ℤ × ℤ) :
    sampledWavenumber Lx Ly m =
      (2 * Real.pi * (m.1 : ℝ) / Lx, 2 * Real.pi * (m.2 : ℝ) / Ly) := by
  rfl

@[simp, grind =]
theorem sampledWavenumber_fst (Lx Ly : ℝ) (m : ℤ × ℤ) :
    (sampledWavenumber Lx Ly m).1 = 2 * Real.pi * (m.1 : ℝ) / Lx := by
  rfl

@[simp, grind =]
theorem sampledWavenumber_snd (Lx Ly : ℝ) (m : ℤ × ℤ) :
    (sampledWavenumber Lx Ly m).2 = 2 * Real.pi * (m.2 : ℝ) / Ly := by
  rfl

@[simp]
theorem sampledWavenumber_zero (Lx Ly : ℝ) :
    sampledWavenumber Lx Ly (0, 0) = (0, 0) := by
  simp [sampledWavenumber]

/-- Discrete wavenumber lattice index set
$\bm{\varepsilon} = \{(m_x, m_y) \in \mathbb{Z}^2 :
(2\pi m_x / L_x)^2 + (2\pi m_y / L_y)^2 \le k^2\}$, specializing to $\bm{\varepsilon}_T$ for
$(L_{T,x}, L_{T,y})$ and $\bm{\varepsilon}_R$ for $(L_{R,x}, L_{R,y})$. -/
def wavenumberIndexSet (Lx Ly k : ℝ) : Set (ℤ × ℤ) :=
  {m : ℤ × ℤ | (2 * Real.pi * (m.1 : ℝ) / Lx) ^ 2 + (2 * Real.pi * (m.2 : ℝ) / Ly) ^ 2 ≤ k ^ 2}

@[simp, grind =]
theorem mem_wavenumberIndexSet_iff {Lx Ly k : ℝ} {m : ℤ × ℤ} :
    m ∈ wavenumberIndexSet Lx Ly k ↔
      (2 * Real.pi * (m.1 : ℝ) / Lx) ^ 2 + (2 * Real.pi * (m.2 : ℝ) / Ly) ^ 2 ≤ k ^ 2 := by
  rfl

theorem mem_wavenumberIndexSet_iff_sampledWavenumber_mem_disk {Lx Ly k : ℝ} {m : ℤ × ℤ} :
    m ∈ wavenumberIndexSet Lx Ly k ↔ sampledWavenumber Lx Ly m ∈ wavenumberDisk k := by
  rw [mem_wavenumberIndexSet_iff, mem_wavenumberDisk_iff, sampledWavenumber_fst,
    sampledWavenumber_snd]

theorem zero_mem_wavenumberIndexSet (Lx Ly k : ℝ) :
    (0, 0) ∈ wavenumberIndexSet Lx Ly k := by
  simp [wavenumberIndexSet, sq_nonneg]

theorem neg_fst_mem_wavenumberIndexSet_iff {Lx Ly k : ℝ} {mx my : ℤ} :
    (-mx, my) ∈ wavenumberIndexSet Lx Ly k ↔ (mx, my) ∈ wavenumberIndexSet Lx Ly k := by
  simp [wavenumberIndexSet, neg_div]

theorem neg_snd_mem_wavenumberIndexSet_iff {Lx Ly k : ℝ} {mx my : ℤ} :
    (mx, -my) ∈ wavenumberIndexSet Lx Ly k ↔ (mx, my) ∈ wavenumberIndexSet Lx Ly k := by
  simp [wavenumberIndexSet, neg_div]

theorem neg_mem_wavenumberIndexSet_iff {Lx Ly k : ℝ} {m : ℤ × ℤ} :
    -m ∈ wavenumberIndexSet Lx Ly k ↔ m ∈ wavenumberIndexSet Lx Ly k := by
  rcases m with ⟨mx, my⟩
  change (-mx, -my) ∈ wavenumberIndexSet Lx Ly k ↔ (mx, my) ∈ wavenumberIndexSet Lx Ly k
  rw [neg_fst_mem_wavenumberIndexSet_iff, neg_snd_mem_wavenumberIndexSet_iff]

/-- Normalized wavenumber characterization: for $k = 2\pi / \lambda$ with $\lambda > 0$,
$(m_x, m_y) \in \bm{\varepsilon}$ if and only if
$(m_x \lambda / L_x)^2 + (m_y \lambda / L_y)^2 \le 1$. -/
theorem mem_wavenumberIndexSet_wavenumber_iff {Lx Ly wavelength : ℝ} (hw : 0 < wavelength)
    {m : ℤ × ℤ} :
    m ∈ wavenumberIndexSet Lx Ly (wavenumber wavelength) ↔
      ((m.1 : ℝ) * wavelength / Lx) ^ 2 + ((m.2 : ℝ) * wavelength / Ly) ^ 2 ≤ 1 := by
  rw [mem_wavenumberIndexSet_iff, wavenumber_def]
  have h2pi : (0 : ℝ) < (2 * Real.pi / wavelength) ^ 2 := by positivity
  have hw_ne : wavelength ≠ 0 := hw.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_ident :
      (2 * Real.pi * (m.1 : ℝ) / Lx) ^ 2 + (2 * Real.pi * (m.2 : ℝ) / Ly) ^ 2 =
        (((m.1 : ℝ) * wavelength / Lx) ^ 2 + ((m.2 : ℝ) * wavelength / Ly) ^ 2) *
          (2 * Real.pi / wavelength) ^ 2 := by
    field_simp
  rw [h_ident]
  exact ⟨fun h ↦ le_of_mul_le_mul_right (by simpa using h) h2pi,
    fun h ↦ by simpa using mul_le_mul_of_nonneg_right h h2pi.le⟩

/-- Enlarging the physical aperture dimensions $(L_x, L_y)$ enlarges the discrete wavenumber index
set $\bm{\varepsilon}$. -/
theorem wavenumberIndexSet_mono {Lx₁ Lx₂ Ly₁ Ly₂ k : ℝ}
    (hLx₁ : 0 < Lx₁) (hLx : Lx₁ ≤ Lx₂) (hLy₁ : 0 < Ly₁) (hLy : Ly₁ ≤ Ly₂) :
    wavenumberIndexSet Lx₁ Ly₁ k ⊆ wavenumberIndexSet Lx₂ Ly₂ k := by
  intro m hm
  rw [mem_wavenumberIndexSet_iff] at hm ⊢
  have hx : (2 * Real.pi * (m.1 : ℝ) / Lx₂) ^ 2 ≤ (2 * Real.pi * (m.1 : ℝ) / Lx₁) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLx₁ 2)
      (pow_le_pow_left₀ hLx₁.le hLx 2)
  have hy : (2 * Real.pi * (m.2 : ℝ) / Ly₂) ^ 2 ≤ (2 * Real.pi * (m.2 : ℝ) / Ly₁) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLy₁ 2)
      (pow_le_pow_left₀ hLy₁.le hLy 2)
  linarith

/-- Explicit finite set (`Finset (ℤ × ℤ)`) representation of the discrete wavenumber index set
$\bm{\varepsilon} = \{(m_x, m_y) \in \mathbb{Z}^2 :
(2\pi m_x / L_x)^2 + (2\pi m_y / L_y)^2 \le (2\pi / \lambda)^2\}$, constructed by filtering the
integer bounding box $[-\lceil L_x/\lambda \rceil, \lceil L_x/\lambda \rceil] \times
[-\lceil L_y/\lambda \rceil, \lceil L_y/\lambda \rceil]$. -/
noncomputable def wavenumberIndexFinset (Lx Ly wavelength : ℝ) : Finset (ℤ × ℤ) :=
  let bx : ℤ := ⌈Lx / wavelength⌉
  let by_ : ℤ := ⌈Ly / wavelength⌉
  (Finset.Icc (-bx) bx ×ˢ Finset.Icc (-by_) by_).filter fun m : ℤ × ℤ ↦
    (2 * Real.pi * (m.1 : ℝ) / Lx) ^ 2 + (2 * Real.pi * (m.2 : ℝ) / Ly) ^ 2 ≤
      (wavenumber wavelength) ^ 2

private lemma int_mem_Icc_ceil_of_sq_mul_div_le_one {L wavelength : ℝ}
    (hL : 0 < L) (hw : 0 < wavelength) {z : ℤ}
    (hz : ((z : ℝ) * wavelength / L) ^ 2 ≤ 1) :
    z ∈ Finset.Icc (-⌈L / wavelength⌉) ⌈L / wavelength⌉ := by
  have habs_div : |(z : ℝ) * wavelength / L| ≤ 1 := by
    have : |(z : ℝ) * wavelength / L| ^ 2 ≤ 1 ^ 2 := by
      rw [sq_abs, one_pow]
      exact hz
    exact abs_le_of_sq_le_sq' this zero_le_one |>.2
  rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos hL, div_le_one hL] at habs_div
  have habs_z : |(z : ℝ)| ≤ L / wavelength := (le_div_iff₀ hw).mpr habs_div
  have hceil : (z : ℝ) ≤ (⌈L / wavelength⌉ : ℝ) :=
    (le_abs_self (z : ℝ)).trans (habs_z.trans (Int.le_ceil _))
  have hneg_ceil : (-⌈L / wavelength⌉ : ℝ) ≤ (z : ℝ) := by
    have : -(L / wavelength) ≤ (z : ℝ) := neg_le_of_abs_le habs_z
    linarith [Int.le_ceil (L / wavelength)]
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hneg_ceil, by exact_mod_cast hceil⟩

/-- For positive aperture lengths $L_x, L_y > 0$ and wavelength $\lambda > 0$, membership in
`wavenumberIndexFinset Lx Ly wavelength` is equivalent to membership in
`wavenumberIndexSet Lx Ly (wavenumber wavelength)`. -/
@[simp]
theorem mem_wavenumberIndexFinset_iff {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) {m : ℤ × ℤ} :
    m ∈ wavenumberIndexFinset Lx Ly wavelength ↔
      m ∈ wavenumberIndexSet Lx Ly (wavenumber wavelength) := by
  simp only [wavenumberIndexFinset, Finset.mem_filter, Finset.mem_product,
    mem_wavenumberIndexSet_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have hnorm := (mem_wavenumberIndexSet_wavenumber_iff hw).mp h
    have hx : ((m.1 : ℝ) * wavelength / Lx) ^ 2 ≤ 1 := by
      linarith [sq_nonneg ((m.2 : ℝ) * wavelength / Ly)]
    exact int_mem_Icc_ceil_of_sq_mul_div_le_one hLx hw hx
  · have hnorm := (mem_wavenumberIndexSet_wavenumber_iff hw).mp h
    have hy : ((m.2 : ℝ) * wavelength / Ly) ^ 2 ≤ 1 := by
      linarith [sq_nonneg ((m.1 : ℝ) * wavelength / Lx)]
    exact int_mem_Icc_ceil_of_sq_mul_div_le_one hLy hw hy

theorem coe_wavenumberIndexFinset {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) :
    (wavenumberIndexFinset Lx Ly wavelength : Set (ℤ × ℤ)) =
      wavenumberIndexSet Lx Ly (wavenumber wavelength) := by
  ext m
  simp [mem_wavenumberIndexFinset_iff hLx hLy hw]

theorem zero_mem_wavenumberIndexFinset {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) :
    (0, 0) ∈ wavenumberIndexFinset Lx Ly wavelength := by
  rw [mem_wavenumberIndexFinset_iff hLx hLy hw]
  exact zero_mem_wavenumberIndexSet Lx Ly (wavenumber wavelength)

/-- The discrete wavenumber index set $\bm{\varepsilon}$ is always nonempty (contains $(0, 0)$), so
its cardinality $n_T$ or $n_R$ satisfies $n \ge 1$. -/
theorem one_le_card_wavenumberIndexFinset {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) :
    1 ≤ (wavenumberIndexFinset Lx Ly wavelength).card :=
  Finset.card_pos.mpr ⟨(0, 0), zero_mem_wavenumberIndexFinset hLx hLy hw⟩

theorem card_wavenumberIndexFinset_mono {Lx₁ Lx₂ Ly₁ Ly₂ wavelength : ℝ}
    (hLx₁ : 0 < Lx₁) (hLx : Lx₁ ≤ Lx₂) (hLy₁ : 0 < Ly₁) (hLy : Ly₁ ≤ Ly₂)
    (hw : 0 < wavelength) :
    (wavenumberIndexFinset Lx₁ Ly₁ wavelength).card ≤
      (wavenumberIndexFinset Lx₂ Ly₂ wavelength).card := by
  refine Finset.card_le_card fun m hm ↦ ?_
  have hLx₂ : 0 < Lx₂ := lt_of_lt_of_le hLx₁ hLx
  have hLy₂ : 0 < Ly₂ := lt_of_lt_of_le hLy₁ hLy
  rw [mem_wavenumberIndexFinset_iff hLx₁ hLy₁ hw] at hm
  rw [mem_wavenumberIndexFinset_iff hLx₂ hLy₂ hw]
  exact wavenumberIndexSet_mono hLx₁ hLx hLy₁ hLy hm

/-! ### Plane-wave transform matrices, separable coupling, and wavenumber channel capacity -/

/-- Spatial-to-wavenumber plane-wave Fourier transform matrix $\mathbf{\Phi} \in
\mathbb{C}^{N \times n}$ with entries
$\mathbf{\Phi}(i; m_x, m_y) =
\frac{1}{\sqrt{N}} e^{-\mathrm{j}(k_x s_{x,i} + k_y s_{y,i} + k_z s_{z,i})}$,
where $(k_x, k_y) = (2\pi m_x / L_x, 2\pi m_y / L_y)$ and $k_z = \sqrt{k^2 - k_x^2 - k_y^2}$. -/
noncomputable def fourierTransformMatrix {N : ℕ} {ι : Type*}
    (Lx Ly k : ℝ) (pos : Fin N → ℝ × ℝ × ℝ) (m : ι → ℤ × ℤ) :
    Matrix (Fin N) ι ℂ :=
  Matrix.of fun i a ↦
    let kv := sampledWavenumber Lx Ly (m a)
    let kz := longitudinalWavenumber k kv.1 kv.2
    let p := pos i
    (1 / Real.sqrt (N : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((kv.1 * p.1 + kv.2 * p.2.1 + kz * p.2.2 : ℝ) : ℂ))

@[simp, grind =]
theorem fourierTransformMatrix_apply {N : ℕ} {ι : Type*}
    (Lx Ly k : ℝ) (pos : Fin N → ℝ × ℝ × ℝ) (m : ι → ℤ × ℤ) (i : Fin N) (a : ι) :
    fourierTransformMatrix Lx Ly k pos m i a =
      let kv := sampledWavenumber Lx Ly (m a)
      let kz := longitudinalWavenumber k kv.1 kv.2
      let p := pos i
      (1 / Real.sqrt (N : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((kv.1 * p.1 + kv.2 * p.2.1 + kz * p.2.2 : ℝ) : ℂ)) := by
  rfl

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_neg_I_mul_ofReal_mul_self (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : (starRingEnd ℂ) (-Complex.I * (θ : ℂ)) + -Complex.I * (θ : ℂ) = 0 := by
    simp
  rw [h, Complex.exp_zero]

/-- Each entry of the plane-wave Fourier transform matrix $\mathbf{\Phi}$ has modulus
$1 / \sqrt{N}$. -/
theorem norm_fourierTransformMatrix_apply {N : ℕ} {ι : Type*}
    (Lx Ly k : ℝ) (pos : Fin N → ℝ × ℝ × ℝ) (m : ι → ℤ × ℤ) (i : Fin N) (a : ι) :
    ‖fourierTransformMatrix Lx Ly k pos m i a‖ = 1 / Real.sqrt (N : ℝ) := by
  rw [fourierTransformMatrix_apply, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
  have hnonneg : 0 ≤ (1 / Real.sqrt (N : ℝ) : ℝ) := by positivity
  exact_mod_cast Real.norm_of_nonneg hnonneg

/-- Every column of the plane-wave Fourier transform matrix $\mathbf{\Phi}$ has unit Euclidean norm
(($\mathbf{\Phi}^H \mathbf{\Phi})_{a, a} = 1$) whenever $N > 0$. -/
theorem conjTranspose_mul_fourierTransformMatrix_self_diag {N : ℕ} {ι : Type*}
    (hN : 0 < N) (Lx Ly k : ℝ) (pos : Fin N → ℝ × ℝ × ℝ) (m : ι → ℤ × ℤ) (a : ι) :
    ((fourierTransformMatrix Lx Ly k pos m)ᴴ *
      fourierTransformMatrix Lx Ly k pos m) a a = 1 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ i : Fin N,
      (fourierTransformMatrix Lx Ly k pos m)ᴴ a i *
        fourierTransformMatrix Lx Ly k pos m i a = (1 / (N : ℝ) : ℂ) := by
    intro i
    rw [conjTranspose_apply, fourierTransformMatrix_apply]
    set θ : ℝ :=
      (sampledWavenumber Lx Ly (m a)).1 * (pos i).1 +
        (sampledWavenumber Lx Ly (m a)).2 * (pos i).2.1 +
        longitudinalWavenumber k (sampledWavenumber Lx Ly (m a)).1
          (sampledWavenumber Lx Ly (m a)).2 * (pos i).2.2
    have hstar_c : star (1 / Real.sqrt (N : ℝ) : ℂ) = (1 / Real.sqrt (N : ℝ) : ℂ) := by
      simp
    calc star ((1 / Real.sqrt (N : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
          ((1 / Real.sqrt (N : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
        = ((1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ)) *
            (star (Complex.exp (-Complex.I * (θ : ℂ))) *
              Complex.exp (-Complex.I * (θ : ℂ))) := by
          rw [star_mul, hstar_c]
          ring
      _ = (1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ) := by
          rw [star_exp_neg_I_mul_ofReal_mul_self, mul_one]
      _ = (1 / (N : ℝ) : ℂ) := by
          have hreal : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg N)]
          exact_mod_cast hreal
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact mul_one_div_cancel hN_ne

/-- Spatial-domain channel matrix $\mathbf{H} = \sqrt{N_T N_R}\,\mathbf{\Phi}_R \mathbf{H}_a
\mathbf{\Phi}_T^H$ synthesized from the wavenumber-domain channel response $\mathbf{H}_a$ via the
transmit and receive plane-wave transform matrices $\mathbf{\Phi}_T$ and $\mathbf{\Phi}_R$. -/
noncomputable def spatialChannelFromWavenumber {NT NR : ℕ} {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Ha : Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ) :
    Matrix (Fin NR) (Fin NT) ℂ :=
  (Real.sqrt ((NT * NR : ℕ) : ℝ) : ℂ) • (ΦR * Ha * ΦTᴴ)

theorem spatialChannelFromWavenumber_def {NT NR : ℕ} {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Ha : Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ) :
    spatialChannelFromWavenumber ΦR Ha ΦT =
      (Real.sqrt ((NT * NR : ℕ) : ℝ) : ℂ) • (ΦR * Ha * ΦTᴴ) := by
  rfl

@[simp]
theorem spatialChannelFromWavenumber_zero {NT NR : ℕ} {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (ΦT : Matrix (Fin NT) ιT ℂ) :
    spatialChannelFromWavenumber ΦR (0 : Matrix ιR ιT ℂ) ΦT = 0 := by
  simp [spatialChannelFromWavenumber]

/-- Sharp discrete rank bound on the spatial degrees of freedom of a wavenumber-synthesized MIMO
channel: $\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H) \le \min(n_T, n_R)$, where
$n_T = |\iota_T|$ and $n_R = |\iota_R|$ are the discrete transmit and receive wavenumber lattice
cardinalities. -/
theorem spatialDoF_spatialChannelFromWavenumber_le_min
    {NT NR : ℕ} {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Ha : Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ)
    (Q : Matrix (Fin NT) (Fin NT) ℂ) :
    spatialDoF (spatialChannelFromWavenumber ΦR Ha ΦT) Q ≤
      min (Fintype.card ιT) (Fintype.card ιR) := by
  rw [spatialDoF_def, spatialCorrelationMatrix_def, spatialChannelFromWavenumber_def]
  set c : ℂ := (Real.sqrt ((NT * NR : ℕ) : ℝ) : ℂ)
  have hfactor : c • (ΦR * Ha * ΦTᴴ) = ΦR * (c • Ha) * ΦTᴴ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have hle_H :
      ((c • (ΦR * Ha * ΦTᴴ)) * Q * (c • (ΦR * Ha * ΦTᴴ))ᴴ).rank ≤
        (ΦR * (c • Ha)).rank := by
    calc ((c • (ΦR * Ha * ΦTᴴ)) * Q * (c • (ΦR * Ha * ΦTᴴ))ᴴ).rank
        ≤ ((c • (ΦR * Ha * ΦTᴴ)) * Q).rank := rank_mul_le_left _ _
      _ ≤ (c • (ΦR * Ha * ΦTᴴ)).rank := rank_mul_le_left _ _
      _ = (ΦR * (c • Ha) * ΦTᴴ).rank := by rw [hfactor]
      _ ≤ (ΦR * (c • Ha)).rank := rank_mul_le_left _ _
  refine le_min ?_ ?_
  · calc ((c • (ΦR * Ha * ΦTᴴ)) * Q * (c • (ΦR * Ha * ΦTᴴ))ᴴ).rank
        ≤ (ΦR * (c • Ha)).rank := hle_H
      _ ≤ (c • Ha).rank := rank_mul_le_right _ _
      _ ≤ Fintype.card ιT := (c • Ha).rank_le_card_width
  · calc ((c • (ΦR * Ha * ΦTᴴ)) * Q * (c • (ΦR * Ha * ΦTᴴ))ᴴ).rank
        ≤ (ΦR * (c • Ha)).rank := hle_H
      _ ≤ ΦR.rank := rank_mul_le_left _ _
      _ ≤ Fintype.card ιR := ΦR.rank_le_card_width

/-- Separable wavenumber-domain coupling variance
$\sigma^2(m_x, m_y; l_x, l_y) = \sigma_T^2(m_x, m_y)\,\sigma_R^2(l_x, l_y)$ under isotropic
scattering where transmit and receive multipath angle distributions are independent. -/
def separableCouplingVariance {ιT ιR : Type*} (σT_sq : ιT → ℝ) (σR_sq : ιR → ℝ)
    (m : ιT) (l : ιR) : ℝ :=
  σT_sq m * σR_sq l

@[simp, grind =]
theorem separableCouplingVariance_apply {ιT ιR : Type*} (σT_sq : ιT → ℝ) (σR_sq : ιR → ℝ)
    (m : ιT) (l : ιR) :
    separableCouplingVariance σT_sq σR_sq m l = σT_sq m * σR_sq l := by
  rfl

theorem separableCouplingVariance_nonneg {ιT ιR : Type*} {σT_sq : ιT → ℝ} {σR_sq : ιR → ℝ}
    (hT : ∀ m, 0 ≤ σT_sq m) (hR : ∀ l, 0 ≤ σR_sq l) (m : ιT) (l : ιR) :
    0 ≤ separableCouplingVariance σT_sq σR_sq m l :=
  mul_nonneg (hT m) (hR l)

theorem sum_separableCouplingVariance {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    (σT_sq : ιT → ℝ) (σR_sq : ιR → ℝ) :
    (∑ m : ιT, ∑ l : ιR, separableCouplingVariance σT_sq σR_sq m l) =
      (∑ m : ιT, σT_sq m) * (∑ l : ιR, σR_sq l) := by
  simp_rw [separableCouplingVariance, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Separable wavenumber-domain channel factorization
$\mathbf{H}_a = \mathrm{diag}(\bm{\sigma}_R)\,\mathbf{H}_w\,\mathrm{diag}(\bm{\sigma}_T)$. -/
def separableWavenumberChannel {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (σR : ιR → ℂ) (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℂ) : Matrix ιR ιT ℂ :=
  diagonal σR * Hw * diagonal σT

theorem separableWavenumberChannel_def {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (σR : ιR → ℂ) (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℂ) :
    separableWavenumberChannel σR Hw σT = diagonal σR * Hw * diagonal σT := by
  rfl

@[simp, grind =]
theorem separableWavenumberChannel_apply {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (σR : ιR → ℂ) (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℂ) (l : ιR) (m : ιT) :
    separableWavenumberChannel σR Hw σT l m = σR l * Hw l m * σT m := by
  simp [separableWavenumberChannel, mul_diagonal, diagonal_mul]

/-- Uniform wavenumber-domain transmit covariance matrix
$\mathbf{Q} = \frac{1}{n_T}\mathbf{\Phi}_T \mathbf{I}_{n_T} \mathbf{\Phi}_T^H$ allocating equal
power across the $n_T = |\bm{\varepsilon}_T|$ wavenumber streams when channel state information is
unknown at the transmitter. -/
noncomputable def uniformWavenumberCovariance {NT : ℕ} {ιT : Type*} [Fintype ιT]
    (ΦT : Matrix (Fin NT) ιT ℂ) : Matrix (Fin NT) (Fin NT) ℂ :=
  ((1 / (Fintype.card ιT : ℝ) : ℝ) : ℂ) • (ΦT * ΦTᴴ)

theorem uniformWavenumberCovariance_def {NT : ℕ} {ιT : Type*} [Fintype ιT]
    (ΦT : Matrix (Fin NT) ιT ℂ) :
    uniformWavenumberCovariance ΦT =
      ((1 / (Fintype.card ιT : ℝ) : ℝ) : ℂ) • (ΦT * ΦTᴴ) := by
  rfl

theorem posSemidef_uniformWavenumberCovariance {NT : ℕ} {ιT : Type*} [Fintype ιT]
    (ΦT : Matrix (Fin NT) ιT ℂ) :
    (uniformWavenumberCovariance ΦT).PosSemidef := by
  unfold uniformWavenumberCovariance
  have hnonneg : (0 : ℂ) ≤ ((1 / (Fintype.card ιT : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card ιT : ℝ))
  exact (posSemidef_self_mul_conjTranspose ΦT).smul hnonneg

theorem isHermitian_uniformWavenumberCovariance {NT : ℕ} {ιT : Type*} [Fintype ιT]
    (ΦT : Matrix (Fin NT) ιT ℂ) :
    (uniformWavenumberCovariance ΦT).IsHermitian :=
  (posSemidef_uniformWavenumberCovariance ΦT).isHermitian

/-- Under a semi-unitary transmit plane-wave basis
($\mathbf{\Phi}_T^H \mathbf{\Phi}_T = \mathbf{I}$), the spatial correlation matrix
$\mathbf{H}\mathbf{Q}\mathbf{H}^H$ with uniform wavenumber covariance
$\mathbf{Q} = \frac{1}{n_T}\mathbf{\Phi}_T\mathbf{\Phi}_T^H$ reduces to
$\frac{N_T N_R}{n_T} \mathbf{\Phi}_R (\mathbf{H}_a \mathbf{H}_a^H) \mathbf{\Phi}_R^H$. -/
theorem spatialCorrelationMatrix_uniformWavenumberCovariance
    {NT NR : ℕ} {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Ha : Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ)
    (hΦT : ΦTᴴ * ΦT = 1) :
    spatialCorrelationMatrix (spatialChannelFromWavenumber ΦR Ha ΦT)
      (uniformWavenumberCovariance ΦT) =
      (((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ) : ℂ) • (ΦR * (Ha * Haᴴ) * ΦRᴴ) := by
  rw [spatialCorrelationMatrix_def, spatialChannelFromWavenumber_def,
    uniformWavenumberCovariance_def]
  have hconj : ((Real.sqrt ((NT * NR : ℕ) : ℝ) : ℂ) • (ΦR * Ha * ΦTᴴ))ᴴ =
      (Real.sqrt ((NT * NR : ℕ) : ℝ) : ℂ) • (ΦT * Haᴴ * ΦRᴴ) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hconj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmat : ΦR * Ha * ΦTᴴ * (ΦT * ΦTᴴ) * (ΦT * Haᴴ * ΦRᴴ) = ΦR * (Ha * Haᴴ) * ΦRᴴ := by
    calc ΦR * Ha * ΦTᴴ * (ΦT * ΦTᴴ) * (ΦT * Haᴴ * ΦRᴴ)
        = ΦR * Ha * (ΦTᴴ * ΦT) * (ΦTᴴ * ΦT) * Haᴴ * ΦRᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ΦR * (Ha * Haᴴ) * ΦRᴴ := by
          rw [hΦT, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc ΦR Ha Haᴴ]
  rw [hmat]
  congr 1
  have hreal :
      Real.sqrt ((NT * NR : ℕ) : ℝ) * ((1 / (Fintype.card ιT : ℝ)) *
        Real.sqrt ((NT * NR : ℕ) : ℝ)) =
      ((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ) := by
    calc Real.sqrt ((NT * NR : ℕ) : ℝ) * ((1 / (Fintype.card ιT : ℝ)) *
          Real.sqrt ((NT * NR : ℕ) : ℝ))
        = (Real.sqrt ((NT * NR : ℕ) : ℝ) * Real.sqrt ((NT * NR : ℕ) : ℝ)) /
            (Fintype.card ιT : ℝ) := by ring
      _ = ((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hreal

/-- Determinant invariance under semi-unitary transmit and receive plane-wave transforms
($\mathbf{\Phi}_T^H\mathbf{\Phi}_T = \mathbf{I}$,
$\mathbf{\Phi}_R^H\mathbf{\Phi}_R = \mathbf{I}$): for every scalar $\alpha \in \mathbb{C}$,
$\det(\mathbf{I}_{N_R} + \alpha\,\mathbf{H}\mathbf{Q}\mathbf{H}^H) =
\det(\mathbf{I}_{n_R} + \alpha\,\frac{N_T N_R}{n_T}\mathbf{H}_a\mathbf{H}_a^H)$. -/
theorem det_one_add_spatialCorrelation_eq_wavenumber
    {NT NR : ℕ} {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Ha : Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ)
    (hΦT : ΦTᴴ * ΦT = 1) (hΦR : ΦRᴴ * ΦR = 1) (α : ℂ) :
    (1 + α • spatialCorrelationMatrix (spatialChannelFromWavenumber ΦR Ha ΦT)
      (uniformWavenumberCovariance ΦT)).det =
      (1 + α • ((((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ) : ℂ) • (Ha * Haᴴ))).det := by
  rw [spatialCorrelationMatrix_uniformWavenumberCovariance ΦR Ha ΦT hΦT]
  set c : ℂ := (((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ) : ℂ)
  have h1 : α • (c • (ΦR * (Ha * Haᴴ) * ΦRᴴ)) = ΦR * (((α * c) • (Ha * Haᴴ)) * ΦRᴴ) := by
    rw [smul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : (((α * c) • (Ha * Haᴴ)) * ΦRᴴ) * ΦR = α • (c • (Ha * Haᴴ)) := by
    rw [Matrix.mul_assoc, hΦR, Matrix.mul_one, smul_smul]
  rw [h1, Matrix.det_one_add_mul_comm, h2]

/-- Wavenumber-domain capacity matrix
$\mathbf{H}_w \mathrm{diag}(\bm{\sigma}_T \odot \bm{\sigma}_T) \mathbf{H}_w^H
\mathrm{diag}(\bm{\sigma}_R \odot \bm{\sigma}_R)$ appearing in the wavenumber-domain ergodic
channel capacity formula. -/
def wavenumberCapacityMatrix {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT_sq : ιT → ℝ) (σR_sq : ιR → ℝ) : Matrix ιR ιR ℂ :=
  Hw * diagonal (fun m ↦ (σT_sq m : ℂ)) * Hwᴴ * diagonal (fun l ↦ (σR_sq l : ℂ))

theorem wavenumberCapacityMatrix_def {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT_sq : ιT → ℝ) (σR_sq : ιR → ℝ) :
    wavenumberCapacityMatrix Hw σT_sq σR_sq =
      Hw * diagonal (fun m ↦ (σT_sq m : ℂ)) * Hwᴴ * diagonal (fun l ↦ (σR_sq l : ℂ)) := by
  rfl

/-- Symmetrized Hermitian wavenumber correlation matrix
$\mathbf{H}_a \mathbf{H}_a^H = \mathrm{diag}(\bm{\sigma}_R)\,\mathbf{H}_w\,
\mathrm{diag}(\bm{\sigma}_T \odot \bm{\sigma}_T)\,\mathbf{H}_w^H\,\mathrm{diag}(\bm{\sigma}_R)$,
which shares the characteristic polynomial and non-zero eigenvalue spectrum of
`wavenumberCapacityMatrix`. -/
def symmetrizedWavenumberMatrix {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) : Matrix ιR ιR ℂ :=
  diagonal (fun l ↦ (σR l : ℂ)) * Hw *
    diagonal (fun m ↦ ((σT m ^ 2 : ℝ) : ℂ)) * Hwᴴ *
    diagonal (fun l ↦ (σR l : ℂ))

theorem symmetrizedWavenumberMatrix_def {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]
    [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) :
    symmetrizedWavenumberMatrix Hw σT σR =
      diagonal (fun l ↦ (σR l : ℂ)) * Hw *
        diagonal (fun m ↦ ((σT m ^ 2 : ℝ) : ℂ)) * Hwᴴ *
        diagonal (fun l ↦ (σR l : ℂ)) := by
  rfl

private lemma diagonal_ofReal_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) :
    diagonal (fun i ↦ (σ i : ℂ)) * diagonal (fun i ↦ (σ i : ℂ)) =
      diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  push_cast
  ring

/-- The symmetrized wavenumber matrix equals $\mathbf{H}_a \mathbf{H}_a^H$ where
$\mathbf{H}_a = \mathrm{diag}(\bm{\sigma}_R)\mathbf{H}_w\mathrm{diag}(\bm{\sigma}_T)$. -/
theorem symmetrizedWavenumberMatrix_eq_mul_conjTranspose {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) :
    symmetrizedWavenumberMatrix Hw σT σR =
      let Ha := separableWavenumberChannel (fun l ↦ (σR l : ℂ)) Hw (fun m ↦ (σT m : ℂ))
      Ha * Haᴴ := by
  dsimp only
  unfold symmetrizedWavenumberMatrix separableWavenumberChannel
  have hdiagT : (diagonal (fun m ↦ (σT m : ℂ)))ᴴ = diagonal (fun m ↦ (σT m : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    ext m
    simp
  have hdiagR : (diagonal (fun l ↦ (σR l : ℂ)))ᴴ = diagonal (fun l ↦ (σR l : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    ext l
    simp
  rw [conjTranspose_mul, conjTranspose_mul, hdiagT, hdiagR, ← diagonal_ofReal_mul_self σT]
  simp only [Matrix.mul_assoc]

theorem isHermitian_symmetrizedWavenumberMatrix {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) :
    (symmetrizedWavenumberMatrix Hw σT σR).IsHermitian := by
  rw [symmetrizedWavenumberMatrix_eq_mul_conjTranspose]
  exact isHermitian_mul_conjTranspose_self _

theorem posSemidef_symmetrizedWavenumberMatrix {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) :
    (symmetrizedWavenumberMatrix Hw σT σR).PosSemidef := by
  rw [symmetrizedWavenumberMatrix_eq_mul_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

/-- Cyclic invariance of the characteristic polynomial between `symmetrizedWavenumberMatrix`
$\mathrm{diag}(\bm{\sigma}_R)\mathbf{H}_w\mathrm{diag}(\bm{\sigma}_T^2)\mathbf{H}_w^H
\mathrm{diag}(\bm{\sigma}_R)$ and `wavenumberCapacityMatrix`
$\mathbf{H}_w\mathrm{diag}(\bm{\sigma}_T^2)\mathbf{H}_w^H\mathrm{diag}(\bm{\sigma}_R^2)$. -/
theorem charpoly_symmetrizedWavenumberMatrix_eq_charpoly_wavenumberCapacityMatrix
    {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) :
    (symmetrizedWavenumberMatrix Hw σT σR).charpoly =
      (wavenumberCapacityMatrix Hw (fun m ↦ σT m ^ 2) (fun l ↦ σR l ^ 2)).charpoly := by
  unfold symmetrizedWavenumberMatrix wavenumberCapacityMatrix
  rw [Matrix.mul_assoc (diagonal (fun l ↦ (σR l : ℂ))),
    Matrix.mul_assoc (diagonal (fun l ↦ (σR l : ℂ))),
    Matrix.mul_assoc (diagonal (fun l ↦ (σR l : ℂ))),
    Matrix.charpoly_mul_comm (diagonal (fun l ↦ (σR l : ℂ)))]
  simp only [Matrix.mul_assoc, diagonal_ofReal_mul_self]

/-- Equality of traces between `symmetrizedWavenumberMatrix` and `wavenumberCapacityMatrix`. -/
theorem trace_symmetrizedWavenumberMatrix_eq_trace_wavenumberCapacityMatrix
    {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) :
    (symmetrizedWavenumberMatrix Hw σT σR).trace =
      (wavenumberCapacityMatrix Hw (fun m ↦ σT m ^ 2) (fun l ↦ σR l ^ 2)).trace := by
  unfold symmetrizedWavenumberMatrix wavenumberCapacityMatrix
  rw [Matrix.mul_assoc (diagonal (fun l ↦ (σR l : ℂ))),
    Matrix.mul_assoc (diagonal (fun l ↦ (σR l : ℂ))),
    Matrix.mul_assoc (diagonal (fun l ↦ (σR l : ℂ))),
    Matrix.trace_mul_comm (diagonal (fun l ↦ (σR l : ℂ)))]
  simp only [Matrix.mul_assoc, diagonal_ofReal_mul_self]

/-- Determinant invariance $\det(\mathbf{I} + \alpha\,\mathbf{H}_a\mathbf{H}_a^H) =
\det(\mathbf{I} + \alpha\,\mathbf{H}_w\mathrm{diag}(\bm{\sigma}_T^2)\mathbf{H}_w^H
\mathrm{diag}(\bm{\sigma}_R^2))$ between `symmetrizedWavenumberMatrix` and
`wavenumberCapacityMatrix` for any scalar $\alpha \in \mathbb{C}$. -/
theorem det_one_add_symmetrizedWavenumberMatrix_eq_wavenumberCapacityMatrix
    {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) (α : ℂ) :
    (1 + α • symmetrizedWavenumberMatrix Hw σT σR).det =
      (1 + α • wavenumberCapacityMatrix Hw (fun m ↦ σT m ^ 2) (fun l ↦ σR l ^ 2)).det := by
  unfold symmetrizedWavenumberMatrix wavenumberCapacityMatrix
  have h1 :
      α • (diagonal (fun l ↦ (σR l : ℂ)) * Hw * diagonal (fun m ↦ ((σT m ^ 2 : ℝ) : ℂ)) *
        Hwᴴ * diagonal (fun l ↦ (σR l : ℂ))) =
        diagonal (fun l ↦ (σR l : ℂ)) *
          (α • (Hw * diagonal (fun m ↦ ((σT m ^ 2 : ℝ) : ℂ)) * Hwᴴ *
            diagonal (fun l ↦ (σR l : ℂ)))) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have h2 :
      (α • (Hw * diagonal (fun m ↦ ((σT m ^ 2 : ℝ) : ℂ)) * Hwᴴ *
        diagonal (fun l ↦ (σR l : ℂ)))) * diagonal (fun l ↦ (σR l : ℂ)) =
        α • (Hw * diagonal (fun m ↦ ((σT m ^ 2 : ℝ) : ℂ)) * Hwᴴ *
          diagonal (fun l ↦ ((σR l ^ 2 : ℝ) : ℂ))) := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc, diagonal_ofReal_mul_self]
  rw [h1, Matrix.det_one_add_mul_comm, h2]

/-- Instantaneous wavenumber-domain channel capacity
$\sum_{i} \log_2\left(1 + \frac{N_T N_R}{n_T \mu^2}
\tau_i(\mathbf{H}_w \mathrm{diag}(\bm{\sigma}_T \odot \bm{\sigma}_T) \mathbf{H}_w^H
\mathrm{diag}(\bm{\sigma}_R \odot \bm{\sigma}_R))\right)$. -/
noncomputable def instantaneousWavenumberCapacity {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (NT NR : ℕ) (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) (μSq : ℝ) : ℝ :=
  let scale : ℝ := ((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq)
  spectralCapacitySum
    (fun i : ιR ↦ (isHermitian_symmetrizedWavenumberMatrix Hw σT σR).eigenvalues i)
    (1 / scale)

theorem instantaneousWavenumberCapacity_def {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (NT NR : ℕ) (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) (μSq : ℝ) :
    instantaneousWavenumberCapacity NT NR Hw σT σR μSq =
      spectralCapacitySum
        (isHermitian_symmetrizedWavenumberMatrix Hw σT σR).eigenvalues
        (1 / (((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq))) := by
  rfl

theorem instantaneousWavenumberCapacity_nonneg {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR] [Nonempty ιT]
    {NT NR : ℕ} (hNT : 0 < NT) (hNR : 0 < NR)
    (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) {μSq : ℝ} (hμ : 0 < μSq) :
    0 ≤ instantaneousWavenumberCapacity NT NR Hw σT σR μSq := by
  unfold instantaneousWavenumberCapacity
  refine spectralCapacitySum_nonneg
    (fun i ↦ (posSemidef_symmetrizedWavenumberMatrix Hw σT σR).eigenvalues_nonneg i) ?_
  have hcard : (0 : ℝ) < (Fintype.card ιT : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprod : (0 : ℝ) < ((NT * NR : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hNT hNR)
  positivity

/-- Log-determinant representation of `instantaneousWavenumberCapacity` for positive noise
variance $\mu^2 > 0$. -/
theorem instantaneousWavenumberCapacity_eq_logb_re_det {ιT ιR : Type*}
    [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (NT NR : ℕ) (Hw : Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) {μSq : ℝ} (hμ : 0 < μSq) :
    instantaneousWavenumberCapacity NT NR Hw σT σR μSq =
      Real.logb 2
        ((1 + ((((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq) : ℝ) : ℂ) •
          symmetrizedWavenumberMatrix Hw σT σR).det.re) := by
  rw [instantaneousWavenumberCapacity_def]
  set scale : ℝ := ((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq)
  by_cases hscale : 0 < scale
  · have hinv : 0 < 1 / scale := one_div_pos.mpr hscale
    rw [spectralCapacitySum_eq_logb_re_det (posSemidef_symmetrizedWavenumberMatrix Hw σT σR) hinv]
    have hcoeff : ((1 / scale : ℝ) : ℂ)⁻¹ = (scale : ℂ) := by
      rw [← Complex.ofReal_inv, one_div, inv_inv]
    rw [hcoeff]
  · have hnonneg : 0 ≤ scale := by positivity
    have hzero : scale = 0 := le_antisymm (not_lt.mp hscale) hnonneg
    rw [hzero]
    simp [spectralCapacitySum_def]

/-- Exact equivalence between instantaneous spatial-domain channel capacity and instantaneous
wavenumber-domain channel capacity under semi-unitary transmit and receive plane-wave transforms
($\mathbf{\Phi}_T^H\mathbf{\Phi}_T = \mathbf{I}$,
$\mathbf{\Phi}_R^H\mathbf{\Phi}_R = \mathbf{I}$) and positive noise variance $\mu^2 > 0$. -/
theorem instantaneousChannelCapacity_eq_wavenumber
    {NT NR : ℕ} {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Hw : Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ)
    (σT : ιT → ℝ) (σR : ιR → ℝ)
    (hΦT : ΦTᴴ * ΦT = 1) (hΦR : ΦRᴴ * ΦR = 1) {μSq : ℝ} (hμ : 0 < μSq) :
    instantaneousChannelCapacity
      (spatialChannelFromWavenumber ΦR
        (separableWavenumberChannel (fun l ↦ (σR l : ℂ)) Hw (fun m ↦ (σT m : ℂ))) ΦT)
      (uniformWavenumberCovariance ΦT)
      (isHermitian_uniformWavenumberCovariance ΦT) μSq =
      instantaneousWavenumberCapacity NT NR Hw σT σR μSq := by
  rw [instantaneousChannelCapacity_def,
    spectralCapacitySum_eq_logb_re_det
      (posSemidef_spatialCorrelationMatrix _ (posSemidef_uniformWavenumberCovariance ΦT)) hμ,
    det_one_add_spatialCorrelation_eq_wavenumber ΦR _ ΦT hΦT hΦR,
    ← symmetrizedWavenumberMatrix_eq_mul_conjTranspose,
    instantaneousWavenumberCapacity_eq_logb_re_det NT NR Hw σT σR hμ,
    smul_smul]
  have hcoeff :
      (μSq⁻¹ : ℂ) * (((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ) : ℂ) =
        ((((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq) : ℝ) : ℂ) := by
    have hreal :
        μSq⁻¹ * (((NT * NR : ℕ) : ℝ) / (Fintype.card ιT : ℝ)) =
          ((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq) := by
      rw [inv_mul_eq_div, div_div, mul_comm (Fintype.card ιT : ℝ) μSq]
    exact_mod_cast hreal
  rw [hcoeff]

/-- Bridge connecting `instantaneousWavenumberCapacity` to the canonical
`InformationTheory.mimoInstCapacity` of the SNR-scaled wavenumber capacity matrix
$\frac{N_T N_R}{n_T \mu^2}\mathbf{H}_w \mathrm{diag}(\bm{\sigma}_T^2) \mathbf{H}_w^H
\mathrm{diag}(\bm{\sigma}_R^2)$. -/
theorem instantaneousWavenumberCapacity_eq_mimoInstCapacity {ιT : Type*} [Fintype ιT]
    [DecidableEq ιT] {nR : ℕ} (NT NR : ℕ) (Hw : Matrix (Fin nR) ιT ℂ)
    (σT : ιT → ℝ) (σR : Fin nR → ℝ) {μSq : ℝ} (hμ : 0 < μSq) :
    instantaneousWavenumberCapacity NT NR Hw σT σR μSq =
      InformationTheory.mimoInstCapacity
        (((((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq) : ℝ) : ℂ) •
          wavenumberCapacityMatrix Hw (fun m ↦ σT m ^ 2) (fun l ↦ σR l ^ 2)) := by
  rw [instantaneousWavenumberCapacity_eq_logb_re_det NT NR Hw σT σR hμ,
    det_one_add_symmetrizedWavenumberMatrix_eq_wavenumberCapacityMatrix,
    InformationTheory.mimoInstCapacity_def]

/-- Wavenumber-domain ergodic channel capacity
$C = \mathbb{E}\left\{\sum_{i=1}^{\eta_u} \log_2\left(1 + \frac{N_T N_R}{n_T \mu^2}
\tau_i(\mathbf{H}_w \mathrm{diag}(\bm{\sigma}_T \odot \bm{\sigma}_T) \mathbf{H}_w^H
\mathrm{diag}(\bm{\sigma}_R \odot \bm{\sigma}_R))\right)\right\}$. -/
noncomputable def ergodicWavenumberCapacity {Ω : Type*} [MeasureSpace Ω]
    {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (NT NR : ℕ) (Hw : Ω → Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) (μSq : ℝ) : ℝ :=
  ∫ ω, instantaneousWavenumberCapacity NT NR (Hw ω) σT σR μSq

theorem ergodicWavenumberCapacity_def {Ω : Type*} [MeasureSpace Ω]
    {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (NT NR : ℕ) (Hw : Ω → Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) (μSq : ℝ) :
    ergodicWavenumberCapacity NT NR Hw σT σR μSq =
      ∫ ω, instantaneousWavenumberCapacity NT NR (Hw ω) σT σR μSq := by
  rfl

theorem ergodicWavenumberCapacity_nonneg {Ω : Type*} [MeasureSpace Ω]
    {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR] [Nonempty ιT]
    {NT NR : ℕ} (hNT : 0 < NT) (hNR : 0 < NR)
    (Hw : Ω → Matrix ιR ιT ℂ) (σT : ιT → ℝ) (σR : ιR → ℝ) {μSq : ℝ} (hμ : 0 < μSq) :
    0 ≤ ergodicWavenumberCapacity NT NR Hw σT σR μSq :=
  integral_nonneg fun ω ↦ instantaneousWavenumberCapacity_nonneg hNT hNR (Hw ω) σT σR hμ

/-- Exact equivalence between spatial-domain ergodic channel capacity and wavenumber-domain ergodic
channel capacity under semi-unitary transmit and receive plane-wave transforms
($\mathbf{\Phi}_T^H\mathbf{\Phi}_T = \mathbf{I}$,
$\mathbf{\Phi}_R^H\mathbf{\Phi}_R = \mathbf{I}$) and positive noise variance $\mu^2 > 0$. -/
theorem ergodicChannelCapacity_eq_wavenumber {Ω : Type*} [MeasureSpace Ω]
    {NT NR : ℕ} {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] [DecidableEq ιR]
    (ΦR : Matrix (Fin NR) ιR ℂ) (Hw : Ω → Matrix ιR ιT ℂ) (ΦT : Matrix (Fin NT) ιT ℂ)
    (σT : ιT → ℝ) (σR : ιR → ℝ)
    (hΦT : ΦTᴴ * ΦT = 1) (hΦR : ΦRᴴ * ΦR = 1) {μSq : ℝ} (hμ : 0 < μSq) :
    ergodicChannelCapacity
      (fun ω ↦ spatialChannelFromWavenumber ΦR
        (separableWavenumberChannel (fun l ↦ (σR l : ℂ)) (Hw ω) (fun m ↦ (σT m : ℂ))) ΦT)
      (uniformWavenumberCovariance ΦT)
      (isHermitian_uniformWavenumberCovariance ΦT) μSq =
      ergodicWavenumberCapacity NT NR Hw σT σR μSq := by
  rw [ergodicChannelCapacity_def, ergodicWavenumberCapacity_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    instantaneousChannelCapacity_eq_wavenumber ΦR (Hw ω) ΦT σT σR hΦT hΦR hμ)

/-! ### Continuum EDoF upper bound $\eta_u$ -/

/-- Single-side continuum wavenumber degree-of-freedom upper bound
$\lfloor \pi L_x L_y / \lambda^2 \rfloor$ corresponding to the normalized area of the ellipse
$(m_x \lambda / L_x)^2 + (m_y \lambda / L_y)^2 \le 1$. -/
noncomputable def edofUpperBoundSide (Lx Ly wavelength : ℝ) : ℕ :=
  ⌊Real.pi * Lx * Ly / wavelength ^ 2⌋₊

theorem edofUpperBoundSide_def (Lx Ly wavelength : ℝ) :
    edofUpperBoundSide Lx Ly wavelength = ⌊Real.pi * Lx * Ly / wavelength ^ 2⌋₊ := by
  rfl

theorem edofUpperBoundSide_comm (Lx Ly wavelength : ℝ) :
    edofUpperBoundSide Lx Ly wavelength = edofUpperBoundSide Ly Lx wavelength := by
  unfold edofUpperBoundSide
  congr 1
  ring

theorem edofUpperBoundSide_mono {Lx₁ Lx₂ Ly₁ Ly₂ wavelength : ℝ}
    (hLx₁ : 0 ≤ Lx₁) (hLx : Lx₁ ≤ Lx₂) (hLy₁ : 0 ≤ Ly₁) (hLy : Ly₁ ≤ Ly₂) :
    edofUpperBoundSide Lx₁ Ly₁ wavelength ≤ edofUpperBoundSide Lx₂ Ly₂ wavelength := by
  unfold edofUpperBoundSide
  refine Nat.floor_mono ?_
  have hprod : Lx₁ * Ly₁ ≤ Lx₂ * Ly₂ := mul_le_mul hLx hLy hLy₁ (hLx₁.trans hLx)
  have hpi : Real.pi * (Lx₁ * Ly₁) ≤ Real.pi * (Lx₂ * Ly₂) :=
    mul_le_mul_of_nonneg_left hprod Real.pi_nonneg
  rw [mul_assoc Real.pi Lx₁ Ly₁, mul_assoc Real.pi Lx₂ Ly₂]
  exact div_le_div_of_nonneg_right hpi (sq_nonneg wavelength)

/-- Scale invariance of `edofUpperBoundSide` under simultaneous rescaling of aperture lengths and
wavelength $(L_x, L_y, \lambda) \mapsto (c L_x, c L_y, c \lambda)$ for $c \ne 0$. -/
theorem edofUpperBoundSide_scale_invariant {Lx Ly wavelength c : ℝ} (hc : c ≠ 0) :
    edofUpperBoundSide (c * Lx) (c * Ly) (c * wavelength) =
      edofUpperBoundSide Lx Ly wavelength := by
  unfold edofUpperBoundSide
  congr 1
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc Real.pi * (c * Lx) * (c * Ly) / (c * wavelength) ^ 2
      = (c ^ 2 * (Real.pi * Lx * Ly)) / (c ^ 2 * wavelength ^ 2) := by ring
    _ = Real.pi * Lx * Ly / wavelength ^ 2 :=
        mul_div_mul_left (Real.pi * Lx * Ly) (wavelength ^ 2) hc2

/-- Continuum upper bound $\eta_u$ on the effective degrees of freedom (EDoF) of the XL-MIMO
channel:
$\eta_u = \min\left\{\lfloor \pi L_{T,x} L_{T,y} / \lambda^2 \rfloor,
\lfloor \pi L_{R,x} L_{R,y} / \lambda^2 \rfloor\right\}$. -/
noncomputable def edofUpperBound (LTx LTy LRx LRy wavelength : ℝ) : ℕ :=
  min (edofUpperBoundSide LTx LTy wavelength) (edofUpperBoundSide LRx LRy wavelength)

theorem edofUpperBound_def (LTx LTy LRx LRy wavelength : ℝ) :
    edofUpperBound LTx LTy LRx LRy wavelength =
      min (edofUpperBoundSide LTx LTy wavelength) (edofUpperBoundSide LRx LRy wavelength) := by
  rfl

theorem edofUpperBound_symm_sides (LTx LTy LRx LRy wavelength : ℝ) :
    edofUpperBound LTx LTy LRx LRy wavelength =
      edofUpperBound LRx LRy LTx LTy wavelength :=
  min_comm _ _

theorem edofUpperBound_le_left (LTx LTy LRx LRy wavelength : ℝ) :
    edofUpperBound LTx LTy LRx LRy wavelength ≤ edofUpperBoundSide LTx LTy wavelength :=
  min_le_left _ _

theorem edofUpperBound_le_right (LTx LTy LRx LRy wavelength : ℝ) :
    edofUpperBound LTx LTy LRx LRy wavelength ≤ edofUpperBoundSide LRx LRy wavelength :=
  min_le_right _ _

theorem edofUpperBound_mono {LTx₁ LTx₂ LTy₁ LTy₂ LRx₁ LRx₂ LRy₁ LRy₂ wavelength : ℝ}
    (hLTx₁ : 0 ≤ LTx₁) (hLTx : LTx₁ ≤ LTx₂) (hLTy₁ : 0 ≤ LTy₁) (hLTy : LTy₁ ≤ LTy₂)
    (hLRx₁ : 0 ≤ LRx₁) (hLRx : LRx₁ ≤ LRx₂) (hLRy₁ : 0 ≤ LRy₁) (hLRy : LRy₁ ≤ LRy₂) :
    edofUpperBound LTx₁ LTy₁ LRx₁ LRy₁ wavelength ≤
      edofUpperBound LTx₂ LTy₂ LRx₂ LRy₂ wavelength :=
  min_le_min (edofUpperBoundSide_mono hLTx₁ hLTx hLTy₁ hLTy)
    (edofUpperBoundSide_mono hLRx₁ hLRx hLRy₁ hLRy)

theorem edofUpperBound_scale_invariant {LTx LTy LRx LRy wavelength c : ℝ} (hc : c ≠ 0) :
    edofUpperBound (c * LTx) (c * LTy) (c * LRx) (c * LRy) (c * wavelength) =
      edofUpperBound LTx LTy LRx LRy wavelength := by
  simp [edofUpperBound, edofUpperBoundSide_scale_invariant hc]

/-- Exact evaluation $\lfloor 100\pi \rfloor = 314$ from $3.1415 < \pi < 3.1416$. -/
theorem nat_floor_hundred_pi_eq_314 : ⌊100 * Real.pi⌋₊ = 314 := by
  have h1 : (0 : ℝ) ≤ 100 * Real.pi := by positivity
  rw [Nat.floor_eq_iff h1]
  have hgt := Real.pi_gt_d4
  have hlt := Real.pi_lt_d4
  constructor <;> norm_num at * <;> linarith

/-- For the benchmark square aperture $L_{T,x} = L_{T,y} = L_{R,x} = L_{R,y} = 10\lambda$ with
$\lambda > 0$, the EDoF continuum upper bound evaluates to
$\eta_u = \lfloor 100\pi \rfloor = 314$. -/
theorem edofUpperBound_ten_wavelength {wavelength : ℝ} (hw : 0 < wavelength) :
    edofUpperBound (10 * wavelength) (10 * wavelength)
      (10 * wavelength) (10 * wavelength) wavelength = 314 := by
  unfold edofUpperBound edofUpperBoundSide
  rw [min_self]
  have hw2 : wavelength ^ 2 ≠ 0 := pow_ne_zero 2 hw.ne'
  have h_eq : Real.pi * (10 * wavelength) * (10 * wavelength) / wavelength ^ 2 = 100 * Real.pi := by
    calc Real.pi * (10 * wavelength) * (10 * wavelength) / wavelength ^ 2
        = (100 * Real.pi) * wavelength ^ 2 / wavelength ^ 2 := by ring
      _ = 100 * Real.pi := mul_div_cancel_right₀ (100 * Real.pi) hw2
  rw [h_eq, nat_floor_hundred_pi_eq_314]

end Papers.arxiv_2412_14657
