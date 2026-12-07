module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.TranslationalTiling.UniformDensity
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cube Orthogonality, Maximality, Spectra, Packings, and Affine Covers

Foundational theory for orthogonal exponential systems on $Q = [-\frac{1}{2}, \frac{1}{2}]^d$:
closed centered cubes, zero set $G$, box sinc Fourier factorization, orthogonality, maximality,
spectra (including 1D real counterparts via `finOneOfReal`), cube packings and tilings, uniform
density $1$ of spectra, the two-subgroup union lemma (`AddCommGroup`), and the density-zero /
non-spectrality obstruction for finite affine-subspace covers of dimension $k < d$.

## Main declarations

* `MeasureTheory.closedCenteredCube`, `MeasureTheory.closedCenteredInterval`,
  `MeasureTheory.cubeZeroSet`, `MeasureTheory.sincBox`,
  `MeasureTheory.fourierMeasure_closedCenteredCube`,
  `MeasureTheory.fourierMeasure_closedCenteredCube_eq_zero_iff`,
  `MeasureTheory.fourierMeasure_closedCenteredCube_finAddEquivProd`
* `MeasureTheory.IsOrthogonalExpSet`, `MeasureTheory.IsMaximalOrthogonalExpSet`,
  `MeasureTheory.IsSpectrumExpSet`, `MeasureTheory.finOneOfReal`, `MeasureTheory.expBasisFunReal`,
  `MeasureTheory.expBasisLpReal`, `MeasureTheory.IsOrthogonalExpSetReal`,
  `MeasureTheory.IsMaximalOrthogonalExpSetReal`, `MeasureTheory.IsSpectrumExpSetReal`,
  `MeasureTheory.IsSpectralSetReal`,
  `MeasureTheory.isOrthogonalExpSetReal_closedCenteredInterval_iff`,
  `MeasureTheory.isSpectrumExpSetReal_iff_spectralSum_eq_one`
* `MeasureTheory.IsCubePacking`, `MeasureTheory.IsMaximalCubePacking`, `MeasureTheory.IsCubeTiling`,
  `MeasureTheory.isCubePacking_iff_diff_notMem_openUnitCube`,
  `MeasureTheory.IsOrthogonalExpSet.isCubePacking`,
  `MeasureTheory.exists_isCubePacking_not_isOrthogonalExpSet`,
  `MeasureTheory.IsCubeTiling.isMaximalCubePacking`
* `MeasureTheory.integral_norm_fourierMeasure_closedCenteredCube_sq`,
  `MeasureTheory.hasUniformDensity_one_of_isSpectrumExpSet`,
  `MeasureTheory.not_isSpectrumExpSet_of_hasUniformDensity_ne_one`
* `AddCommGroup.sub_subset_left_or_right_of_sub_subset_union`
* `MeasureTheory.IsCoveredByFiniteAffineSubspacesOfDim`,
  `hasUniformDensity_zero_of_isCoveredByFiniteAffineSubspacesOfDim`,
  `MeasureTheory.not_isSpectrumExpSet_of_isCoveredByFiniteAffineSubspacesOfDim`

## Source correspondence

* `main.tex` (`arXiv:2410.12387v2`): §1.1–1.2 (`\label{eqEXPSYS}`,
  `\label{zero-set}`), §2 (`\label{lemG5}`, lines 338–340), and §3–5.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal Function InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-! ### 1. Closed centered cubes, zero sets, and box sinc Fourier transforms -/

section CubesAndZeroSet
/-- The closed centered unit cube $[-\frac{1}{2}, \frac{1}{2}]^d \subset \mathbb{R}^d$. -/
def closedCenteredCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
lemma closedCenteredCube_def (d : ℕ) : closedCenteredCube d =
    {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := rfl
@[simp, grind =] lemma mem_closedCenteredCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCenteredCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := Iff.rfl
/-- `centeredCube d` is contained in `closedCenteredCube d`. -/
lemma centeredCube_subset_closedCenteredCube (d : ℕ) :
    centeredCube d ⊆ closedCenteredCube d := fun _ hx i ↦ Ico_subset_Icc_self (hx i)
/-- The closed centered unit cube $[-\frac{1}{2}, \frac{1}{2}]^d$ is compact. -/
theorem isCompact_closedCenteredCube (d : ℕ) : IsCompact (closedCenteredCube d) := by
  rw [show closedCenteredCube d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) from by
    ext x; simp only [mem_closedCenteredCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
/-- The closed centered unit cube $[-\frac{1}{2}, \frac{1}{2}]^d$ is Borel measurable. -/
theorem measurableSet_closedCenteredCube (d : ℕ) : MeasurableSet (closedCenteredCube d) :=
  (isCompact_closedCenteredCube d).isClosed.measurableSet
/-- The closed centered unit cube $[-\frac{1}{2}, \frac{1}{2}]^d$ has Lebesgue measure $1$. -/
@[simp] theorem volume_closedCenteredCube (d : ℕ) : volume (closedCenteredCube d) = 1 := by
  rw [show closedCenteredCube d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) from by
    ext x; simp only [mem_closedCenteredCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]; norm_num
/-- `centeredCube d` and `closedCenteredCube d` coincide almost everywhere. -/
theorem centeredCube_ae_eq_closedCenteredCube (d : ℕ) :
    centeredCube d =ᵐ[volume] closedCenteredCube d := by
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr (centeredCube_subset_closedCenteredCube d)], ?_⟩
  rw [measure_sdiff (centeredCube_subset_closedCenteredCube d)
    (measurableSet_centeredCube d).nullMeasurableSet (by simp)]; simp
/-- Restricting Lebesgue measure to `centeredCube d` or `closedCenteredCube d` agrees. -/
theorem volume_restrict_centeredCube_eq (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (centeredCube d) =
      volume.restrict (closedCenteredCube d) :=
  Measure.restrict_congr_set (centeredCube_ae_eq_closedCenteredCube d)
/-- Lebesgue measure restricted to `closedCenteredCube d` is a probability measure. -/
instance instIsProbabilityMeasureRestrictClosedCenteredCube (d : ℕ) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (closedCenteredCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_closedCenteredCube]⟩

/-- The closed centered unit interval $[-\frac{1}{2}, \frac{1}{2}] \subset \mathbb{R}$. -/
def closedCenteredInterval : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
lemma closedCenteredInterval_def : closedCenteredInterval = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := rfl
@[simp, grind =] lemma mem_closedCenteredInterval_iff {t : ℝ} :
    t ∈ closedCenteredInterval ↔ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := Iff.rfl
/-- `closedCenteredInterval` is Borel measurable. -/
theorem measurableSet_closedCenteredInterval : MeasurableSet closedCenteredInterval :=
  measurableSet_Icc
/-- The closed centered unit interval $[-\frac{1}{2}, \frac{1}{2}]$ has Lebesgue measure $1$. -/
@[simp] theorem volume_closedCenteredInterval : volume closedCenteredInterval = 1 := by
  rw [closedCenteredInterval_def, Real.volume_Icc]; norm_num

/-- Zero set $G = \{\xi \in \mathbb{R}^d : \exists j,\ \xi_j \in \mathbb{Z} \setminus \{0\}\}$. -/
def cubeZeroSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ j : Fin d, ∃ k : ℤ, k ≠ 0 ∧ ξ j = (k : ℝ)}
lemma cubeZeroSet_def (d : ℕ) : cubeZeroSet d =
    {ξ : EuclideanSpace ℝ (Fin d) | ∃ j : Fin d, ∃ k : ℤ, k ≠ 0 ∧ ξ j = (k : ℝ)} := rfl
@[simp, grind =] lemma mem_cubeZeroSet_iff {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ cubeZeroSet d ↔ ∃ j : Fin d, ∃ k : ℤ, k ≠ 0 ∧ ξ j = (k : ℝ) := Iff.rfl
lemma neg_mem_cubeZeroSet_iff {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} :
    -ξ ∈ cubeZeroSet d ↔ ξ ∈ cubeZeroSet d := by
  simp only [mem_cubeZeroSet_iff, PiLp.neg_apply]
  exact ⟨fun ⟨j, k, hk, h⟩ ↦ ⟨j, -k, neg_ne_zero.mpr hk, by push_cast; linarith⟩,
    fun ⟨j, k, hk, h⟩ ↦ ⟨j, -k, neg_ne_zero.mpr hk, by push_cast; linarith⟩⟩
lemma zero_notMem_cubeZeroSet (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ cubeZeroSet d := by
  rintro ⟨j, k, hk, h⟩; simp only [PiLp.zero_apply] at h; exact hk (by simpa using h.symm)
/-- Coordinate characterization of `cubeZeroSet 1` in dimension $1$. -/
lemma mem_cubeZeroSet_finOne_iff {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ cubeZeroSet 1 ↔ ∃ k : ℤ, k ≠ 0 ∧ ξ 0 = (k : ℝ) := by
  simp only [mem_cubeZeroSet_iff, Fin.exists_fin_one]

/-- The normalized sinc function $\mathrm{sincBox}(u) = \frac{\sin(\pi u)}{\pi u}$ ($1$ at $0$). -/
def sincBox (u : ℝ) : ℝ := if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u)
lemma sincBox_def (u : ℝ) :
    sincBox u = if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u) := rfl
@[simp] lemma sincBox_zero : sincBox 0 = 1 := by simp [sincBox_def]
@[grind =] lemma sincBox_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    sincBox u = Real.sin (Real.pi * u) / (Real.pi * u) := by simp [sincBox_def, hu]
private lemma sincBox_eq_sinc (u : ℝ) : sincBox u = Real.sinc (Real.pi * u) := by
  by_cases hu : u = 0
  · subst hu; simp [Real.sinc_zero]
  · rw [sincBox_of_ne_zero hu, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu)]
@[simp] lemma sincBox_neg (u : ℝ) : sincBox (-u) = sincBox u := by
  rw [sincBox_eq_sinc, sincBox_eq_sinc, mul_neg, Real.sinc_neg]
/-- `sincBox` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_sincBox : Continuous sincBox := by
  rw [show sincBox = fun u ↦ Real.sinc (Real.pi * u) from funext sincBox_eq_sinc]; fun_prop
/-- Uniform bound $|\mathrm{sincBox}(u)| \le 1$ on $\mathbb{R}$. -/
theorem abs_sincBox_le_one (u : ℝ) : |sincBox u| ≤ 1 := by
  rw [sincBox_eq_sinc]; exact Real.abs_sinc_le_one _
/-- Decay bound $|\mathrm{sincBox}(u)| \le (\pi |u|)^{-1}$ for $u \neq 0$. -/
theorem abs_sincBox_le_inv_pi_mul {u : ℝ} (hu : u ≠ 0) :
    |sincBox u| ≤ (Real.pi * |u|)⁻¹ := by
  rw [sincBox_of_ne_zero hu, abs_div, abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (mul_pos Real.pi_pos (abs_pos.mpr hu)).le)
    (Real.abs_sin_le_one _)
@[simp] theorem sincBox_eq_zero_iff {u : ℝ} :
    sincBox u = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ u = (k : ℝ) := by
  by_cases hu : u = 0
  · subst hu; simp only [sincBox_zero, one_ne_zero, false_iff, not_exists, not_and]
    intro k hk h; exact hk (by simpa using h.symm)
  · rw [sincBox_of_ne_zero hu, div_eq_zero_iff]
    have hpiu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    simp only [hpiu, or_false, Real.sin_eq_zero_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, by rw [hk, mul_comm]⟩⟩
    have heq : u = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    exact ⟨k, fun hk0 ↦ hu (by simpa [hk0] using heq), heq⟩
private lemma intervalIntegral_exp_neg_two_pi_I_centered (s : ℝ) :
    ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * s * t : ℝ) * Complex.I) = (sincBox s : ℂ) := by
  by_cases hs : s = 0
  · subst hs; norm_num [sincBox_zero]
  · let c : ℂ := -(2 * Real.pi * s : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hs))) Complex.I_ne_zero
    rw [show (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * s * t : ℝ) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp (c * t) from
        funext fun t ↦ by congr 1; simp only [c]; push_cast; ring,
      integral_exp_mul_complex hc, sincBox_of_ne_zero hs,
      show c * ((1 / 2 : ℝ) : ℂ) = -((Real.pi * s : ℝ) : ℂ) * Complex.I by
        simp only [c]; push_cast; ring,
      show c * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = ((Real.pi * s : ℝ) : ℂ) * Complex.I by
        simp only [c]; push_cast; ring,
      ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    have hpi_s : ((Real.pi * s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hs)
    rw [show (Real.cos (Real.pi * s) + -(Real.sin (Real.pi * s) : ℂ) * Complex.I) -
        (Real.cos (Real.pi * s) + (Real.sin (Real.pi * s) : ℂ) * Complex.I) =
        -(2 * (Real.sin (Real.pi * s) : ℂ) * Complex.I) by ring]
    simp only [c]; push_cast; field_simp [hpi_s, Complex.I_ne_zero]
/-- Explicit product formula for `fourierMeasure (volume.restrict (closedCenteredCube d))`. -/
theorem fourierMeasure_closedCenteredCube {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (volume.restrict (closedCenteredCube d)) ξ =
      ∏ i : Fin d, (sincBox (ξ i) : ℂ) := by
  rw [← volume_restrict_centeredCube_eq, centeredCube_def,
    fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ -(1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
      (fun _ ↦ by norm_num) ξ]
  exact Finset.prod_congr rfl fun i _ ↦ intervalIntegral_exp_neg_two_pi_I_centered (ξ i)
/-- `fourierMeasure (volume.restrict (closedCenteredCube d)) ξ = 0` iff `ξ ∈ cubeZeroSet d`. -/
theorem fourierMeasure_closedCenteredCube_eq_zero_iff {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} :
    fourierMeasure (volume.restrict (closedCenteredCube d)) ξ = 0 ↔ ξ ∈ cubeZeroSet d := by
  rw [fourierMeasure_closedCenteredCube, Finset.prod_eq_zero_iff]
  simp [Complex.ofReal_eq_zero, sincBox_eq_zero_iff]
/-- Product splitting of `fourierMeasure (volume.restrict (closedCenteredCube (n + m)))`. -/
theorem fourierMeasure_closedCenteredCube_finAddEquivProd {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    fourierMeasure (volume.restrict (closedCenteredCube (n + m)))
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm (u, v)) =
      fourierMeasure (volume.restrict (closedCenteredCube n)) u *
        fourierMeasure (volume.restrict (closedCenteredCube m)) v := by
  rw [fourierMeasure_closedCenteredCube, fourierMeasure_closedCenteredCube,
    fourierMeasure_closedCenteredCube, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ congrArg (fun t : ℝ ↦ (sincBox t : ℂ)) ?_ <;>
    simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
end CubesAndZeroSet

/-! ### 2. Orthogonality, maximality, and spectrum predicates -/

section ExpSystems
variable {d : ℕ}
/-- `Λ` is an orthogonal exponential set for `Ω ⊆ ℝ^d`. -/
def IsOrthogonalExpSet (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    ∀ hΩ : volume Ω ≠ ⊤, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
      ⟪expBasisLp Ω hΩ l₁, expBasisLp Ω hΩ l₂⟫_ℂ = 0
lemma isOrthogonalExpSet_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalExpSet Ω Λ = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ hΩ : volume Ω ≠ ⊤, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ⟪expBasisLp Ω hΩ l₁, expBasisLp Ω hΩ l₂⟫_ℂ = 0) := rfl
@[grind =] lemma isOrthogonalExpSet_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsOrthogonalExpSet Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ hΩ : volume Ω ≠ ⊤, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ⟪expBasisLp Ω hΩ l₁, expBasisLp Ω hΩ l₂⟫_ℂ = 0 := Iff.rfl
section OrthProjections
variable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
lemma IsOrthogonalExpSet.measurableSet (h : IsOrthogonalExpSet Ω Λ) : MeasurableSet Ω := h.1
lemma IsOrthogonalExpSet.volume_pos (h : IsOrthogonalExpSet Ω Λ) : 0 < volume Ω := h.2.1
lemma IsOrthogonalExpSet.volume_lt_top (h : IsOrthogonalExpSet Ω Λ) : volume Ω < ⊤ := h.2.2.1
lemma IsOrthogonalExpSet.volume_ne_top (h : IsOrthogonalExpSet Ω Λ) : volume Ω ≠ ⊤ := h.2.2.1.ne
end OrthProjections
private lemma inner_expBasisLp_eq_fourierMeasure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (l₁ l₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪expBasisLp Ω hΩ l₁, expBasisLp Ω hΩ l₂⟫_ℂ = fourierMeasure (volume.restrict Ω) (l₁ - l₂) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [expBasisLp_eq_expCharLp, expBasisLp_eq_expCharLp, inner_expCharLp]; congr 1; abel
/-- Fourier-transform characterization of `IsOrthogonalExpSet`. -/
theorem isOrthogonalExpSet_iff_fourierMeasure {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsOrthogonalExpSet Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → fourierMeasure (volume.restrict Ω) (l₁ - l₂) = 0 := by
  rw [isOrthogonalExpSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hlt ↦
    ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h _ l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  · rw [← inner_expBasisLp_eq_fourierMeasure hlt.ne]; exact h hlt.ne l₁ hl₁ l₂ hl₂ hne
  · rw [inner_expBasisLp_eq_fourierMeasure hlt.ne]; exact h l₁ hl₁ l₂ hl₂ hne
/-- Orthonormality characterization of `IsOrthogonalExpSet` for normalized exponentials. -/
theorem isOrthogonalExpSet_iff_orthonormal {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsOrthogonalExpSet Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ hΩ : volume Ω ≠ ⊤,
        Orthonormal ℂ (fun l : Λ ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hΩ l.1) := by
  rw [isOrthogonalExpSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ and_congr_right fun hlt ↦ ?_
  have hvp : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hc0 : (((volume.real Ω).sqrt : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hvp).ne')
  have hnorm : ∀ l : Λ, ‖((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hlt.ne l.1‖ = 1 := fun l ↦ by
    have hsq : ‖((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hlt.ne l.1‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_expBasisLp_sq, inv_pow, Real.sq_sqrt hvp.le]
      change (volume.real Ω)⁻¹ * volume.real Ω = 1; exact inv_mul_cancel₀ hvp.ne'
    have hn := norm_nonneg (((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hlt.ne l.1); nlinarith
  refine ⟨fun h ↦ ⟨hlt.ne, orthonormal_iff_ite.mpr fun l₁ l₂ ↦ ?_⟩,
      fun ⟨_, horth⟩ _ l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  · by_cases heq : l₁ = l₂
    · subst heq; simp [inner_self_eq_norm_sq_to_K, hnorm]
    · simp only [heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        h hlt.ne l₁.1 l₁.2 l₂.1 l₂.2 (fun hv ↦ heq (Subtype.ext hv)), mul_zero]
  · have h0 := (orthonormal_iff_ite.mp horth) ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
    have hne' : (⟨l₁, hl₁⟩ : Λ) ≠ ⟨l₂, hl₂⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
    have hst : (starRingEnd ℂ) ((volume.real Ω).sqrt : ℂ)⁻¹ = ((volume.real Ω).sqrt : ℂ)⁻¹ := by
      simp
    simp only [hne', ↓reduceIte, inner_smul_left, inner_smul_right, hst, mul_eq_zero] at h0
    rcases h0 with h1 | h2 | h3 <;> [exact absurd h1 hc0; exact absurd h2 hc0; exact h3]
/-- Every orthogonal exponential set on a finite-positive-measure domain `Ω` is countable. -/
theorem IsOrthogonalExpSet.countable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsOrthogonalExpSet Ω Λ) : Λ.Countable := by
  have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict h.volume_pos h.volume_lt_top
  obtain ⟨_, _, _, hf⟩ := isOrthogonalExpSet_iff_fourierMeasure.mp h
  have horth : Orthonormal ℂ (fun l : (-Λ : Set (EuclideanSpace ℝ (Fin d))) ↦
      expCharLp ((volume Ω)⁻¹ • volume.restrict Ω) l.1) := by
    rw [orthonormal_expCharLp_iff]; intro l₁ hl₁ l₂ hl₂ hne
    rw [fourierMeasure_smul, show l₂ - l₁ = (-l₁) - (-l₂) by abel,
      hf (-l₁) hl₁ (-l₂) hl₂ (fun heq ↦ hne (neg_injective heq)), mul_zero]
  simpa using (countable_of_orthonormal_expCharLp _ horth).image Neg.neg
/-- Any subset of an orthogonal exponential set is orthogonal. -/
theorem IsOrthogonalExpSet.mono {Ω Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : Λ₁ ⊆ Λ₂) (h : IsOrthogonalExpSet Ω Λ₂) : IsOrthogonalExpSet Ω Λ₁ :=
  ⟨h.1, h.2.1, h.2.2.1, fun hΩ l₁ hl₁ l₂ hl₂ ↦ h.2.2.2 hΩ l₁ (hsub hl₁) l₂ (hsub hl₂)⟩
/-- Frequency-translation invariance of `IsOrthogonalExpSet`. -/
@[simp] theorem isOrthogonalExpSet_vadd_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) :
    IsOrthogonalExpSet Ω (a +ᵥ Λ) ↔ IsOrthogonalExpSet Ω Λ := by
  simp only [isOrthogonalExpSet_iff_fourierMeasure, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  · simpa [add_sub_add_left_eq_sub] using
      h (a + l₁) (by simpa using hl₁) (a + l₂) (by simpa using hl₂) (by simpa using hne)
  · rw [show l₁ - l₂ = (-a + l₁) - (-a + l₂) by abel]
    exact h (-a + l₁) hl₁ (-a + l₂) hl₂ fun heq ↦ hne (by
      have := congrArg (a + ·) heq; simpa [add_neg_cancel_left] using this)
/-- Characterization of orthogonal sets for `closedCenteredCube d` via `cubeZeroSet d`. -/
theorem isOrthogonalExpSet_closedCenteredCube_iff {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsOrthogonalExpSet (closedCenteredCube d) Λ ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → l₁ - l₂ ∈ cubeZeroSet d := by
  rw [isOrthogonalExpSet_iff_fourierMeasure]
  simp only [measurableSet_closedCenteredCube, volume_closedCenteredCube, zero_lt_one,
    ENNReal.one_lt_top, true_and, fourierMeasure_closedCenteredCube_eq_zero_iff]

/-- `Λ` is a maximal orthogonal exponential set for `Ω`. -/
def IsMaximalOrthogonalExpSet (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOrthogonalExpSet Ω Λ ∧
    ∀ x : EuclideanSpace ℝ (Fin d), x ∉ Λ → ¬ IsOrthogonalExpSet Ω (insert x Λ)
lemma isMaximalOrthogonalExpSet_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaximalOrthogonalExpSet Ω Λ = (IsOrthogonalExpSet Ω Λ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ∉ Λ → ¬ IsOrthogonalExpSet Ω (insert x Λ)) := rfl
@[grind =] lemma isMaximalOrthogonalExpSet_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaximalOrthogonalExpSet Ω Λ ↔ IsOrthogonalExpSet Ω Λ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ∉ Λ → ¬ IsOrthogonalExpSet Ω (insert x Λ) := Iff.rfl
/-- Superset characterization of `IsMaximalOrthogonalExpSet`. -/
theorem isMaximalOrthogonalExpSet_iff_forall_subset {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaximalOrthogonalExpSet Ω Λ ↔ IsOrthogonalExpSet Ω Λ ∧
      ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), IsOrthogonalExpSet Ω Γ → Λ ⊆ Γ → Γ = Λ := by
  rw [isMaximalOrthogonalExpSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Γ hΓ hsub ↦ ?_, fun h x hx hins ↦ ?_⟩
  · refine Set.Subset.antisymm (fun x hxΓ ↦ ?_) hsub
    by_contra hxΛ; exact h x hxΛ (hΓ.mono (Set.insert_subset_iff.mpr ⟨hxΓ, hsub⟩))
  · exact hx (h (insert x Λ) hins (Set.subset_insert x Λ) ▸ Set.mem_insert x Λ)
/-- Frequency-translation invariance of `IsMaximalOrthogonalExpSet`. -/
@[simp] theorem isMaximalOrthogonalExpSet_vadd_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) :
    IsMaximalOrthogonalExpSet Ω (a +ᵥ Λ) ↔ IsMaximalOrthogonalExpSet Ω Λ := by
  rw [isMaximalOrthogonalExpSet_iff, isMaximalOrthogonalExpSet_iff, isOrthogonalExpSet_vadd_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx hins ↦ ?_, fun h x hx hins ↦ ?_⟩
  · refine h (a + x) (fun hm ↦ hx (by simpa [Set.mem_vadd_set_iff_neg_vadd_mem] using hm)) ?_
    rw [show insert (a + x) (a +ᵥ Λ) = a +ᵥ insert x Λ by ext y; simp [Set.vadd_set_insert]]
    exact (isOrthogonalExpSet_vadd_iff a).mpr hins
  · refine h (-a + x) (fun hm ↦ hx ⟨-a + x, hm, by simp⟩) ?_
    rw [show insert (-a + x) Λ = (-a) +ᵥ insert x (a +ᵥ Λ) by
      ext y; simp [Set.vadd_set_insert, vadd_vadd]]
    exact (isOrthogonalExpSet_vadd_iff (-a)).mpr hins
/-- Characterization of maximal orthogonal sets for `closedCenteredCube d` via `cubeZeroSet d`. -/
theorem isMaximalOrthogonalExpSet_closedCenteredCube_iff {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ↔
      IsOrthogonalExpSet (closedCenteredCube d) Λ ∧
        ∀ s : EuclideanSpace ℝ (Fin d), s ∉ Λ → ¬ ∀ l ∈ Λ, s - l ∈ cubeZeroSet d := by
  rw [isMaximalOrthogonalExpSet_iff]
  refine and_congr_right fun horth ↦ forall₂_congr fun s hs ↦ not_congr ?_
  rw [isOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨fun h l hl ↦ h s (Set.mem_insert s Λ) l (Set.mem_insert_of_mem s hl) ?_, fun h ↦ ?_⟩
  · rintro rfl; exact hs hl
  · rw [isOrthogonalExpSet_closedCenteredCube_iff] at horth
    rintro l₁ (rfl | hl₁) l₂ (rfl | hl₂) hne
    · exact absurd rfl hne
    · exact h l₂ hl₂
    · exact neg_mem_cubeZeroSet_iff.mp (by simpa [neg_sub] using h l₁ hl₁)
    · exact horth l₁ hl₁ l₂ hl₂ hne

/-- `Λ` is a spectrum of `Ω` if `{|Ω|^{-1/2} expBasisLp Ω hΩ l : l ∈ Λ}` is a `HilbertBasis`
of `L^2(Ω)`. -/
def IsSpectrumExpSet (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    ∃ (hΩ : volume Ω ≠ ⊤) (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
      ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hΩ l.1
lemma isSpectrumExpSet_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectrumExpSet Ω Λ = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ (hΩ : volume Ω ≠ ⊤) (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
        ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hΩ l.1) := rfl
@[grind =] lemma isSpectrumExpSet_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectrumExpSet Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ (hΩ : volume Ω ≠ ⊤) (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
        ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hΩ l.1 := Iff.rfl
private lemma spectralSum_neg_eq (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ (-Λ) ξ = spectralSum μ Λ (-ξ) := by
  rw [spectralSum_def, spectralSum_def]
  let e : Λ ≃ (-Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨fun l ↦ ⟨-l.1, by simp [l.2]⟩, fun l ↦ ⟨-l.1, Set.mem_neg.mp l.2⟩,
      fun l ↦ Subtype.ext (neg_neg l.1), fun l ↦ Subtype.ext (neg_neg l.1)⟩
  rw [← e.tsum_eq]; refine tsum_congr fun l ↦ ?_
  change ‖fourierMeasure μ (ξ + -l.1)‖ ^ 2 = ‖fourierMeasure μ (-ξ + l.1)‖ ^ 2
  rw [show ξ + -l.1 = -(-ξ + l.1) by abel, fourierMeasure_neg, norm_star]
private lemma isSpectralPair_neg_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ (-Λ) ↔ IsSpectralPair μ Λ := by
  rw [isSpectralPair_iff_spectralSum_eq_one, isSpectralPair_iff_spectralSum_eq_one]
  exact ⟨fun h ξ ↦ by simpa [spectralSum_neg_eq] using h (-ξ),
    fun h ξ ↦ by rw [spectralSum_neg_eq]; exact h (-ξ)⟩
/-- Equivalence between `IsSpectrumExpSet Ω Λ` and `IsSpectralPair` for the normalized
restricted Lebesgue measure on `Ω`. -/
theorem isSpectrumExpSet_iff_isSpectralPair {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectrumExpSet Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ := by
  rw [isSpectrumExpSet_iff]
  refine and_congr_right fun hmeas ↦ and_congr_right fun hpos ↦ and_congr_right fun hlt ↦ ?_
  have hvp : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hlt.ne
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hlt⟩
  have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hlt
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have hinv_r : (volume Ω)⁻¹.toReal = (volume.real Ω)⁻¹ := ENNReal.toReal_inv (volume Ω)
  constructor
  · rintro ⟨hΩ, b, hb⟩; rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ; rw [spectralSum_def]
    have hre := Complex.reCLM.hasSum
      (b.hasSum_inner_mul_inner (expBasisLp Ω hΩ (-ξ)) (expBasisLp Ω hΩ (-ξ)))
    have hterm : ∀ l : Λ, (⟪expBasisLp Ω hΩ (-ξ), b l⟫_ℂ * ⟪b l, expBasisLp Ω hΩ (-ξ)⟫_ℂ).re =
        volume.real Ω * ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 := fun l ↦ by
      rw [hb l, inner_smul_right, inner_smul_left, inner_expBasisLp_eq_fourierMeasure hΩ,
        inner_expBasisLp_eq_fourierMeasure hΩ, show -ξ - l.1 = -(ξ + l.1) by abel,
        show l.1 - -ξ = ξ + l.1 by abel, fourierMeasure_neg, fourierMeasure_smul, hinv_r]
      simp only [Complex.conj_ofReal, map_inv₀, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hvp.le, Complex.ofReal_inv]
      let f0 := fourierMeasure (volume.restrict Ω) (ξ + l.1)
      have hsq : ((volume.real Ω).sqrt : ℂ) * ((volume.real Ω).sqrt : ℂ) = volume.real Ω := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvp.le]
      have hmul : ((volume.real Ω).sqrt : ℂ)⁻¹ * star f0 * (((volume.real Ω).sqrt : ℂ)⁻¹ * f0) =
          ((volume.real Ω)⁻¹ : ℂ) * (f0 * starRingEnd ℂ f0) := by
        rw [← Complex.star_def, show ((volume.real Ω).sqrt : ℂ)⁻¹ * star f0 *
            (((volume.real Ω).sqrt : ℂ)⁻¹ * f0) = (((volume.real Ω).sqrt : ℂ) *
            ((volume.real Ω).sqrt : ℂ))⁻¹ * (f0 * star f0) by ring, hsq]
      rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [f0]; norm_cast; field_simp [hvp.ne']
    have h1 : (⟪expBasisLp Ω hΩ (-ξ), expBasisLp Ω hΩ (-ξ)⟫_ℂ).re = volume.real Ω := by
      rw [← RCLike.re_to_complex, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ,
        norm_expBasisLp_sq]; rfl
    simp only [Complex.reCLM_apply, hterm, h1] at hre
    have hdiv := hre.mul_left (volume.real Ω)⁻¹
    simp_rw [← mul_assoc, inv_mul_cancel₀ hvp.ne', one_mul] at hdiv; exact hdiv.tsum_eq
  · intro hpair
    have horth : Orthonormal ℂ
        (fun l : Λ ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hlt.ne l.1) := by
      refine (isOrthogonalExpSet_iff_orthonormal.mp (isOrthogonalExpSet_iff_fourierMeasure.mpr
        ⟨hmeas, hpos, hlt, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩)).2.2.2.choose_spec
      have h0 := (orthonormal_expCharLp_iff μ Λ).mp hpair.orthonormal l₁ hl₁ l₂ hl₂ hne
      rw [fourierMeasure_smul, hinv_r, mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero] at h0
      rw [show l₁ - l₂ = -(l₂ - l₁) by abel, fourierMeasure_neg, h0.resolve_left hvp.ne', star_zero]
    have hpair_neg := (isSpectralPair_neg_iff μ Λ).mpr hpair
    let v : Λ → Lp ℂ 2 (volume.restrict Ω) :=
      fun l ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hlt.ne l.1
    have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
      rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf
      have hmem_g : MemLp f 2 μ := (Lp.memLp f).smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
      let g : Lp ℂ 2 μ := hmem_g.toLp f
      have hg_orth : ∀ l : (-Λ : Set (EuclideanSpace ℝ (Fin d))), ⟪expCharLp μ l.1, g⟫_ℂ = 0 := by
        intro l
        have hfl : ⟪v ⟨-l.1, Set.mem_neg.mp l.2⟩, f⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨⟨-l.1, _⟩, rfl⟩)
        rw [inner_smul_left, mul_eq_zero] at hfl
        have hfl0 : ⟪expBasisLp Ω hlt.ne (-l.1), f⟫_ℂ = 0 := hfl.resolve_left (by
          simp [Complex.ofReal_eq_zero, (Real.sqrt_pos.mpr hvp).ne'])
        have hae3 : (expBasisLp Ω hlt.ne (-l.1) : _ → ℂ) =ᵐ[volume.restrict Ω] expChar l.1 := by
          filter_upwards [coeFn_expBasisLp Ω hlt.ne (-l.1)] with x hx
          rw [hx, expBasisFun_def, neg_neg]
        rw [L2.inner_def]
        calc ∫ x, ⟪(expCharLp μ l.1 : _ → ℂ) x, (g : _ → ℂ) x⟫_ℂ ∂μ
            = ∫ x, ⟪expChar l.1 x, (f : _ → ℂ) x⟫_ℂ ∂((volume Ω)⁻¹ • volume.restrict Ω) := by
              refine integral_congr_ae ?_
              filter_upwards [expCharLp_ae_eq μ l.1, MemLp.coeFn_toLp hmem_g] with x h1 h2
              rw [h1, h2]
          _ = (volume Ω)⁻¹.toReal • ∫ x, ⟪expChar l.1 x, (f : _ → ℂ) x⟫_ℂ ∂volume.restrict Ω :=
              integral_smul_measure _ _
          _ = (volume Ω)⁻¹.toReal • ⟪expBasisLp Ω hlt.ne (-l.1), f⟫_ℂ := by
              congr 1; rw [L2.inner_def]
              exact integral_congr_ae (hae3.mono fun x hx ↦ by dsimp only; rw [← hx])
          _ = 0 := by rw [hfl0, smul_zero]
      have hg0 : g = 0 := by
        have hmem : g ∈ (Submodule.span ℂ (Set.range
            fun l : (-Λ : Set (EuclideanSpace ℝ (Fin d))) ↦ expCharLp μ l.1))ᗮ :=
          (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ by
            induction hy using Submodule.span_induction with
            | mem _ h => obtain ⟨l, rfl⟩ := h; exact hg_orth l
            | zero => simp
            | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
            | smul a _ _ hx => rw [inner_smul_left, hx, mul_zero]
        rw [← Submodule.orthogonal_closure, hpair_neg.dense_span, Submodule.top_orthogonal_eq_bot,
          Submodule.mem_bot] at hmem; exact hmem
      have hae_f : (f : _ → ℂ) =ᵐ[volume.restrict Ω] 0 := by
        have h3 := (MemLp.coeFn_toLp hmem_g).symm.trans (hg0 ▸ Lp.coeFn_zero ℂ 2 μ)
        rwa [Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr hlt.ne)] at h3
      exact Lp.ext (hae_f.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm)
    exact ⟨hlt.ne, HilbertBasis.mk horth hdense,
      fun l ↦ congrFun (HilbertBasis.coe_mk horth hdense) l⟩
/-- Jorgensen–Pedersen spectral sum criterion for `IsSpectrumExpSet`. -/
theorem isSpectrumExpSet_iff_spectralSum_eq_one {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectrumExpSet Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), spectralSum ((volume Ω)⁻¹ • volume.restrict Ω) Λ ξ = 1 := by
  rw [isSpectrumExpSet_iff_isSpectralPair]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ and_congr_right fun hlt ↦ ?_
  have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hlt
  exact isSpectralPair_iff_spectralSum_eq_one _ _
/-- Every spectrum is an orthogonal exponential set. -/
theorem IsSpectrumExpSet.isOrthogonalExpSet {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSpectrumExpSet Ω Λ) : IsOrthogonalExpSet Ω Λ := by
  obtain ⟨hmeas, hpos, hlt, hΩ, b, hb⟩ := isSpectrumExpSet_iff.mp h
  refine isOrthogonalExpSet_iff_orthonormal.mpr ⟨hmeas, hpos, hlt, hΩ, ?_⟩
  exact (funext fun l ↦ (hb l).symm :
    (fun l : Λ ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hΩ l.1) = b) ▸ b.orthonormal
/-- Every spectrum is a maximal orthogonal exponential set. -/
theorem IsSpectrumExpSet.isMaximalOrthogonalExpSet {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSpectrumExpSet Ω Λ) : IsMaximalOrthogonalExpSet Ω Λ := by
  refine isMaximalOrthogonalExpSet_iff.mpr ⟨h.isOrthogonalExpSet, fun x hx hins ↦ ?_⟩
  obtain ⟨_, hpos, hlt, hΩ, b, hb⟩ := isSpectrumExpSet_iff.mp h
  let v : Lp ℂ 2 (volume.restrict Ω) := ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLp Ω hΩ x
  have hv_zero : v = 0 := by
    apply b.repr.injective; ext l; rw [map_zero, HilbertBasis.repr_apply_apply, hb l]
    have hin := (isOrthogonalExpSet_iff.mp hins).2.2.2 hΩ l.1 (Set.mem_insert_of_mem x l.2)
      x (Set.mem_insert x Λ) (fun heq ↦ hx (heq ▸ l.2))
    simp [v, inner_smul_left, inner_smul_right, hin]
  have hvp : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hsq : ‖v‖ ^ 2 = 1 := by
    dsimp only [v]; rw [norm_smul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_expBasisLp_sq, inv_pow, Real.sq_sqrt hvp.le]
    change (volume.real Ω)⁻¹ * volume.real Ω = 1; exact inv_mul_cancel₀ hvp.ne'
  rw [hv_zero, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq
/-- A domain admitting an exponential spectrum is a spectral set. -/
theorem IsSpectrumExpSet.isSpectralSet {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSpectrumExpSet Ω Λ) : IsSpectralSet Ω := by
  obtain ⟨hmeas, hpos, hlt, hpair⟩ := isSpectrumExpSet_iff_isSpectralPair.mp h
  exact isSpectralSet_iff.mpr ⟨hmeas, hpos, hlt, ⟨Λ, hpair⟩⟩
/-- Frequency-translation invariance of `IsSpectrumExpSet`. -/
@[simp] theorem isSpectrumExpSet_vadd_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) : IsSpectrumExpSet Ω (a +ᵥ Λ) ↔ IsSpectrumExpSet Ω Λ := by
  rw [isSpectrumExpSet_iff_isSpectralPair, isSpectrumExpSet_iff_isSpectralPair]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ and_congr_right fun hlt ↦ ?_
  have himg : a +ᵥ Λ = (a + ·) '' Λ := by ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  have himg' : Λ = (-a + ·) '' (a +ᵥ Λ) := by ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  exact ⟨fun h ↦ himg' ▸ h.image_add_left (-a), fun h ↦ himg ▸ h.image_add_left a⟩
/-- `Set.range (zLatticeVec (d := d))` is a spectrum of `closedCenteredCube d`. -/
theorem isSpectrumExpSet_closedCenteredCube_range_zLatticeVec (d : ℕ) :
    IsSpectrumExpSet (closedCenteredCube d) (Set.range (zLatticeVec (d := d))) := by
  rw [isSpectrumExpSet_iff_isSpectralPair, volume_closedCenteredCube, inv_one, one_smul,
    ← volume_restrict_centeredCube_eq]
  exact ⟨measurableSet_closedCenteredCube d, zero_lt_one, ENNReal.one_lt_top,
    isSpectralPair_restrict_centeredCube d⟩
/-- `zLattice d` is a spectrum of `closedCenteredCube d`. -/
theorem isSpectrumExpSet_closedCenteredCube_zLattice (d : ℕ) :
    IsSpectrumExpSet (closedCenteredCube d) (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [zLattice_def]; exact isSpectrumExpSet_closedCenteredCube_range_zLatticeVec d
/-- Parseval-sum characterization of spectra for `closedCenteredCube d`. -/
theorem isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectrumExpSet (closedCenteredCube d) Λ ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        spectralSum (volume.restrict (closedCenteredCube d)) Λ ξ = 1 := by
  rw [isSpectrumExpSet_iff_spectralSum_eq_one]
  simp [measurableSet_closedCenteredCube, volume_closedCenteredCube]
end ExpSystems

/-! ### 3. Real 1D identifications via `finOneOfReal` -/

section RealOneDim
/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def finOneOfReal : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
lemma finOneOfReal_def (t : ℝ) : finOneOfReal t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl
@[simp, grind =] lemma finOneOfReal_apply (t : ℝ) (i : Fin 1) : finOneOfReal t i = t := rfl
lemma finOneOfReal_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneOfReal.symm x = x 0 := rfl

/-- Positive-sign 1D exponential character `x ↦ exp (2πi ξ x)` on `ℝ`. -/
def expBasisFunReal (ξ x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ))
lemma expBasisFunReal_def (ξ x : ℝ) :
    expBasisFunReal ξ x = Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ)) := rfl
@[simp, grind =] lemma expBasisFunReal_apply (ξ x : ℝ) :
    expBasisFunReal ξ x = Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ)) := rfl
lemma expBasisFun_finOneOfReal (ξ x : ℝ) :
    expBasisFun (finOneOfReal ξ) (finOneOfReal x) = expBasisFunReal ξ x := by
  rw [expBasisFun_eq_exp, expBasisFunReal_apply, PiLp.inner_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, finOneOfReal_apply,
    RCLike.inner_apply, conj_trivial]; rw [mul_comm x ξ]
@[fun_prop] lemma continuous_expBasisFunReal (ξ : ℝ) : Continuous (expBasisFunReal ξ) := by
  unfold expBasisFunReal; fun_prop
lemma norm_expBasisFunReal (ξ x : ℝ) : ‖expBasisFunReal ξ x‖ = 1 := by
  rw [expBasisFunReal_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((ξ * x : ℝ) : ℂ) =
    ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
lemma memLp_expBasisFunReal (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (ξ : ℝ) :
    MemLp (expBasisFunReal ξ) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  exact MemLp.of_bound (continuous_expBasisFunReal ξ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_expBasisFunReal ξ x).le)
/-- The `L^2(Ω)` equivalence class of `expBasisFunReal ξ` on a finite-measure subset `Ω ⊆ ℝ`. -/
def expBasisLpReal (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (ξ : ℝ) : Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_expBasisFunReal Ω hΩ ξ).toLp (expBasisFunReal ξ)
lemma expBasisLpReal_def (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (ξ : ℝ) :
    expBasisLpReal Ω hΩ ξ = (memLp_expBasisFunReal Ω hΩ ξ).toLp (expBasisFunReal ξ) := rfl
lemma coeFn_expBasisLpReal (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (ξ : ℝ) :
    (expBasisLpReal Ω hΩ ξ : ℝ → ℂ) =ᵐ[volume.restrict Ω] expBasisFunReal ξ :=
  (memLp_expBasisFunReal Ω hΩ ξ).coeFn_toLp

/-- `Λ ⊆ ℝ` is an orthogonal exponential set for `Ω ⊆ ℝ`. -/
def IsOrthogonalExpSetReal (Ω Λ : Set ℝ) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    ∀ hΩ : volume Ω ≠ ⊤, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
      ⟪expBasisLpReal Ω hΩ l₁, expBasisLpReal Ω hΩ l₂⟫_ℂ = 0
lemma isOrthogonalExpSetReal_def (Ω Λ : Set ℝ) :
    IsOrthogonalExpSetReal Ω Λ = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ hΩ : volume Ω ≠ ⊤, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ⟪expBasisLpReal Ω hΩ l₁, expBasisLpReal Ω hΩ l₂⟫_ℂ = 0) := rfl
@[grind =] lemma isOrthogonalExpSetReal_iff {Ω Λ : Set ℝ} :
    IsOrthogonalExpSetReal Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ hΩ : volume Ω ≠ ⊤, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ⟪expBasisLpReal Ω hΩ l₁, expBasisLpReal Ω hΩ l₂⟫_ℂ = 0 := Iff.rfl
/-- `Λ ⊆ ℝ` is a maximal orthogonal exponential set for `Ω ⊆ ℝ`. -/
def IsMaximalOrthogonalExpSetReal (Ω Λ : Set ℝ) : Prop :=
  IsOrthogonalExpSetReal Ω Λ ∧ ∀ x : ℝ, x ∉ Λ → ¬ IsOrthogonalExpSetReal Ω (insert x Λ)
lemma isMaximalOrthogonalExpSetReal_def (Ω Λ : Set ℝ) :
    IsMaximalOrthogonalExpSetReal Ω Λ = (IsOrthogonalExpSetReal Ω Λ ∧
      ∀ x : ℝ, x ∉ Λ → ¬ IsOrthogonalExpSetReal Ω (insert x Λ)) := rfl
@[grind =] lemma isMaximalOrthogonalExpSetReal_iff {Ω Λ : Set ℝ} :
    IsMaximalOrthogonalExpSetReal Ω Λ ↔ IsOrthogonalExpSetReal Ω Λ ∧
      ∀ x : ℝ, x ∉ Λ → ¬ IsOrthogonalExpSetReal Ω (insert x Λ) := Iff.rfl
/-- `Λ ⊆ ℝ` is a spectrum of `Ω ⊆ ℝ` in `L^2(Ω)`. -/
def IsSpectrumExpSetReal (Ω Λ : Set ℝ) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    ∃ (hΩ : volume Ω ≠ ⊤) (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
      ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLpReal Ω hΩ l.1
lemma isSpectrumExpSetReal_def (Ω Λ : Set ℝ) :
    IsSpectrumExpSetReal Ω Λ = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ (hΩ : volume Ω ≠ ⊤) (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
        ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLpReal Ω hΩ l.1) := rfl
@[grind =] lemma isSpectrumExpSetReal_iff {Ω Λ : Set ℝ} :
    IsSpectrumExpSetReal Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ (hΩ : volume Ω ≠ ⊤) (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
        ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLpReal Ω hΩ l.1 := Iff.rfl
/-- `Ω ⊆ ℝ` is a spectral set if it is Borel measurable with `0 < volume Ω < ⊤` and admits a
spectrum. -/
def IsSpectralSetReal (Ω : Set ℝ) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ ∃ Λ : Set ℝ, IsSpectrumExpSetReal Ω Λ
lemma isSpectralSetReal_def (Ω : Set ℝ) :
    IsSpectralSetReal Ω = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ Λ : Set ℝ, IsSpectrumExpSetReal Ω Λ) := rfl
@[grind =] lemma isSpectralSetReal_iff {Ω : Set ℝ} :
    IsSpectralSetReal Ω ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ ∃ Λ : Set ℝ, IsSpectrumExpSetReal Ω Λ :=
  Iff.rfl

private lemma volume_image_finOneOfReal (Ω : Set ℝ) : volume (finOneOfReal '' Ω) = volume Ω := by
  have hmap := (finOneOfReal.toMeasurableEquiv.map_apply (μ := volume) (finOneOfReal '' Ω)).symm
  rw [show Measure.map finOneOfReal.toMeasurableEquiv volume = volume from
    finOneOfReal.measurePreserving.map_eq] at hmap
  rw [← hmap, show finOneOfReal.toMeasurableEquiv ⁻¹' (finOneOfReal '' Ω) = Ω by ext t; simp]
private lemma measurableSet_image_finOneOfReal_iff {Ω : Set ℝ} :
    MeasurableSet (finOneOfReal '' Ω) ↔ MeasurableSet Ω :=
  finOneOfReal.toMeasurableEquiv.measurableEmbedding.measurableSet_image
private lemma image_finOneOfReal_symm (S : Set (EuclideanSpace ℝ (Fin 1))) :
    finOneOfReal '' (finOneOfReal.symm '' S) = S := by
  ext x; exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ by rwa [← hyx, finOneOfReal.apply_symm_apply],
    fun hx ↦ ⟨finOneOfReal.symm x, ⟨x, hx, rfl⟩, finOneOfReal.apply_symm_apply x⟩⟩
private def lpFinOneCompEquiv (Ω : Set ℝ) :
    Lp ℂ 2 (volume.restrict (finOneOfReal '' Ω)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  let hf := finOneOfReal.measurePreserving.restrict_image_emb
    finOneOfReal.toMeasurableEquiv.measurableEmbedding Ω
  have hpre : finOneOfReal.symm '' (finOneOfReal '' Ω) = Ω := by ext x; simp
  let hg : MeasurePreserving finOneOfReal.symm (volume.restrict (finOneOfReal '' Ω))
      (volume.restrict Ω) := by
    simpa [hpre] using finOneOfReal.symm.measurePreserving.restrict_image_emb
      finOneOfReal.symm.toMeasurableEquiv.measurableEmbedding (finOneOfReal '' Ω)
  { toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ finOneOfReal hf).toLinearMap
    invFun := Lp.compMeasurePreserving finOneOfReal.symm hg
    left_inv := fun h ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving finOneOfReal hf h) hg,
        hg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving h hf)] with x hx1 hx2
      change (Lp.compMeasurePreserving finOneOfReal.symm hg
        (Lp.compMeasurePreserving finOneOfReal hf h) : EuclideanSpace ℝ (Fin 1) → ℂ) x = h x
      rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢; rw [hx2, finOneOfReal.apply_symm_apply]
    right_inv := fun h ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving finOneOfReal.symm hg h) hf,
        hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving h hg)] with x hx1 hx2
      change (Lp.compMeasurePreserving finOneOfReal hf
        (Lp.compMeasurePreserving finOneOfReal.symm hg h) : ℝ → ℂ) x = h x
      rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢; rw [hx2, finOneOfReal.symm_apply_apply]
    norm_map' := fun h ↦ Lp.norm_compMeasurePreserving h hf }
private lemma lpFinOneCompEquiv_expBasisLp (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (ξ : ℝ) :
    lpFinOneCompEquiv Ω (expBasisLp (finOneOfReal '' Ω)
        (by rwa [volume_image_finOneOfReal]) (finOneOfReal ξ)) = expBasisLpReal Ω hΩ ξ := by
  have hf := finOneOfReal.measurePreserving.restrict_image_emb
    finOneOfReal.toMeasurableEquiv.measurableEmbedding Ω
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (expBasisLp (finOneOfReal '' Ω)
      (by rwa [volume_image_finOneOfReal]) (finOneOfReal ξ)) hf,
    hf.quasiMeasurePreserving.ae_eq_comp (coeFn_expBasisLp (finOneOfReal '' Ω)
      (by rwa [volume_image_finOneOfReal]) (finOneOfReal ξ)),
    coeFn_expBasisLpReal Ω hΩ ξ] with x hx1 hx2 hx3
  change (Lp.compMeasurePreserving finOneOfReal hf _ : ℝ → ℂ) x = _
  rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢; rw [hx2, hx3, expBasisFun_finOneOfReal]
private lemma exists_hilbertBasis_of_equiv {ι₁ ι₂ H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (e : ι₁ ≃ ι₂) {v₁ : ι₁ → H₁} {v₂ : ι₂ → H₂}
    (hv : ∀ i : ι₁, Φ (v₁ i) = v₂ (e i))
    (hb : ∃ b : HilbertBasis ι₁ ℂ H₁, ∀ i, b i = v₁ i) :
    ∃ b : HilbertBasis ι₂ ℂ H₂, ∀ j, b j = v₂ j := by
  obtain ⟨b, hb⟩ := hb
  have horth : Orthonormal ℂ v₂ := by
    rw [show v₂ = Φ ∘ b ∘ e.symm from funext fun j ↦ by simp [hb, hv]]
    exact Φ.toLinearIsometry.orthonormal_comp_iff.mpr (b.orthonormal.comp e.symm e.symm.injective)
  have hdense : (Submodule.span ℂ (Set.range v₂)).topologicalClosure = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    change y ∈ closure (Submodule.span ℂ (Set.range v₂) : Set H₂)
    rw [Metric.mem_closure_iff]; intro ε hε
    have hx : Φ.symm y ∈ closure (Submodule.span ℂ (Set.range (b : ι₁ → H₁)) : Set H₁) := by
      change Φ.symm y ∈ (Submodule.span ℂ (Set.range (b : ι₁ → H₁))).topologicalClosure
      rw [b.dense_span]; trivial
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    have hsub : Submodule.span ℂ (Set.range (b : ι₁ → H₁)) ≤
        Submodule.comap (Φ : H₁ →ₗ[ℂ] H₂) (Submodule.span ℂ (Set.range v₂)) :=
      Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ Submodule.subset_span ⟨e i, by simp [← hi, hb, hv]⟩
    refine ⟨Φ z, hsub hz, ?_⟩
    rw [dist_eq_norm, ← Φ.apply_symm_apply y, ← map_sub, Φ.norm_map, ← dist_eq_norm]; exact hdist
  exact ⟨HilbertBasis.mk horth hdense.ge, fun j ↦ congrFun (HilbertBasis.coe_mk horth hdense.ge) j⟩
/-- Bridge between `IsOrthogonalExpSet` on `ℝ^1` and `IsOrthogonalExpSetReal` on `ℝ`. -/
theorem isOrthogonalExpSet_image_finOneOfReal_iff (Ω Λ : Set ℝ) :
    IsOrthogonalExpSet (finOneOfReal '' Ω) (finOneOfReal '' Λ) ↔ IsOrthogonalExpSetReal Ω Λ := by
  rw [isOrthogonalExpSet_iff, isOrthogonalExpSetReal_iff, measurableSet_image_finOneOfReal_iff]
  have hvol := volume_image_finOneOfReal Ω
  constructor
  · rintro ⟨hm, hpos, hlt, h⟩
    refine ⟨hm, hvol ▸ hpos, hvol ▸ hlt, fun hne l₁ hl₁ l₂ hl₂ hne_l ↦ ?_⟩
    rw [← lpFinOneCompEquiv_expBasisLp Ω hne l₁, ← lpFinOneCompEquiv_expBasisLp Ω hne l₂,
      LinearIsometryEquiv.inner_map_map]
    exact h (hvol ▸ hne) (finOneOfReal l₁) ⟨l₁, hl₁, rfl⟩ (finOneOfReal l₂) ⟨l₂, hl₂, rfl⟩
      (fun heq ↦ hne_l (finOneOfReal.injective heq))
  · rintro ⟨hm, hpos, hlt, h⟩
    refine ⟨hm, hvol.symm ▸ hpos, hvol.symm ▸ hlt, fun hne' _ hl₁ _ hl₂ hn ↦ ?_⟩
    rcases hl₁ with ⟨l₁, hl₁, rfl⟩; rcases hl₂ with ⟨l₂, hl₂, rfl⟩
    rw [← LinearIsometryEquiv.inner_map_map (lpFinOneCompEquiv Ω),
      lpFinOneCompEquiv_expBasisLp Ω (hvol ▸ hne') l₁,
      lpFinOneCompEquiv_expBasisLp Ω (hvol ▸ hne') l₂]
    exact h (hvol ▸ hne') l₁ hl₁ l₂ hl₂ (fun heq ↦ hn (congrArg finOneOfReal heq))
/-- Bridge between `IsOrthogonalExpSet` on `ℝ^1` and `IsOrthogonalExpSetReal`. -/
theorem isOrthogonalExpSet_finOne_iff (Ω Λ : Set (EuclideanSpace ℝ (Fin 1))) :
    IsOrthogonalExpSet Ω Λ ↔
      IsOrthogonalExpSetReal (finOneOfReal.symm '' Ω) (finOneOfReal.symm '' Λ) := by
  rw [← isOrthogonalExpSet_image_finOneOfReal_iff, image_finOneOfReal_symm,
    image_finOneOfReal_symm]
/-- Bridge between `IsMaximalOrthogonalExpSet` on `ℝ^1` and `IsMaximalOrthogonalExpSetReal`. -/
theorem isMaximalOrthogonalExpSet_image_finOneOfReal_iff (Ω Λ : Set ℝ) :
    IsMaximalOrthogonalExpSet (finOneOfReal '' Ω) (finOneOfReal '' Λ) ↔
      IsMaximalOrthogonalExpSetReal Ω Λ := by
  rw [isMaximalOrthogonalExpSet_iff, isMaximalOrthogonalExpSetReal_iff,
    isOrthogonalExpSet_image_finOneOfReal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h t ht h1 ↦ ?_, fun h x hx h1 ↦ ?_⟩
  · refine h (finOneOfReal t) (fun ⟨s, hs, hst⟩ ↦ ht (finOneOfReal.injective hst ▸ hs)) ?_
    rw [← Set.image_insert_eq, isOrthogonalExpSet_image_finOneOfReal_iff]; exact h1
  · refine h (finOneOfReal.symm x) (fun ht ↦ hx ⟨finOneOfReal.symm x, ht, by simp⟩) ?_
    rw [← isOrthogonalExpSet_image_finOneOfReal_iff, Set.image_insert_eq,
      finOneOfReal.apply_symm_apply]; exact h1
/-- Bridge between `IsMaximalOrthogonalExpSet` on `ℝ^1` and `IsMaximalOrthogonalExpSetReal`. -/
theorem isMaximalOrthogonalExpSet_finOne_iff (Ω Λ : Set (EuclideanSpace ℝ (Fin 1))) :
    IsMaximalOrthogonalExpSet Ω Λ ↔
      IsMaximalOrthogonalExpSetReal (finOneOfReal.symm '' Ω) (finOneOfReal.symm '' Λ) := by
  rw [← isMaximalOrthogonalExpSet_image_finOneOfReal_iff, image_finOneOfReal_symm,
    image_finOneOfReal_symm]
/-- Bridge between `IsSpectrumExpSet` on `ℝ^1` and `IsSpectrumExpSetReal` on `ℝ`. -/
theorem isSpectrumExpSet_image_finOneOfReal_iff (Ω Λ : Set ℝ) :
    IsSpectrumExpSet (finOneOfReal '' Ω) (finOneOfReal '' Λ) ↔ IsSpectrumExpSetReal Ω Λ := by
  rw [isSpectrumExpSet_iff, isSpectrumExpSetReal_iff, measurableSet_image_finOneOfReal_iff]
  have hvol := volume_image_finOneOfReal Ω
  have hreal : volume.real (finOneOfReal '' Ω) = volume.real Ω := by simp [Measure.real, hvol]
  let e : (finOneOfReal '' Λ) ≃ Λ := (Equiv.Set.image finOneOfReal Λ finOneOfReal.injective).symm
  have hiff : ∀ (hΩ : volume Ω ≠ ⊤),
      (∃ b : HilbertBasis (finOneOfReal '' Λ) ℂ (Lp ℂ 2 (volume.restrict (finOneOfReal '' Ω))),
        ∀ l, b l = ((volume.real (finOneOfReal '' Ω)).sqrt : ℂ)⁻¹ •
          expBasisLp (finOneOfReal '' Ω) (hvol ▸ hΩ) l.1) ↔
      (∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)),
        ∀ l, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLpReal Ω hΩ l.1) := fun hΩ ↦ by
    have hv : ∀ l : (finOneOfReal '' Λ), (lpFinOneCompEquiv Ω)
        (((volume.real (finOneOfReal '' Ω)).sqrt : ℂ)⁻¹ •
          expBasisLp (finOneOfReal '' Ω) (hvol ▸ hΩ) l.1) =
        ((volume.real Ω).sqrt : ℂ)⁻¹ • expBasisLpReal Ω hΩ (e l).1 := fun l ↦ by
      obtain ⟨t, ht, htl⟩ := l.2
      have hsub : e l = ⟨t, ht⟩ := Subtype.ext (finOneOfReal.injective
        ((congrArg Subtype.val ((Equiv.Set.image finOneOfReal Λ
          finOneOfReal.injective).apply_symm_apply l)).trans htl.symm))
      rw [map_smul, hreal, hsub]; congr 1
      rw [show expBasisLp (finOneOfReal '' Ω) (hvol ▸ hΩ) l.1 =
          expBasisLp (finOneOfReal '' Ω) (by rwa [volume_image_finOneOfReal]) (finOneOfReal t) by
        simp [htl], lpFinOneCompEquiv_expBasisLp]
    refine ⟨exists_hilbertBasis_of_equiv (lpFinOneCompEquiv Ω) e hv,
      exists_hilbertBasis_of_equiv (lpFinOneCompEquiv Ω).symm e.symm fun j ↦ ?_⟩
    apply (lpFinOneCompEquiv Ω).injective
    rw [(lpFinOneCompEquiv Ω).apply_symm_apply, hv, e.apply_symm_apply]
  exact ⟨fun ⟨hm, hp, hf, _, b, hb⟩ ↦
      ⟨hm, hvol ▸ hp, hvol ▸ hf, hvol ▸ hf.ne, (hiff (hvol ▸ hf.ne)).mp ⟨b, hb⟩⟩,
    fun ⟨hm, hp, hf, _, b, hb⟩ ↦
      ⟨hm, hvol.symm ▸ hp, hvol.symm ▸ hf, hvol ▸ hf.ne, (hiff hf.ne).mpr ⟨b, hb⟩⟩⟩
/-- Bridge between `IsSpectrumExpSet` on `ℝ^1` and `IsSpectrumExpSetReal`. -/
theorem isSpectrumExpSet_finOne_iff (Ω Λ : Set (EuclideanSpace ℝ (Fin 1))) :
    IsSpectrumExpSet Ω Λ ↔
      IsSpectrumExpSetReal (finOneOfReal.symm '' Ω) (finOneOfReal.symm '' Λ) := by
  rw [← isSpectrumExpSet_image_finOneOfReal_iff, image_finOneOfReal_symm, image_finOneOfReal_symm]
/-- Bridge between `IsSpectralSet` on `ℝ^1` and `IsSpectralSetReal` on `ℝ`. -/
theorem isSpectralSet_image_finOneOfReal_iff (Ω : Set ℝ) :
    IsSpectralSet (finOneOfReal '' Ω) ↔ IsSpectralSetReal Ω := by
  rw [isSpectralSet_iff, isSpectralSetReal_iff, measurableSet_image_finOneOfReal_iff]
  have hvol := volume_image_finOneOfReal Ω
  constructor
  · rintro ⟨hm, hpos, hlt, Λ', hΛ'⟩
    refine ⟨hm, hvol ▸ hpos, hvol ▸ hlt, finOneOfReal.symm '' Λ',
      (isSpectrumExpSet_image_finOneOfReal_iff Ω _).mp ?_⟩
    rw [image_finOneOfReal_symm, isSpectrumExpSet_iff_isSpectralPair,
      measurableSet_image_finOneOfReal_iff]; exact ⟨hm, hpos, hlt, hΛ'⟩
  · rintro ⟨hm, hpos, hlt, Λ, hΛ⟩
    have hsp := (isSpectrumExpSet_image_finOneOfReal_iff Ω Λ).mpr hΛ
    rw [isSpectrumExpSet_iff_isSpectralPair] at hsp
    exact ⟨hm, hvol.symm ▸ hpos, hvol.symm ▸ hlt, finOneOfReal '' Λ, hsp.2.2.2⟩
/-- Bridge between `IsSpectralSet` on `ℝ^1` and `IsSpectralSetReal`. -/
theorem isSpectralSet_finOne_iff (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    IsSpectralSet Ω ↔ IsSpectralSetReal (finOneOfReal.symm '' Ω) := by
  rw [← isSpectralSet_image_finOneOfReal_iff, image_finOneOfReal_symm]
/-- Every 1D spectrum is an orthogonal exponential set. -/
theorem IsSpectrumExpSetReal.isOrthogonalExpSetReal {Ω Λ : Set ℝ}
    (h : IsSpectrumExpSetReal Ω Λ) : IsOrthogonalExpSetReal Ω Λ :=
  (isOrthogonalExpSet_image_finOneOfReal_iff Ω Λ).mp
    ((isSpectrumExpSet_image_finOneOfReal_iff Ω Λ).mpr h).isOrthogonalExpSet
/-- Every 1D spectrum is a maximal orthogonal exponential set. -/
theorem IsSpectrumExpSetReal.isMaximalOrthogonalExpSetReal {Ω Λ : Set ℝ}
    (h : IsSpectrumExpSetReal Ω Λ) : IsMaximalOrthogonalExpSetReal Ω Λ :=
  (isMaximalOrthogonalExpSet_image_finOneOfReal_iff Ω Λ).mp
    ((isSpectrumExpSet_image_finOneOfReal_iff Ω Λ).mpr h).isMaximalOrthogonalExpSet
/-- A real subset admitting a spectrum is a spectral set. -/
theorem IsSpectrumExpSetReal.isSpectralSetReal {Ω Λ : Set ℝ}
    (h : IsSpectrumExpSetReal Ω Λ) : IsSpectralSetReal Ω := ⟨h.1, h.2.1, h.2.2.1, Λ, h⟩
/-- Characterization of orthogonal exponential sets on `closedCenteredInterval = [-1/2, 1/2]`. -/
theorem isOrthogonalExpSetReal_closedCenteredInterval_iff {Λ : Set ℝ} :
    IsOrthogonalExpSetReal closedCenteredInterval Λ ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → ∃ k : ℤ, k ≠ 0 ∧ l₁ - l₂ = (k : ℝ) := by
  have himg : finOneOfReal '' closedCenteredInterval = closedCenteredCube 1 := by
    ext x; simp only [Set.mem_image, mem_closedCenteredInterval_iff, mem_closedCenteredCube_iff,
      Fin.forall_fin_one]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht, fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩⟩
  rw [← isOrthogonalExpSet_image_finOneOfReal_iff, himg, isOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h _ hl₁' _ hl₂' hne ↦ ?_⟩
  · simpa using (mem_cubeZeroSet_finOne_iff).mp (h (finOneOfReal l₁) ⟨l₁, hl₁, rfl⟩
      (finOneOfReal l₂) ⟨l₂, hl₂, rfl⟩ (fun heq ↦ hne (finOneOfReal.injective heq)))
  · rcases hl₁' with ⟨l₁, hl₁, rfl⟩; rcases hl₂' with ⟨l₂, hl₂, rfl⟩
    rw [mem_cubeZeroSet_finOne_iff]
    simpa using h l₁ hl₁ l₂ hl₂ (fun heq ↦ hne (congrArg finOneOfReal heq))
/-- Parseval-sum characterization of 1D spectra via `finOneOfReal`. -/
theorem isSpectrumExpSetReal_iff_spectralSum_eq_one {Ω Λ : Set ℝ} :
    IsSpectrumExpSetReal Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ ξ : ℝ,
        spectralSum ((volume (finOneOfReal '' Ω))⁻¹ • volume.restrict (finOneOfReal '' Ω))
          (finOneOfReal '' Λ) (finOneOfReal ξ) = 1 := by
  rw [← isSpectrumExpSet_image_finOneOfReal_iff, isSpectrumExpSet_iff_spectralSum_eq_one,
    measurableSet_image_finOneOfReal_iff, volume_image_finOneOfReal]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ξ ↦ h (finOneOfReal ξ), fun h ξ ↦ ?_⟩
  simpa only [finOneOfReal.apply_symm_apply] using h (finOneOfReal.symm ξ)
end RealOneDim

/-! ### 4. Cube packings and tilings -/

section PackingsAndTilings
variable {d : ℕ}
/-- A collection `T` forms a **cube packing** if distinct translates of `closedCenteredCube d`
intersect in measure zero. -/
def IsCubePacking (d : ℕ) (T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
    volume ((t₁ +ᵥ closedCenteredCube d) ∩ (t₂ +ᵥ closedCenteredCube d)) = 0
lemma isCubePacking_def (d : ℕ) (T : Set (EuclideanSpace ℝ (Fin d))) :
    IsCubePacking d T = (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      volume ((t₁ +ᵥ closedCenteredCube d) ∩ (t₂ +ᵥ closedCenteredCube d)) = 0) := rfl
@[grind =] lemma isCubePacking_iff {T : Set (EuclideanSpace ℝ (Fin d))} :
    IsCubePacking d T ↔ ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      volume ((t₁ +ᵥ closedCenteredCube d) ∩ (t₂ +ᵥ closedCenteredCube d)) = 0 := Iff.rfl
/-- Every cube packing is countable. -/
theorem IsCubePacking.countable {T : Set (EuclideanSpace ℝ (Fin d))} (h : IsCubePacking d T) :
    T.Countable := by
  have hpa : Pairwise (AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin d))) on
      fun t : T ↦ t.1 +ᵥ closedCenteredCube d) :=
    fun t₁ t₂ hne ↦ h t₁.1 t₁.2 t₂.1 t₂.2 (fun hv ↦ hne (Subtype.ext hv))
  exact Set.countable_univ_iff.mp <| by
    rw [show (Set.univ : Set T) = {t : T | 0 < volume (t.1 +ᵥ closedCenteredCube d)} by
      ext t; simp [measure_vadd]]
    exact Measure.countable_meas_pos_of_disjoint_iUnion₀
      (fun t : T ↦ ((measurableSet_closedCenteredCube d).const_vadd t.1).nullMeasurableSet) hpa
/-- Any subset of a cube packing is a cube packing. -/
theorem IsCubePacking.mono {T₁ T₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : T₁ ⊆ T₂)
    (h : IsCubePacking d T₂) : IsCubePacking d T₁ :=
  fun t₁ ht₁ t₂ ht₂ ↦ h t₁ (hsub ht₁) t₂ (hsub ht₂)
/-- A cube packing `T` is **maximal** if no point outside `T` can be added. -/
def IsMaximalCubePacking (d : ℕ) (T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCubePacking d T ∧ ∀ x : EuclideanSpace ℝ (Fin d), x ∉ T → ¬ IsCubePacking d (insert x T)
lemma isMaximalCubePacking_def (d : ℕ) (T : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaximalCubePacking d T = (IsCubePacking d T ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ∉ T → ¬ IsCubePacking d (insert x T)) := rfl
@[grind =] lemma isMaximalCubePacking_iff {T : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaximalCubePacking d T ↔ IsCubePacking d T ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ∉ T → ¬ IsCubePacking d (insert x T) := Iff.rfl
/-- A collection `T` forms a **cube tiling** if it is a cube packing covering $\mathbb{R}^d$
almost everywhere. -/
def IsCubeTiling (d : ℕ) (T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCubePacking d T ∧ volume (Set.univ \ ⋃ t ∈ T, t +ᵥ closedCenteredCube d) = 0
lemma isCubeTiling_def (d : ℕ) (T : Set (EuclideanSpace ℝ (Fin d))) :
    IsCubeTiling d T = (IsCubePacking d T ∧
      volume (Set.univ \ ⋃ t ∈ T, t +ᵥ closedCenteredCube d) = 0) := rfl
@[grind =] lemma isCubeTiling_iff {T : Set (EuclideanSpace ℝ (Fin d))} :
    IsCubeTiling d T ↔
      IsCubePacking d T ∧ volume (Set.univ \ ⋃ t ∈ T, t +ᵥ closedCenteredCube d) = 0 := Iff.rfl
lemma IsCubeTiling.isCubePacking {T : Set (EuclideanSpace ℝ (Fin d))} (h : IsCubeTiling d T) :
    IsCubePacking d T := h.1
/-- Any cube tiling determines a translational tiling of `closedCenteredCube d`. -/
theorem IsCubeTiling.isTranslationalTile {T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsCubeTiling d T) : IsTranslationalTile (closedCenteredCube d) :=
  isTranslationalTile_iff.mpr ⟨measurableSet_closedCenteredCube d, by simp, by simp,
    T, h.1.countable, h.1, h.2⟩
private lemma volume_vadd_closedCenteredCube_inter_self (u : EuclideanSpace ℝ (Fin d)) :
    volume ((u +ᵥ closedCenteredCube d) ∩ closedCenteredCube d) =
      ∏ i : Fin d, ENNReal.ofReal (min (1 / 2) (u i + 1 / 2) - max (-(1 / 2)) (u i - 1 / 2)) := by
  have himg : (u +ᵥ closedCenteredCube d) ∩ closedCenteredCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun i : Fin d ↦
        Set.Icc (max (-(1 / 2 : ℝ)) (u i - 1 / 2)) (min (1 / 2 : ℝ) (u i + 1 / 2))) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      mem_closedCenteredCube_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc, Set.mem_preimage,
      Set.mem_univ_pi]
    change (∀ i, -(1 / 2) ≤ -u i + x i ∧ -u i + x i ≤ 1 / 2) ∧
      (∀ i, -(1 / 2) ≤ x i ∧ x i ≤ 1 / 2) ↔ ∀ i, _ ≤ x i ∧ x i ≤ _
    refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨max_le (h2 i).1 (by linarith [(h1 i).1]),
        le_min (h2 i).2 (by linarith [(h1 i).2])⟩,
      fun h ↦ ⟨fun i ↦ ⟨by linarith [(le_max_right _ _).trans (h i).1],
        by linarith [(h i).2.trans (min_le_right _ _)]⟩,
        fun i ↦ ⟨(le_max_left _ _).trans (h i).1, (h i).2.trans (min_le_left _ _)⟩⟩⟩
  rw [himg, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]
/-- A set `T` forms a cube packing iff no nonzero difference `t₁ - t₂` lies in `(-1, 1)^d`. -/
theorem isCubePacking_iff_diff_notMem_openUnitCube {T : Set (EuclideanSpace ℝ (Fin d))} :
    IsCubePacking d T ↔ ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      t₁ - t₂ ∉ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (-1 : ℝ) 1} := by
  rw [isCubePacking_iff]
  refine forall₄_congr fun t₁ _ t₂ _ ↦ imp_congr_right fun _ ↦ ?_
  have hshift : (t₁ +ᵥ closedCenteredCube d) ∩ (t₂ +ᵥ closedCenteredCube d) =
      t₂ +ᵥ (((t₁ - t₂) +ᵥ closedCenteredCube d) ∩ closedCenteredCube d) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩ <;> convert h1 using 1 <;> abel
  rw [hshift, measure_vadd, volume_vadd_closedCenteredCube_inter_self, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, ENNReal.ofReal_eq_zero, sub_nonpos, min_le_iff,
    le_max_iff, Set.mem_ofPred_eq, Set.mem_Ioo, not_forall, not_and, not_lt]
  refine ⟨fun ⟨j, h⟩ ↦ ⟨j, fun hgt ↦ ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
  · have hsub : (t₁ - t₂) j = t₁ j - t₂ j := rfl; rcases h with (h1 | h1) | (h1 | h1) <;> linarith
  · have hsub : (t₁ - t₂) j = t₁ j - t₂ j := rfl
    by_cases hle : t₁ j - t₂ j ≤ -1
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith [hj (lt_of_not_ge hle)]))
/-- Every orthogonal exponential set for `closedCenteredCube d` is a cube packing. -/
theorem IsOrthogonalExpSet.isCubePacking {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsOrthogonalExpSet (closedCenteredCube d) Λ) : IsCubePacking d Λ := by
  rw [isOrthogonalExpSet_closedCenteredCube_iff] at h
  rw [isCubePacking_iff_diff_notMem_openUnitCube]
  intro l₁ hl₁ l₂ hl₂ hne hmem; obtain ⟨j, k, hk, hjk⟩ := h l₁ hl₁ l₂ hl₂ hne
  have hj := hmem j; rw [hjk, Set.mem_Ioo] at hj
  have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩; omega
/-- For $d \ge 1$, there exist cube packings that are not orthogonal exponential sets for
`closedCenteredCube d`. -/
theorem exists_isCubePacking_not_isOrthogonalExpSet (d : ℕ) [NeZero d] :
    ∃ T : Set (EuclideanSpace ℝ (Fin d)),
      IsCubePacking d T ∧ ¬ IsOrthogonalExpSet (closedCenteredCube d) T := by
  let p : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (3 / 2 : ℝ)
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) h0
    simp [p, EuclideanSpace.single] at h0'
  refine ⟨{0, p}, ?_, ?_⟩
  · rw [isCubePacking_iff_diff_notMem_openUnitCube]
    rintro t₁ (rfl | rfl) t₂ (rfl | rfl) hne hmem
    · exact hne rfl
    · have h0 := hmem 0; simp [p, EuclideanSpace.single] at h0; norm_num at h0
    · have h0 := hmem 0; simp [p, EuclideanSpace.single] at h0; norm_num at h0
    · exact hne rfl
  · rw [isOrthogonalExpSet_closedCenteredCube_iff]; intro h
    obtain ⟨j, k, hk, hjk⟩ := h p (Set.mem_insert_of_mem 0 rfl) 0 (Set.mem_insert 0 _) hp_ne
    rw [sub_zero] at hjk
    by_cases hj : j = 0
    · subst hj; simp only [p, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hjk
      have : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
      omega
    · simp only [p, EuclideanSpace.single, PiLp.single_apply, hj, ↓reduceIte] at hjk
      exact hk (Int.cast_eq_zero.mp hjk.symm)
/-- Every cube tiling is a maximal cube packing. -/
theorem IsCubeTiling.isMaximalCubePacking {T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsCubeTiling d T) : IsMaximalCubePacking d T := by
  refine isMaximalCubePacking_iff.mpr ⟨h.1, fun x hx hpack ↦ ?_⟩
  have hnull : volume ((x +ᵥ closedCenteredCube d) ∩ ⋃ t ∈ T, t +ᵥ closedCenteredCube d) = 0 := by
    rw [Set.inter_iUnion₂]
    exact (measure_biUnion_null_iff h.1.countable).mpr fun t ht ↦
      hpack x (Set.mem_insert x T) t (Set.mem_insert_of_mem x ht) (fun heq ↦ hx (heq ▸ ht))
  have hsub : x +ᵥ closedCenteredCube d ⊆
      ((x +ᵥ closedCenteredCube d) ∩ ⋃ t ∈ T, t +ᵥ closedCenteredCube d) ∪
        (Set.univ \ ⋃ t ∈ T, t +ᵥ closedCenteredCube d) := fun y hy ↦ by
    by_cases hm : y ∈ ⋃ t ∈ T, t +ᵥ closedCenteredCube d
    · exact Or.inl ⟨hy, hm⟩
    · exact Or.inr ⟨Set.mem_univ y, hm⟩
  have hle : volume (x +ᵥ closedCenteredCube d) ≤ 0 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, h.2, add_zero]))
  rw [measure_vadd, volume_closedCenteredCube] at hle; exact absurd hle (by simp)
end PackingsAndTilings

/-! ### 5. Uniform density 1 of cube spectra -/

section UniformDensityOne
private lemma lintegral_sincBox_sq_eq_one :
    ∫⁻ u : ℝ, ENNReal.ofReal (sincBox u ^ 2) = 1 := by
  have hspec := isSpectralPair_restrict_centeredCube 1
  have hsum : ∀ t : ℝ, (∑' k : ℤ, ENNReal.ofReal (sincBox (t + k) ^ 2)) = 1 := fun t ↦ by
    have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp hspec (finOneOfReal t)
    rw [spectralSum_def] at hQ
    let e : ℤ ≃ Set.range (zLatticeVec (d := 1)) :=
      (Equiv.funUnique (Fin 1) ℤ).symm.trans (Equiv.ofInjective _ (zLatticeVec_injective 1))
    rw [← e.tsum_eq] at hQ
    have hterm : ∀ k : ℤ, ‖fourierMeasure (volume.restrict (centeredCube 1))
        (finOneOfReal t + (e k).1)‖ ^ 2 = sincBox (t + k) ^ 2 := fun k ↦ by
      rw [volume_restrict_centeredCube_eq, fourierMeasure_closedCenteredCube, Fin.prod_univ_one]
      have hcoord : (finOneOfReal t + (e k).1) 0 = t + k := by simp [e, PiLp.add_apply]
      rw [hcoord, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm] at hQ
    have hs : Summable (fun k : ℤ ↦ sincBox (t + k) ^ 2) := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hQ; norm_num at hQ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hQ, ENNReal.ofReal_one]
  have hmeas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (sincBox u ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_sincBox.pow 2).measurable)
  have hcov : Set.univ = ⋃ k : ℤ, Set.Ico (k : ℝ) (k + 1 : ℝ) := by
    ext u; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ico, true_iff]
    exact ⟨⌊u⌋, Int.floor_le u, Int.lt_floor_add_one u⟩
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Set.Ico (k : ℝ) (k + 1 : ℝ)) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2; exact hne ((Int.floor_eq_iff.mpr h1).symm.trans (Int.floor_eq_iff.mpr h2))
  calc ∫⁻ u : ℝ, ENNReal.ofReal (sincBox u ^ 2)
      = ∫⁻ u in Set.univ, ENNReal.ofReal (sincBox u ^ 2) := (setLIntegral_univ _).symm
    _ = ∑' k : ℤ, ∫⁻ u in Set.Ico (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (sincBox u ^ 2) := by
        rw [hcov]; exact lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj _
    _ = ∑' k : ℤ, ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (sincBox (t + k) ^ 2) := by
        refine tsum_congr fun k ↦ ?_
        rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
          ← lintegral_add_right_eq_self _ (k : ℝ)]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem (Set.mem_Ico.mpr
            ⟨by linarith [ht.1], by linarith [ht.2]⟩), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (fun hmem ↦ ht (Set.mem_Ico.mpr
            ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)), Set.indicator_of_notMem ht]
    _ = ∫⁻ t in Set.Ico (0 : ℝ) 1, ∑' k : ℤ, ENNReal.ofReal (sincBox (t + k) ^ 2) := by
        rw [← lintegral_tsum (f := fun (k : ℤ) (t : ℝ) ↦ ENNReal.ofReal (sincBox (t + k) ^ 2))
          fun k ↦ (hmeas.comp (measurable_id.add_const (k : ℝ))).aemeasurable.restrict]
    _ = ∫⁻ _ in Set.Ico (0 : ℝ) 1, (1 : ℝ≥0∞) := lintegral_congr hsum
    _ = 1 := by simp [Real.volume_Ico]
private lemma integrable_sincBox_sq : Integrable (fun u : ℝ ↦ sincBox u ^ 2) volume := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((continuous_sincBox.pow 2).aestronglyMeasurable) (ae_of_all _ fun _ ↦ sq_nonneg _)).mp ?_
  have h1 : (∫⁻ u : ℝ, ENNReal.ofReal (sincBox u ^ 2)) = 1 := lintegral_sincBox_sq_eq_one
  simpa using h1 ▸ ENNReal.one_ne_top
private lemma integral_sincBox_sq_eq_one : ∫ u : ℝ, sincBox u ^ 2 = 1 := by
  have h1 : ENNReal.ofReal (∫ u : ℝ, sincBox u ^ 2) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_sincBox_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _), lintegral_sincBox_sq_eq_one]
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ENNReal.toReal_one] at h2
/-- $\int_{\mathbb{R}^d} \|\widehat{\mathbf{1}_Q}(\xi)\|^2 \,\mathrm{d}\xi = 1$. -/
theorem integral_norm_fourierMeasure_closedCenteredCube_sq (d : ℕ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure (volume.restrict (closedCenteredCube d)) ξ‖ ^ 2 = 1 := by
  have hprod : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure (volume.restrict (closedCenteredCube d)) ξ‖ ^ 2) =
      fun ξ ↦ ∏ i : Fin d, sincBox (ξ i) ^ 2 := by
    ext ξ; rw [fourierMeasure_closedCenteredCube, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hprod]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  change (∫ ξ : EuclideanSpace ℝ (Fin d), (fun y : Fin d → ℝ ↦ ∏ i : Fin d, sincBox (y i) ^ 2)
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ξ)) = 1
  rw [hmp.integral_comp' (f := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
      (g := fun y : Fin d → ℝ ↦ ∏ i : Fin d, sincBox (y i) ^ 2),
    integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ sincBox u ^ 2),
    integral_sincBox_sq_eq_one, one_pow]
/-- Every spectrum of `closedCenteredCube d` has uniform density $1$. -/
theorem hasUniformDensity_one_of_isSpectrumExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectrumExpSet (closedCenteredCube d) Λ) :
    HasUniformDensity Λ 1 := by
  let H : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ ‖fourierMeasure (volume.restrict (closedCenteredCube d)) ξ‖ ^ 2
  have hH_meas : AEStronglyMeasurable H volume :=
    ((continuous_fourierMeasure
      (volume.restrict (closedCenteredCube d))).norm.pow 2).aestronglyMeasurable
  have hH_nonneg : 0 ≤ᵐ[volume] H := ae_of_all _ fun _ ↦ sq_nonneg _
  have hsum := isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one.mp hΛ
  have htile : TilesAtLevelAE H Λ 1 := TilesAtLevel.tilesAtLevelAE (tilesAtLevel_iff.mpr fun ξ ↦ by
    have hQ := hsum (-ξ); have hs := summable_of_spectralSum_eq_one hQ; rw [spectralSum_def] at hQ
    have heq : (fun s : Λ ↦ H (ξ - s.1)) =
        fun s : Λ ↦ ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (-ξ + s.1)‖ ^ 2 := by
      ext s; dsimp only [H]
      rw [show ξ - s.1 = -(-ξ + s.1) by abel, fourierMeasure_neg, norm_star]
    rw [heq]; exact ⟨hs, hQ⟩)
  have hdens := hasUniformDensity_of_tilesAtLevelAE hH_meas hH_nonneg
    hΛ.isOrthogonalExpSet.countable htile
  have hH_int : Integrable H volume := by
    have hprod : H = fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, sincBox (ξ i) ^ 2 := by
      ext ξ; dsimp only [H]; rw [fourierMeasure_closedCenteredCube, norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hprod]
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
      (Integrable.fintype_prod (ι := Fin d) (μ := fun _ ↦ volume) fun _ ↦ integrable_sincBox_sq)
  have hlint : ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (H ξ) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int hH_nonneg,
      integral_norm_fourierMeasure_closedCenteredCube_sq, ENNReal.ofReal_one]
  rwa [hlint, inv_one, ENNReal.toReal_one] at hdens
/-- No set whose uniform density differs from $1$ can be a spectrum of `closedCenteredCube d`. -/
theorem not_isSpectrumExpSet_of_hasUniformDensity_ne_one {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hD : HasUniformDensity Λ D) (hD1 : D ≠ 1) :
    ¬ IsSpectrumExpSet (closedCenteredCube d) Λ := fun hspec ↦
  hD1 (hD.unique (hasUniformDensity_one_of_isSpectrumExpSet hspec))
end UniformDensityOne

end MeasureTheory

/-! ### 6. Two-subgroup union lemma (`lem:lemG5`) -/

namespace AddCommGroup
/-- If $X - X \subseteq H_1 \cup H_2$ for two additive subgroups $H_1, H_2$ of an abelian group
$H$, then $X - X \subseteq H_1$ or $X - X \subseteq H_2$. -/
theorem sub_subset_left_or_right_of_sub_subset_union {H : Type*} [AddCommGroup H]
    {X : Set H} {H₁ H₂ : AddSubgroup H} (h : X - X ⊆ (H₁ : Set H) ∪ (H₂ : Set H)) :
    X - X ⊆ (H₁ : Set H) ∨ X - X ⊆ (H₂ : Set H) := by
  by_contra hnot; rw [not_or] at hnot; obtain ⟨hnot₁, hnot₂⟩ := hnot
  obtain ⟨z₁, hz₁, hz₁_not⟩ := Set.not_subset.mp hnot₁
  obtain ⟨z₂, hz₂, hz₂_not⟩ := Set.not_subset.mp hnot₂
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Set.mem_sub.mp hz₁
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Set.mem_sub.mp hz₂
  have hx₁y₁_H₂ : x₁ - y₁ ∈ H₂ := (h (Set.sub_mem_sub hx₁ hy₁)).resolve_left hz₁_not
  have hx₂y₂_H₁ : x₂ - y₂ ∈ H₁ := (h (Set.sub_mem_sub hx₂ hy₂)).resolve_right hz₂_not
  rcases h (Set.sub_mem_sub hx₁ hx₂) with hx₁x₂ | hx₁x₂ <;>
    rcases h (Set.sub_mem_sub hy₂ hy₁) with hy₂y₁ | hy₂y₁
  · have hm : x₁ - y₁ ∈ H₁ := by
      convert H₁.add_mem (H₁.add_mem hx₁x₂ hx₂y₂_H₁) hy₂y₁ using 1; abel
    exact hz₁_not hm
  · rcases h (Set.sub_mem_sub hx₂ hy₁) with hx₂y₁ | hx₂y₁
    · have hm : x₁ - y₁ ∈ H₁ := by convert H₁.add_mem hx₁x₂ hx₂y₁ using 1; abel
      exact hz₁_not hm
    · have hm : x₂ - y₂ ∈ H₂ := by convert H₂.sub_mem hx₂y₁ hy₂y₁ using 1; abel
      exact hz₂_not hm
  · rcases h (Set.sub_mem_sub hx₁ hy₂) with hx₁y₂ | hx₁y₂
    · have hm : x₁ - y₁ ∈ H₁ := by convert H₁.add_mem hx₁y₂ hy₂y₁ using 1; abel
      exact hz₁_not hm
    · have hm : x₂ - y₂ ∈ H₂ := by convert H₂.add_mem (H₂.neg_mem hx₁x₂) hx₁y₂ using 1; abel
      exact hz₂_not hm
  · have hm : x₂ - y₂ ∈ H₂ := by
      convert H₂.sub_mem (H₂.add_mem (H₂.neg_mem hx₁x₂) hx₁y₁_H₂) hy₂y₁ using 1; abel
    exact hz₂_not hm
end AddCommGroup

/-! ### 7. Affine-subspace covers and density-zero obstruction -/

namespace MeasureTheory

section AffineCovers
/-- `Λ ⊆ ℝ^d` is covered by finitely many affine subspaces of dimension at most `k`. -/
def IsCoveredByFiniteAffineSubspacesOfDim (d k : ℕ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (S : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    (∀ i, (S i : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Module.finrank ℝ (S i).direction ≤ k) ∧ Λ ⊆ ⋃ i, (S i : Set (EuclideanSpace ℝ (Fin d)))
lemma isCoveredByFiniteAffineSubspacesOfDim_def (d k : ℕ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoveredByFiniteAffineSubspacesOfDim d k Λ =
      (∃ (ι : Type) (_ : Finite ι) (S : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        (∀ i, (S i : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
          Module.finrank ℝ (S i).direction ≤ k) ∧
          Λ ⊆ ⋃ i, (S i : Set (EuclideanSpace ℝ (Fin d)))) := rfl
@[grind =] lemma isCoveredByFiniteAffineSubspacesOfDim_iff {d k : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsCoveredByFiniteAffineSubspacesOfDim d k Λ ↔
      ∃ (ι : Type) (_ : Finite ι) (S : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        (∀ i, (S i : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
          Module.finrank ℝ (S i).direction ≤ k) ∧
          Λ ⊆ ⋃ i, (S i : Set (EuclideanSpace ℝ (Fin d))) := Iff.rfl
/-- Monotonicity of finite affine-subspace covering in the subset and dimension bound. -/
theorem isCoveredByFiniteAffineSubspacesOfDim_mono {d k₁ k₂ : ℕ}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Λ₁ ⊆ Λ₂) (hk : k₁ ≤ k₂)
    (hcov : IsCoveredByFiniteAffineSubspacesOfDim d k₁ Λ₂) :
    IsCoveredByFiniteAffineSubspacesOfDim d k₂ Λ₁ := by
  obtain ⟨ι, hfin, S, hS, hsub⟩ := isCoveredByFiniteAffineSubspacesOfDim_iff.mp hcov
  exact ⟨ι, hfin, S, fun i ↦ ⟨(hS i).1, (hS i).2.trans hk⟩, hΛ.trans hsub⟩
private lemma exists_unit_ortho_of_finrank_lt {d : ℕ}
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hdim : Module.finrank ℝ S.direction < d) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ v ∈ S.directionᗮ := by
  have hne_top : S.direction ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) ↦ Module.finrank ℝ W) htop
    rw [_root_.finrank_top, finrank_euclideanSpace_fin] at hfr; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hne_top ((Submodule.orthogonal_eq_bot_iff).mp hbot))
  refine ⟨‖w‖⁻¹ • w, ?_, S.directionᗮ.smul_mem _ hw⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
private lemma exists_coord_ne_zero_of_norm_eq_one {m : ℕ} {v : EuclideanSpace ℝ (Fin (m + 1))}
    (hv : ‖v‖ = 1) : ∃ j₀ : Fin (m + 1), v j₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hv0 : v = 0 := by ext i; exact hall i
  rw [hv0, norm_zero] at hv; norm_num at hv
private lemma volume_box_inter_affine_slab_le {m : ℕ}
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (hne : (S : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty)
    (hdim : Module.finrank ℝ S.direction < m + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ}, 0 ≤ r →
      volume {y : EuclideanSpace ℝ (Fin (m + 1)) |
        (∀ j, y j ∈ Set.Icc (x j - 1 / 2) (x j + r + 1 / 2)) ∧
          ∃ t ∈ S, y ∈ t +ᵥ closedCenteredCube (m + 1)} ≤ ENNReal.ofReal (C * (r + 1) ^ m) := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_ortho_of_finrank_lt S hdim
  obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero_of_norm_eq_one hv_norm
  let R : ℝ := ((m + 1 : ℝ) / 2) / |v j₀|
  refine ⟨2 * R, by positivity, fun x r hr ↦ ?_⟩
  let B := {y : EuclideanSpace ℝ (Fin (m + 1)) |
    (∀ j, y j ∈ Set.Icc (x j - 1 / 2) (x j + r + 1 / 2)) ∧
      ∃ t ∈ S, y ∈ t +ᵥ closedCenteredCube (m + 1)}
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j₀)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j₀).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  let Qrest : Set (Fin m → ℝ) := Set.univ.pi fun i : Fin m ↦
    Set.Icc (x (j₀.succAbove i) - 1 / 2) (x (j₀.succAbove i) + r + 1 / 2)
  let center : (Fin m → ℝ) → ℝ := fun z ↦
    (⟪v, p₀⟫_ℝ - ∑ i : Fin m, v (j₀.succAbove i) * z i) / v j₀
  let T : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.2 ∈ Qrest ∧ p.1 ∈ Set.Icc (center p.2 - R) (center p.2 + R)}
  have hB_sub : B ⊆ e ⁻¹' T := fun y ⟨hy_box, t, htS, hy_cube⟩ ↦ by
    have hinner_tp : ⟪v, t⟫_ℝ = ⟪v, p₀⟫_ℝ := by
      have h0 : ⟪t - p₀, v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hv_orth _ (AffineSubspace.vsub_mem_direction htS hp₀)
      rw [real_inner_comm, inner_sub_right, sub_eq_zero] at h0; exact h0
    have hy_sub : y - t ∈ closedCenteredCube (m + 1) := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm] using hy_cube
    have hinner_yt : |⟪v, y - t⟫_ℝ| ≤ (m + 1 : ℝ) / 2 := by
      rw [PiLp.inner_apply]
      calc |∑ j : Fin (m + 1), ⟪v j, (y - t) j⟫_ℝ|
          ≤ ∑ j : Fin (m + 1), |⟪v j, (y - t) j⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (m + 1), (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial, abs_mul]
            have hvj : |v j| ≤ 1 := by
              have hle := PiLp.norm_apply_le v j; rwa [Real.norm_eq_abs, hv_norm] at hle
            have hm := mem_closedCenteredCube_iff.mp hy_sub j
            have hyj : |(y - t) j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
            nlinarith [abs_nonneg (v j), abs_nonneg ((y - t) j)]
        _ = (m + 1 : ℝ) / 2 := by simp; ring
    have hinner_diff : |⟪v, y⟫_ℝ - ⟪v, p₀⟫_ℝ| ≤ (m + 1 : ℝ) / 2 := by
      rwa [← hinner_tp, ← inner_sub_right]
    have hcoord_split : ⟪v, y⟫_ℝ =
        v j₀ * y j₀ + ∑ i : Fin m, v (j₀.succAbove i) * y (j₀.succAbove i) := by
      rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ j₀]; simp [RCLike.inner_apply, mul_comm]
    have he1 : (e y).1 = y j₀ := rfl
    have he2 : (e y).2 = fun i : Fin m ↦ y (j₀.succAbove i) := rfl
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · rw [he2]; exact hy_box (j₀.succAbove i)
    · have hmul : v j₀ * (y j₀ - center (fun i : Fin m ↦ y (j₀.succAbove i))) =
          ⟪v, y⟫_ℝ - ⟪v, p₀⟫_ℝ := by
        dsimp only [center]; field_simp [hj₀]; linarith [hcoord_split]
      have hdist : |y j₀ - center (fun i : Fin m ↦ y (j₀.succAbove i))| ≤ R := by
        rw [show y j₀ - center (fun i : Fin m ↦ y (j₀.succAbove i)) =
            (⟪v, y⟫_ℝ - ⟪v, p₀⟫_ℝ) / v j₀ by rw [← hmul]; field_simp [hj₀], abs_div]
        exact div_le_div_of_nonneg_right hinner_diff (abs_nonneg _)
      have hab := abs_le.mp hdist
      rw [he1, he2]; exact Set.mem_Icc.mpr ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hQrest_meas : MeasurableSet Qrest := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hT_meas : MeasurableSet T := by
    have hc_meas : Measurable center := by fun_prop
    exact (hQrest_meas.preimage measurable_snd).inter
      ((measurableSet_le (hc_meas.comp measurable_snd |>.sub measurable_const) measurable_fst).inter
        (measurableSet_le measurable_fst (hc_meas.comp measurable_snd |>.add measurable_const)))
  have hQrest_vol : volume Qrest = ENNReal.ofReal ((r + 1) ^ m) := by
    rw [volume_pi_pi]
    have hterm : ∀ i : Fin m,
        volume (Set.Icc (x (j₀.succAbove i) - 1 / 2) (x (j₀.succAbove i) + r + 1 / 2)) =
          ENNReal.ofReal (r + 1) := fun i ↦ by rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_fin,
      ← ENNReal.ofReal_pow (by linarith : 0 ≤ r + 1)]
  calc volume B ≤ volume (e ⁻¹' T) := measure_mono hB_sub
    _ = volume T := hmp.measure_preimage hT_meas.nullMeasurableSet
    _ = ∫⁻ z : Fin m → ℝ, (volume : Measure ℝ) {t | (t, z) ∈ T} := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT_meas]; rfl
    _ ≤ ∫⁻ z in Qrest, ENNReal.ofReal (2 * R) := by
        rw [← lintegral_indicator hQrest_meas]; refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ Qrest
        · rw [Set.indicator_of_mem hz]
          have hsub : {t : ℝ | (t, z) ∈ T} ⊆ Set.Icc (center z - R) (center z + R) :=
            fun _ ht ↦ ht.2
          refine (measure_mono hsub).trans_eq ?_; rw [Real.volume_Icc]; congr 1; ring
        · rw [Set.indicator_of_notMem hz, show {t : ℝ | (t, z) ∈ T} = ∅ by ext t; simp [T, hz],
            measure_empty]
    _ = ENNReal.ofReal (2 * R) * volume Qrest := setLIntegral_const Qrest _
    _ = ENNReal.ofReal (2 * R * (r + 1) ^ m) := by
        rw [hQrest_vol, ← ENNReal.ofReal_mul (by positivity)]
/-- Any orthogonal exponential set for `closedCenteredCube d` covered by finitely many affine
subspaces of dimension $k < d$ has uniform density $0$. -/
theorem hasUniformDensity_zero_of_isCoveredByFiniteAffineSubspacesOfDim
    {d k : ℕ} [NeZero d] (hk : k < d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsOrthogonalExpSet (closedCenteredCube d) Λ)
    (hcov : IsCoveredByFiniteAffineSubspacesOfDim d k Λ) :
    HasUniformDensity Λ 0 := by
  classical
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hpack : IsCubePacking (m + 1) Λ := horth.isCubePacking
    obtain ⟨ι, hfin, S, hS, hsub⟩ := isCoveredByFiniteAffineSubspacesOfDim_iff.mp hcov
    have : Fintype ι := Fintype.ofFinite ι
    have hslab : ∀ i : ι, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ}, 0 ≤ r →
          volume {y : EuclideanSpace ℝ (Fin (m + 1)) |
            (∀ j, y j ∈ Set.Icc (x j - 1 / 2) (x j + r + 1 / 2)) ∧
              ∃ t ∈ S i, y ∈ t +ᵥ closedCenteredCube (m + 1)} ≤
            ENNReal.ofReal (C * (r + 1) ^ m) := fun i ↦
      volume_box_inter_affine_slab_le (S i) (hS i).1 ((hS i).2.trans_lt hk)
    let C : ι → ℝ := fun i ↦ (hslab i).choose
    let Ctot : ℝ := ∑ i : ι, C i
    have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun i _ ↦ (hslab i).choose_spec.1
    have hfinset_bound : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ}, 0 ≤ r →
        ∀ F : Finset (EuclideanSpace ℝ (Fin (m + 1))),
        (F : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Λ ∩ (x +ᵥ closedCube (m + 1) r) →
        (F.card : ℝ) ≤ Ctot * (r + 1) ^ m := fun x r hr F hF ↦ by
      have hdisj : (F : Set (EuclideanSpace ℝ (Fin (m + 1)))).PairwiseDisjoint
          (fun t ↦ t +ᵥ centeredCube (m + 1)) := by
        intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]
        rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hy⟩
        apply (isCubePacking_iff_diff_notMem_openUnitCube.mp hpack) t₁ (hF ht₁).1 t₂ (hF ht₂).1 hne
        intro j
        have hz₁j := mem_centeredCube_iff.mp hz₁ j; have hz₂j := mem_centeredCube_iff.mp hz₂ j
        have hyj := congrArg (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u j) hy
        change t₂ j + z₂ j = t₁ j + z₁ j at hyj; rw [PiLp.sub_apply, Set.mem_Ioo]
        exact ⟨by linarith [hz₁j.2, hz₂j.1, hyj], by linarith [hz₁j.1, hz₂j.2, hyj]⟩
      have hunion_sub : (⋃ t ∈ F, t +ᵥ centeredCube (m + 1)) ⊆
          ⋃ i : ι, {y : EuclideanSpace ℝ (Fin (m + 1)) |
            (∀ j, y j ∈ Set.Icc (x j - 1 / 2) (x j + r + 1 / 2)) ∧
              ∃ t ∈ S i, y ∈ t +ᵥ closedCenteredCube (m + 1)} := by
        rintro y hy; obtain ⟨t, htF, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub (hF htF).1)
        refine Set.mem_iUnion.mpr ⟨i, fun j ↦ ?_, t, hi,
          z, centeredCube_subset_closedCenteredCube _ hz, rfl⟩
        have hzj := mem_centeredCube_iff.mp hz j
        have htj := mem_closedCube_iff.mp (Set.mem_vadd_set_iff_neg_vadd_mem.mp (hF htF).2) j
        rw [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc] at htj
        simp only [Set.mem_Icc]
        change x j - 1 / 2 ≤ t j + z j ∧ t j + z j ≤ x j + r + 1 / 2
        exact ⟨by linarith [hzj.1, htj.1], by linarith [hzj.2, htj.2]⟩
      have hcard_enn : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (Ctot * (r + 1) ^ m) := by
        calc (F.card : ℝ≥0∞)
            = ∑ t ∈ F, volume (t +ᵥ centeredCube (m + 1)) := by simp [measure_vadd]
          _ = volume (⋃ t ∈ F, t +ᵥ centeredCube (m + 1)) :=
              (measure_biUnion_finset hdisj fun t _ ↦
                (measurableSet_centeredCube (m + 1)).const_vadd t).symm
          _ ≤ ∑ i : ι, volume {y : EuclideanSpace ℝ (Fin (m + 1)) |
                (∀ j, y j ∈ Set.Icc (x j - 1 / 2) (x j + r + 1 / 2)) ∧
                  ∃ t ∈ S i, y ∈ t +ᵥ closedCenteredCube (m + 1)} :=
              (measure_mono hunion_sub).trans (measure_iUnion_fintype_le _ _)
          _ ≤ ∑ i : ι, ENNReal.ofReal (C i * (r + 1) ^ m) :=
              Finset.sum_le_sum fun i _ ↦ (hslab i).choose_spec.2 x hr
          _ = ENNReal.ofReal (Ctot * (r + 1) ^ m) := by
              rw [← ENNReal.ofReal_sum_of_nonneg
                (fun i _ ↦ mul_nonneg (hslab i).choose_spec.1 (by positivity)), Finset.sum_mul]
      rw [← ENNReal.ofReal_natCast] at hcard_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcard_enn
    intro ε hε; refine ⟨max 1 (Ctot * 2 ^ m / ε + 1), by positivity, fun r hr x ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
    have hfin_inter : (Λ ∩ (x +ᵥ closedCube (m + 1) r)).Finite := by
      by_contra hinf
      obtain ⟨F, hF_sub, hF_card⟩ :=
        (Set.not_finite.mp hinf).exists_subset_card_eq (⌈Ctot * (r + 1) ^ m⌉₊ + 1)
      have hle := hfinset_bound x hr_pos.le F hF_sub; rw [hF_card] at hle
      have hceil : Ctot * (r + 1) ^ m ≤ ⌈Ctot * (r + 1) ^ m⌉₊ := Nat.le_ceil _
      push_cast at hle; linarith
    refine ⟨hfin_inter, ?_⟩; rw [sub_zero, abs_of_nonneg (by positivity)]
    have hncard := hfinset_bound x hr_pos.le hfin_inter.toFinset
      (fun _ hy ↦ hfin_inter.mem_toFinset.mp hy)
    rw [← Set.ncard_eq_toFinset_card _ hfin_inter] at hncard
    have hpow_le : (r + 1) ^ m ≤ 2 ^ m * r ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (by linarith [(le_max_left _ _).trans hr]) m
    have hnum_le : ((Λ ∩ (x +ᵥ closedCube (m + 1) r)).ncard : ℝ) ≤ Ctot * 2 ^ m * r ^ m :=
      hncard.trans ((mul_le_mul_of_nonneg_left hpow_le hCtot_nn).trans_eq (by ring))
    have hdiv_le : ((Λ ∩ (x +ᵥ closedCube (m + 1) r)).ncard : ℝ) / r ^ (m + 1) ≤
        Ctot * 2 ^ m / r := by
      calc ((Λ ∩ (x +ᵥ closedCube (m + 1) r)).ncard : ℝ) / r ^ (m + 1)
          ≤ (Ctot * 2 ^ m * r ^ m) / (r ^ m * r) := by
            rw [pow_succ]; exact div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = Ctot * 2 ^ m / r := by field_simp [(pow_pos hr_pos m).ne', hr_pos.ne']
    have hlt_eps : Ctot * 2 ^ m / r < ε := by
      rw [div_lt_iff₀ hr_pos]
      have hge : Ctot * 2 ^ m / ε + 1 ≤ r := (le_max_right _ _).trans hr
      have hmul : Ctot * 2 ^ m + ε ≤ ε * r :=
        (by field_simp [hε.ne'] : Ctot * 2 ^ m + ε = ε * (Ctot * 2 ^ m / ε + 1)).trans_le
          (mul_le_mul_of_nonneg_left hge hε.le)
      linarith
    exact hdiv_le.trans_lt hlt_eps
/-- In positive dimension $d \ge 1$, no subset covered by finitely many affine subspaces of
dimension $k < d$ can be a spectrum of `closedCenteredCube d`. -/
theorem not_isSpectrumExpSet_of_isCoveredByFiniteAffineSubspacesOfDim
    {d k : ℕ} [NeZero d] (hk : k < d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : IsCoveredByFiniteAffineSubspacesOfDim d k Λ) :
    ¬ IsSpectrumExpSet (closedCenteredCube d) Λ := fun hspec ↦
  not_isSpectrumExpSet_of_hasUniformDensity_ne_one
    (hasUniformDensity_zero_of_isCoveredByFiniteAffineSubspacesOfDim
      hk hspec.isOrthogonalExpSet hcov)
    zero_ne_one hspec
end AffineCovers

end MeasureTheory

end Papers.arxiv_2410_12387
