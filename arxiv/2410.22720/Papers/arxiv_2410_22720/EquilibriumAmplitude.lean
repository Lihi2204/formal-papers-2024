module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_22720.VariationalModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# QDRG Oscillatory Estimates and Equilibrium Crystal Amplitudes

Formalization of the Section 2 quick-and-dirty renormalization group (QDRG) unit-cell identities,
the Appendix B.3 oscillatory and long-wavelength error bounds (Remarks 1 and 2), and the
Appendix B.2 equilibrium crystal amplitude polynomials and minimality criteria for the Amplitude
Expansion Phase Field Crystal (APFC) model of `arXiv:2410.22720v3`:

1. Unit-cell oscillatory plane-wave integrals on `[0, 1]^d` (`integral_cellCube_one_planeWave`) and
   on general primitive Bravais unit cells (`bravaisUnitCell`,
   `integral_bravaisUnitCell_reciprocalVec`, `average_bravaisUnitCell_reciprocalVec`), together
   with the QDRG mode-projection identity (`qdrg_mode_projection_torusBox`,
   `qdrg_mode_projection_torusBox_zeroMean`).
2. Appendix B.3 proofs of Remarks 1 and 2 (`cellCube`, `cellAverage`,
   `cellAverage_oscillatory_sub_eq`, `norm_sq_integral_cellCube_one_oscillatory_le`,
   `integral_cellCube_one_norm_sub_sq_eq`, `cellAverage_oscillatory_error_lip`,
   `cellAverage_oscillatory_error_fderiv`, `apfcSigmaOp_planeWave`, `apfcSigmaOp_scaledPlaneWave`,
   `tendsto_cellAverage_sigmaOp_longWavelength`).
3. Appendix B.2 equilibrium amplitude polynomials (`triEquilibriumPoly`, `bccEquilibriumPoly`) and
   positive-branch roots (`triEquilibriumAmp`, `bccEquilibriumAmp`), proving homogeneous energy
   reduction, PDE stationarity, strict local minimality, exact global minimality equivalences on
   `ℝ`, global minimality for 3D BCC at `benchmarkPfc`, and counterexamples showing that the 2D
   triangular root at `benchmarkPfc` (and whenever `γ < 0`) is metastable rather than globally
   minimal on `ℝ`.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian Pointwise
open MeasureTheory

/-! ### 1. Cell Cubes, Unit-Cell Oscillatory Integrals, and QDRG Mode Projection -/

/-- Axis-aligned `d`-dimensional cell cube `C_ε = [0, ε]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def cellCube (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc 0 ε}

theorem cellCube_def (d : ℕ) (ε : ℝ) :
    cellCube d ε = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc 0 ε} := by rfl

@[simp]
theorem mem_cellCube_iff {d : ℕ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cellCube d ε ↔ ∀ i : Fin d, x i ∈ Set.Icc 0 ε := by rfl

theorem zero_mem_cellCube {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ cellCube d ε :=
  fun _ ↦ ⟨le_rfl, hε⟩

theorem isCompact_cellCube (d : ℕ) (ε : ℝ) : IsCompact (cellCube d ε) := by
  have heq : cellCube d ε =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 ε) := by
    ext x
    simp only [mem_cellCube_iff, Set.mem_image, Set.mem_univ_pi]
    refine ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i; exact hy i
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem measurableSet_cellCube (d : ℕ) (ε : ℝ) : MeasurableSet (cellCube d ε) :=
  (isCompact_cellCube d ε).isClosed.measurableSet

theorem convex_cellCube (d : ℕ) (ε : ℝ) : Convex ℝ (cellCube d ε) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc (0 : ℝ) ε (hx i) (hy i) ha hb hab

theorem smul_cellCube_one {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ε • cellCube d 1 = cellCube d ε := by
  ext x
  simp only [Set.mem_smul_set, mem_cellCube_iff, Set.mem_Icc]
  rcases eq_or_lt_of_le hε with rfl | hpos
  · refine ⟨?_, fun hx ↦ ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
    · rintro ⟨y, _, rfl⟩ _; simp
    · ext i; simp [le_antisymm (hx i).2 (hx i).1]
  · refine ⟨?_, fun hx ↦ ⟨ε⁻¹ • x, fun i ↦ ?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hpos.le (hy i).1,
        (mul_le_mul_of_nonneg_left (hy i).2 hpos.le).trans_eq (mul_one _)⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hx i).1,
        (inv_mul_le_iff₀ hpos).mpr (by linarith [(hx i).2])⟩
    · ext i; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hpos.ne']

theorem two_pi_smul_cellCube_one (d : ℕ) :
    (2 * Real.pi) • cellCube d 1 = NumericalAnalysis.torusBox d := by
  rw [smul_cellCube_one (by positivity), NumericalAnalysis.torusBox_def, cellCube_def]

theorem volume_cellCube_one (d : ℕ) : volume (cellCube d 1) = 1 := by
  have htor := NumericalAnalysis.volume_torusBox d
  rw [← two_pi_smul_cellCube_one d, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ d)] at htor
  have hne0 : ENNReal.ofReal ((2 * Real.pi) ^ d) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hnetop : ENNReal.ofReal ((2 * Real.pi) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_eq_left hne0 hnetop).mp htor

theorem volume_cellCube {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    volume (cellCube d ε) = ENNReal.ofReal (ε ^ d) := by
  rw [← smul_cellCube_one hε, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    volume_cellCube_one, mul_one, abs_of_nonneg (pow_nonneg hε d)]

theorem volume_real_cellCube {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (cellCube d ε) = ε ^ d := by
  rw [Measure.real, volume_cellCube hε, ENNReal.toReal_ofReal (pow_nonneg hε d)]

@[simp]
theorem volume_real_cellCube_one (d : ℕ) : volume.real (cellCube d 1) = 1 := by
  simpa using volume_real_cellCube (d := d) zero_le_one

/-- Unit-cube oscillatory integral `∫_{[0,1]^d} exp(2π i ∑ m_i y_i) dy = δ_{m, 0}` (Eq. (6) on the
unit reference cell `C_1 = [0, 1]^d`). -/
theorem integral_cellCube_one_planeWave {d : ℕ} (m : Fin d → ℤ) :
    (∫ y in cellCube d 1,
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin d, (m i : ℝ) * y i : ℝ) : ℂ))) =
      if m = 0 then 1 else 0 := by
  have htor := NumericalAnalysis.integral_torusBox_planeWave_mul_conj m 0
  simp only [NumericalAnalysis.planeWave_zero, map_one, mul_one] at htor
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (NumericalAnalysis.planeWave m) (cellCube d 1) (by positivity : 0 < 2 * Real.pi)
  rw [finrank_euclideanSpace_fin, two_pi_smul_cellCube_one, htor] at hscale
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin d, (m i : ℝ) * y i : ℝ) : ℂ))) =
      fun y ↦ NumericalAnalysis.planeWave m ((2 * Real.pi) • y) := by
    ext y
    rw [NumericalAnalysis.planeWave_def]
    congr 2
    apply congrArg Complex.ofReal
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, hscale]
  split_ifs
  · rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_mul_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr (by positivity)))]
  · simp

/-- Primitive Bravais unit cell `C_1(b) = {r ∈ ℝ^d | ∀ i, (b.repr r)_i ∈ [0, 1]}` spanned by a real
basis `b` of `EuclideanSpace ℝ (Fin d)`. -/
def bravaisUnitCell {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {r | ∀ i : Fin d, b.repr r i ∈ Set.Icc (0 : ℝ) 1}

theorem bravaisUnitCell_def {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    bravaisUnitCell b = {r | ∀ i : Fin d, b.repr r i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_bravaisUnitCell_iff {d : ℕ} {b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {r : EuclideanSpace ℝ (Fin d)} :
    r ∈ bravaisUnitCell b ↔ ∀ i : Fin d, b.repr r i ∈ Set.Icc (0 : ℝ) 1 := by rfl

private noncomputable def bravaisCoordCLE {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.trans b.equivFun.symm).toContinuousLinearEquiv

private lemma bravaisCoordCLE_symm_apply {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (r : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (bravaisCoordCLE b).symm r i = b.repr r i := by
  rfl

private lemma bravaisCoordCLE_apply_eq_sum {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    bravaisCoordCLE b y = ∑ i : Fin d, y i • b i := by
  simp [bravaisCoordCLE, Module.Basis.equivFun_symm_apply]

private lemma preimage_bravaisCoordCLE_symm {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (bravaisCoordCLE b).symm ⁻¹' cellCube d 1 = bravaisUnitCell b := by
  ext r; simp [bravaisCoordCLE_symm_apply]

private lemma integral_bravaisUnitCell_eq {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    (∫ r in bravaisUnitCell b, f r) =
      |(LinearMap.det (bravaisCoordCLE b).symm.toLinearMap)⁻¹| •
        ∫ y in cellCube d 1, f (bravaisCoordCLE b y) := by
  let e := bravaisCoordCLE b
  have hdet : LinearMap.det e.symm.toLinearMap ≠ 0 :=
    e.symm.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map (⇑e.symm) volume =
      ENNReal.ofReal |(LinearMap.det e.symm.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
  have hemb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hint := hemb.setIntegral_map (μ := volume) (fun y ↦ f (e y)) (cellCube d 1)
  have hpre : (⇑e.symm) ⁻¹' cellCube d 1 = bravaisUnitCell b := preimage_bravaisCoordCLE_symm b
  have hcomp : (fun r ↦ f (e (e.symm r))) = f := funext fun r ↦ congrArg f (e.apply_symm_apply r)
  rw [hpre, hcomp] at hint
  rw [← hint, hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Every primitive Bravais unit cell `bravaisUnitCell b` has strictly positive Lebesgue volume. -/
theorem volume_real_bravaisUnitCell_pos {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    0 < volume.real (bravaisUnitCell b) := by
  have h1 := integral_bravaisUnitCell_eq b (fun _ ↦ (1 : ℂ))
  simp only [setIntegral_const, volume_real_cellCube_one, one_smul, Complex.real_smul,
    mul_one] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  exact abs_pos.mpr (inv_ne_zero (bravaisCoordCLE b).symm.toLinearEquiv.isUnit_det'.ne_zero)

/-- Oscillatory integral of a reciprocal-lattice plane wave `exp(i G_m · r)` over the primitive
Bravais unit cell `bravaisUnitCell b`: vanishes for every nonzero reciprocal vector `m ≠ 0` and
equals `|C_1(b)|` when `m = 0` (`template.tex`, Eq. (6), lines 189-193). -/
theorem integral_bravaisUnitCell_reciprocalVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m : Fin d → ℤ) :
    (∫ r in bravaisUnitCell b, Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ))) =
      if m = 0 then (volume.real (bravaisUnitCell b) : ℂ) else 0 := by
  have h1 := integral_bravaisUnitCell_eq b (fun _ ↦ (1 : ℂ))
  simp only [setIntegral_const, volume_real_cellCube_one, one_smul, Complex.real_smul,
    mul_one] at h1
  have hvol : |(LinearMap.det (bravaisCoordCLE b).symm.toLinearMap)⁻¹| =
      volume.real (bravaisUnitCell b) := by
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at hre
    exact hre.symm
  rw [integral_bravaisUnitCell_eq, hvol]
  have hphase : ∀ y : EuclideanSpace ℝ (Fin d),
      ⟪reciprocalVec b m, bravaisCoordCLE b y⟫_ℝ =
        2 * Real.pi * ∑ i : Fin d, (m i : ℝ) * y i := fun y ↦ by
    simp only [reciprocalVec_def, bravaisCoordCLE_apply_eq_sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, inner_reciprocalBasisVec_basis]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hphase]
  have hint := integral_cellCube_one_planeWave m
  rw [hint]
  split_ifs <;> simp [Complex.real_smul]

/-- Volume-normalized unit-cell average of `exp(i G_m · r)` on `bravaisUnitCell b`. -/
theorem average_bravaisUnitCell_reciprocalVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m : Fin d → ℤ) :
    (volume.real (bravaisUnitCell b))⁻¹ •
        (∫ r in bravaisUnitCell b, Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ))) =
      if m = 0 then 1 else 0 := by
  rw [integral_bravaisUnitCell_reciprocalVec]
  have hne : (volume.real (bravaisUnitCell b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (volume_real_bravaisUnitCell_pos b).ne'
  split_ifs
  · rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀ hne]
  · simp

/-- QDRG mode-projection identity (`template.tex`, lines 210-215): for spatially constant
time-differentiable amplitudes `η_l(t)`, time-independent reference density `nZero(r)`, and
pairwise distinct non-antipodal integer wavevectors `m_l` on `NumericalAnalysis.torusBox d`,
projecting `∂_t n(r, t)` against `e^{-i k_j · r}` recovers `∂_t η_j(t)` exactly. -/
theorem qdrg_mode_projection_torusBox {d M : ℕ} (m : Fin M → Fin d → ℤ)
    (hm_inj : Function.Injective m) (hm_antipodal : ∀ l j : Fin M, m l + m j ≠ 0)
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ)
    {η : Fin M → ℝ → ℂ} {η' : Fin M → ℂ} {t : ℝ}
    (hη : ∀ l : Fin M, HasDerivAt (η l) (η' l) t) (j : Fin M) :
    let k : Fin M → EuclideanSpace ℝ (Fin d) :=
      fun l ↦ WithLp.toLp 2 (fun i ↦ (m l i : ℝ))
    ((2 * Real.pi) ^ d)⁻¹ •
      (∫ r in NumericalAnalysis.torusBox d,
        Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) *
          (deriv (fun s ↦ apfcDensity k nZero (fun l _ ↦ η l s) r) t : ℂ)) = η' j := by
  intro k
  have hk_inner : ∀ (v : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)),
      ⟪WithLp.toLp 2 (fun i ↦ (v i : ℝ)), r⟫_ℝ = ∑ i : Fin d, (v i : ℝ) * r i := fun v r ↦ by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have hexp_pw : ∀ (v : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)),
      Complex.exp (Complex.I * (⟪WithLp.toLp 2 (fun i ↦ (v i : ℝ)), r⟫_ℝ : ℂ)) =
        NumericalAnalysis.planeWave v r := fun v r ↦ by
    rw [hk_inner, NumericalAnalysis.planeWave_def]
  have hexp_neg_pw : ∀ (v : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)),
      Complex.exp (-Complex.I * (⟪WithLp.toLp 2 (fun i ↦ (v i : ℝ)), r⟫_ℝ : ℂ)) =
        NumericalAnalysis.planeWave (-v) r := fun v r ↦ by
    rw [hk_inner, NumericalAnalysis.planeWave_def]
    congr 1; simp [Finset.sum_neg_distrib]
  have hderiv_pt : ∀ r : EuclideanSpace ℝ (Fin d),
      (deriv (fun s ↦ apfcDensity k nZero (fun l _ ↦ η l s) r) t : ℂ) =
        ∑ l : Fin M,
          (η' l * NumericalAnalysis.planeWave (m l) r +
            starRingEnd ℂ (η' l) * NumericalAnalysis.planeWave (-m l) r) := fun r ↦ by
    have hd_sum : HasDerivAt (fun s ↦ apfcDensity k nZero (fun l _ ↦ η l s) r)
        (∑ l : Fin M,
          (η' l * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ)) +
            starRingEnd ℂ (η' l) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ))).re) t := by
      simp_rw [apfcDensity_apply]
      refine (HasDerivAt.const_add (nZero r) (HasDerivAt.fun_sum fun l _ ↦ ?_))
      have hpos : HasDerivAt (fun s ↦ η l s * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ)))
          (η' l * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ))) t :=
        (hη l).mul_const _
      have hneg : HasDerivAt
          (fun s ↦ starRingEnd ℂ (η l s) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ)))
          (starRingEnd ℂ (η' l) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ))) t :=
        (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hη l)).mul_const _
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hpos.add hneg)
    have hderiv_c : HasDerivAt (fun s ↦ (apfcDensity k nZero (fun l _ ↦ η l s) r : ℂ))
        ((∑ l : Fin M,
          (η' l * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ)) +
            starRingEnd ℂ (η' l) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ))).re : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_sum
    rw [hderiv_c.deriv, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconj : starRingEnd ℂ (η' l * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ))) =
        starRingEnd ℂ (η' l) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ)) := by
      rw [map_mul, ← Complex.exp_conj]; congr 2; simp
    have hsum_re : ((η' l * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ)) +
        starRingEnd ℂ (η' l) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ))).re : ℂ) =
        η' l * Complex.exp (Complex.I * (⟪k l, r⟫_ℝ : ℂ)) +
          starRingEnd ℂ (η' l) * Complex.exp (-Complex.I * (⟪k l, r⟫_ℝ : ℂ)) := by
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im, ← hconj, Complex.add_im, Complex.conj_im, add_neg_cancel]
    rw [hsum_re]
    dsimp [k]
    rw [hexp_pw, hexp_neg_pw]
  have hfactor : ∀ r : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) =
        starRingEnd ℂ (NumericalAnalysis.planeWave (m j) r) := fun r ↦ by
    rw [hexp_neg_pw (m j) r, NumericalAnalysis.planeWave_neg_eq_conj]
  simp_rw [hderiv_pt, hfactor, Finset.mul_sum]
  let term : Fin M → EuclideanSpace ℝ (Fin d) → ℂ := fun l r ↦
    η' l * (NumericalAnalysis.planeWave (m l) r *
        starRingEnd ℂ (NumericalAnalysis.planeWave (m j) r)) +
      starRingEnd ℂ (η' l) * (NumericalAnalysis.planeWave (-m l) r *
        starRingEnd ℂ (NumericalAnalysis.planeWave (m j) r))
  have hrew : ∀ r : EuclideanSpace ℝ (Fin d),
      (∑ l : Fin M, starRingEnd ℂ (NumericalAnalysis.planeWave (m j) r) *
        (η' l * NumericalAnalysis.planeWave (m l) r +
          starRingEnd ℂ (η' l) * NumericalAnalysis.planeWave (-m l) r)) =
        ∑ l : Fin M, term l r := fun r ↦
    Finset.sum_congr rfl fun l _ ↦ by dsimp [term]; ring
  simp_rw [hrew]
  have hint_term : ∀ l ∈ (Finset.univ : Finset (Fin M)),
      IntegrableOn (term l) (NumericalAnalysis.torusBox d) := fun l _ ↦ by
    have hcont : Continuous (term l) := by
      have h1 := NumericalAnalysis.continuous_planeWave (m l)
      have h2 := NumericalAnalysis.continuous_planeWave (-m l)
      have h3 := NumericalAnalysis.continuous_planeWave (m j)
      dsimp [term]; fun_prop
    exact hcont.continuousOn.integrableOn_compact (NumericalAnalysis.isCompact_torusBox d)
  have hsum_int : (∫ r in NumericalAnalysis.torusBox d, ∑ l : Fin M, term l r) =
      ∑ l : Fin M, ∫ r in NumericalAnalysis.torusBox d, term l r := by
    classical
    have haux : ∀ s : Finset (Fin M),
        (∀ l ∈ s, IntegrableOn (term l) (NumericalAnalysis.torusBox d)) →
        (∫ r in NumericalAnalysis.torusBox d, ∑ l ∈ s, term l r) =
          ∑ l ∈ s, ∫ r in NumericalAnalysis.torusBox d, term l r := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have hsa : IntegrableOn (term a) (NumericalAnalysis.torusBox d) :=
          hs a (Finset.mem_insert_self a s)
        have hss : ∀ l ∈ s, IntegrableOn (term l) (NumericalAnalysis.torusBox d) :=
          fun l hl ↦ hs l (Finset.mem_insert_of_mem hl)
        have hsum_s : IntegrableOn (fun r ↦ ∑ l ∈ s, term l r) (NumericalAnalysis.torusBox d) := by
          clear ih ha hsa hs; induction s using Finset.induction_on with
          | empty => simp
          | insert b u hb ihu =>
            simpa [Finset.sum_insert hb, Pi.add_def] using
              (hss b (Finset.mem_insert_self b u)).add
                (ihu fun l hl ↦ hss l (Finset.mem_insert_of_mem hl))
        simp_rw [Finset.sum_insert ha]
        rw [integral_add hsa hsum_s, ih hss]
    exact haux Finset.univ hint_term
  rw [hsum_int]
  have heval : ∀ l : Fin M, (∫ r in NumericalAnalysis.torusBox d, term l r) =
      if l = j then η' l * ((2 * Real.pi : ℝ) ^ d : ℂ) else 0 := fun l ↦ by
    have hp1 : IntegrableOn
        (fun r ↦ η' l * (NumericalAnalysis.planeWave (m l) r *
          starRingEnd ℂ (NumericalAnalysis.planeWave (m j) r)))
        (NumericalAnalysis.torusBox d) :=
      ((continuous_const.mul ((NumericalAnalysis.continuous_planeWave (m l)).mul
        (Complex.continuous_conj.comp
          (NumericalAnalysis.continuous_planeWave (m j))))).continuousOn).integrableOn_compact
        (NumericalAnalysis.isCompact_torusBox d)
    have hp2 : IntegrableOn
        (fun r ↦ starRingEnd ℂ (η' l) * (NumericalAnalysis.planeWave (-m l) r *
          starRingEnd ℂ (NumericalAnalysis.planeWave (m j) r)))
        (NumericalAnalysis.torusBox d) :=
      ((continuous_const.mul ((NumericalAnalysis.continuous_planeWave (-m l)).mul
        (Complex.continuous_conj.comp
          (NumericalAnalysis.continuous_planeWave (m j))))).continuousOn).integrableOn_compact
        (NumericalAnalysis.isCompact_torusBox d)
    dsimp [term]
    rw [integral_add hp1 hp2, integral_const_mul, integral_const_mul,
      NumericalAnalysis.integral_torusBox_planeWave_mul_conj (m l) (m j),
      NumericalAnalysis.integral_torusBox_planeWave_mul_conj (-m l) (m j)]
    have hanti : -m l ≠ m j := fun h ↦ hm_antipodal l j (by rw [← h, add_neg_cancel])
    have hmlj : (m l = m j) ↔ (l = j) := hm_inj.eq_iff
    simp only [hanti, ↓reduceIte, mul_zero, add_zero, hmlj]
    split_ifs <;> simp
  simp_rw [heval]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow]
  have hpi : (((2 * Real.pi : ℝ) : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne')
  push_cast at hpi ⊢
  field_simp [hpi]

/-- Zero-mean specialization (`nZero = 0`) of `qdrg_mode_projection_torusBox`. -/
theorem qdrg_mode_projection_torusBox_zeroMean {d M : ℕ} (m : Fin M → Fin d → ℤ)
    (hm_inj : Function.Injective m) (hm_antipodal : ∀ l j : Fin M, m l + m j ≠ 0)
    {η : Fin M → ℝ → ℂ} {η' : Fin M → ℂ} {t : ℝ}
    (hη : ∀ l : Fin M, HasDerivAt (η l) (η' l) t) (j : Fin M) :
    let k : Fin M → EuclideanSpace ℝ (Fin d) :=
      fun l ↦ WithLp.toLp 2 (fun i ↦ (m l i : ℝ))
    ((2 * Real.pi) ^ d)⁻¹ •
      (∫ r in NumericalAnalysis.torusBox d,
        Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) *
          (deriv (fun s ↦ apfcDensity k 0 (fun l _ ↦ η l s) r) t : ℂ)) = η' j :=
  qdrg_mode_projection_torusBox m hm_inj hm_antipodal 0 hη j

/-! ### 2. Remarks 1 and 2 (Section 2 and Appendix B.3) -/

/-- Cell average `I_η = ε^{-d} ∫_{C_ε} η(x) dx` of a complex envelope over `cellCube d ε`
(`template.tex`, Eq. (7a), line 203). -/
noncomputable def cellAverage {d : ℕ} (ε : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  (ε ^ d)⁻¹ • ∫ x in cellCube d ε, η x

theorem cellAverage_def {d : ℕ} (ε : ℝ) :
    (@cellAverage d ε) = fun η ↦ (ε ^ d)⁻¹ • ∫ x in cellCube d ε, η x := by rfl

@[simp]
theorem cellAverage_apply {d : ℕ} (ε : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℂ) :
    cellAverage ε η = (ε ^ d)⁻¹ • ∫ x in cellCube d ε, η x := by rfl

theorem cellAverage_eq_integral_cellCube_one {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (η : EuclideanSpace ℝ (Fin d) → ℂ) :
    cellAverage ε η = ∫ y in cellCube d 1, η (ε • y) := by
  have hsc := Measure.setIntegral_comp_smul_of_pos (μ := volume) η (cellCube d 1) hε
  rw [finrank_euclideanSpace_fin, smul_cellCube_one hε.le] at hsc
  rw [cellAverage_apply, hsc]

/-- Exact rescaling identity of Appendix B.3 (`template.tex`, line 1080) reducing the Remark 1
cell-averaged oscillatory discrepancy on `C_ε` to an integral over the unit cube `C_1`. -/
theorem cellAverage_oscillatory_sub_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : ContinuousOn η (cellCube d ε))
    (k : EuclideanSpace ℝ (Fin d)) :
    (ε ^ d)⁻¹ • (∫ x in cellCube d ε, η x * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))) -
      (ε ^ d)⁻¹ •
        (∫ x in cellCube d ε,
          cellAverage ε η * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))) =
      ∫ y in cellCube d 1,
        (η (ε • y) - cellAverage ε η) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) := by
  let e1 : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ η x * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))
  let e2 : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ cellAverage ε η * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))
  have hs1 := Measure.setIntegral_comp_smul_of_pos (μ := volume) e1 (cellCube d 1) hε
  have hs2 := Measure.setIntegral_comp_smul_of_pos (μ := volume) e2 (cellCube d 1) hε
  rw [finrank_euclideanSpace_fin, smul_cellCube_one hε.le] at hs1 hs2
  change (ε ^ d)⁻¹ • (∫ x in cellCube d ε, e1 x) -
      (ε ^ d)⁻¹ • (∫ x in cellCube d ε, e2 x) = _
  rw [← hs1, ← hs2]
  have hη1 : ContinuousOn (fun y ↦ η (ε • y)) (cellCube d 1) :=
    hη.comp ((continuous_const_smul ε :
      Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ε • y).continuousOn)
      fun y hy ↦ by rw [← smul_cellCube_one hε.le]; exact ⟨y, hy, rfl⟩
  have hexp : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((innerSL ℝ k).continuous)))
  have hi1 : IntegrableOn (fun y ↦ e1 (ε • y)) (cellCube d 1) := by
    have heq : (fun y ↦ e1 (ε • y)) =
        fun y ↦ η (ε • y) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) := by
      ext y; dsimp [e1]; rw [inv_smul_smul₀ hε.ne']
    rw [heq]; exact (hη1.mul hexp.continuousOn).integrableOn_compact (isCompact_cellCube d 1)
  have hi2 : IntegrableOn (fun y ↦ e2 (ε • y)) (cellCube d 1) := by
    have heq : (fun y ↦ e2 (ε • y)) =
        fun y ↦ cellAverage ε η * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) := by
      ext y; dsimp [e2]; rw [inv_smul_smul₀ hε.ne']
    rw [heq]
    exact (continuousOn_const.mul hexp.continuousOn).integrableOn_compact (isCompact_cellCube d 1)
  rw [← integral_sub hi1 hi2]
  refine setIntegral_congr_fun (measurableSet_cellCube d 1) fun y _ ↦ ?_
  dsimp [e1, e2]; rw [inv_smul_smul₀ hε.ne', sub_mul]

/-- Cauchy-Schwarz `L²(C_1)` bound of Appendix B.3 (`template.tex`, lines 1081-1082):
`‖∫_{C_1} (η(ε y) - I_η) e^{i k · y} dy‖² ≤ ∫_{C_1} ‖η(ε y) - I_η‖² dy`. -/
theorem norm_sq_integral_cellCube_one_oscillatory_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : ContinuousOn η (cellCube d ε))
    (k : EuclideanSpace ℝ (Fin d)) :
    ‖∫ y in cellCube d 1,
      (η (ε • y) - cellAverage ε η) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ ^ 2 ≤
      ∫ y in cellCube d 1, ‖η (ε • y) - cellAverage ε η‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖η (ε • y) - cellAverage ε η‖
  have hg_cont : ContinuousOn g (cellCube d 1) := by
    have hη1 : ContinuousOn (fun y ↦ η (ε • y)) (cellCube d 1) :=
      hη.comp ((continuous_const_smul ε :
        Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ε • y).continuousOn)
        fun y hy ↦ by rw [← smul_cellCube_one hε.le]; exact ⟨y, hy, rfl⟩
    exact (hη1.sub continuousOn_const).norm
  have hnorm_pt : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖(η (ε • y) - cellAverage ε η) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = g y :=
    fun y ↦ by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hle1 : ‖∫ y in cellCube d 1,
      (η (ε • y) - cellAverage ε η) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ ≤
        ∫ y in cellCube d 1, g y := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [hnorm_pt]
  let m : ℝ := ∫ y in cellCube d 1, g y
  have hsq1 : ‖∫ y in cellCube d 1,
      (η (ε • y) - cellAverage ε η) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle1 2
  have hg_int : IntegrableOn g (cellCube d 1) :=
    hg_cont.integrableOn_compact (isCompact_cellCube d 1)
  have hg2_int : IntegrableOn (fun y ↦ g y ^ 2) (cellCube d 1) :=
    (hg_cont.pow 2).integrableOn_compact (isCompact_cellCube d 1)
  have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ m ^ 2) (cellCube d 1) :=
    integrableOn_const (hs := (isCompact_cellCube d 1).measure_lt_top.ne)
  have hnonneg : 0 ≤ ∫ y in cellCube d 1, (g y - m) ^ 2 :=
    setIntegral_nonneg (measurableSet_cellCube d 1) fun _ _ ↦ sq_nonneg _
  have hexpand : (∫ y in cellCube d 1, (g y - m) ^ 2) =
      (∫ y in cellCube d 1, g y ^ 2) - m ^ 2 := by
    have hpt : (fun y ↦ (g y - m) ^ 2) =
        fun y ↦ (g y ^ 2 - 2 * m * g y) + m ^ 2 := by
      ext y; ring
    have hsub_int : IntegrableOn (fun y ↦ g y ^ 2 - 2 * m * g y) (cellCube d 1) := by
      simpa only [Pi.sub_def] using hg2_int.sub (hg_int.const_mul (2 * m))
    rw [hpt, integral_add hsub_int hc_int,
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul,
      setIntegral_const, volume_real_cellCube_one, one_smul]
    change (∫ y in cellCube d 1, g y ^ 2) - 2 * m * m + m ^ 2 = _
    ring
  linarith

/-- Variance rescaling identity of Appendix B.3 (`template.tex`, line 1083). -/
theorem integral_cellCube_one_norm_sub_sq_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (η : EuclideanSpace ℝ (Fin d) → ℂ) :
    (∫ y in cellCube d 1, ‖η (ε • y) - cellAverage ε η‖ ^ 2) =
      (ε ^ d)⁻¹ * ∫ x in cellCube d ε, ‖η x - cellAverage ε η‖ ^ 2 := by
  have h := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun x ↦ ‖η x - cellAverage ε η‖ ^ 2) (cellCube d 1) hε
  rw [finrank_euclideanSpace_fin, smul_cellCube_one hε.le, smul_eq_mul] at h
  exact h

private lemma norm_sub_le_sqrt_of_mem_cellCube_one {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ cellCube d 1) (hz : z ∈ cellCube d 1) :
    ‖y - z‖ ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg (y - z))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin d, ‖(y - z) i‖ ^ 2 ≤ (1 : ℝ) := fun i ↦ by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hyi := hy i; have hzi := hz i
    rw [Set.mem_Icc] at hyi hzi
    nlinarith
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans (by simp)

/-- Remark 1 (`template.tex`, Eq. (7) and Appendix B.3, lines 197-206 & 1076-1087): for any `0 < ε`
and any Lipschitz-continuous envelope `η` on `cellCube d ε` with constant `M`, the cell-averaged
oscillatory integral error is bounded by `√d · M · ε = O(ε)`. -/
theorem cellAverage_oscillatory_error_lip {d : ℕ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη_cont : ContinuousOn η (cellCube d ε))
    (hη_lip : ∀ x ∈ cellCube d ε, ∀ x' ∈ cellCube d ε, ‖η x - η x'‖ ≤ M * ‖x - x'‖)
    (k : EuclideanSpace ℝ (Fin d)) :
    ‖(ε ^ d)⁻¹ • (∫ x in cellCube d ε, η x * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))) -
      (ε ^ d)⁻¹ •
        (∫ x in cellCube d ε,
          cellAverage ε η * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ)))‖ ≤
      Real.sqrt d * M * ε := by
  rw [cellAverage_oscillatory_sub_eq hε hη_cont k]
  have hη1 : ContinuousOn (fun z ↦ η (ε • z)) (cellCube d 1) :=
    hη_cont.comp ((continuous_const_smul ε :
      Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ ε • z).continuousOn)
      fun z hz ↦ by rw [← smul_cellCube_one hε.le]; exact ⟨z, hz, rfl⟩
  have hη1_int : IntegrableOn (fun z ↦ η (ε • z)) (cellCube d 1) :=
    hη1.integrableOn_compact (isCompact_cellCube d 1)
  have hpt : ∀ y ∈ cellCube d 1, ‖η (ε • y) - cellAverage ε η‖ ≤ Real.sqrt d * M * ε := by
    intro y hy
    have hconst : η (ε • y) = ∫ z in cellCube d 1, η (ε • y) := by
      rw [setIntegral_const, volume_real_cellCube_one, one_smul]
    have hdiff : η (ε • y) - cellAverage ε η =
        ∫ z in cellCube d 1, (η (ε • y) - η (ε • z)) := by
      rw [cellAverage_eq_integral_cellCube_one hε,
        integral_sub (integrableOn_const (hs := (isCompact_cellCube d 1).measure_lt_top.ne))
          hη1_int, ← hconst]
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound : ∀ z ∈ cellCube d 1, ‖η (ε • y) - η (ε • z)‖ ≤ Real.sqrt d * M * ε := by
      intro z hz
      have hey : ε • y ∈ cellCube d ε := by rw [← smul_cellCube_one hε.le]; exact ⟨y, hy, rfl⟩
      have hez : ε • z ∈ cellCube d ε := by rw [← smul_cellCube_one hε.le]; exact ⟨z, hz, rfl⟩
      calc ‖η (ε • y) - η (ε • z)‖
          ≤ M * ‖ε • y - ε • z‖ := hη_lip _ hey _ hez
        _ = M * (ε * ‖y - z‖) := by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ M * (ε * Real.sqrt d) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_sub_le_sqrt_of_mem_cellCube_one hy hz) hε.le) hM
        _ = Real.sqrt d * M * ε := by ring
    have hnorm_int : IntegrableOn (fun z ↦ ‖η (ε • y) - η (ε • z)‖) (cellCube d 1) :=
      (continuousOn_const.sub hη1).norm.integrableOn_compact (isCompact_cellCube d 1)
    exact (setIntegral_mono_on hnorm_int
      (integrableOn_const (hs := (isCompact_cellCube d 1).measure_lt_top.ne))
      (measurableSet_cellCube d 1) hbound).trans_eq
      (by rw [setIntegral_const, volume_real_cellCube_one, one_smul])
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖(η (ε • y) - cellAverage ε η) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ =
        ‖η (ε • y) - cellAverage ε η‖ :=
    fun y ↦ by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm_eq]
  have hint : IntegrableOn (fun y ↦ ‖η (ε • y) - cellAverage ε η‖) (cellCube d 1) :=
    (hη1.sub continuousOn_const).norm.integrableOn_compact (isCompact_cellCube d 1)
  exact (setIntegral_mono_on hint
    (integrableOn_const (hs := (isCompact_cellCube d 1).measure_lt_top.ne))
    (measurableSet_cellCube d 1) hpt).trans_eq
    (by rw [setIntegral_const, volume_real_cellCube_one, one_smul])

/-- Gradient-bounded differentiable version of Remark 1 (`template.tex`, Eq. (7)): if `η` is
differentiable on `cellCube d ε` with `‖fderivWithin ℝ η (cellCube d ε) x‖ ≤ M`, then the
cell-averaged oscillatory discrepancy is at most `√d · M · ε`. -/
theorem cellAverage_oscillatory_error_fderiv {d : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : DifferentiableOn ℝ η (cellCube d ε))
    (hM : ∀ x ∈ cellCube d ε, ‖fderivWithin ℝ η (cellCube d ε) x‖ ≤ M)
    (k : EuclideanSpace ℝ (Fin d)) :
    ‖(ε ^ d)⁻¹ • (∫ x in cellCube d ε, η x * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))) -
      (ε ^ d)⁻¹ •
        (∫ x in cellCube d ε,
          cellAverage ε η * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ)))‖ ≤
      Real.sqrt d * M * ε := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (zero_mem_cellCube hε.le))
  refine cellAverage_oscillatory_error_lip hε hM0 hη.continuousOn (fun x hx x' hx' ↦ ?_) k
  simpa [norm_sub_rev] using
    (convex_cellCube d ε).norm_image_sub_le_of_norm_fderivWithin_le hη hM hx' hx

/-- Global `C¹` specialization of Remark 1 (`template.tex`, Eq. (7)) with `‖fderiv ℝ η x‖ ≤ M` on
`cellCube d ε`. -/
theorem cellAverage_oscillatory_error_contDiff {d : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : ContDiff ℝ 1 η)
    (hM : ∀ x ∈ cellCube d ε, ‖fderiv ℝ η x‖ ≤ M) (k : EuclideanSpace ℝ (Fin d)) :
    ‖(ε ^ d)⁻¹ • (∫ x in cellCube d ε, η x * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))) -
      (ε ^ d)⁻¹ •
        (∫ x in cellCube d ε,
          cellAverage ε η * Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ)))‖ ≤
      Real.sqrt d * M * ε := by
  have hdiff : ∀ x ∈ cellCube d ε, DifferentiableAt ℝ η x :=
    fun x _ ↦ hη.differentiable one_ne_zero x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (zero_mem_cellCube hε.le))
  refine cellAverage_oscillatory_error_lip hε hM0 hη.continuous.continuousOn
    (fun x hx x' hx' ↦ ?_) k
  simpa [norm_sub_rev] using
    (convex_cellCube d ε).norm_image_sub_le_of_norm_fderiv_le hdiff hM hx' hx

/-- Exact action of `apfcSigmaOp k_j = Δ + 2 i k_j · ∇` on a Fourier mode `ηHat e^{i k · y}`
(`template.tex`, Appendix B.3, line 1094). -/
theorem apfcSigmaOp_planeWave {d : ℕ} (k_j k : EuclideanSpace ℝ (Fin d)) (ηHat : ℂ)
    (y : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k_j (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) y =
      ((-‖k‖ ^ 2 - 2 * ⟪k_j, k⟫_ℝ : ℝ) : ℂ) * ηHat *
        Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) := by
  have hlap := laplacian_mul_exp_I_inner k (η := fun _ ↦ ηHat) contDiff_const y
  rw [apfcLinOp_apply, apfcSigmaOp_apply] at hlap
  have hlap_const : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ ηHat) y = 0 := by simp
  have hfd_const : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ ηHat) y k = 0 := by simp
  rw [hlap_const, hfd_const, mul_zero, add_zero, zero_sub] at hlap
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k)).smulRight
      Complex.I
  have hexp_fd : HasFDerivAt (fun z ↦ Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      (((ContinuousLinearMap.id ℂ ℂ).smulRight
        (Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)))).restrictScalars ℝ |>.comp L) y := by
    have hfun : (fun z ↦ Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) =
        fun z ↦ Complex.exp (L z) := by ext z; simp [L, mul_comm]
    have hL0 : L y = Complex.I * (⟪k, y⟫_ℝ : ℂ) := by simp [L, mul_comm]
    rw [hfun, ← hL0]
    exact ((Complex.hasDerivAt_exp (L y)).hasFDerivAt.restrictScalars ℝ).comp y L.hasFDerivAt
  have hfd : fderiv ℝ (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) y k_j =
      ηHat * (Complex.I * (⟪k_j, k⟫_ℝ : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) := by
    rw [fderiv_const_mul hexp_fd.differentiableAt, smul_apply, hexp_fd.fderiv]
    simp [L, real_inner_comm k k_j, smul_eq_mul, mul_assoc, mul_comm]
  rw [apfcSigmaOp_apply, hlap, hfd]
  push_cast
  linear_combination (2 * (⟪k_j, k⟫_ℝ : ℂ) * ηHat *
    Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))) * Complex.I_sq

/-- Action of `apfcSigmaOp k_j` on the cell-scaled Fourier mode `ηHat e^{i k · (x / ε)}`
(`template.tex`, Eq. (8), line 228). -/
theorem apfcSigmaOp_scaledPlaneWave {d : ℕ} (k_j k : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (ηHat : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k_j (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, ε⁻¹ • z⟫_ℝ : ℂ))) x =
      ((-‖ε⁻¹ • k‖ ^ 2 - 2 * ⟪k_j, ε⁻¹ • k⟫_ℝ : ℝ) : ℂ) * ηHat *
        Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ)) := by
  have hfun : (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, ε⁻¹ • z⟫_ℝ : ℂ))) =
      fun z ↦ ηHat * Complex.exp (Complex.I * (⟪ε⁻¹ • k, z⟫_ℝ : ℂ)) := by
    ext z; rw [real_inner_smul_right, real_inner_smul_left]
  rw [hfun, apfcSigmaOp_planeWave]
  simp only [real_inner_smul_left, real_inner_smul_right]

/-- Rescaled unit-cell long-wavelength limit (`template.tex`, Appendix B.3, lines 1093-1095):
`lim_{k → 0} ∫_{C_1} (Δ + 2 i k_j · ∇)(ηHat e^{i k · y}) dy = 0`. -/
theorem tendsto_integral_cellCube_one_sigmaOp_longWavelength {d : ℕ}
    (k_j : EuclideanSpace ℝ (Fin d)) (ηHat : ℂ) :
    Filter.Tendsto
      (fun k : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in cellCube d 1,
          apfcSigmaOp k_j (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) y)
      (nhds 0) (nhds 0) := by
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ |-‖k‖ ^ 2 - 2 * ⟪k_j, k⟫_ℝ| * ‖ηHat‖
  have hbound : ∀ k : EuclideanSpace ℝ (Fin d),
      ‖∫ y in cellCube d 1,
        apfcSigmaOp k_j (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) y‖ ≤
        bound k := fun k ↦ by
    simp_rw [apfcSigmaOp_planeWave]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        ‖((-‖k‖ ^ 2 - 2 * ⟪k_j, k⟫_ℝ : ℝ) : ℂ) * ηHat *
          Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = bound k := fun y ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hpt, setIntegral_const, volume_real_cellCube_one, one_smul]
    exact le_rfl
  have hcont : Continuous bound :=
    (((continuous_norm.pow 2).neg.sub
      (continuous_const.mul ((innerSL ℝ k_j).continuous))).abs).mul continuous_const
  have h0 : bound 0 = 0 := by simp [bound]
  exact squeeze_zero_norm hbound (h0 ▸ hcont.tendsto 0)

/-- Remark 2 (`template.tex`, Eq. (8), line 228): for any `0 < ε`, any reciprocal wavevector `k_j`,
and any Fourier amplitude `ηHat`, the cell-averaged envelope operator applied to `ηHat e^{i k·x/ε}`
tends to `0` as the modulation wavevector `k → 0`. -/
theorem tendsto_cellAverage_sigmaOp_longWavelength {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (k_j : EuclideanSpace ℝ (Fin d)) (ηHat : ℂ) :
    Filter.Tendsto
      (fun k : EuclideanSpace ℝ (Fin d) ↦
        (ε ^ d)⁻¹ •
          ∫ x in cellCube d ε,
            apfcSigmaOp k_j
              (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, ε⁻¹ • z⟫_ℝ : ℂ))) x)
      (nhds 0) (nhds 0) := by
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ↦ |-‖ε⁻¹ • k‖ ^ 2 - 2 * ⟪k_j, ε⁻¹ • k⟫_ℝ| * ‖ηHat‖
  have hbound : ∀ k : EuclideanSpace ℝ (Fin d),
      ‖(ε ^ d)⁻¹ •
        ∫ x in cellCube d ε,
          apfcSigmaOp k_j
            (fun z ↦ ηHat * Complex.exp (Complex.I * (⟪k, ε⁻¹ • z⟫_ℝ : ℂ))) x‖ ≤
        bound k := fun k ↦ by
    simp_rw [apfcSigmaOp_scaledPlaneWave]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hε d))]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖((-‖ε⁻¹ • k‖ ^ 2 - 2 * ⟪k_j, ε⁻¹ • k⟫_ℝ : ℝ) : ℂ) * ηHat *
          Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ))‖ = bound k := fun x ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hle := norm_integral_le_integral_norm
      (μ := volume.restrict (cellCube d ε))
      (fun x ↦ ((-‖ε⁻¹ • k‖ ^ 2 - 2 * ⟪k_j, ε⁻¹ • k⟫_ℝ : ℝ) : ℂ) * ηHat *
        Complex.exp (Complex.I * (⟪k, ε⁻¹ • x⟫_ℝ : ℂ)))
    simp_rw [hpt, setIntegral_const, volume_real_cellCube hε.le, smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg hε.le d))).trans_eq
      (inv_mul_cancel_left₀ (pow_ne_zero d hε.ne') (bound k))
  have hscale : Continuous (fun k : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • k) :=
    (continuous_const (y := ε⁻¹)).smul
      (continuous_id' : Continuous fun k : EuclideanSpace ℝ (Fin d) ↦ k)
  have hcont : Continuous bound :=
    ((((continuous_norm.comp hscale).pow 2).neg.sub
      (continuous_const.mul ((innerSL ℝ k_j).continuous.comp hscale))).abs).mul continuous_const
  have h0 : bound 0 = 0 := by simp [bound]
  exact squeeze_zero_norm hbound (h0 ▸ hcont.tendsto 0)

/-! ### 3. Appendix B.2: Equilibrium Crystal Amplitudes `ϕ₀` and Minimality Analysis -/

/-- Homogeneous 2D triangular free-energy polynomial
`P_tri(ϕ) = (45/2) v ϕ⁴ - 4 γ ϕ³ + 3 B₀ ϕ²` (`template.tex`, Eq. (44), `eqn:Fphi2D`). -/
noncomputable def triEquilibriumPoly (p : PfcCoefficients) (ϕ : ℝ) : ℝ :=
  45 / 2 * p.coeffV * ϕ ^ 4 - 4 * p.gamma * ϕ ^ 3 + 3 * p.bZero * ϕ ^ 2

theorem triEquilibriumPoly_def (p : PfcCoefficients) :
    triEquilibriumPoly p =
      fun ϕ ↦ 45 / 2 * p.coeffV * ϕ ^ 4 - 4 * p.gamma * ϕ ^ 3 + 3 * p.bZero * ϕ ^ 2 := by rfl

@[simp]
theorem triEquilibriumPoly_apply (p : PfcCoefficients) (ϕ : ℝ) :
    triEquilibriumPoly p ϕ =
      45 / 2 * p.coeffV * ϕ ^ 4 - 4 * p.gamma * ϕ ^ 3 + 3 * p.bZero * ϕ ^ 2 := by rfl

theorem triEquilibriumPoly_zero (p : PfcCoefficients) : triEquilibriumPoly p 0 = 0 := by
  simp [triEquilibriumPoly_apply]

/-- Homogeneous 3D BCC free-energy polynomial
`P_bcc(ϕ) = 135 v ϕ⁴ - 16 γ ϕ³ + 6 B₀ ϕ²` (`template.tex`, Eq. (45), `eqn:Fphi3D`). -/
noncomputable def bccEquilibriumPoly (p : PfcCoefficients) (ϕ : ℝ) : ℝ :=
  135 * p.coeffV * ϕ ^ 4 - 16 * p.gamma * ϕ ^ 3 + 6 * p.bZero * ϕ ^ 2

theorem bccEquilibriumPoly_def (p : PfcCoefficients) :
    bccEquilibriumPoly p =
      fun ϕ ↦ 135 * p.coeffV * ϕ ^ 4 - 16 * p.gamma * ϕ ^ 3 + 6 * p.bZero * ϕ ^ 2 := by rfl

@[simp]
theorem bccEquilibriumPoly_apply (p : PfcCoefficients) (ϕ : ℝ) :
    bccEquilibriumPoly p ϕ =
      135 * p.coeffV * ϕ ^ 4 - 16 * p.gamma * ϕ ^ 3 + 6 * p.bZero * ϕ ^ 2 := by rfl

theorem bccEquilibriumPoly_zero (p : PfcCoefficients) : bccEquilibriumPoly p 0 = 0 := by
  simp [bccEquilibriumPoly_apply]

/-- Exact parameter-rescaling identity reducing `bccEquilibriumPoly` to `triEquilibriumPoly`. -/
theorem bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly (p : PfcCoefficients) (ϕ : ℝ) :
    bccEquilibriumPoly p ϕ =
      2 * triEquilibriumPoly ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩ ϕ := by
  simp only [bccEquilibriumPoly_apply, triEquilibriumPoly_apply]; ring

private lemma apfcSigmaOp_const {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k (fun _ ↦ c) r = 0 := by
  simp [apfcSigmaOp_apply]

private lemma ofReal_add_conj_re (x : ℝ) : ((x : ℂ) + starRingEnd ℂ (x : ℂ)).re = 2 * x := by
  simp only [Complex.conj_ofReal, Complex.add_re, Complex.ofReal_re]; ring

/-- Evaluating `apfcEnergy` on a spatially constant real amplitude `η_j(r) = ϕ` for the 2D
triangular crystal symmetry yields `triEquilibriumPoly p ϕ` (`template.tex`, Eq. (44)). -/
theorem apfcEnergy_triCrystalSymmetry_const (p : PfcCoefficients)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : 0 < volume.real Ω) (ϕ : ℝ) :
    apfcEnergy p triCrystalSymmetry Ω (fun _ _ ↦ (ϕ : ℂ)) = triEquilibriumPoly p ϕ := by
  rw [apfcEnergy_apply]
  have hpt : ∀ r : EuclideanSpace ℝ (Fin 2),
      p.bZero / 2 * amplitudeSq (fun _ : Fin 3 ↦ (ϕ : ℂ)) +
        3 * p.coeffV / 4 * amplitudeSq (fun _ : Fin 3 ↦ (ϕ : ℂ)) ^ 2 +
        (∑ j : Fin 3,
          (p.bX * ‖apfcSigmaOp (triCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ : ℂ)) r‖ ^ 2 -
            3 * p.coeffV / 2 * ‖(ϕ : ℂ)‖ ^ 4)) +
        triCrystalSymmetry.symPotential p (fun _ ↦ (ϕ : ℂ)) =
        triEquilibriumPoly p ϕ := fun r ↦ by
    have hn2 : ‖(ϕ : ℂ)‖ ^ 2 = ϕ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn4 : ‖(ϕ : ℂ)‖ ^ 4 = ϕ ^ 4 := by
      calc ‖(ϕ : ℂ)‖ ^ 4 = (‖(ϕ : ℂ)‖ ^ 2) ^ 2 := by ring
        _ = ϕ ^ 4 := by rw [hn2]; ring
    have hsym : triCrystalSymmetry.symPotential p (fun _ ↦ (ϕ : ℂ)) = -4 * p.gamma * ϕ ^ 3 := by
      rw [triCrystalSymmetry_symPotential]
      have h3 : (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) = ((ϕ ^ 3 : ℝ) : ℂ) := by push_cast; ring
      rw [h3, ofReal_add_conj_re]; ring
    simp only [amplitudeSq_apply, apfcSigmaOp_const, norm_zero, hn2, hn4, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hsym,
      triEquilibriumPoly_apply]
    ring
  simp_rw [hpt, setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hΩ.ne']

/-- Evaluating `apfcEnergy` on a spatially constant real amplitude `η_j(r) = ϕ` for the 3D BCC
crystal symmetry yields `bccEquilibriumPoly p ϕ` (`template.tex`, Eq. (45)). -/
theorem apfcEnergy_bccCrystalSymmetry_const (p : PfcCoefficients)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : 0 < volume.real Ω) (ϕ : ℝ) :
    apfcEnergy p bccCrystalSymmetry Ω (fun _ _ ↦ (ϕ : ℂ)) = bccEquilibriumPoly p ϕ := by
  rw [apfcEnergy_apply]
  have hpt : ∀ r : EuclideanSpace ℝ (Fin 3),
      p.bZero / 2 * amplitudeSq (fun _ : Fin 6 ↦ (ϕ : ℂ)) +
        3 * p.coeffV / 4 * amplitudeSq (fun _ : Fin 6 ↦ (ϕ : ℂ)) ^ 2 +
        (∑ j : Fin 6,
          (p.bX * ‖apfcSigmaOp (bccCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ : ℂ)) r‖ ^ 2 -
            3 * p.coeffV / 2 * ‖(ϕ : ℂ)‖ ^ 4)) +
        bccCrystalSymmetry.symPotential p (fun _ ↦ (ϕ : ℂ)) =
        bccEquilibriumPoly p ϕ := fun r ↦ by
    have hn2 : ‖(ϕ : ℂ)‖ ^ 2 = ϕ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn4 : ‖(ϕ : ℂ)‖ ^ 4 = ϕ ^ 4 := by
      calc ‖(ϕ : ℂ)‖ ^ 4 = (‖(ϕ : ℂ)‖ ^ 2) ^ 2 := by ring
        _ = ϕ ^ 4 := by rw [hn2]; ring
    have hsym : bccCrystalSymmetry.symPotential p (fun _ ↦ (ϕ : ℂ)) =
        -16 * p.gamma * ϕ ^ 3 + 36 * p.coeffV * ϕ ^ 4 := by
      rw [bccCrystalSymmetry_symPotential, bccSymmetryPotential_apply]
      dsimp only
      simp only [Complex.conj_ofReal]
      have hw3 : (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) + (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) +
          (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) + (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) =
          ((4 * ϕ ^ 3 : ℝ) : ℂ) := by push_cast; ring
      have hw4 : (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) +
          (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) +
          (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) * (ϕ : ℂ) = ((3 * ϕ ^ 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hw3, hw4, ofReal_add_conj_re, ofReal_add_conj_re]; ring
    simp only [amplitudeSq_apply, apfcSigmaOp_const, norm_zero, hn2, hn4, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hsym,
      bccEquilibriumPoly_apply]
    ring
  simp_rw [hpt, setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hΩ.ne']

/-- On equal real amplitudes `z_j = ϕ`, `bccLiteralPrintedPotential` coincides with
`bccSymmetryPotential`, explaining why the non-resonant misprint in `f^s_bcc` does not alter the
homogeneous polynomial `bccEquilibriumPoly` in Eq. (45). -/
theorem bccLiteralPrintedPotential_const_eq (p : PfcCoefficients) (ϕ : ℝ) :
    bccLiteralPrintedPotential p (fun _ ↦ (ϕ : ℂ)) =
      bccSymmetryPotential p (fun _ ↦ (ϕ : ℂ)) := by
  rw [bccLiteralPrintedPotential_apply, bccSymmetryPotential_apply]

/-- Positive-branch 2D triangular equilibrium amplitude
`ϕ₀ = (γ + √(γ² - 15 v B₀)) / (15 v)` (`template.tex`, line 1052). -/
noncomputable def triEquilibriumAmp (p : PfcCoefficients) : ℝ :=
  (p.gamma + Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)) / (15 * p.coeffV)

theorem triEquilibriumAmp_def (p : PfcCoefficients) :
    triEquilibriumAmp p =
      (p.gamma + Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)) / (15 * p.coeffV) := by rfl

/-- Positive-branch 3D BCC equilibrium amplitude
`ϕ₀ = (2 γ + √(4 γ² - 45 v B₀)) / (45 v)` (`template.tex`, line 1067). -/
noncomputable def bccEquilibriumAmp (p : PfcCoefficients) : ℝ :=
  (2 * p.gamma + Real.sqrt (4 * p.gamma ^ 2 - 45 * p.coeffV * p.bZero)) / (45 * p.coeffV)

theorem bccEquilibriumAmp_def (p : PfcCoefficients) :
    bccEquilibriumAmp p =
      (2 * p.gamma + Real.sqrt (4 * p.gamma ^ 2 - 45 * p.coeffV * p.bZero)) / (45 * p.coeffV) := by
  rfl

/-- Parameter-rescaling identity `bccEquilibriumAmp p = triEquilibriumAmp ⟨B₀, Bₓ, 2γ, 3v⟩`. -/
theorem bccEquilibriumAmp_eq_triEquilibriumAmp (p : PfcCoefficients) :
    bccEquilibriumAmp p = triEquilibriumAmp ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩ := by
  rw [bccEquilibriumAmp_def, triEquilibriumAmp_def]
  congr 1
  · congr 2; ring
  · ring

/-- Exact completed-square factorization of `triEquilibriumPoly p ϕ - triEquilibriumPoly p ϕ₀`
around `ϕ₀ = triEquilibriumAmp p` whenever `p.coeffV ≠ 0` and `15 * p.coeffV * p.bZero ≤ p.gamma²`:
`90 v (P(ϕ) - P(ϕ₀)) = (ϕ - ϕ₀)² [(45 v (ϕ - ϕ₀) + 2γ + 6s)² + 4γ(3s - γ)]`
with `s = √(γ² - 15 v B₀)`. -/
theorem triEquilibriumPoly_sub_equilibriumAmp_factor (p : PfcCoefficients) (hv : p.coeffV ≠ 0)
    (hdisc : 15 * p.coeffV * p.bZero ≤ p.gamma ^ 2) (ϕ : ℝ) :
    let s := Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)
    let ϕ₀ := triEquilibriumAmp p
    90 * p.coeffV * (triEquilibriumPoly p ϕ - triEquilibriumPoly p ϕ₀) =
      (ϕ - ϕ₀) ^ 2 *
        ((45 * p.coeffV * (ϕ - ϕ₀) + 2 * p.gamma + 6 * s) ^ 2 +
          4 * p.gamma * (3 * s - p.gamma)) := by
  intro s ϕ₀
  have hs2 : s ^ 2 = p.gamma ^ 2 - 15 * p.coeffV * p.bZero :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have h15 : 15 * p.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv
  have hB0 : p.bZero = (p.gamma ^ 2 - s ^ 2) / (15 * p.coeffV) := by
    rw [eq_div_iff h15]; linarith
  have hϕ0 : ϕ₀ = (p.gamma + s) / (15 * p.coeffV) := rfl
  rw [triEquilibriumPoly_apply, triEquilibriumPoly_apply, hϕ0, hB0]
  field_simp [h15]
  ring

private lemma hasDerivAt_triEquilibriumPoly (p : PfcCoefficients) (ϕ : ℝ) :
    HasDerivAt (triEquilibriumPoly p)
      (90 * p.coeffV * ϕ ^ 3 - 12 * p.gamma * ϕ ^ 2 + 6 * p.bZero * ϕ) ϕ := by
  rw [triEquilibriumPoly_def]
  have hid := hasDerivAt_id ϕ
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ϕ) ϕ := by
    have heq : (fun x : ℝ ↦ x ^ 2) = fun x ↦ x * x := by ext x; ring
    rw [heq]; exact (hid.mul hid).congr_deriv (by dsimp only [id_eq]; ring)
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * ϕ ^ 2) ϕ := by
    have heq : (fun x : ℝ ↦ x ^ 3) = fun x ↦ x ^ 2 * x := by ext x; ring
    rw [heq]; exact (h2.mul hid).congr_deriv (by dsimp only [id_eq]; ring)
  have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * ϕ ^ 3) ϕ := by
    have heq : (fun x : ℝ ↦ x ^ 4) = fun x ↦ x ^ 3 * x := by ext x; ring
    rw [heq]; exact (h3.mul hid).congr_deriv (by dsimp only [id_eq]; ring)
  exact (((h4.const_mul (45 / 2 * p.coeffV)).sub (h3.const_mul (4 * p.gamma))).add
    (h2.const_mul (3 * p.bZero))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_triEquilibriumPoly (p : PfcCoefficients) (ϕ : ℝ) :
    HasDerivAt (deriv (triEquilibriumPoly p))
      (270 * p.coeffV * ϕ ^ 2 - 24 * p.gamma * ϕ + 6 * p.bZero) ϕ := by
  have hfun : deriv (triEquilibriumPoly p) =
      fun x ↦ 90 * p.coeffV * x ^ 3 - 12 * p.gamma * x ^ 2 + 6 * p.bZero * x :=
    funext fun x ↦ (hasDerivAt_triEquilibriumPoly p x).deriv
  rw [hfun]
  have hid := hasDerivAt_id ϕ
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ϕ) ϕ := by
    have heq : (fun x : ℝ ↦ x ^ 2) = fun x ↦ x * x := by ext x; ring
    rw [heq]; exact (hid.mul hid).congr_deriv (by dsimp only [id_eq]; ring)
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * ϕ ^ 2) ϕ := by
    have heq : (fun x : ℝ ↦ x ^ 3) = fun x ↦ x ^ 2 * x := by ext x; ring
    rw [heq]; exact (h2.mul hid).congr_deriv (by dsimp only [id_eq]; ring)
  exact (((h3.const_mul (90 * p.coeffV)).sub (h2.const_mul (12 * p.gamma))).add
    (hid.const_mul (6 * p.bZero))).congr_deriv (by ring)

/-- Stationarity of `triEquilibriumAmp p` for `triEquilibriumPoly p` whenever `p.coeffV ≠ 0` and
`15 * p.coeffV * p.bZero ≤ p.gamma ^ 2`. -/
theorem triEquilibriumAmp_deriv_eq_zero (p : PfcCoefficients) (hv : p.coeffV ≠ 0)
    (hdisc : 15 * p.coeffV * p.bZero ≤ p.gamma ^ 2) :
    deriv (triEquilibriumPoly p) (triEquilibriumAmp p) = 0 := by
  rw [(hasDerivAt_triEquilibriumPoly p (triEquilibriumAmp p)).deriv, triEquilibriumAmp_def]
  set s := Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)
  have hs2 : s ^ 2 = p.gamma ^ 2 - 15 * p.coeffV * p.bZero :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have h15 : 15 * p.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv
  have hB0 : p.bZero = (p.gamma ^ 2 - s ^ 2) / (15 * p.coeffV) := by
    rw [eq_div_iff h15]; linarith
  rw [hB0]; field_simp [h15]; ring

/-- PDE stationarity of the homogeneous 2D triangular crystal state `η_j(r) = triEquilibriumAmp p`:
all APFC variational derivatives `apfcVarDeriv` vanish identically. -/
theorem apfcVarDeriv_triCrystalSymmetry_equilibriumAmp (p : PfcCoefficients) (hv : p.coeffV ≠ 0)
    (hdisc : 15 * p.coeffV * p.bZero ≤ p.gamma ^ 2) (j : Fin 3)
    (r : EuclideanSpace ℝ (Fin 2)) :
    apfcVarDeriv p triCrystalSymmetry (fun _ _ ↦ (triEquilibriumAmp p : ℂ)) j r = 0 := by
  let ϕ₀ := triEquilibriumAmp p
  have hd := triEquilibriumAmp_deriv_eq_zero p hv hdisc
  rw [(hasDerivAt_triEquilibriumPoly p ϕ₀).deriv] at hd
  rw [apfcVarDeriv_apply]
  have hs2 : apfcSigmaOp (triCrystalSymmetry.wavevec j)
      (apfcSigmaOp (triCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ₀ : ℂ))) r = 0 := by
    change apfcSigmaOp (triCrystalSymmetry.wavevec j)
      (fun x ↦ apfcSigmaOp (triCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ₀ : ℂ)) x) r = 0
    simp_rw [apfcSigmaOp_const]
  change (p.bZero : ℂ) * (ϕ₀ : ℂ) +
      (p.bX : ℂ) * apfcSigmaOp (triCrystalSymmetry.wavevec j)
        (apfcSigmaOp (triCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ₀ : ℂ))) r +
      (3 * p.coeffV * (amplitudeSq (fun _ : Fin 3 ↦ (ϕ₀ : ℂ)) - ‖(ϕ₀ : ℂ)‖ ^ 2) : ℂ) *
        (ϕ₀ : ℂ) +
      triCrystalSymmetry.symVarDeriv p j (fun _ ↦ (ϕ₀ : ℂ)) = 0
  rw [hs2, mul_zero, add_zero]
  have hn2 : ‖(ϕ₀ : ℂ)‖ ^ 2 = ϕ₀ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn2c : ((‖(ϕ₀ : ℂ)‖ : ℝ) : ℂ) ^ 2 = (ϕ₀ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hn2, Complex.ofReal_pow]
  have herase : (∏ i ∈ Finset.univ.erase j, starRingEnd ℂ (ϕ₀ : ℂ)) = ((ϕ₀ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.conj_ofReal, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    norm_cast
  simp only [amplitudeSq_apply, hn2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, triCrystalSymmetry_symVarDeriv, herase]
  have hreal : p.bZero * ϕ₀ + 3 * p.coeffV * (2 * (3 * ϕ₀ ^ 2) - ϕ₀ ^ 2) * ϕ₀ +
      (-2 * p.gamma * ϕ₀ ^ 2) = 0 := by linarith
  have hc := congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hc ⊢
  rw [hn2c]
  exact hc

/-- Strictly positive second derivative `P_tri''(ϕ₀) > 0` at `ϕ₀ = triEquilibriumAmp p` whenever
`0 < p.coeffV`, `0 ≤ p.gamma`, and `15 * p.coeffV * p.bZero < p.gamma ^ 2`. -/
theorem triEquilibriumAmp_deriv_deriv_pos (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : 0 ≤ p.gamma) (hdisc : 15 * p.coeffV * p.bZero < p.gamma ^ 2) :
    0 < deriv (deriv (triEquilibriumPoly p)) (triEquilibriumAmp p) := by
  rw [(hasDerivAt_deriv_triEquilibriumPoly p (triEquilibriumAmp p)).deriv, triEquilibriumAmp_def]
  set s := Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hs2 : s ^ 2 = p.gamma ^ 2 - 15 * p.coeffV * p.bZero :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have h15 : 15 * p.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv.ne'
  have hB0 : p.bZero = (p.gamma ^ 2 - s ^ 2) / (15 * p.coeffV) := by
    rw [eq_div_iff h15]; linarith
  have heq : 270 * p.coeffV * ((p.gamma + s) / (15 * p.coeffV)) ^ 2 -
      24 * p.gamma * ((p.gamma + s) / (15 * p.coeffV)) + 6 * p.bZero =
      4 * s * (s + p.gamma) / (5 * p.coeffV) := by
    rw [hB0]; field_simp [hv.ne']; ring
  rw [heq]
  positivity

/-- Strict local minimality of `triEquilibriumAmp p` for `triEquilibriumPoly p` whenever
`0 < p.coeffV`, `0 ≤ p.gamma`, and `15 * p.coeffV * p.bZero < p.gamma ^ 2`. -/
theorem triEquilibriumAmp_isStrictLocalMin (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : 0 ≤ p.gamma) (hdisc : 15 * p.coeffV * p.bZero < p.gamma ^ 2) :
    ∀ᶠ ϕ in nhds (triEquilibriumAmp p),
      ϕ ≠ triEquilibriumAmp p →
        triEquilibriumPoly p (triEquilibriumAmp p) < triEquilibriumPoly p ϕ := by
  let s := Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)
  let ϕ₀ := triEquilibriumAmp p
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  let Q : ℝ → ℝ :=
    fun ϕ ↦ (45 * p.coeffV * (ϕ - ϕ₀) + 2 * p.gamma + 6 * s) ^ 2 + 4 * p.gamma * (3 * s - p.gamma)
  have hQ0 : 0 < Q ϕ₀ := by
    dsimp [Q]; rw [sub_self, mul_zero, zero_add]
    have hrew : (2 * p.gamma + 6 * s) ^ 2 + 4 * p.gamma * (3 * s - p.gamma) =
        36 * s * (s + p.gamma) := by ring
    rw [hrew]; positivity
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hev : ∀ᶠ ϕ in nhds ϕ₀, 0 < Q ϕ :=
    (hQ_cont.tendsto ϕ₀).eventually (lt_mem_nhds hQ0)
  refine hev.mono fun ϕ hQϕ hne ↦ ?_
  have hfac := triEquilibriumPoly_sub_equilibriumAmp_factor p hv.ne' hdisc.le ϕ
  change 90 * p.coeffV * (triEquilibriumPoly p ϕ - triEquilibriumPoly p ϕ₀) =
    (ϕ - ϕ₀) ^ 2 * Q ϕ at hfac
  have hpos_rhs : 0 < (ϕ - ϕ₀) ^ 2 * Q ϕ :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hQϕ
  linarith [(mul_pos_iff_of_pos_left (by positivity : 0 < 90 * p.coeffV)).mp
    (hfac.symm ▸ hpos_rhs)]

/-- Local minimality of `triEquilibriumAmp p` for `triEquilibriumPoly p`. -/
theorem triEquilibriumAmp_isLocalMin (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : 0 ≤ p.gamma) (hdisc : 15 * p.coeffV * p.bZero < p.gamma ^ 2) :
    IsLocalMin (triEquilibriumPoly p) (triEquilibriumAmp p) := by
  refine (triEquilibriumAmp_isStrictLocalMin p hv hγ hdisc).mono fun ϕ hlt ↦ ?_
  rcases eq_or_ne ϕ (triEquilibriumAmp p) with rfl | hne
  · exact le_rfl
  · exact (hlt hne).le

/-- Necessary and sufficient condition for `triEquilibriumAmp p` to be a global minimizer of
`triEquilibriumPoly p` on all of `ℝ` (given `0 < p.coeffV` and `15 * p.coeffV * p.bZero ≤ γ²`):
`0 ≤ p.gamma ∧ 135 * p.coeffV * p.bZero ≤ 8 * p.gamma ^ 2`. -/
theorem triEquilibriumAmp_isGlobalMin_iff (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hdisc : 15 * p.coeffV * p.bZero ≤ p.gamma ^ 2) :
    (∀ ϕ : ℝ, triEquilibriumPoly p (triEquilibriumAmp p) ≤ triEquilibriumPoly p ϕ) ↔
      0 ≤ p.gamma ∧ 135 * p.coeffV * p.bZero ≤ 8 * p.gamma ^ 2 := by
  let s := Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)
  let ϕ₀ := triEquilibriumAmp p
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = p.gamma ^ 2 - 15 * p.coeffV * p.bZero :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have hfac : ∀ ϕ : ℝ, 90 * p.coeffV * (triEquilibriumPoly p ϕ - triEquilibriumPoly p ϕ₀) =
      (ϕ - ϕ₀) ^ 2 *
        ((45 * p.coeffV * (ϕ - ϕ₀) + 2 * p.gamma + 6 * s) ^ 2 +
          4 * p.gamma * (3 * s - p.gamma)) :=
    triEquilibriumPoly_sub_equilibriumAmp_factor p hv.ne' hdisc
  refine ⟨fun hmin ↦ ?_, fun ⟨hγ, hcoex⟩ ϕ ↦ ?_⟩
  · by_cases hγ : 0 ≤ p.gamma
    · refine ⟨hγ, ?_⟩
      rcases eq_or_lt_of_le hγ with hγ0 | hγ_pos
      · linarith [hdisc, show p.gamma ^ 2 = 0 by rw [← hγ0]; ring]
      · let ϕstar : ℝ := ϕ₀ - (2 * p.gamma + 6 * s) / (45 * p.coeffV)
        have h45 : 45 * p.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv.ne'
        have hsub : ϕstar - ϕ₀ = -(2 * p.gamma + 6 * s) / (45 * p.coeffV) := by
          dsimp [ϕstar]; ring
        have hne : ϕstar - ϕ₀ ≠ 0 := by
          rw [hsub]
          exact div_ne_zero (by linarith) h45
        have hsq_zero : 45 * p.coeffV * (ϕstar - ϕ₀) + 2 * p.gamma + 6 * s = 0 := by
          rw [hsub]; field_simp [h45]; ring
        have hval := hfac ϕstar
        rw [hsq_zero, zero_pow two_ne_zero, zero_add] at hval
        have hge0 : 0 ≤ (ϕstar - ϕ₀) ^ 2 * (4 * p.gamma * (3 * s - p.gamma)) := by
          linarith [hmin ϕstar, mul_nonneg (by positivity : 0 ≤ 90 * p.coeffV)
            (sub_nonneg.mpr (hmin ϕstar))]
        have h3s : 0 ≤ 3 * s - p.gamma := by
          have h1 : 0 ≤ 4 * p.gamma * (3 * s - p.gamma) :=
            nonneg_of_mul_nonneg_right hge0 (sq_pos_of_ne_zero hne)
          exact nonneg_of_mul_nonneg_right h1 (by positivity)
        have h9s2 : p.gamma ^ 2 ≤ 9 * s ^ 2 := by nlinarith
        linarith [hs2]
    · push Not at hγ
      exfalso
      have h45 : 45 * p.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv.ne'
      by_cases h26 : 2 * p.gamma + 6 * s = 0
      · let ϕ1 : ℝ := ϕ₀ + p.gamma / (45 * p.coeffV)
        have hsub : ϕ1 - ϕ₀ = p.gamma / (45 * p.coeffV) := by dsimp [ϕ1]; ring
        have hne : ϕ1 - ϕ₀ ≠ 0 := by rw [hsub]; exact div_ne_zero hγ.ne h45
        have hval := hfac ϕ1
        have hbr : (45 * p.coeffV * (ϕ1 - ϕ₀) + 2 * p.gamma + 6 * s) ^ 2 +
            4 * p.gamma * (3 * s - p.gamma) = -7 * p.gamma ^ 2 := by
          rw [hsub]; field_simp [h45]; nlinarith [h26]
        rw [hbr] at hval
        have hneg : (ϕ1 - ϕ₀) ^ 2 * (-7 * p.gamma ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) (by nlinarith [sq_pos_of_ne_zero hγ.ne])
        linarith [hmin ϕ1, mul_nonneg (by positivity : 0 ≤ 90 * p.coeffV)
          (sub_nonneg.mpr (hmin ϕ1))]
      · let ϕstar : ℝ := ϕ₀ - (2 * p.gamma + 6 * s) / (45 * p.coeffV)
        have hsub : ϕstar - ϕ₀ = -(2 * p.gamma + 6 * s) / (45 * p.coeffV) := by
          dsimp [ϕstar]; ring
        have hne : ϕstar - ϕ₀ ≠ 0 := by
          rw [hsub]; exact div_ne_zero (neg_ne_zero.mpr h26) h45
        have hsq_zero : 45 * p.coeffV * (ϕstar - ϕ₀) + 2 * p.gamma + 6 * s = 0 := by
          rw [hsub]; field_simp [h45]; ring
        have hval := hfac ϕstar
        rw [hsq_zero, zero_pow two_ne_zero, zero_add] at hval
        have hneg : (ϕstar - ϕ₀) ^ 2 * (4 * p.gamma * (3 * s - p.gamma)) < 0 :=
          mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) (by nlinarith)
        linarith [hmin ϕstar, mul_nonneg (by positivity : 0 ≤ 90 * p.coeffV)
          (sub_nonneg.mpr (hmin ϕstar))]
  · have h9s2 : p.gamma ^ 2 ≤ (3 * s) ^ 2 := by nlinarith [hs2]
    have h3s : p.gamma ≤ 3 * s := by nlinarith [hs_nonneg]
    have hbr_nonneg : 0 ≤ (45 * p.coeffV * (ϕ - ϕ₀) + 2 * p.gamma + 6 * s) ^ 2 +
        4 * p.gamma * (3 * s - p.gamma) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.mpr h3s))
    have hrhs : 0 ≤ 90 * p.coeffV * (triEquilibriumPoly p ϕ - triEquilibriumPoly p ϕ₀) := by
      rw [hfac ϕ]; exact mul_nonneg (sq_nonneg _) hbr_nonneg
    linarith [nonneg_of_mul_nonneg_right hrhs (by positivity : 0 < 90 * p.coeffV)]

/-- Strict global uniqueness of `triEquilibriumAmp p` on `ℝ` when `0 < p.coeffV`, `0 < p.gamma`,
and `135 * p.coeffV * p.bZero < 8 * p.gamma ^ 2`. -/
theorem triEquilibriumAmp_lt_of_ne (p : PfcCoefficients) (hv : 0 < p.coeffV) (hγ : 0 < p.gamma)
    (hcoex : 135 * p.coeffV * p.bZero < 8 * p.gamma ^ 2) {ϕ : ℝ}
    (hϕ : ϕ ≠ triEquilibriumAmp p) :
    triEquilibriumPoly p (triEquilibriumAmp p) < triEquilibriumPoly p ϕ := by
  have hdisc : 15 * p.coeffV * p.bZero ≤ p.gamma ^ 2 := by linarith [sq_nonneg p.gamma]
  let s := Real.sqrt (p.gamma ^ 2 - 15 * p.coeffV * p.bZero)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = p.gamma ^ 2 - 15 * p.coeffV * p.bZero :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have h3s : p.gamma < 3 * s := by nlinarith [hs2, hs_nonneg]
  have hfac := triEquilibriumPoly_sub_equilibriumAmp_factor p hv.ne' hdisc ϕ
  have hpos : 0 < (ϕ - triEquilibriumAmp p) ^ 2 *
      ((45 * p.coeffV * (ϕ - triEquilibriumAmp p) + 2 * p.gamma + 6 * s) ^ 2 +
        4 * p.gamma * (3 * s - p.gamma)) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hϕ))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (by nlinarith))
  linarith [(mul_pos_iff_of_pos_left (by positivity : 0 < 90 * p.coeffV)).mp (hfac.symm ▸ hpos)]

/-- Erratum counterexample for Appendix B.2 (`template.tex`, lines 1050-1053): at `benchmarkPfc`
(`B₀ = 0.02, γ = 1/3, v = 1/3`), `triEquilibriumAmp benchmarkPfc` is a strict local minimizer of
`triEquilibriumPoly benchmarkPfc`, yet `triEquilibriumPoly benchmarkPfc 0 = 0` is strictly lower
than `triEquilibriumPoly benchmarkPfc (triEquilibriumAmp benchmarkPfc)`, so `ϕ₀` is metastable and
NOT the global minimum on `ℝ`. -/
theorem triEquilibriumAmp_not_globalMin_benchmarkPfc :
    (∀ᶠ ϕ in nhds (triEquilibriumAmp benchmarkPfc),
      ϕ ≠ triEquilibriumAmp benchmarkPfc →
        triEquilibriumPoly benchmarkPfc (triEquilibriumAmp benchmarkPfc) <
          triEquilibriumPoly benchmarkPfc ϕ) ∧
      IsLocalMin (triEquilibriumPoly benchmarkPfc) (triEquilibriumAmp benchmarkPfc) ∧
      triEquilibriumPoly benchmarkPfc 0 <
        triEquilibriumPoly benchmarkPfc (triEquilibriumAmp benchmarkPfc) ∧
      ¬ ∀ ϕ : ℝ,
        triEquilibriumPoly benchmarkPfc (triEquilibriumAmp benchmarkPfc) ≤
          triEquilibriumPoly benchmarkPfc ϕ := by
  have hv : 0 < benchmarkPfc.coeffV := by simp [benchmarkPfc_coeffV]
  have hγ : 0 ≤ benchmarkPfc.gamma := by simp [benchmarkPfc_gamma]
  have hdisc : 15 * benchmarkPfc.coeffV * benchmarkPfc.bZero < benchmarkPfc.gamma ^ 2 := by
    simp [benchmarkPfc_coeffV, benchmarkPfc_bZero, benchmarkPfc_gamma]; norm_num
  have hstrict := triEquilibriumAmp_isStrictLocalMin benchmarkPfc hv hγ hdisc
  have hloc := triEquilibriumAmp_isLocalMin benchmarkPfc hv hγ hdisc
  have hlt0 : triEquilibriumPoly benchmarkPfc 0 <
      triEquilibriumPoly benchmarkPfc (triEquilibriumAmp benchmarkPfc) := by
    have hfac := triEquilibriumPoly_sub_equilibriumAmp_factor benchmarkPfc hv.ne' hdisc.le 0
    set s := Real.sqrt (benchmarkPfc.gamma ^ 2 - 15 * benchmarkPfc.coeffV * benchmarkPfc.bZero)
    have hs_val : s = Real.sqrt (1 / 90) := by
      dsimp [s]; congr 1
      simp [benchmarkPfc_gamma, benchmarkPfc_coeffV, benchmarkPfc_bZero]; norm_num
    have hs_pos : 0 < s := by rw [hs_val]; positivity
    have hs2 : s ^ 2 = 1 / 90 := by rw [hs_val]; exact Real.sq_sqrt (by norm_num)
    have h3s_lt : 3 * s < 1 / 3 := by nlinarith [hs2, hs_pos]
    have hϕ0 : triEquilibriumAmp benchmarkPfc = (1 / 3 + s) / 5 := by
      rw [triEquilibriumAmp_def]
      change (benchmarkPfc.gamma + s) / (15 * benchmarkPfc.coeffV) = _
      simp [benchmarkPfc_gamma, benchmarkPfc_coeffV]; ring
    rw [triEquilibriumPoly_zero, hϕ0] at hfac ⊢
    simp only [benchmarkPfc_coeffV, benchmarkPfc_gamma] at hfac
    have hbr_neg : (45 * (1 / 3 : ℝ) * (0 - (1 / 3 + s) / 5) + 2 * (1 / 3) + 6 * s) ^ 2 +
        4 * (1 / 3) * (3 * s - 1 / 3) < 0 := by
      have hrew : (45 * (1 / 3 : ℝ) * (0 - (1 / 3 + s) / 5) + 2 * (1 / 3) + 6 * s) ^ 2 +
          4 * (1 / 3) * (3 * s - 1 / 3) = (3 * s - 1 / 3) * (3 * s + 1) := by ring
      rw [hrew]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hrhs_neg : (0 - (1 / 3 + s) / 5) ^ 2 *
        ((45 * (1 / 3 : ℝ) * (0 - (1 / 3 + s) / 5) + 2 * (1 / 3) + 6 * s) ^ 2 +
          4 * (1 / 3) * (3 * s - 1 / 3)) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) hbr_neg
    linarith
  refine ⟨hstrict, hloc, hlt0, fun hall ↦ (hall 0).not_gt hlt0⟩

/-- Negative-`γ` counterexample for Appendix B.2: whenever `0 < p.coeffV`, `p.gamma < 0`, and
`15 * p.coeffV * p.bZero ≤ p.gamma ^ 2`, the positive-radical formula `triEquilibriumAmp p` is
never a global minimizer of `triEquilibriumPoly p` on `ℝ`. -/
theorem triEquilibriumAmp_not_globalMin_of_gamma_neg (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : p.gamma < 0) (hdisc : 15 * p.coeffV * p.bZero ≤ p.gamma ^ 2) :
    ∃ ϕ : ℝ, triEquilibriumPoly p ϕ < triEquilibriumPoly p (triEquilibriumAmp p) := by
  by_contra! hall
  exact hγ.not_ge ((triEquilibriumAmp_isGlobalMin_iff p hv hdisc).mp hall).1

/-- Stationarity of `bccEquilibriumAmp p` for `bccEquilibriumPoly p` whenever `p.coeffV ≠ 0` and
`45 * p.coeffV * p.bZero ≤ 4 * p.gamma ^ 2`. -/
theorem bccEquilibriumAmp_deriv_eq_zero (p : PfcCoefficients) (hv : p.coeffV ≠ 0)
    (hdisc : 45 * p.coeffV * p.bZero ≤ 4 * p.gamma ^ 2) :
    deriv (bccEquilibriumPoly p) (bccEquilibriumAmp p) = 0 := by
  let p' : PfcCoefficients := ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩
  have hv' : p'.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv
  have hdisc' : 15 * p'.coeffV * p'.bZero ≤ p'.gamma ^ 2 := by dsimp [p']; linarith
  have hfun : bccEquilibriumPoly p = fun ϕ ↦ 2 * triEquilibriumPoly p' ϕ :=
    funext (bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly p)
  rw [hfun, bccEquilibriumAmp_eq_triEquilibriumAmp]
  change deriv (fun ϕ ↦ 2 * triEquilibriumPoly p' ϕ) (triEquilibriumAmp p') = 0
  have hd := (hasDerivAt_triEquilibriumPoly p' (triEquilibriumAmp p')).const_mul 2
  rw [hd.deriv, ← (hasDerivAt_triEquilibriumPoly p' (triEquilibriumAmp p')).deriv,
    triEquilibriumAmp_deriv_eq_zero p' hv' hdisc', mul_zero]

/-- PDE stationarity of the homogeneous 3D BCC crystal state `η_j(r) = bccEquilibriumAmp p`: all
six APFC variational derivatives `apfcVarDeriv` vanish identically. -/
theorem apfcVarDeriv_bccCrystalSymmetry_equilibriumAmp (p : PfcCoefficients) (hv : p.coeffV ≠ 0)
    (hdisc : 45 * p.coeffV * p.bZero ≤ 4 * p.gamma ^ 2) (j : Fin 6)
    (r : EuclideanSpace ℝ (Fin 3)) :
    apfcVarDeriv p bccCrystalSymmetry (fun _ _ ↦ (bccEquilibriumAmp p : ℂ)) j r = 0 := by
  let ϕ₀ := bccEquilibriumAmp p
  let p' : PfcCoefficients := ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩
  have hv' : p'.coeffV ≠ 0 := mul_ne_zero (by norm_num) hv
  have hdisc' : 15 * p'.coeffV * p'.bZero ≤ p'.gamma ^ 2 := by dsimp [p']; linarith
  have hd := triEquilibriumAmp_deriv_eq_zero p' hv' hdisc'
  rw [← bccEquilibriumAmp_eq_triEquilibriumAmp p, (hasDerivAt_triEquilibriumPoly p' ϕ₀).deriv] at hd
  dsimp [p'] at hd
  rw [apfcVarDeriv_apply]
  have hs2 : apfcSigmaOp (bccCrystalSymmetry.wavevec j)
      (apfcSigmaOp (bccCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ₀ : ℂ))) r = 0 := by
    change apfcSigmaOp (bccCrystalSymmetry.wavevec j)
      (fun x ↦ apfcSigmaOp (bccCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ₀ : ℂ)) x) r = 0
    simp_rw [apfcSigmaOp_const]
  change (p.bZero : ℂ) * (ϕ₀ : ℂ) +
      (p.bX : ℂ) * apfcSigmaOp (bccCrystalSymmetry.wavevec j)
        (apfcSigmaOp (bccCrystalSymmetry.wavevec j) (fun _ ↦ (ϕ₀ : ℂ))) r +
      (3 * p.coeffV * (amplitudeSq (fun _ : Fin 6 ↦ (ϕ₀ : ℂ)) - ‖(ϕ₀ : ℂ)‖ ^ 2) : ℂ) *
        (ϕ₀ : ℂ) +
      bccCrystalSymmetry.symVarDeriv p j (fun _ ↦ (ϕ₀ : ℂ)) = 0
  rw [hs2, mul_zero, add_zero]
  have hn2 : ‖(ϕ₀ : ℂ)‖ ^ 2 = ϕ₀ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn2c : ((‖(ϕ₀ : ℂ)‖ : ℝ) : ℂ) ^ 2 = (ϕ₀ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hn2, Complex.ofReal_pow]
  have hsym : bccCrystalSymmetry.symVarDeriv p j (fun _ ↦ (ϕ₀ : ℂ)) =
      ((-4 * p.gamma * ϕ₀ ^ 2 + 12 * p.coeffV * ϕ₀ ^ 3 : ℝ) : ℂ) := by
    rw [bccCrystalSymmetry_symVarDeriv]
    fin_cases j <;> simp only [bccSymmetryVarDeriv_def, Complex.conj_ofReal] <;> push_cast <;> ring
  simp only [amplitudeSq_apply, hn2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, hsym]
  have hreal : p.bZero * ϕ₀ + 3 * p.coeffV * (2 * (6 * ϕ₀ ^ 2) - ϕ₀ ^ 2) * ϕ₀ +
      (-4 * p.gamma * ϕ₀ ^ 2 + 12 * p.coeffV * ϕ₀ ^ 3) = 0 := by linarith
  have hc := congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hc ⊢
  rw [hn2c]
  exact hc

/-- Strictly positive second derivative `P_bcc''(ϕ₀) > 0` at `ϕ₀ = bccEquilibriumAmp p` whenever
`0 < p.coeffV`, `0 ≤ p.gamma`, and `45 * p.coeffV * p.bZero < 4 * p.gamma ^ 2`. -/
theorem bccEquilibriumAmp_deriv_deriv_pos (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : 0 ≤ p.gamma) (hdisc : 45 * p.coeffV * p.bZero < 4 * p.gamma ^ 2) :
    0 < deriv (deriv (bccEquilibriumPoly p)) (bccEquilibriumAmp p) := by
  let p' : PfcCoefficients := ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩
  have hv' : 0 < p'.coeffV := by dsimp [p']; positivity
  have hγ' : 0 ≤ p'.gamma := by dsimp [p']; linarith
  have hdisc' : 15 * p'.coeffV * p'.bZero < p'.gamma ^ 2 := by dsimp [p']; linarith
  have hfun : bccEquilibriumPoly p = fun ϕ ↦ 2 * triEquilibriumPoly p' ϕ :=
    funext (bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly p)
  have hd1 : deriv (bccEquilibriumPoly p) = fun ϕ ↦ 2 * deriv (triEquilibriumPoly p') ϕ := by
    rw [hfun]; ext ϕ
    rw [((hasDerivAt_triEquilibriumPoly p' ϕ).const_mul 2).deriv,
      (hasDerivAt_triEquilibriumPoly p' ϕ).deriv]
  rw [hd1, bccEquilibriumAmp_eq_triEquilibriumAmp]
  change 0 < deriv (fun ϕ ↦ 2 * deriv (triEquilibriumPoly p') ϕ) (triEquilibriumAmp p')
  rw [((hasDerivAt_deriv_triEquilibriumPoly p' (triEquilibriumAmp p')).const_mul 2).deriv,
    ← (hasDerivAt_deriv_triEquilibriumPoly p' (triEquilibriumAmp p')).deriv]
  exact mul_pos zero_lt_two (triEquilibriumAmp_deriv_deriv_pos p' hv' hγ' hdisc')

/-- Strict local minimality of `bccEquilibriumAmp p` for `bccEquilibriumPoly p` whenever
`0 < p.coeffV`, `0 ≤ p.gamma`, and `45 * p.coeffV * p.bZero < 4 * p.gamma ^ 2`. -/
theorem bccEquilibriumAmp_isStrictLocalMin (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : 0 ≤ p.gamma) (hdisc : 45 * p.coeffV * p.bZero < 4 * p.gamma ^ 2) :
    ∀ᶠ ϕ in nhds (bccEquilibriumAmp p),
      ϕ ≠ bccEquilibriumAmp p →
        bccEquilibriumPoly p (bccEquilibriumAmp p) < bccEquilibriumPoly p ϕ := by
  let p' : PfcCoefficients := ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩
  have hv' : 0 < p'.coeffV := by dsimp [p']; positivity
  have hγ' : 0 ≤ p'.gamma := by dsimp [p']; linarith
  have hdisc' : 15 * p'.coeffV * p'.bZero < p'.gamma ^ 2 := by dsimp [p']; linarith
  rw [bccEquilibriumAmp_eq_triEquilibriumAmp]
  refine (triEquilibriumAmp_isStrictLocalMin p' hv' hγ' hdisc').mono fun ϕ hlt hne ↦ ?_
  rw [bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly,
    bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly]
  exact mul_lt_mul_of_pos_left (hlt hne) zero_lt_two

/-- Local minimality of `bccEquilibriumAmp p` for `bccEquilibriumPoly p`. -/
theorem bccEquilibriumAmp_isLocalMin (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hγ : 0 ≤ p.gamma) (hdisc : 45 * p.coeffV * p.bZero < 4 * p.gamma ^ 2) :
    IsLocalMin (bccEquilibriumPoly p) (bccEquilibriumAmp p) := by
  refine (bccEquilibriumAmp_isStrictLocalMin p hv hγ hdisc).mono fun ϕ hlt ↦ ?_
  rcases eq_or_ne ϕ (bccEquilibriumAmp p) with rfl | hne
  · exact le_rfl
  · exact (hlt hne).le

/-- Necessary and sufficient condition for `bccEquilibriumAmp p` to be a global minimizer of
`bccEquilibriumPoly p` on all of `ℝ` (given `0 < p.coeffV` and `45 * p.coeffV * p.bZero ≤ 4 γ²`):
`0 ≤ p.gamma ∧ 405 * p.coeffV * p.bZero ≤ 32 * p.gamma ^ 2`. -/
theorem bccEquilibriumAmp_isGlobalMin_iff (p : PfcCoefficients) (hv : 0 < p.coeffV)
    (hdisc : 45 * p.coeffV * p.bZero ≤ 4 * p.gamma ^ 2) :
    (∀ ϕ : ℝ, bccEquilibriumPoly p (bccEquilibriumAmp p) ≤ bccEquilibriumPoly p ϕ) ↔
      0 ≤ p.gamma ∧ 405 * p.coeffV * p.bZero ≤ 32 * p.gamma ^ 2 := by
  let p' : PfcCoefficients := ⟨p.bZero, p.bX, 2 * p.gamma, 3 * p.coeffV⟩
  have hv' : 0 < p'.coeffV := by dsimp [p']; positivity
  have hdisc' : 15 * p'.coeffV * p'.bZero ≤ p'.gamma ^ 2 := by dsimp [p']; linarith
  have heq : (∀ ϕ : ℝ, bccEquilibriumPoly p (bccEquilibriumAmp p) ≤ bccEquilibriumPoly p ϕ) ↔
      ∀ ϕ : ℝ, triEquilibriumPoly p' (triEquilibriumAmp p') ≤ triEquilibriumPoly p' ϕ := by
    simp_rw [bccEquilibriumAmp_eq_triEquilibriumAmp,
      bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly]
    exact forall_congr' fun _ ↦ mul_le_mul_iff_right₀ zero_lt_two
  rw [heq, triEquilibriumAmp_isGlobalMin_iff p' hv' hdisc']
  dsimp [p']
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- At `benchmarkPfc` (`B₀ = 0.02, γ = 1/3, v = 1/3`), `bccEquilibriumAmp benchmarkPfc` is the
unique global minimizer of `bccEquilibriumPoly benchmarkPfc` on `ℝ` (`2.7 < 32/9`), with strictly
negative crystalline free energy relative to the homogeneous liquid state `ϕ = 0`. -/
theorem bccEquilibriumAmp_isGlobalMin_benchmarkPfc :
    (∀ ϕ : ℝ, bccEquilibriumPoly benchmarkPfc (bccEquilibriumAmp benchmarkPfc) ≤
      bccEquilibriumPoly benchmarkPfc ϕ) ∧
      (∀ ϕ : ℝ, ϕ ≠ bccEquilibriumAmp benchmarkPfc →
        bccEquilibriumPoly benchmarkPfc (bccEquilibriumAmp benchmarkPfc) <
          bccEquilibriumPoly benchmarkPfc ϕ) ∧
      bccEquilibriumPoly benchmarkPfc (bccEquilibriumAmp benchmarkPfc) < 0 := by
  let p' : PfcCoefficients :=
    ⟨benchmarkPfc.bZero, benchmarkPfc.bX, 2 * benchmarkPfc.gamma, 3 * benchmarkPfc.coeffV⟩
  have hv' : 0 < p'.coeffV := by dsimp [p']; simp [benchmarkPfc_coeffV]
  have hγ' : 0 < p'.gamma := by dsimp [p']; simp [benchmarkPfc_gamma]
  have hcoex' : 135 * p'.coeffV * p'.bZero < 8 * p'.gamma ^ 2 := by
    dsimp [p']; simp [benchmarkPfc_coeffV, benchmarkPfc_bZero, benchmarkPfc_gamma]; norm_num
  have hstrict : ∀ ϕ : ℝ, ϕ ≠ bccEquilibriumAmp benchmarkPfc →
      bccEquilibriumPoly benchmarkPfc (bccEquilibriumAmp benchmarkPfc) <
        bccEquilibriumPoly benchmarkPfc ϕ := by
    intro ϕ hne
    rw [bccEquilibriumAmp_eq_triEquilibriumAmp] at hne ⊢
    rw [bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly,
      bccEquilibriumPoly_eq_two_mul_triEquilibriumPoly]
    exact mul_lt_mul_of_pos_left (triEquilibriumAmp_lt_of_ne p' hv' hγ' hcoex' hne) zero_lt_two
  have hall : ∀ ϕ : ℝ, bccEquilibriumPoly benchmarkPfc (bccEquilibriumAmp benchmarkPfc) ≤
      bccEquilibriumPoly benchmarkPfc ϕ := fun ϕ ↦ by
    rcases eq_or_ne ϕ (bccEquilibriumAmp benchmarkPfc) with rfl | hne
    · exact le_rfl
    · exact (hstrict ϕ hne).le
  have h0_ne : (0 : ℝ) ≠ bccEquilibriumAmp benchmarkPfc := by
    rw [bccEquilibriumAmp_def, benchmarkPfc_gamma, benchmarkPfc_coeffV, benchmarkPfc_bZero]
    have hs : 0 ≤ Real.sqrt (4 * (1 / 3 : ℝ) ^ 2 - 45 * (1 / 3) * 0.02) := Real.sqrt_nonneg _
    linarith
  have hneg : bccEquilibriumPoly benchmarkPfc (bccEquilibriumAmp benchmarkPfc) < 0 := by
    simpa [bccEquilibriumPoly_zero] using hstrict 0 h0_ne
  exact ⟨hall, hstrict, hneg⟩

end Papers.arxiv_2410_22720
