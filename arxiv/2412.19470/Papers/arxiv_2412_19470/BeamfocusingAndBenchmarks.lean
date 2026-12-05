module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v1), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.MetricsAndFormulation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Near-Field Beamfocusing, FPA Benchmarks, and Joint Non-Vacuity

This module formalizes Sections IV-C and IV-D of `arXiv:2412.19470v1` (*Movable Antenna-Aided
Near-Field Integrated Sensing and Communication*), together with a concrete 3D intended-domain
joint non-vacuity theorem matching the simulation geometry of Section IV-A (Table I). It covers
the near-field spherical-wave array response, multi-point beamfocusing vector, and normalized
beamforming gain (44)--(46); Rayleigh-distance and near-field region expansion with the moving
region size $A$; the asymptotic far-field plane-wave limit, collinear range ambiguity in the
far-field regime, and strict near-field range discrimination along a single direction; the
centered uniform planar array (UPA) benchmark geometries FPAF and FPAH, their feasibility,
variational dominance of movable-antenna joint optimization over fixed-position benchmarks, and
pure communication / pure sensing weighted sum-rate (WSR) boundary reductions; and joint
satisfiability of all standing constraints with strictly positive WSR under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19470.arrayResponseVec`, `beamfocusingVec`, `beamformingGain`: near-field
  array response $\mathbf{a}(\mathbf{q})$, multi-focus beamformer $\mathbf{w}_{\mathrm{bf}}$, and
  normalized gain $G(\mathbf{q})$, with `beamformingGain_nonneg`, `beamformingGain_le_card`,
  `beamformingGain_singleton_self`, `beamformingGain_singleton_le_one`,
  `rayleighDistance_strictMono`, and `inNearField_mono`.
- `Papers.arxiv_2412_19470.farFieldResponseVec`, `farFieldBeamfocusingVec`, `farFieldGain`:
  plane-wave far-field response and gain, with `farFieldGain_collinear_eq`,
  `tendsto_spherical_range_diff`, `tendsto_phaseCompensated_arrayResponseVec_ofLp`,
  `twoElemPlanarArray`, and `beamformingGain_strict_range_discrimination`.
- `Papers.arxiv_2412_19470.upaGrid`, `fpafArray`, `fpahArray`: centered 2D UPA geometry and
  full-aperture (FPAF) / half-wavelength (FPAH) benchmarks, with `isFeasiblePositionArray_upaGrid`,
  `isFeasiblePositionArray_fpafArray`, `isFeasiblePositionArray_fpahArray`,
  `isFeasibleJoint_of_fpa`, `fpa_wsr_le_of_ma_upper_bound`, `weightedSumRate_pure_comm`, and
  `weightedSumRate_pure_sensing`.
- `Papers.arxiv_2412_19470.nearFieldISAC_joint_nonvacuity`: concrete 3D near-field ISAC
  realization satisfying simplex weights, full C1--C7 joint feasibility, near-field containment,
  and strictly positive `jointWSR`.

## Source correspondence

- Section IV-A, `MA_ISAC.tex:428-457`, Table I: 3D near-field BS/ground geometry and parameters.
- Section IV-C, `MA_ISAC.tex:477-495`, equations (44)--(46): near-field array response,
  multi-location beamfocusing, Rayleigh near-field expansion, and spherical-to-planar transition.
- Section IV-D, `MA_ISAC.tex:496-530`: FPAF and FPAH UPA benchmarks, MA variational dominance,
  and sensing-communication WSR trade-off extremes.

## Formalization Notes

None in Sections IV-C and IV-D.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators Filter
open scoped ComplexOrder ComplexInnerProductSpace Topology

noncomputable section

/-! ### Near-Field Beamfocusing Model (Section IV-C, Equations (44)--(46)) -/

/-- Near-field spherical-wave array response vector
$\mathbf{a}(\mathbf{q}) = [e^{\mathrm{j}\frac{2\pi}{\lambda}\|\mathbf{t}_1 - \mathbf{q}\|_2},
\dots, e^{\mathrm{j}\frac{2\pi}{\lambda}\|\mathbf{t}_N - \mathbf{q}\|_2}]^T \in \mathbb{C}^N$
evaluated at 3D spatial point $\mathbf{q}$. -/
def arrayResponseVec {N : ℕ} (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n => sphericalPhase lam (t n) q

/-- Explicit formula for `arrayResponseVec` in terms of `sphericalPhase`. -/
theorem arrayResponseVec_def {N : ℕ} (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arrayResponseVec lam q t = WithLp.toLp 2 fun n => sphericalPhase lam (t n) q := by
  rfl

/-- Coordinate evaluation of `arrayResponseVec` at antenna index `n`. -/
@[simp]
theorem arrayResponseVec_ofLp_apply {N : ℕ} (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    (arrayResponseVec lam q t).ofLp n = sphericalPhase lam (t n) q := by
  rfl

/-- `arrayResponseVec` coincides with the transmit near-field response vector `txNearFieldVec`. -/
theorem arrayResponseVec_eq_txNearFieldVec {N : ℕ} (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arrayResponseVec lam q t = txNearFieldVec lam q t := by
  ext n
  simp

/-- Squared Euclidean norm of an $N$-antenna `arrayResponseVec` equals $N$. -/
theorem norm_sq_arrayResponseVec {N : ℕ} (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖arrayResponseVec lam q t‖ ^ 2 = (N : ℝ) := by
  rw [arrayResponseVec_eq_txNearFieldVec]
  exact norm_sq_txNearFieldVec lam q t

/-- Euclidean norm of an $N$-antenna `arrayResponseVec` equals $\sqrt{N}$. -/
@[simp]
theorem norm_arrayResponseVec {N : ℕ} (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖arrayResponseVec lam q t‖ = Real.sqrt (N : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_arrayResponseVec]

/-- Multi-location near-field beamfocusing vector
$\mathbf{w}_{\mathrm{bf}} = \sum_{b=1}^B \mathbf{a}(\tilde{\mathbf{q}}_b) \in \mathbb{C}^N$
superposing the array responses at $B$ desired focal points. -/
def beamfocusingVec {N B : ℕ} (lam : ℝ) (qFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin N) :=
  ∑ b, arrayResponseVec lam (qFocus b) t

/-- Explicit sum formula for `beamfocusingVec`. -/
theorem beamfocusingVec_def {N B : ℕ} (lam : ℝ) (qFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    beamfocusingVec lam qFocus t = ∑ b, arrayResponseVec lam (qFocus b) t := by
  rfl

/-- Coordinate evaluation of `beamfocusingVec` at antenna index `n`. -/
@[simp]
theorem beamfocusingVec_ofLp_apply {N B : ℕ} (lam : ℝ) (qFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    (beamfocusingVec lam qFocus t).ofLp n = ∑ b, sphericalPhase lam (t n) (qFocus b) := by
  simp [beamfocusingVec_def]

/-- Normalized near-field beamforming gain
$G(\mathbf{q}) = \frac{1}{N} |\mathbf{w}_{\mathrm{bf}}^H \mathbf{a}(\mathbf{q})|$ at spatial
query point $\mathbf{q}$. -/
def beamformingGain {N B : ℕ} (lam : ℝ) (qFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (N : ℝ)) * ‖inner ℂ (beamfocusingVec lam qFocus t) (arrayResponseVec lam q t)‖

/-- Explicit formula for `beamformingGain`. -/
theorem beamformingGain_def {N B : ℕ} (lam : ℝ) (qFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    beamformingGain lam qFocus t q =
      (1 / (N : ℝ)) * ‖inner ℂ (beamfocusingVec lam qFocus t) (arrayResponseVec lam q t)‖ := by
  rfl

/-- Normalized beamforming gain is nonnegative everywhere in $\mathbb{R}^3$. -/
theorem beamformingGain_nonneg {N B : ℕ} (lam : ℝ) (qFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ beamformingGain lam qFocus t q := by
  rw [beamformingGain_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _)

/-- For a nonempty $N$-element array interacting with $B$ focal points, the normalized beamforming
gain is bounded above by $B$ everywhere in $\mathbb{R}^3$. -/
theorem beamformingGain_le_card {N B : ℕ} [NeZero N] (lam : ℝ)
    (qFocus : Fin B → EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    beamformingGain lam qFocus t q ≤ (B : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hinner :
      ‖inner ℂ (beamfocusingVec lam qFocus t) (arrayResponseVec lam q t)‖ ≤
        (B : ℝ) * (N : ℝ) := by
    rw [beamfocusingVec_def, sum_inner]
    calc
      ‖∑ b : Fin B, inner ℂ (arrayResponseVec lam (qFocus b) t) (arrayResponseVec lam q t)‖
        ≤ ∑ b : Fin B,
            ‖inner ℂ (arrayResponseVec lam (qFocus b) t) (arrayResponseVec lam q t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _b : Fin B, (N : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          calc
            ‖inner ℂ (arrayResponseVec lam (qFocus b) t) (arrayResponseVec lam q t)‖
              ≤ ‖arrayResponseVec lam (qFocus b) t‖ * ‖arrayResponseVec lam q t‖ :=
                norm_inner_le_norm _ _
            _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by simp
            _ = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
      _ = (B : ℝ) * (N : ℝ) := by simp
  rw [beamformingGain_def]
  calc
    (1 / (N : ℝ)) * ‖inner ℂ (beamfocusingVec lam qFocus t) (arrayResponseVec lam q t)‖
      ≤ (1 / (N : ℝ)) * ((B : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner (one_div_nonneg.mpr (Nat.cast_nonneg N))
    _ = (B : ℝ) := by field_simp [hNpos.ne']

/-- Single-target near-field beamfocusing ($B = 1$) achieves unit normalized gain $G(q_0) = 1$ at
the focal point $q_0$. -/
theorem beamformingGain_singleton_self {N : ℕ} [NeZero N] (lam : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    beamformingGain lam (fun _ : Fin 1 => q₀) t q₀ = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [beamformingGain_def, beamfocusingVec_def, Fin.sum_univ_one]
  rw [inner_self_eq_norm_sq_to_K]
  simp [hNne]

/-- Single-target near-field beamfocusing ($B = 1$) satisfies $G(q) \le 1$ at all points $q$,
confirming that $q_0$ is a global maximum of $G$. -/
theorem beamformingGain_singleton_le_one {N : ℕ} [NeZero N] (lam : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    beamformingGain lam (fun _ : Fin 1 => q₀) t q ≤ 1 := by
  simpa using beamformingGain_le_card lam (fun _ : Fin 1 => q₀) t q

/-- Enlarging the side length $A$ of the planar square moving region expands the feasible region
monotonically. -/
theorem planarSquareRegion_mono (center : ℝ × ℝ) {A₁ A₂ : ℝ} (hA : A₁ ≤ A₂) :
    planarSquareRegion center A₁ ⊆ planarSquareRegion center A₂ := by
  intro p hp
  simp only [mem_planarSquareRegion_iff] at hp ⊢
  exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩

/-- The Rayleigh distance $4 A^2 / \lambda$ is strictly increasing in the moving-region side length
$A$ on $[0, \infty)$ for any positive wavelength $\lambda > 0$. -/
theorem rayleighDistance_strictMono {lam A₁ A₂ : ℝ} (hlam : 0 < lam) (hA₁ : 0 ≤ A₁)
    (hA : A₁ < A₂) : rayleighDistance A₁ lam < rayleighDistance A₂ lam := by
  rw [rayleighDistance_def, rayleighDistance_def]
  have hsq : A₁ ^ 2 < A₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hA₁, abs_of_pos (by linarith)]; exact hA)
  exact div_lt_div_of_pos_right (by linarith) hlam

/-- Non-strict monotonicity of `rayleighDistance` in the moving-region side length $A$. -/
theorem rayleighDistance_mono {lam A₁ A₂ : ℝ} (hlam : 0 < lam) (hA₁ : 0 ≤ A₁)
    (hA : A₁ ≤ A₂) : rayleighDistance A₁ lam ≤ rayleighDistance A₂ lam := by
  rcases eq_or_lt_of_le hA with rfl | hlt
  · exact le_rfl
  · exact (rayleighDistance_strictMono hlam hA₁ hlt).le

/-- Increasing the moving-region side length from $A_1$ to $A_2$ expands the BS near-field ball:
every point in `InNearField A₁ lam` remains in `InNearField A₂ lam`. -/
theorem inNearField_mono {lam A₁ A₂ : ℝ} (hlam : 0 < lam) (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : InNearField A₁ lam q) :
    InNearField A₂ lam q := by
  rw [inNearField_iff] at hq ⊢
  exact lt_of_lt_of_le hq (rayleighDistance_mono hlam hA₁ hA)

/-! ### Plane-Wave Far-Field Limit vs Near-Field Range Discrimination -/

/-- Far-field plane-wave array response vector along direction $\mathbf{u} \in \mathbb{R}^3$, with
entry $n$ equal to $\exp(-\mathrm{j}\frac{2\pi}{\lambda} \langle \mathbf{t}_n, \mathbf{u}
\rangle_{\mathbb{R}})$. -/
def farFieldResponseVec {N : ℕ} (lam : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n =>
    Complex.exp (-Complex.I * (((2 * Real.pi / lam) * inner ℝ (t n) u : ℝ) : ℂ))

/-- Coordinate evaluation of `farFieldResponseVec` at antenna index `n`. -/
@[simp]
theorem farFieldResponseVec_ofLp_apply {N : ℕ} (lam : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    (farFieldResponseVec lam u t).ofLp n =
      Complex.exp (-Complex.I * (((2 * Real.pi / lam) * inner ℝ (t n) u : ℝ) : ℂ)) := by
  rfl

/-- Multi-direction far-field beamforming vector superposing plane-wave responses across $B$
steering directions. -/
def farFieldBeamfocusingVec {N B : ℕ} (lam : ℝ) (uFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin N) :=
  ∑ b, farFieldResponseVec lam (uFocus b) t

/-- Normalized far-field beampattern gain along direction $\mathbf{u}$. -/
def farFieldGain {N B : ℕ} (lam : ℝ) (uFocus : Fin B → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (N : ℝ)) * ‖inner ℂ (farFieldBeamfocusingVec lam uFocus t) (farFieldResponseVec lam u t)‖

private lemma unitDir_ray {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖r • u‖⁻¹ • (r • u) = u := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one, inv_smul_smul₀ hr.ne']

/-- Collinear range ambiguity in the far-field plane-wave model: any two points $r_1 \mathbf{u}$
and $r_2 \mathbf{u}$ ($r_1, r_2 > 0$) along the same unit ray $\mathbf{u}$ have identical unit
direction and therefore identical far-field gain, yielding zero distance resolution. -/
theorem farFieldGain_collinear_eq {N B : ℕ} (lam : ℝ)
    (uFocus : Fin B → EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    farFieldGain lam uFocus t (‖r₁ • u‖⁻¹ • (r₁ • u)) =
      farFieldGain lam uFocus t (‖r₂ • u‖⁻¹ • (r₂ • u)) := by
  rw [unitDir_ray hu hr₁, unitDir_ray hu hr₂]

/-- First-order spherical-to-planar path-difference asymptotics: for any antenna position
$\mathbf{p}$ and unit propagation direction $\mathbf{u}$, $\|\mathbf{p} - R \mathbf{u}\|_2 - R \to
-\langle \mathbf{p}, \mathbf{u} \rangle_{\mathbb{R}}$ as $R \to +\infty$. -/
theorem tendsto_spherical_range_diff (p : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    Tendsto (fun R : ℝ => ‖p - R • u‖ - R) atTop (nhds (-inner ℝ p u)) := by
  have heq : (fun R : ℝ => (‖p‖ ^ 2 * R⁻¹ - 2 * inner ℝ p u) / (‖R⁻¹ • p - u‖ + 1)) =ᶠ[atTop]
      fun R : ℝ => ‖p - R • u‖ - R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRne : R ≠ 0 := hR.ne'
    have hscale : p - R • u = R • (R⁻¹ • p - u) := by
      rw [smul_sub, smul_inv_smul₀ hRne]
    have hnorm : ‖p - R • u‖ = R * ‖R⁻¹ • p - u‖ := by
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hdenom_pos : 0 < ‖R⁻¹ • p - u‖ + 1 := by positivity
    have hsq : ‖p - R • u‖ ^ 2 - R ^ 2 = ‖p‖ ^ 2 - 2 * R * inner ℝ p u := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hu]
      ring
    have hprod : (‖p - R • u‖ - R) * (R * (‖R⁻¹ • p - u‖ + 1)) =
        R * (‖p‖ ^ 2 * R⁻¹ - 2 * inner ℝ p u) := by
      calc
        (‖p - R • u‖ - R) * (R * (‖R⁻¹ • p - u‖ + 1))
          = (‖p - R • u‖ - R) * (‖p - R • u‖ + R) := by rw [hnorm]; ring
        _ = ‖p - R • u‖ ^ 2 - R ^ 2 := by ring
        _ = ‖p‖ ^ 2 - 2 * R * inner ℝ p u := hsq
        _ = R * (‖p‖ ^ 2 * R⁻¹ - 2 * inner ℝ p u) := by
            field_simp [hRne]
    rw [div_eq_iff hdenom_pos.ne']
    exact mul_left_cancel₀ hRne (by simpa [mul_assoc, mul_comm, mul_left_comm] using hprod.symm)
  have hnum : Tendsto (fun R : ℝ => ‖p‖ ^ 2 * R⁻¹ - 2 * inner ℝ p u) atTop
      (nhds (‖p‖ ^ 2 * 0 - 2 * inner ℝ p u)) :=
    ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).sub tendsto_const_nhds)
  have hden_vec : Tendsto (fun R : ℝ => R⁻¹ • p - u) atTop (nhds ((0 : ℝ) • p - u)) :=
    (tendsto_inv_atTop_zero.smul_const p).sub tendsto_const_nhds
  have hden : Tendsto (fun R : ℝ => ‖R⁻¹ • p - u‖ + 1) atTop
      (nhds (‖(0 : ℝ) • p - u‖ + 1)) :=
    hden_vec.norm.add tendsto_const_nhds
  have hden_val : ‖(0 : ℝ) • p - u‖ + 1 = 2 := by
    rw [zero_smul, zero_sub, norm_neg, hu]
    norm_num
  rw [hden_val] at hden
  have hlim : (‖p‖ ^ 2 * 0 - 2 * inner ℝ p u) / 2 = -inner ℝ p u := by ring
  rw [← hlim]
  exact (hnum.div hden (by norm_num)).congr' heq

/-- Coordinatewise asymptotic convergence of the range-phase-compensated spherical-wave array
response $e^{-\mathrm{j}\frac{2\pi}{\lambda} R} \mathbf{a}(R \mathbf{u})$ to the far-field
plane-wave response $\mathbf{a}_{\mathrm{ff}}(\mathbf{u})$ as $R \to +\infty$. -/
theorem tendsto_phaseCompensated_arrayResponseVec_ofLp {N : ℕ} (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    Tendsto
      (fun R : ℝ =>
        ((Complex.exp (-Complex.I * (((2 * Real.pi / lam) * R : ℝ) : ℂ)) •
          arrayResponseVec lam (R • u) t).ofLp n))
      atTop (nhds ((farFieldResponseVec lam u t).ofLp n)) := by
  have hfun :
      (fun R : ℝ =>
        ((Complex.exp (-Complex.I * (((2 * Real.pi / lam) * R : ℝ) : ℂ)) •
          arrayResponseVec lam (R • u) t).ofLp n)) =
      fun R : ℝ =>
        Complex.exp (Complex.I * (((2 * Real.pi / lam) * (‖t n - R • u‖ - R) : ℝ) : ℂ)) := by
    ext R
    simp only [PiLp.smul_apply, arrayResponseVec_ofLp_apply, sphericalPhase_def, smul_eq_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, farFieldResponseVec_ofLp_apply]
  have harg : Tendsto
      (fun R : ℝ => Complex.I * (((2 * Real.pi / lam) * (‖t n - R • u‖ - R) : ℝ) : ℂ))
      atTop
      (nhds (-Complex.I * (((2 * Real.pi / lam) * inner ℝ (t n) u : ℝ) : ℂ))) := by
    have hreal : Tendsto (fun R : ℝ => (2 * Real.pi / lam) * (‖t n - R • u‖ - R)) atTop
        (nhds ((2 * Real.pi / lam) * (-inner ℝ (t n) u))) :=
      tendsto_const_nhds.mul (tendsto_spherical_range_diff (t n) hu)
    have hcast : Tendsto
        (fun R : ℝ => Complex.I * (((2 * Real.pi / lam) * (‖t n - R • u‖ - R) : ℝ) : ℂ))
        atTop
        (nhds (Complex.I * (((2 * Real.pi / lam) * (-inner ℝ (t n) u) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    have htarget : Complex.I * (((2 * Real.pi / lam) * (-inner ℝ (t n) u) : ℝ) : ℂ) =
        -Complex.I * (((2 * Real.pi / lam) * inner ℝ (t n) u : ℝ) : ℂ) := by
      push_cast
      ring
    rwa [htarget] at hcast
  exact Complex.continuous_exp.continuousAt.tendsto.comp harg

private def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma mkVec3_ofLp_zero (x y z : ℝ) : (mkVec3 x y z).ofLp 0 = x := rfl
private lemma mkVec3_ofLp_one (x y z : ℝ) : (mkVec3 x y z).ofLp 1 = y := rfl
private lemma mkVec3_ofLp_two (x y z : ℝ) : (mkVec3 x y z).ofLp 2 = z := rfl

private lemma norm_sq_mkVec3 (x y z : ℝ) : ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mkVec3_ofLp_zero, mkVec3_ofLp_one, mkVec3_ofLp_two, add_assoc]

private lemma norm_sq_sub_mkVec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖mkVec3 x₁ y₁ z₁ - mkVec3 x₂ y₂ z₂‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mkVec3_ofLp_zero, mkVec3_ofLp_one, mkVec3_ofLp_two, add_assoc]

/-- Two-element planar transmit array placing antenna $0$ at the origin $(0, 0, 0)$ and antenna $1$
at $(d, 0, 0)$ in the $z = 0$ array plane. -/
def twoElemPlanarArray (d : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![mkVec3 0 0 0, mkVec3 d 0 0]

/-- Point $(0, 0, r)$ along the boresight $z$-axis at distance $r$ from the BS origin. -/
def boresightPoint (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 0 0 r

/-- Strict near-field range discrimination along a common ray: for any wavelength $\lambda > 0$,
region size $A > 0$, aperture $0 < d \le \min(A / 2, \lambda)$, and distinct positive boresight
distances $0 < r_1 < r_2$, the 2-element array `twoElemPlanarArray d` lies inside
`planarSquareRegion (0, 0) A`, the collinear points $q_1 = (0, 0, r_1)$ and $q_2 = (0, 0, r_2)$
share the exact same unit direction $(0, 0, 1)$, and single-target near-field beamfocusing at
$q_1$ achieves peak gain $G(q_1) = 1$ while strictly suppressing $G(q_2) < 1$. -/
theorem beamformingGain_strict_range_discrimination {lam A d r₁ r₂ : ℝ}
    (hlam : 0 < lam) (hd_pos : 0 < d) (hd_reg : d ≤ A / 2) (hd_lam : d ≤ lam)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    let t := twoElemPlanarArray d
    let q₁ := boresightPoint r₁
    let q₂ := boresightPoint r₂
    (∀ n, t n ∈ planarSquareRegion (0, 0) A) ∧
      ‖q₁‖⁻¹ • q₁ = ‖q₂‖⁻¹ • q₂ ∧
      beamformingGain lam (fun _ : Fin 1 => q₁) t q₁ = 1 ∧
      beamformingGain lam (fun _ : Fin 1 => q₁) t q₂ < 1 := by
  intro t q₁ q₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hA_nonneg : 0 ≤ A / 2 := le_trans hd_pos.le hd_reg
  refine ⟨?_, ?_, beamformingGain_singleton_self lam q₁ t, ?_⟩
  · intro n
    fin_cases n <;>
      simp [t, twoElemPlanarArray, mem_planarSquareRegion_iff, mkVec3_ofLp_zero,
        mkVec3_ofLp_one, mkVec3_ofLp_two, abs_of_pos hd_pos, hA_nonneg, hd_reg]
  · have hq₁ : q₁ = r₁ • mkVec3 0 0 1 := by
      ext i
      fin_cases i <;> simp [q₁, boresightPoint, mkVec3]
    have hq₂ : q₂ = r₂ • mkVec3 0 0 1 := by
      ext i
      fin_cases i <;> simp [q₂, boresightPoint, mkVec3]
    have hu : ‖mkVec3 0 0 1‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkVec3]
      norm_num
    rw [hq₁, hq₂, unitDir_ray hu hr₁, unitDir_ray hu hr₂]
  · have hd01 : ‖t 0 - q₁‖ = r₁ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      have hsq : ‖t 0 - q₁‖ ^ 2 = r₁ ^ 2 := by
        simp only [t, q₁, twoElemPlanarArray, boresightPoint, Matrix.cons_val_zero]
        rw [norm_sq_sub_mkVec3]
        ring
      rw [hsq, Real.sqrt_sq hr₁.le]
    have hd02 : ‖t 0 - q₂‖ = r₂ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      have hsq : ‖t 0 - q₂‖ ^ 2 = r₂ ^ 2 := by
        simp only [t, q₂, twoElemPlanarArray, boresightPoint, Matrix.cons_val_zero]
        rw [norm_sq_sub_mkVec3]
        ring
      rw [hsq, Real.sqrt_sq hr₂.le]
    have hd11 : ‖t 1 - q₁‖ = Real.sqrt (d ^ 2 + r₁ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      simp only [t, q₁, twoElemPlanarArray, boresightPoint, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [norm_sq_sub_mkVec3]
      ring
    have hd12 : ‖t 1 - q₂‖ = Real.sqrt (d ^ 2 + r₂ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      simp only [t, q₂, twoElemPlanarArray, boresightPoint, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [norm_sq_sub_mkVec3]
      ring
    set f₁ : ℝ := Real.sqrt (d ^ 2 + r₁ ^ 2) - r₁
    set f₂ : ℝ := Real.sqrt (d ^ 2 + r₂ ^ 2) - r₂
    have hf₁_rat : f₁ = d ^ 2 / (Real.sqrt (d ^ 2 + r₁ ^ 2) + r₁) := by
      have hpos : 0 < Real.sqrt (d ^ 2 + r₁ ^ 2) + r₁ := by positivity
      rw [eq_div_iff hpos.ne']
      calc
        (Real.sqrt (d ^ 2 + r₁ ^ 2) - r₁) * (Real.sqrt (d ^ 2 + r₁ ^ 2) + r₁)
          = Real.sqrt (d ^ 2 + r₁ ^ 2) ^ 2 - r₁ ^ 2 := by ring
        _ = (d ^ 2 + r₁ ^ 2) - r₁ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = d ^ 2 := by ring
    have hf₂_rat : f₂ = d ^ 2 / (Real.sqrt (d ^ 2 + r₂ ^ 2) + r₂) := by
      have hpos : 0 < Real.sqrt (d ^ 2 + r₂ ^ 2) + r₂ := by positivity
      rw [eq_div_iff hpos.ne']
      calc
        (Real.sqrt (d ^ 2 + r₂ ^ 2) - r₂) * (Real.sqrt (d ^ 2 + r₂ ^ 2) + r₂)
          = Real.sqrt (d ^ 2 + r₂ ^ 2) ^ 2 - r₂ ^ 2 := by ring
        _ = (d ^ 2 + r₂ ^ 2) - r₂ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = d ^ 2 := by ring
    have hf₂_lt_f₁ : f₂ < f₁ := by
      rw [hf₁_rat, hf₂_rat]
      have hden₁ : 0 < Real.sqrt (d ^ 2 + r₁ ^ 2) + r₁ := by positivity
      have hsq_lt : d ^ 2 + r₁ ^ 2 < d ^ 2 + r₂ ^ 2 := by nlinarith
      have hsqrt_lt : Real.sqrt (d ^ 2 + r₁ ^ 2) < Real.sqrt (d ^ 2 + r₂ ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsq_lt
      exact div_lt_div_of_pos_left (sq_pos_of_pos hd_pos) hden₁ (by linarith)
    have hf₂_pos : 0 < f₂ := by
      rw [hf₂_rat]
      positivity
    have hf₁_lt_d : f₁ < d := by
      have hlt : Real.sqrt (d ^ 2 + r₁ ^ 2) < d + r₁ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ d + r₁)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    set δ : ℝ := (r₂ - r₁) - (Real.sqrt (d ^ 2 + r₂ ^ 2) - Real.sqrt (d ^ 2 + r₁ ^ 2))
    have hδ_eq : δ = f₁ - f₂ := by simp [δ, f₁, f₂]; ring
    have hδ_pos : 0 < δ := by linarith
    have hδ_lt_lam : δ < lam := by linarith
    set φ : ℝ := (2 * Real.pi / lam) * δ
    have hφ_pos : 0 < φ := mul_pos (div_pos (by positivity) hlam) hδ_pos
    have hφ_lt : φ < 2 * Real.pi := by
      have hdiv : δ / lam < 1 := (div_lt_one hlam).mpr hδ_lt_lam
      calc
        φ = 2 * Real.pi * (δ / lam) := by simp [φ]; ring
        _ < 2 * Real.pi * 1 := mul_lt_mul_of_pos_left hdiv (by positivity)
        _ = 2 * Real.pi := mul_one _
    have hcos_ne_one : Real.cos φ ≠ 1 := by
      intro hcos
      rw [Real.cos_eq_one_iff] at hcos
      rcases hcos with ⟨k, hk⟩
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < 1 := by nlinarith
      have hk_int_pos : 0 < k := Int.cast_pos.mp hk_pos
      have hk_int_lt : k < 1 := by exact_mod_cast hk_lt
      omega
    have hcos_lt_one : Real.cos φ < 1 := lt_of_le_of_ne (Real.cos_le_one φ) hcos_ne_one
    have hexp_norm_lt : ‖Complex.exp (Complex.I * (φ : ℂ)) + 1‖ < 2 := by
      have hsq : ‖Complex.exp (Complex.I * (φ : ℂ)) + 1‖ ^ 2 < 2 ^ 2 := by
        have hre : (Complex.exp (Complex.I * (φ : ℂ)) + 1).re = Real.cos φ + 1 := by
          rw [mul_comm, Complex.exp_mul_I]
          simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have him : (Complex.exp (Complex.I * (φ : ℂ)) + 1).im = Real.sin φ := by
          rw [mul_comm, Complex.exp_mul_I]
          simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hsc := Real.sin_sq_add_cos_sq φ
        nlinarith
      nlinarith [norm_nonneg (Complex.exp (Complex.I * (φ : ℂ)) + 1)]
    let θ₁ : ℝ := (2 * Real.pi / lam) * (Real.sqrt (d ^ 2 + r₂ ^ 2) - Real.sqrt (d ^ 2 + r₁ ^ 2))
    have hinner_eq :
        inner ℂ (beamfocusingVec lam (fun _ : Fin 1 => q₁) t) (arrayResponseVec lam q₂ t) =
          Complex.exp (Complex.I * (θ₁ : ℂ)) * (Complex.exp (Complex.I * (φ : ℂ)) + 1) := by
      rw [beamfocusingVec_def, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [arrayResponseVec_ofLp_apply, sphericalPhase_def, RCLike.inner_apply,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, ← Complex.exp_add, hd01, hd02, hd11, hd12]
      rw [mul_add, mul_one, ← Complex.exp_add]
      congr 1
      · congr 1
        simp only [θ₁, φ, δ]
        push_cast
        ring
      · congr 1
        simp only [θ₁]
        push_cast
        ring
    rw [beamformingGain_def, hinner_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    norm_num
    linarith

/-! ### Benchmark Schemes FPAF and FPAH and Sensing-Communication Trade-Off (Section IV-D) -/

/-- Centered 2D uniform planar array (UPA) of $N_x \times N_y$ elements in the $z = 0$ plane
centered at `center`, with horizontal spacing `dx` and vertical spacing `dy`, indexed via
`finProdFinEquiv.symm`. -/
def upaGrid (center : ℝ × ℝ) (dx dy : ℝ) (Nx Ny : ℕ)
    (idx : Fin (Nx * Ny)) : EuclideanSpace ℝ (Fin 3) :=
  let ij := finProdFinEquiv.symm idx
  WithLp.toLp 2
    ![center.1 + ((ij.1 : ℝ) - ((Nx : ℝ) - 1) / 2) * dx,
      center.2 + ((ij.2 : ℝ) - ((Ny : ℝ) - 1) / 2) * dy,
      0]

/-- Explicit coordinate formula for `upaGrid` on a product index `finProdFinEquiv (i, j)`. -/
@[simp]
theorem upaGrid_finProdFinEquiv (center : ℝ × ℝ) (dx dy : ℝ) (Nx Ny : ℕ)
    (i : Fin Nx) (j : Fin Ny) :
    upaGrid center dx dy Nx Ny (finProdFinEquiv (i, j)) =
      WithLp.toLp 2
        ![center.1 + ((i : ℝ) - ((Nx : ℝ) - 1) / 2) * dx,
          center.2 + ((j : ℝ) - ((Ny : ℝ) - 1) / 2) * dy,
          0] := by
  simp [upaGrid]

/-- Fixed-position antenna array with full aperture (FPAF), spanning the largest achievable
$A \times A$ square moving region via spacing $A / (N_x - 1)$ and $A / (N_y - 1)$ when
$N_x, N_y \ge 2$. -/
def fpafArray (center : ℝ × ℝ) (A : ℝ) (Nx Ny : ℕ) :
    Fin (Nx * Ny) → EuclideanSpace ℝ (Fin 3) :=
  upaGrid center
    (if 2 ≤ Nx then A / ((Nx : ℝ) - 1) else 0)
    (if 2 ≤ Ny then A / ((Ny : ℝ) - 1) else 0)
    Nx Ny

/-- Explicit definition of `fpafArray` in terms of `upaGrid`. -/
theorem fpafArray_def (center : ℝ × ℝ) (A : ℝ) (Nx Ny : ℕ) :
    fpafArray center A Nx Ny =
      upaGrid center
        (if 2 ≤ Nx then A / ((Nx : ℝ) - 1) else 0)
        (if 2 ≤ Ny then A / ((Ny : ℝ) - 1) else 0)
        Nx Ny := by
  rfl

/-- Fixed-position antenna array with half-wavelength inter-antenna spacing $\lambda / 2$ (FPAH)
along both horizontal and vertical axes. -/
def fpahArray (center : ℝ × ℝ) (lam : ℝ) (Nx Ny : ℕ) :
    Fin (Nx * Ny) → EuclideanSpace ℝ (Fin 3) :=
  upaGrid center (lam / 2) (lam / 2) Nx Ny

/-- Explicit definition of `fpahArray` in terms of `upaGrid`. -/
theorem fpahArray_def (center : ℝ × ℝ) (lam : ℝ) (Nx Ny : ℕ) :
    fpahArray center lam Nx Ny = upaGrid center (lam / 2) (lam / 2) Nx Ny := by
  rfl

private lemma abs_fin_centered_mul_le {n : ℕ} (i : Fin n) {d A : ℝ}
    (hd : 0 ≤ d) (hA : ((n : ℝ) - 1) * d ≤ A) :
    |((i : ℝ) - ((n : ℝ) - 1) / 2) * d| ≤ A / 2 := by
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
  have hi1 : (i : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt : i.val + 1 ≤ n := i.isLt
    have hcast : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith
  have habs : |(i : ℝ) - ((n : ℝ) - 1) / 2| ≤ ((n : ℝ) - 1) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hd]
  have hmul : |(i : ℝ) - ((n : ℝ) - 1) / 2| * d ≤ (((n : ℝ) - 1) / 2) * d :=
    mul_le_mul_of_nonneg_right habs hd
  linarith

private lemma one_le_abs_sub_of_fin_ne {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    (1 : ℝ) ≤ |(i₁ : ℝ) - (i₂ : ℝ)| := by
  have hval : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hle : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have hle : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_pos (by linarith)]
    linarith

private lemma abs_coord_le_norm_fin3 (v : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) :
    |v.ofLp c| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v c

/-- Any centered UPA whose nonnegative grid spacings `dx`, `dy` span at most $A$ along both axes
and are each at least $D$ satisfies the moving-region containment and minimum inter-antenna
spacing constraints `IsFeasiblePositionArray`. -/
theorem isFeasiblePositionArray_upaGrid (center : ℝ × ℝ) {dx dy A D : ℝ} {Nx Ny : ℕ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hAx : ((Nx : ℝ) - 1) * dx ≤ A) (hAy : ((Ny : ℝ) - 1) * dy ≤ A)
    (hDx : D ≤ dx) (hDy : D ≤ dy) :
    IsFeasiblePositionArray (planarSquareRegion center A) D (upaGrid center dx dy Nx Ny) := by
  rw [isFeasiblePositionArray_iff]
  refine ⟨?_, ?_⟩
  · intro idx
    rw [mem_planarSquareRegion_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [upaGrid] using abs_fin_centered_mul_le (finProdFinEquiv.symm idx).1 hdx hAx
    · simpa [upaGrid] using abs_fin_centered_mul_le (finProdFinEquiv.symm idx).2 hdy hAy
    · simp [upaGrid]
  · intro idx₁ idx₂ hne
    have hij_ne : finProdFinEquiv.symm idx₁ ≠ finProdFinEquiv.symm idx₂ :=
      fun h => hne (finProdFinEquiv.symm.injective h)
    have hor : (finProdFinEquiv.symm idx₁).1 ≠ (finProdFinEquiv.symm idx₂).1 ∨
        (finProdFinEquiv.symm idx₁).2 ≠ (finProdFinEquiv.symm idx₂).2 := by
      by_contra hnot
      push Not at hnot
      exact hij_ne (Prod.ext hnot.1 hnot.2)
    rcases hor with hx | hy
    · have h1 := one_le_abs_sub_of_fin_ne hx
      have hcoord :
          |(upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂).ofLp 0| =
            |((finProdFinEquiv.symm idx₁).1 : ℝ) - ((finProdFinEquiv.symm idx₂).1 : ℝ)| * dx := by
        have hsub :
            (upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂).ofLp 0 =
              (((finProdFinEquiv.symm idx₁).1 : ℝ) - ((finProdFinEquiv.symm idx₂).1 : ℝ)) * dx := by
          simp [upaGrid]
          ring
        rw [hsub, abs_mul, abs_of_nonneg hdx]
      calc
        D ≤ dx := hDx
        _ = 1 * dx := (one_mul dx).symm
        _ ≤ |((finProdFinEquiv.symm idx₁).1 : ℝ) - ((finProdFinEquiv.symm idx₂).1 : ℝ)| * dx :=
          mul_le_mul_of_nonneg_right h1 hdx
        _ = |(upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂).ofLp 0| :=
          hcoord.symm
        _ ≤ ‖upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂‖ :=
          abs_coord_le_norm_fin3 _ 0
    · have h1 := one_le_abs_sub_of_fin_ne hy
      have hcoord :
          |(upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂).ofLp 1| =
            |((finProdFinEquiv.symm idx₁).2 : ℝ) - ((finProdFinEquiv.symm idx₂).2 : ℝ)| * dy := by
        have hsub :
            (upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂).ofLp 1 =
              (((finProdFinEquiv.symm idx₁).2 : ℝ) - ((finProdFinEquiv.symm idx₂).2 : ℝ)) * dy := by
          simp [upaGrid]
          ring
        rw [hsub, abs_mul, abs_of_nonneg hdy]
      calc
        D ≤ dy := hDy
        _ = 1 * dy := (one_mul dy).symm
        _ ≤ |((finProdFinEquiv.symm idx₁).2 : ℝ) - ((finProdFinEquiv.symm idx₂).2 : ℝ)| * dy :=
          mul_le_mul_of_nonneg_right h1 hdy
        _ = |(upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂).ofLp 1| :=
          hcoord.symm
        _ ≤ ‖upaGrid center dx dy Nx Ny idx₁ - upaGrid center dx dy Nx Ny idx₂‖ :=
          abs_coord_le_norm_fin3 _ 1

/-- The full-aperture FPAF benchmark array is feasible in `planarSquareRegion center A` whenever
$N_x, N_y \ge 2$ and the minimum inter-antenna distance satisfies $0 \le D \le A / (N_x - 1)$ and
$D \le A / (N_y - 1)$. -/
theorem isFeasiblePositionArray_fpafArray (center : ℝ × ℝ) {A D : ℝ} {Nx Ny : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hD : 0 ≤ D)
    (hDx : D ≤ A / ((Nx : ℝ) - 1)) (hDy : D ≤ A / ((Ny : ℝ) - 1)) :
    IsFeasiblePositionArray (planarSquareRegion center A) D (fpafArray center A Nx Ny) := by
  rw [fpafArray_def, ite_eq_left_iff.mpr fun h => (h hNx).elim,
    ite_eq_left_iff.mpr fun h => (h hNy).elim]
  have hNx_pos : (0 : ℝ) < (Nx : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast hNx
    linarith
  have hNy_pos : (0 : ℝ) < (Ny : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Ny : ℝ) := by exact_mod_cast hNy
    linarith
  refine isFeasiblePositionArray_upaGrid center (le_trans hD hDx) (le_trans hD hDy) ?_ ?_ hDx hDy
  · rw [mul_div_cancel₀ _ hNx_pos.ne']
  · rw [mul_div_cancel₀ _ hNy_pos.ne']

/-- The half-wavelength FPAH benchmark array is feasible in `planarSquareRegion center A` whenever
$0 \le D \le \lambda / 2$ and the array spans $(N_x - 1) \frac{\lambda}{2} \le A$ and
$(N_y - 1) \frac{\lambda}{2} \le A$. -/
theorem isFeasiblePositionArray_fpahArray (center : ℝ × ℝ) {lam A D : ℝ} {Nx Ny : ℕ}
    (hAx : ((Nx : ℝ) - 1) * (lam / 2) ≤ A) (hAy : ((Ny : ℝ) - 1) * (lam / 2) ≤ A)
    (hD0 : 0 ≤ D) (hD : D ≤ lam / 2) :
    IsFeasiblePositionArray (planarSquareRegion center A) D (fpahArray center lam Nx Ny) :=
  isFeasiblePositionArray_upaGrid center (le_trans hD0 hD) (le_trans hD0 hD) hAx hAy hD hD

/-- Feasibility embedding of fixed-position antenna (FPA) benchmarks into the movable-antenna (MA)
joint feasible set: pairing any inner-feasible beamforming/power tuple `(u, b, S, w, p)` with a
feasible static array pair `(t_FPA, r_FPA)` yields a jointly feasible MA configuration. -/
theorem isFeasibleJoint_of_fpa {N M K J L : ℕ}
    {C_t C_r : Set (EuclideanSpace ℝ (Fin 3))} {D P_D_max P_U_max : ℝ}
    {t_FPA : Fin N → EuclideanSpace ℝ (Fin 3)} {r_FPA : Fin M → EuclideanSpace ℝ (Fin 3)}
    (ht : IsFeasiblePositionArray C_t D t_FPA) (hr : IsFeasiblePositionArray C_r D r_FPA)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    {p : Fin J → ℝ} (hInner : IsFeasibleInner P_D_max P_U_max u b S w p) :
    IsFeasibleJoint C_t C_r D P_D_max P_U_max u b S w p t_FPA r_FPA :=
  (isFeasibleJoint_iff C_t C_r D P_D_max P_U_max u b S w p t_FPA r_FPA).mpr ⟨hInner, ht, hr⟩

/-- Variational dominance of movable-antenna (MA) joint optimization over any feasible FPA
benchmark `(t_FPA, r_FPA)`: any upper bound `V` on `jointWSR` across `IsFeasibleJoint` bounds the
WSR achieved by `(t_FPA, r_FPA)` under every inner-feasible resource allocation
`IsFeasibleInner`. -/
theorem fpa_wsr_le_of_ma_upper_bound {N M K J L : ℕ}
    (lam rhoSI : ℝ) (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    {C_t C_r : Set (EuclideanSpace ℝ (Fin 3))} {D P_D_max P_U_max V : ℝ}
    {t_FPA : Fin N → EuclideanSpace ℝ (Fin 3)} {r_FPA : Fin M → EuclideanSpace ℝ (Fin 3)}
    (ht : IsFeasiblePositionArray C_t D t_FPA) (hr : IsFeasiblePositionArray C_r D r_FPA)
    (hMA : ∀ (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
      (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
      (p : Fin J → ℝ) (t : Fin N → EuclideanSpace ℝ (Fin 3))
      (r : Fin M → EuclideanSpace ℝ (Fin 3)),
      IsFeasibleJoint C_t C_r D P_D_max P_U_max u b S w p t r →
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq u b S w p t r ≤ V)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    {p : Fin J → ℝ} (hInner : IsFeasibleInner P_D_max P_U_max u b S w p) :
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      u b S w p t_FPA r_FPA ≤ V :=
  hMA u b S w p t_FPA r_FPA (isFeasibleJoint_of_fpa ht hr hInner)

/-- Pure communication boundary of the sensing-communication trade-off: setting all sensing
weights to zero ($\varpi_{\mathrm{S}_l} = 0$) reduces `weightedSumRate` to the weighted sum of
uplink and downlink communication rates. -/
theorem weightedSumRate_pure_comm {N M K J L : ℕ}
    {wS : Fin L → ℝ} (hwS : ∀ l, wS l = 0) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p =
      (∑ j, wU j * ulRate f G H_SI (txCovariance S w) p sigmaBS_sq j (b j)) +
        (∑ k, wD k * dlRate h S w sigmaD_sq k) := by
  rw [weightedSumRate_def]
  simp [hwS]

/-- Pure sensing boundary of the sensing-communication trade-off: setting all uplink and downlink
communication weights to zero ($\varpi_{\mathrm{U}_j} = 0$, $\varpi_{\mathrm{D}_k} = 0$) reduces
`weightedSumRate` to the weighted sensing sum-rate. -/
theorem weightedSumRate_pure_sensing {N M K J L : ℕ}
    (wS : Fin L → ℝ) {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwU : ∀ j, wU j = 0) (hwD : ∀ k, wD k = 0)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (p : Fin J → ℝ) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p =
      ∑ l, wS l * sensingRate f G H_SI (txCovariance S w) p sigmaBS_sq l (u l) := by
  rw [weightedSumRate_def]
  simp [hwU, hwD]

/-! ### Intended-Domain Joint Non-Vacuity Theorem (Section IV-A Geometry) -/

private lemma inNearField_mkVec3 {x y z : ℝ}
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 < 400 ^ 2) :
    InNearField 1 (1 / 100) (mkVec3 x y z) := by
  rw [inNearField_iff, rayleighDistance_def]
  have h400 : (4 : ℝ) * 1 ^ 2 / (1 / 100) = 400 := by norm_num
  rw [h400, ← Real.sqrt_sq (norm_nonneg _), norm_sq_mkVec3]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 400)]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- Joint intended-domain non-vacuity of the full-duplex MA-aided near-field ISAC optimization
model: for $N = M = 4$ ($2 \times 2$ planar arrays in disjoint square regions $\mathcal{C}_t,
\mathcal{C}_r$ of side length $A = 1 = 100\lambda$ at $\lambda = 1 / 100$, minimum spacing
$D = \lambda / 2 = 1 / 200$), $L = J = K = 2$, equal simplex rate weights $1 / 6$, power budgets
$P_{\mathrm{D}}^{\max} = 10$ and $P_{\mathrm{U}}^{\max} = 1$, unit noise variances, residual SI
factor $0 < \rho_{\mathrm{SI}} < 1$, nonzero path-loss coefficients, and 6 distinct 3D ground
targets/users at height $z = -15$ and horizontal distances in $[25, 30]$ inside the BS near-field
region, there exist feasible beamformers, sensing covariances, UL powers, and MA positions
achieving strictly positive `jointWSR`. -/
theorem nearFieldISAC_joint_nonvacuity :
    let A : ℝ := 1
    let lam : ℝ := 1 / 100
    let D : ℝ := 1 / 200
    let P_D_max : ℝ := 10
    let P_U_max : ℝ := 1
    let sigmaBS_sq : ℝ := 1
    let sigmaD_sq : Fin 2 → ℝ := fun _ => 1
    let wS : Fin 2 → ℝ := fun _ => 1 / 6
    let wU : Fin 2 → ℝ := fun _ => 1 / 6
    let wD : Fin 2 → ℝ := fun _ => 1 / 6
    let C_t : Set (EuclideanSpace ℝ (Fin 3)) := planarSquareRegion (-1, 0) A
    let C_r : Set (EuclideanSpace ℝ (Fin 3)) := planarSquareRegion (1, 0) A
    ∃ (rhoSI : ℝ) (rhoD rhoU rhoS : Fin 2 → ℂ)
      (qD qU qS : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (u b : Fin 2 → EuclideanSpace ℂ (Fin 4))
      (S : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 4))
      (p : Fin 2 → ℝ)
      (t r : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      Disjoint C_t C_r ∧
      (0 < rhoSI ∧ rhoSI < 1) ∧
      ((∀ k, rhoD k ≠ 0) ∧ (∀ j, rhoU j ≠ 0) ∧ (∀ l, rhoS l ≠ 0)) ∧
      Function.Injective (Sum.elim qS (Sum.elim qU qD)) ∧
      (∀ x, (Sum.elim qS (Sum.elim qU qD) x).ofLp 2 = -15 ∧
        25 ^ 2 ≤ ((Sum.elim qS (Sum.elim qU qD) x).ofLp 0) ^ 2 +
          ((Sum.elim qS (Sum.elim qU qD) x).ofLp 1) ^ 2 ∧
        ((Sum.elim qS (Sum.elim qU qD) x).ofLp 0) ^ 2 +
          ((Sum.elim qS (Sum.elim qU qD) x).ofLp 1) ^ 2 ≤ 30 ^ 2) ∧
      ((∀ l, InNearField A lam (qS l)) ∧
        (∀ j, InNearField A lam (qU j)) ∧
        (∀ k, InNearField A lam (qD k))) ∧
      IsSimplexWeightTriplet wS wU wD ∧
      IsFeasibleJoint C_t C_r D P_D_max P_U_max u b S w p t r ∧
      0 < jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD
            sigmaBS_sq sigmaD_sq u b S w p t r := by
  intro A lam D P_D_max P_U_max sigmaBS_sq sigmaD_sq wS wU wD C_t C_r
  let rhoSI : ℝ := 1 / 100000
  let rhoD : Fin 2 → ℂ := fun _ => ((1 / 100 : ℝ) : ℂ)
  let rhoU : Fin 2 → ℂ := fun _ => ((1 / 100 : ℝ) : ℂ)
  let rhoS : Fin 2 → ℂ := fun _ => ((1 / 1000 : ℝ) : ℂ)
  let qS : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![mkVec3 25 0 (-15), mkVec3 0 26 (-15)]
  let qU : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![mkVec3 27 0 (-15), mkVec3 0 28 (-15)]
  let qD : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![mkVec3 29 0 (-15), mkVec3 0 30 (-15)]
  let e0 : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single 0 1
  let u : Fin 2 → EuclideanSpace ℂ (Fin 4) := fun _ => e0
  let b : Fin 2 → EuclideanSpace ℂ (Fin 4) := fun _ => e0
  let S : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun _ => 1
  let t : Fin 4 → EuclideanSpace ℝ (Fin 3) := fpafArray (-1, 0) A 2 2
  let r : Fin 4 → EuclideanSpace ℝ (Fin 3) := fpafArray (1, 0) A 2 2
  let w : Fin 2 → EuclideanSpace ℂ (Fin 4) :=
    fun k => ((1 / 2 : ℝ) : ℂ) • txNearFieldVec lam (qD k) t
  let p : Fin 2 → ℝ := fun _ => 1
  refine ⟨rhoSI, rhoD, rhoU, rhoS, qD, qU, qS, u, b, S, w, p, t, r,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro pt hpt_t hpt_r
    simp only [C_t, C_r, A, mem_planarSquareRegion_iff] at hpt_t hpt_r
    have h1 := (abs_le.mp hpt_t.1).2
    have h2 := (abs_le.mp hpt_r.1).1
    linarith
  · simp only [rhoSI]
    constructor <;> norm_num
  · refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num [rhoD, rhoU, rhoS]
  · intro x₁ x₂ hx
    have h0 := congrArg (fun v => v.ofLp 0) hx
    have h1 := congrArg (fun v => v.ofLp 1) hx
    rcases x₁ with i₁ | (j₁ | k₁) <;> rcases x₂ with i₂ | (j₂ | k₂)
    · fin_cases i₁ <;> fin_cases i₂ <;>
        simp [qS, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1 ⊢
    · fin_cases i₁ <;> fin_cases j₂ <;>
        simp [qS, qU, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1
    · fin_cases i₁ <;> fin_cases k₂ <;>
        simp [qS, qD, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1
    · fin_cases j₁ <;> fin_cases i₂ <;>
        simp [qS, qU, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1
    · fin_cases j₁ <;> fin_cases j₂ <;>
        simp [qU, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1 ⊢
    · fin_cases j₁ <;> fin_cases k₂ <;>
        simp [qU, qD, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1
    · fin_cases k₁ <;> fin_cases i₂ <;>
        simp [qS, qD, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1
    · fin_cases k₁ <;> fin_cases j₂ <;>
        simp [qU, qD, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1
    · fin_cases k₁ <;> fin_cases k₂ <;>
        simp [qD, mkVec3_ofLp_zero, mkVec3_ofLp_one] at h0 h1 ⊢
  · intro x
    rcases x with l | (j | k)
    · fin_cases l <;>
        (simp only [Sum.elim_inl, qS]; dsimp [mkVec3]; norm_num)
    · fin_cases j <;>
        (simp only [Sum.elim_inr, Sum.elim_inl, qU]; dsimp [mkVec3]; norm_num)
    · fin_cases k <;>
        (simp only [Sum.elim_inr, qD]; dsimp [mkVec3]; norm_num)
  · refine ⟨fun l => ?_, fun j => ?_, fun k => ?_⟩
    · fin_cases l <;> exact inNearField_mkVec3 (by norm_num)
    · fin_cases j <;> exact inNearField_mkVec3 (by norm_num)
    · fin_cases k <;> exact inNearField_mkVec3 (by norm_num)
  · rw [isSimplexWeightTriplet_iff]
    refine ⟨fun _ => by norm_num [wS], fun _ => by norm_num [wU], fun _ => by norm_num [wD], ?_⟩
    simp [wS, wU, wD]
    norm_num
  · have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
    have hUnit : IsUnitNormFamily u := (isUnitNormFamily_iff u).mpr fun _ => he0_norm
    have hBnit : IsUnitNormFamily b := (isUnitNormFamily_iff b).mpr fun _ => he0_norm
    have hw_norm : ∀ k, ‖w k‖ ^ 2 = 1 := by
      intro k
      simp only [w, norm_smul, mul_pow, norm_sq_txNearFieldVec]
      norm_num
    have hS_psd : ∀ l, (S l).PosSemidef := fun _ => Matrix.PosSemidef.one
    have hDL : IsFeasibleDLBeamforming P_D_max S w := by
      rw [isFeasibleDLBeamforming_iff]
      refine ⟨hS_psd, ?_⟩
      simp only [S, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hw_norm, Fin.sum_univ_two,
        P_D_max]
      norm_num
    have hUL : IsFeasibleULPower P_U_max p := by
      rw [isFeasibleULPower_iff]
      intro j
      simp [p, P_U_max]
    have ht_feas : IsFeasiblePositionArray C_t D t :=
      isFeasiblePositionArray_fpafArray (-1, 0) (by decide) (by decide)
        (by norm_num [D]) (by norm_num [D, A]) (by norm_num [D, A])
    have hr_feas : IsFeasiblePositionArray C_r D r :=
      isFeasiblePositionArray_fpafArray (1, 0) (by decide) (by decide)
        (by norm_num [D]) (by norm_num [D, A]) (by norm_num [D, A])
    exact isFeasibleJoint_of_fpa ht_feas hr_feas
      ((isFeasibleInner_iff P_D_max P_U_max u b S w p).mpr ⟨hUnit, hBnit, hDL, hUL⟩)
  · rw [jointWSR_def, weightedSumRate_def]
    let f := fun j => ulChannel lam (rhoU j) (qU j) r
    let h := fun k => dlChannel lam (rhoD k) (qD k) t
    let G := fun l => sensingChannel lam (rhoS l) (qS l) t r
    let H_SI := siChannel lam rhoSI t r
    have hS_psd : ∀ l, (S l).PosSemidef := fun _ => Matrix.PosSemidef.one
    have hR_psd : (txCovariance S w).PosSemidef := posSemidef_txCovariance hS_psd w
    have hp_nn : ∀ j, 0 ≤ p j := fun _ => by norm_num [p]
    have hsig_nn : (0 : ℝ) ≤ sigmaBS_sq := by norm_num [sigmaBS_sq]
    have hS_rate_nn : ∀ l, 0 ≤ sensingRate f G H_SI (txCovariance S w) p sigmaBS_sq l (u l) := by
      intro l
      rw [sensingRate_def]
      exact Real.logb_nonneg (by norm_num)
        (by linarith [sensingSINR_nonneg f G H_SI hR_psd hp_nn hsig_nn l (u l)])
    have hU_rate_nn : ∀ j, 0 ≤ ulRate f G H_SI (txCovariance S w) p sigmaBS_sq j (b j) := by
      intro j
      rw [ulRate_def]
      exact Real.logb_nonneg (by norm_num)
        (by linarith [ulSINR_nonneg f G H_SI hR_psd hp_nn hsig_nn j (b j)])
    have hD_rate_pos : ∀ k, 0 < dlRate h S w sigmaD_sq k := by
      intro k
      rw [dlRate_def]
      refine Real.logb_pos (by norm_num) ?_
      have hsinr_pos : 0 < dlSINR h S w sigmaD_sq k := by
        rw [dlSINR_def]
        have hinner_ne : inner ℂ (h k) (w k) ≠ 0 := by
          have hh_eq : h k = (rhoD k) • txNearFieldVec lam (qD k) t := by
            ext n
            simp [h, dlChannel_ofLp_apply, txNearFieldVec_ofLp_apply]
          have hnorm_vec : ‖txNearFieldVec lam (qD k) t‖ ^ 2 = (4 : ℝ) :=
            norm_sq_txNearFieldVec lam (qD k) t
          have hnorm_ne : ‖txNearFieldVec lam (qD k) t‖ ≠ 0 := by
            intro h0
            rw [h0] at hnorm_vec
            norm_num at hnorm_vec
          rw [hh_eq, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp [rhoD, hnorm_ne]
        have hnum_pos : 0 < ‖inner ℂ (h k) (w k)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr hinner_ne)
        have hsum1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum2 : 0 ≤ ∑ l, quadForm (S l) (h k) :=
          Finset.sum_nonneg fun l _ => quadForm_nonneg_of_posSemidef (hS_psd l) (h k)
        have hden_pos : 0 < (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) +
            (∑ l, quadForm (S l) (h k)) + sigmaD_sq k := by
          have hs : (0 : ℝ) < sigmaD_sq k := by norm_num [sigmaD_sq]
          linarith
        exact div_pos hnum_pos hden_pos
      linarith
    have htermS : 0 ≤ ∑ l, wS l * sensingRate f G H_SI (txCovariance S w) p sigmaBS_sq l (u l) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (by norm_num [wS]) (hS_rate_nn l)
    have htermU : 0 ≤ ∑ j, wU j * ulRate f G H_SI (txCovariance S w) p sigmaBS_sq j (b j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num [wU]) (hU_rate_nn j)
    have htermD : 0 < ∑ k, wD k * dlRate h S w sigmaD_sq k := by
      rw [Fin.sum_univ_two]
      have h0 := hD_rate_pos 0
      have h1 := hD_rate_pos 1
      change 0 < (1 / 6 : ℝ) * dlRate h S w sigmaD_sq 0 + (1 / 6 : ℝ) * dlRate h S w sigmaD_sq 1
      linarith
    linarith

end

end Papers.arxiv_2412_19470
