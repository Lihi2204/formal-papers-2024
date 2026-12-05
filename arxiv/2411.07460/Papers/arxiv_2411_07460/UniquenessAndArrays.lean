module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC
   algorithm in real-world microwave imaging of unknown anomalies from scattering matrix",
   arXiv:2411.07460, https://arxiv.org/abs/2411.07460v1, DOI:
   https://doi.org/10.1016/j.ymssp.2020.107501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07460.JacobiAngerExpansion

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FarField
import Mathlib.NumberTheory.Real.Irrational

/-!
# Uniqueness of Anomaly Localization, Circular Antenna Arrays, and Multiple-Anomaly Structure

This module analyzes the uniqueness, antenna-array geometry, asymptotic convergence, and
multiple-anomaly structure of the zero-diagonal MUSIC imaging functional from
`Papers.arxiv_2411_07460.JacobiAngerExpansion` (all declarations reside in
`namespace Papers.arxiv_2411_07460`):

1. **Antipodal and uniform circular antenna-array Bessel cancellation**:
   exact odd-mode cancellation (`jacobiAngerMode_add_antipodal_of_odd`) and even-mode doubling
   (`jacobiAngerMode_add_antipodal_of_even`) for antipodal pairs `θ₂ = θ₁ + π`, closed-form
   two-antenna residual `jacobiAngerResidual_add_antipodal`, and counterexamples showing that even
   nonzero modes do not cancel for a single antipodal pair. For uniform `N`-antenna circular arrays
   (`uniformCircleAngle` and `clockwiseCircleAngle`), discrete character orthogonality
   (`sum_exp_uniformCircleAngle`) isolates `N`-divisible aliased Bessel modes
   (`inv_mul_sum_jacobiAngerResidual_uniformCircleAngle`), yielding a factorial tail bound and
   `N → ∞` convergence to `1 - J_0(k ‖rStar - r‖)^2`.
2. **Unique determination of a single anomaly**:
   continuum uniqueness (`continuumRadicand_eq_zero_iff`), finite-`N` phase-alignment
   characterization (`asympImagingRadicand_eq_zero_iff_phase_aligned`), sub-half-wavelength ROI
   uniqueness for non-collinear arrays (`asympImagingRadicand_eq_zero_iff_of_lt_pi`), global `ℝ²`
   uniqueness for `8 ∣ N` uniform circular arrays
   (`asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd` and
   `asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd`), and an explicit `N = 4`
   grating-lobe counterexample (`exists_alias_zero_asympImagingRadicand_four`).
3. **Multiple-anomaly imaging structure and discrepancy resolution**:
   the orthogonal multi-anomaly radicand `multiAnomalyRadicand` versus the summed radicand
   `paperMultiAnomalySum`, their `(S - 1)` discrepancy (`paperMultiAnomalySum_eq`), the exact
   noise-projection identity, `[0, 1]` bounds, and zero-locus property for orthonormal steering
   vectors (`norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq`), an approximate-orthogonality
   bound with two-anomaly Gram–Schmidt orthonormalization (`gramSchmidtPair`), and positivity
   counterexamples for `paperMultiAnomalySum` at true anomaly locations
   (`paperMultiAnomalySum_pos_at_anomaly_of_two`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_07460`:

* `jacobiAngerMode_add_antipodal_of_odd`, `jacobiAngerMode_add_antipodal_of_even`,
  `jacobiAngerResidual_add_antipodal`, `jacobiAngerResidual_add_antipodal_ne_zero_of_orthog`,
  `jacobiAngerResidual_add_antipodal_ne_zero_witness`.
* `uniformCircleAngle`, `clockwiseCircleAngle`, `clockwiseCircleAngle_eq_perm`,
  `sum_exp_uniformCircleAngle`, `inv_mul_sum_jacobiAngerResidual_uniformCircleAngle`,
  `norm_inv_mul_sum_jacobiAngerResidual_uniformCircleAngle_le`,
  `tendsto_inv_mul_re_imagingResidualE_uniformCircleAngle`,
  `tendsto_asympImagingRadicand_uniformCircleAngle`.
* `continuumRadicand_eq_zero_iff`, `asympImagingRadicand_eq_zero_iff_phase_aligned`,
  `linearIndependent_unitDir2D_sub_of_mem_Ico`, `asympImagingRadicand_eq_zero_iff_of_lt_pi`,
  `asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd`,
  `asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd`,
  `exists_alias_zero_asympImagingRadicand_four`.
* `multiAnomalyRadicand`, `paperMultiAnomalySum`, `paperMultiAnomalySum_eq`,
  `norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq`,
  `abs_norm_sq_noiseProj_sub_multiAnomalyRadicand_le`, `gramSchmidtPair`,
  `paperMultiAnomalySum_pos_at_anomaly_of_two`.

## Source correspondence

* Section 3 (`\label{UniqueDetermination}`, Remarks 3.2–3.4, lines 359–378) of `arXiv:2411.07460v1`:
  `continuumRadicand_eq_zero_iff`, `asympImagingRadicand_eq_zero_iff_phase_aligned`,
  `asympImagingRadicand_eq_zero_iff_of_lt_pi`,
  `asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd`,
  `exists_alias_zero_asympImagingRadicand_four`,
  `tendsto_inv_mul_re_imagingResidualE_uniformCircleAngle`,
  `tendsto_asympImagingRadicand_uniformCircleAngle`, `jacobiAngerMode_add_antipodal_of_odd`,
  `jacobiAngerMode_add_antipodal_of_even`, `jacobiAngerResidual_add_antipodal`, and
  `jacobiAngerResidual_add_antipodal_ne_zero_of_orthog`.
* Section 3 (`\label{StructureImagingFunctionMultiple}`, lines 382–389) of `arXiv:2411.07460v1`:
  `multiAnomalyRadicand`, `paperMultiAnomalySum`, `paperMultiAnomalySum_eq`,
  `norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq`,
  `abs_norm_sq_noiseProj_sub_multiAnomalyRadicand_le`, `gramSchmidtPair`, and
  `paperMultiAnomalySum_pos_at_anomaly_of_two`.
* Section 4 (line 393) of `arXiv:2411.07460v1`: `clockwiseCircleAngle`,
  `clockwiseCircleAngle_eq_perm`, and
  `asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd`.

## Formalization Notes

* **Antipodal two-antenna cancellation (Remark 3.4, line 376)**: the text states that two antipodal
  antennas at `θ₁` and `θ₁ + π` cancel `∑_{n=1}^2 ∑_{ν ≠ 0} i^ν J_ν(x) e^{i ν (θ_n - φ)}`
  identically. Only odd modes cancel (`jacobiAngerMode_add_antipodal_of_odd`) while even nonzero
  modes double (`jacobiAngerMode_add_antipodal_of_even`), leaving `2 cos(x cos(θ₁ - φ)) - 2 J_0(x)`
  (`jacobiAngerResidual_add_antipodal`), which is nonzero for `x ≠ 0` when `θ₁ - φ = π / 2`
  (`jacobiAngerResidual_add_antipodal_ne_zero_of_orthog`). Cancellation of modes `1 ≤ |ν| < N`
  requires a uniform `N`-antenna circular array.
* **Unconditional finite-array uniqueness (Corollary `\label{UniqueDetermination}`)**: for finite
  `N`, vanishing of `asympImagingRadicand` is equivalent to pairwise phase alignment modulo `2π`.
  A `4`-element uniform circular array admits grating lobes at `r = r_* + (2π / k) unitDir2D θ₀`
  (`exists_alias_zero_asympImagingRadicand_four`), whereas global uniqueness holds in the `N → ∞`
  limit, inside `k ‖r - r_*‖ < π` for non-collinear arrays, and globally for `8 ∣ N` uniform
  circular arrays.
* **Multiple-anomaly radicand (`\label{StructureImagingFunctionMultiple}`, line 385)**: the
  displayed sum `∑_{s=1}^S (1 - J_0(k |r_s - r|)^2 - N⁻¹ Re(E(r, r_s)))` differs from the
  orthogonal noise-projection norm squared `1 - ∑_{s=1}^S (J_0(k |r_s - r|)^2 + N⁻¹ Re(E(r, r_s)))`
  by `S - 1` (`paperMultiAnomalySum_eq`). For `S = 2` distinct targets and `8 ∣ N`,
  `paperMultiAnomalySum` stays strictly positive at each true anomaly location `r_s`
  (`paperMultiAnomalySum_pos_at_anomaly_of_two`).
-/

public section

namespace Papers.arxiv_2411_07460

open Filter
open scoped InnerProductSpace Real Topology

/-! ### 1. Antipodal Two-Antenna and Uniform Circular Array Bessel Cancellation -/

section CircularArrayAndBesselCancellation

/-- Shifting the angle by `π` multiplies `jacobiAngerMode ν x α` by `(-1 : ℂ)^ν`. -/
theorem jacobiAngerMode_add_pi (ν : ℤ) (x α : ℝ) :
    jacobiAngerMode ν x (α + Real.pi) = (-1 : ℂ) ^ ν * jacobiAngerMode ν x α := by
  rw [jacobiAngerMode_def, jacobiAngerMode_def]
  have hexp : Complex.exp (Complex.I * (ν : ℂ) * ((α + Real.pi : ℝ) : ℂ)) =
      (-1 : ℂ) ^ ν * Complex.exp (Complex.I * (ν : ℂ) * (α : ℂ)) := by
    rw [show Complex.I * (ν : ℂ) * ((α + Real.pi : ℝ) : ℂ) =
        (ν : ℂ) * ((Real.pi : ℂ) * Complex.I) + Complex.I * (ν : ℂ) * (α : ℂ) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hexp]
  ring

/-- `jacobiAngerMode` is `2π`-periodic in the angle variable `α`. -/
theorem jacobiAngerMode_add_two_pi (ν : ℤ) (x α : ℝ) :
    jacobiAngerMode ν x (α + 2 * Real.pi) = jacobiAngerMode ν x α := by
  rw [show α + 2 * Real.pi = (α + Real.pi) + Real.pi by ring, jacobiAngerMode_add_pi,
    jacobiAngerMode_add_pi, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul,
    (even_two_mul ν).neg_one_zpow, one_mul]

/-- `jacobiAngerResidual` is `2π`-periodic in the angle variable `α`. -/
theorem jacobiAngerResidual_add_two_pi (x α : ℝ) :
    jacobiAngerResidual x (α + 2 * Real.pi) = jacobiAngerResidual x α := by
  rw [jacobiAngerResidual_def, jacobiAngerResidual_def]
  exact tsum_congr fun ν ↦ jacobiAngerMode_add_two_pi ν.val x α

/-- Odd-order Jacobi–Anger modes cancel identically across an antipodal pair `θ₂ = θ₁ + π`. -/
theorem jacobiAngerMode_add_antipodal_of_odd {ν : ℤ} (hν : Odd ν) (x θ₁ φ : ℝ) :
    jacobiAngerMode ν x (θ₁ - φ) + jacobiAngerMode ν x (θ₁ + Real.pi - φ) = 0 := by
  rw [show θ₁ + Real.pi - φ = (θ₁ - φ) + Real.pi by ring, jacobiAngerMode_add_pi,
    hν.neg_one_zpow]
  ring

/-- Even-order Jacobi–Anger modes double across an antipodal pair `θ₂ = θ₁ + π`. -/
theorem jacobiAngerMode_add_antipodal_of_even {ν : ℤ} (hν : Even ν) (x θ₁ φ : ℝ) :
    jacobiAngerMode ν x (θ₁ - φ) + jacobiAngerMode ν x (θ₁ + Real.pi - φ) =
      2 * jacobiAngerMode ν x (θ₁ - φ) := by
  rw [show θ₁ + Real.pi - φ = (θ₁ - φ) + Real.pi by ring, jacobiAngerMode_add_pi,
    hν.neg_one_zpow]
  ring

/-- Exact closed form for the sum of `jacobiAngerResidual` over an antipodal pair `θ₁`, `θ₁ + π`:
odd modes cancel while even nonzero modes leave `2 cos(x cos(θ₁ - φ)) - 2 J_0(x)`. -/
theorem jacobiAngerResidual_add_antipodal (x θ₁ φ : ℝ) :
    jacobiAngerResidual x (θ₁ - φ) + jacobiAngerResidual x (θ₁ + Real.pi - φ) =
      ((2 * Real.cos (x * Real.cos (θ₁ - φ)) - 2 * Real.besselJ 0 x : ℝ) : ℂ) := by
  have h1 := exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual x (θ₁ - φ)
  have h2 := exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual x (θ₁ + Real.pi - φ)
  have hcos : Real.cos (θ₁ + Real.pi - φ) = -Real.cos (θ₁ - φ) := by
    rw [show θ₁ + Real.pi - φ = (θ₁ - φ) + Real.pi by ring, Real.cos_add_pi]
  rw [hcos, mul_neg] at h2
  have hr1 : jacobiAngerResidual x (θ₁ - φ) =
      Complex.exp (Complex.I * ((x * Real.cos (θ₁ - φ) : ℝ) : ℂ)) - (Real.besselJ 0 x : ℂ) :=
    eq_sub_of_add_eq' h1.symm
  have hr2 : jacobiAngerResidual x (θ₁ + Real.pi - φ) =
      Complex.exp (Complex.I * ((-(x * Real.cos (θ₁ - φ)) : ℝ) : ℂ)) -
        (Real.besselJ 0 x : ℂ) :=
    eq_sub_of_add_eq' (by simpa using h2.symm)
  rw [hr1, hr2, show Complex.I * ((x * Real.cos (θ₁ - φ) : ℝ) : ℂ) =
      ((x * Real.cos (θ₁ - φ) : ℝ) : ℂ) * Complex.I by ring,
    show Complex.I * ((-(x * Real.cos (θ₁ - φ)) : ℝ) : ℂ) =
      ((-(x * Real.cos (θ₁ - φ)) : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Evaluation of the antipodal two-antenna residual sum when `θ₁ - φ = π / 2`. -/
theorem jacobiAngerResidual_add_antipodal_of_orthog {x θ₁ φ : ℝ}
    (hθ : θ₁ - φ = Real.pi / 2) :
    jacobiAngerResidual x (θ₁ - φ) + jacobiAngerResidual x (θ₁ + Real.pi - φ) =
      ((2 * (1 - Real.besselJ 0 x) : ℝ) : ℂ) := by
  rw [jacobiAngerResidual_add_antipodal, hθ, Real.cos_pi_div_two, mul_zero, Real.cos_zero]
  congr 1
  ring

/-- **Non-cancellation of antipodal pairs along the perpendicular bisector**: for every `x ≠ 0`
and `θ₁ - φ = π / 2`, the two-antenna antipodal residual sum is strictly nonzero. -/
theorem jacobiAngerResidual_add_antipodal_ne_zero_of_orthog {x θ₁ φ : ℝ}
    (hx : x ≠ 0) (hθ : θ₁ - φ = Real.pi / 2) :
    jacobiAngerResidual x (θ₁ - φ) + jacobiAngerResidual x (θ₁ + Real.pi - φ) ≠ 0 := by
  rw [jacobiAngerResidual_add_antipodal_of_orthog hθ, Complex.ofReal_ne_zero]
  have hJ : Real.besselJ 0 x ≠ 1 := mt Real.besselJ_zero_eq_one_iff.mp hx
  exact fun h0 ↦ hJ (by linarith)

/-- Concrete `x = 1` witness refuting identical cancellation of the two-antenna antipodal
Jacobi–Anger residual sum. -/
theorem jacobiAngerResidual_add_antipodal_ne_zero_witness :
    jacobiAngerResidual 1 (Real.pi / 2 - 0) +
      jacobiAngerResidual 1 (Real.pi / 2 + Real.pi - 0) ≠ 0 :=
  jacobiAngerResidual_add_antipodal_ne_zero_of_orthog one_ne_zero (sub_zero _)

/-- Geometric two-antenna antipodal counterexample showing that the literal double sum
`∑_{n=1}^2 ∑_{ν ≠ 0} i^ν J_ν(k ‖rStar - r‖) exp(i ν (θ_n - φStar))` is nonzero at `k = 1`,
`θ₁ = π / 2`, `r = EuclideanSpace.single 0 1`, and `rStar = 0`. -/
theorem exists_antipodal_two_antenna_residual_ne_zero :
    ∃ (k : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ),
      0 < k ∧ r ≠ rStar ∧
      let θ : Fin 2 → ℝ := ![θ₁, θ₁ + Real.pi]
      (∑ n : Fin 2, ∑' ν : {ν : ℤ // ν ≠ 0},
        jacobiAngerMode ν.val (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) ≠ 0 := by
  refine ⟨1, EuclideanSpace.single 0 1, 0, Real.pi / 2, one_pos, ?_, ?_⟩
  · intro h0
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  · dsimp only
    simp_rw [← jacobiAngerResidual_def]
    have hdisp : dispAngle (EuclideanSpace.single 0 (1 : ℝ)) 0 = 0 := by
      rw [dispAngle_def]
      simp [EuclideanSpace.single]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 (1 : ℝ)‖ = 1 := by
      rw [zero_sub, norm_neg, PiLp.norm_single, norm_one]
    rw [Fin.sum_univ_two, hdisp, hnorm, one_mul]
    simpa using jacobiAngerResidual_add_antipodal_ne_zero_witness

/-- Counterclockwise uniform `N`-antenna circular array angle `θ₀ + 2π n / N` for `n : Fin N`. -/
noncomputable def uniformCircleAngle (N : ℕ) (θ₀ : ℝ) (n : Fin N) : ℝ :=
  θ₀ + 2 * Real.pi * (n.val : ℝ) / (N : ℝ)

/-- Definitional unfolding of `uniformCircleAngle`. -/
theorem uniformCircleAngle_def (N : ℕ) (θ₀ : ℝ) (n : Fin N) :
    uniformCircleAngle N θ₀ n = θ₀ + 2 * Real.pi * (n.val : ℝ) / (N : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformCircleAngle_apply (N : ℕ) (θ₀ : ℝ) (n : Fin N) :
    uniformCircleAngle N θ₀ n = θ₀ + 2 * Real.pi * (n.val : ℝ) / (N : ℝ) := by
  rfl

/-- Clockwise uniform `N`-antenna circular array angle `θ₀ - 2π n / N` for `n : Fin N`. -/
noncomputable def clockwiseCircleAngle (N : ℕ) (θ₀ : ℝ) (n : Fin N) : ℝ :=
  θ₀ - 2 * Real.pi * (n.val : ℝ) / (N : ℝ)

/-- Definitional unfolding of `clockwiseCircleAngle`. -/
theorem clockwiseCircleAngle_def (N : ℕ) (θ₀ : ℝ) (n : Fin N) :
    clockwiseCircleAngle N θ₀ n = θ₀ - 2 * Real.pi * (n.val : ℝ) / (N : ℝ) := by
  rfl

@[simp, grind =]
theorem clockwiseCircleAngle_apply (N : ℕ) (θ₀ : ℝ) (n : Fin N) :
    clockwiseCircleAngle N θ₀ n = θ₀ - 2 * Real.pi * (n.val : ℝ) / (N : ℝ) := by
  rfl

/-- Index-reversal equivalence `n ↦ (N - n) mod N` on `Fin N` relates `clockwiseCircleAngle` to
`uniformCircleAngle` modulo `2π`, so any `2π`-periodic observable has identical sum over both
arrays. -/
theorem clockwiseCircleAngle_eq_perm {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 1 ≤ N)
    (θ₀ : ℝ) {f : ℝ → M} (hf : ∀ α : ℝ, f (α + 2 * Real.pi) = f α) :
    ∑ n : Fin N, f (clockwiseCircleAngle N θ₀ n) =
      ∑ n : Fin N, f (uniformCircleAngle N θ₀ n) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  let rev : Fin N → Fin N := fun n ↦ ⟨(N - n.val) % N, Nat.mod_lt _ hN⟩
  have hrev_invol : Function.Involutive rev := fun n ↦ by
    ext
    dsimp only [rev]
    rcases Nat.eq_zero_or_pos n.val with hn0 | hn_pos
    · simp [hn0]
    · have h1 : N - n.val < N := by omega
      have h2 : N - (N - n.val) < N := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      omega
  let e : Fin N ≃ Fin N := ⟨rev, rev, hrev_invol, hrev_invol⟩
  refine Fintype.sum_equiv e _ _ fun n ↦ ?_
  change f (clockwiseCircleAngle N θ₀ n) = f (uniformCircleAngle N θ₀ (rev n))
  rcases Nat.eq_zero_or_pos n.val with hn0 | hn_pos
  · simp [rev, hn0]
  · have hshift : uniformCircleAngle N θ₀ (rev n) = clockwiseCircleAngle N θ₀ n + 2 * Real.pi := by
      rw [uniformCircleAngle_apply, clockwiseCircleAngle_apply]
      change θ₀ + 2 * Real.pi * (((N - n.val) % N : ℕ) : ℝ) / (N : ℝ) =
        θ₀ - 2 * Real.pi * (n.val : ℝ) / (N : ℝ) + 2 * Real.pi
      rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub n.isLt.le]
      field_simp [hN_ne]
      ring
    rw [hshift, hf]

/-- `imagingResidualE` is invariant under switching between `clockwiseCircleAngle` and
`uniformCircleAngle`. -/
theorem imagingResidualE_clockwiseCircleAngle_eq {N : ℕ} (hN : 1 ≤ N) (k θ₀ : ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    imagingResidualE k (clockwiseCircleAngle N θ₀) r rStar =
      imagingResidualE k (uniformCircleAngle N θ₀) r rStar := by
  have hsum :
      (∑ n : Fin N,
          jacobiAngerResidual (k * ‖rStar - r‖) (clockwiseCircleAngle N θ₀ n - dispAngle r rStar)) =
        ∑ n : Fin N,
          jacobiAngerResidual (k * ‖rStar - r‖)
            (uniformCircleAngle N θ₀ n - dispAngle r rStar) := by
    refine clockwiseCircleAngle_eq_perm hN θ₀
      (f := fun α ↦ jacobiAngerResidual (k * ‖rStar - r‖) (α - dispAngle r rStar)) fun α ↦ ?_
    rw [show α + 2 * Real.pi - dispAngle r rStar = (α - dispAngle r rStar) + 2 * Real.pi by ring,
      jacobiAngerResidual_add_two_pi]
  rw [imagingResidualE_eq_jacobiAngerResidual, imagingResidualE_eq_jacobiAngerResidual, hsum]

/-- `asympImagingRadicand` is invariant under switching between `clockwiseCircleAngle` and
`uniformCircleAngle`. -/
theorem asympImagingRadicand_clockwiseCircleAngle_eq {N : ℕ} (hN : 1 ≤ N) (k θ₀ : ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k (clockwiseCircleAngle N θ₀) r rStar =
      asympImagingRadicand k (uniformCircleAngle N θ₀) r rStar := by
  rw [asympImagingRadicand_def, asympImagingRadicand_def,
    imagingResidualE_clockwiseCircleAngle_eq hN]

/-- **Discrete character orthogonality on a uniform `N`-antenna circular array**:
for `1 ≤ N` and `ν : ℤ`, `∑ n, exp(i ν (uniformCircleAngle N θ₀ n - φ))` equals
`N * exp(i ν (θ₀ - φ))` when `(N : ℤ) ∣ ν` and vanishes otherwise. -/
theorem sum_exp_uniformCircleAngle {N : ℕ} (hN : 1 ≤ N) (θ₀ φ : ℝ) (ν : ℤ) :
    ∑ n : Fin N, Complex.exp (Complex.I * (ν : ℂ) * ((uniformCircleAngle N θ₀ n - φ : ℝ) : ℂ)) =
      if (N : ℤ) ∣ ν then
        (N : ℂ) * Complex.exp (Complex.I * (ν : ℂ) * ((θ₀ - φ : ℝ) : ℂ))
      else 0 := by
  have hN_ne_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hN_ne_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let base : ℂ := Complex.exp (Complex.I * (ν : ℂ) * ((θ₀ - φ : ℝ) : ℂ))
  let ω : ℂ := Complex.exp (((2 * Real.pi * (ν : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hterm (n : Fin N) :
      Complex.exp (Complex.I * (ν : ℂ) * ((uniformCircleAngle N θ₀ n - φ : ℝ) : ℂ)) =
        base * ω ^ n.val := by
    rw [uniformCircleAngle_apply]
    have hsplit : Complex.I * (ν : ℂ) *
        ((θ₀ + 2 * Real.pi * (n.val : ℝ) / (N : ℝ) - φ : ℝ) : ℂ) =
        Complex.I * (ν : ℂ) * ((θ₀ - φ : ℝ) : ℂ) +
          (n.val : ℂ) * (((2 * Real.pi * (ν : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      field_simp [hN_ne_c]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k)]
  split_ifs with hdvd
  · rcases hdvd with ⟨m, rfl⟩
    have hω_one : ω = 1 := by
      have harg : (2 * Real.pi * (((N : ℤ) * m : ℤ) : ℝ) / (N : ℝ) : ℝ) =
          (m : ℝ) * (2 * Real.pi) := by push_cast; field_simp [hN_ne_real]
      have hω_eq : ω = Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
        dsimp only [ω]
        rw [harg]
        congr 1
        push_cast
        ring
      rw [hω_eq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hω_one]
    simp [base, mul_comm]
  · have hω_ne_one : ω ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hI : ((2 * Real.pi * (ν : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [hm]; push_cast; ring
      have hreal : 2 * Real.pi * (ν : ℝ) / (N : ℝ) = (m : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
      have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul : (ν : ℝ) = ((N : ℤ) * m : ℤ) := by
        push_cast; field_simp [hN_ne_real] at hreal ⊢; linarith
      exact hdvd ⟨m, Int.cast_injective (α := ℝ) hmul⟩
    have hω_pow : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul, show (N : ℂ) *
          (((2 * Real.pi * (ν : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (ν : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hN_ne_c]]
      exact Complex.exp_int_mul_two_pi_mul_I ν
    rw [geom_sum_eq hω_ne_one N, hω_pow, sub_self, zero_div, mul_zero]

/-- **Exact aliased Bessel-mode formula for a uniform `N`-antenna circular array**:
for `1 ≤ N`, all modes `ν` not divisible by `N` cancel identically, leaving only multiples
`m * N` (`m ≠ 0`). -/
theorem inv_mul_sum_jacobiAngerResidual_uniformCircleAngle {N : ℕ} (hN : 1 ≤ N)
    (x θ₀ φ : ℝ) :
    ((N : ℂ))⁻¹ * ∑ n : Fin N, jacobiAngerResidual x (uniformCircleAngle N θ₀ n - φ) =
      ∑' m : {m : ℤ // m ≠ 0}, jacobiAngerMode (m.val * (N : ℤ)) x (θ₀ - φ) := by
  have hN_ne_int : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hN_ne_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp_rw [jacobiAngerResidual_def]
  rw [← Summable.tsum_finsetSum (fun n _ ↦ summable_jacobiAngerMode_nonzero x _),
    ← tsum_mul_left]
  have hterm (ν : {ν : ℤ // ν ≠ 0}) :
      ((N : ℂ))⁻¹ * ∑ n : Fin N, jacobiAngerMode ν.val x (uniformCircleAngle N θ₀ n - φ) =
        if (N : ℤ) ∣ ν.val then jacobiAngerMode ν.val x (θ₀ - φ) else 0 := by
    simp_rw [jacobiAngerMode_def]
    rw [← Finset.mul_sum, sum_exp_uniformCircleAngle hN θ₀ φ ν.val]
    split_ifs with hdvd
    · rw [mul_left_comm ((N : ℂ)⁻¹) _ ((N : ℂ) * _), ← mul_assoc ((N : ℂ)⁻¹),
        inv_mul_cancel₀ hN_ne_c, one_mul, mul_assoc]
    · simp
  simp_rw [hterm]
  let ι : {m : ℤ // m ≠ 0} → {ν : ℤ // ν ≠ 0} :=
    fun m ↦ ⟨m.val * (N : ℤ), mul_ne_zero m.property hN_ne_int⟩
  have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦
    Subtype.ext (mul_right_cancel₀ hN_ne_int (congrArg Subtype.val h))
  refine (Function.Injective.tsum_eq hι_inj (f := fun ν : {ν : ℤ // ν ≠ 0} ↦
      if (N : ℤ) ∣ ν.val then jacobiAngerMode ν.val x (θ₀ - φ) else 0) ?_).symm.trans ?_
  · intro ν hν_supp
    have hdvd : (N : ℤ) ∣ ν.val := by
      by_contra hnot
      exact hν_supp (by simp [hnot])
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact ν.property (by simpa using hk)
    exact ⟨⟨k, hk0⟩, Subtype.ext (by dsimp only [ι]; linarith)⟩
  · exact tsum_congr fun m ↦ by simp [ι]

/-- **Super-exponential factorial bound** on the averaged nonzero-mode Jacobi–Anger residual over a
uniform `N`-antenna circular array (`1 ≤ N`). -/
theorem norm_inv_mul_sum_jacobiAngerResidual_uniformCircleAngle_le {N : ℕ} (hN : 1 ≤ N)
    (x θ₀ φ : ℝ) :
    ‖((N : ℂ))⁻¹ * ∑ n : Fin N, jacobiAngerResidual x (uniformCircleAngle N θ₀ n - φ)‖ ≤
      2 * ∑' m : ℕ, (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ) := by
  have hN_ne_int : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsum_norm :
      Summable (fun m : {m : ℤ // m ≠ 0} ↦ ‖jacobiAngerMode (m.val * (N : ℤ)) x (θ₀ - φ)‖) :=
    (summable_norm_jacobiAngerMode x (θ₀ - φ)).comp_injective fun _ _ h ↦
      Subtype.ext (mul_right_cancel₀ hN_ne_int h)
  have hsum_nat :
      Summable (fun m : ℕ ↦ (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (|x| / 2)).comp_injective fun _ _ h ↦ by
      have := Nat.eq_of_mul_eq_mul_right hN h; omega
  let e : ℕ ⊕ ℕ ≃ {m : ℤ // m ≠ 0} :=
    { toFun := Sum.elim (fun m ↦ ⟨((m + 1 : ℕ) : ℤ), by positivity⟩)
        (fun m ↦ ⟨-((m + 1 : ℕ) : ℤ), by omega⟩)
      invFun := fun m ↦ if 0 ≤ m.val then Sum.inl (m.val.natAbs - 1)
        else Sum.inr (m.val.natAbs - 1)
      left_inv := by
        rintro (m | m)
        · have hpos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by positivity
          simp only [Sum.elim_inl, hpos, ↓reduceIte, Int.natAbs_natCast, Nat.add_sub_cancel]
        · have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
          simp only [Sum.elim_inr, hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
            Nat.add_sub_cancel]
      right_inv := by
        rintro ⟨m, hm⟩
        by_cases hpos : 0 ≤ m
        · simp only [hpos, ↓reduceIte, Sum.elim_inl]
          apply Subtype.ext
          change ((m.natAbs - 1 + 1 : ℕ) : ℤ) = m
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m.natAbs), Int.natAbs_of_nonneg hpos]
        · simp only [hpos, ↓reduceIte, Sum.elim_inr]
          apply Subtype.ext
          change -((m.natAbs - 1 + 1 : ℕ) : ℤ) = m
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m.natAbs), Int.ofNat_natAbs_of_nonpos (by omega),
            neg_neg] }
  have hterm_le (m : {m : ℤ // m ≠ 0}) :
      ‖jacobiAngerMode (m.val * (N : ℤ)) x (θ₀ - φ)‖ ≤
        (|x| / 2) ^ (m.val * (N : ℤ)).natAbs / ((m.val * (N : ℤ)).natAbs.factorial : ℝ) := by
    rw [norm_jacobiAngerMode]
    have habs_arg : |Real.besselJ ((m.val * (N : ℤ) : ℤ) : ℝ) x| =
        |Real.besselJ ((m.val * (N : ℤ) : ℤ) : ℝ) (2 * (|x| / 2))| := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, ← neg_neg x, Real.besselJ_int_neg, neg_neg, abs_mul, abs_zpow,
          abs_neg, abs_one, one_zpow, one_mul]
    rw [habs_arg]
    exact Real.abs_besselJ_int_le_pow_div_factorial (m.val * (N : ℤ)) (by positivity)
  let maj : {m : ℤ // m ≠ 0} → ℝ :=
    fun m ↦ (|x| / 2) ^ (m.val * (N : ℤ)).natAbs / ((m.val * (N : ℤ)).natAbs.factorial : ℝ)
  have hmaj_inl :
      (maj ∘ e ∘ Sum.inl) =
        fun m : ℕ ↦ (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ) := by
    ext m
    change (|x| / 2) ^ (((m + 1 : ℕ) : ℤ) * (N : ℤ)).natAbs /
      ((((m + 1 : ℕ) : ℤ) * (N : ℤ)).natAbs.factorial : ℝ) = _
    rw [show (((m + 1 : ℕ) : ℤ) * (N : ℤ)).natAbs = (m + 1) * N by
      rw [← Int.natCast_mul, Int.natAbs_natCast]]
  have hmaj_inr :
      (maj ∘ e ∘ Sum.inr) =
        fun m : ℕ ↦ (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ) := by
    ext m
    change (|x| / 2) ^ ((-((m + 1 : ℕ) : ℤ)) * (N : ℤ)).natAbs /
      (((-((m + 1 : ℕ) : ℤ)) * (N : ℤ)).natAbs.factorial : ℝ) = _
    rw [show ((-((m + 1 : ℕ) : ℤ)) * (N : ℤ)).natAbs = (m + 1) * N by
      rw [neg_mul, Int.natAbs_neg, ← Int.natCast_mul, Int.natAbs_natCast]]
  have hsum_inl : Summable (maj ∘ e ∘ Sum.inl) := hmaj_inl ▸ hsum_nat
  have hsum_inr : Summable (maj ∘ e ∘ Sum.inr) := hmaj_inr ▸ hsum_nat
  have hsum_maj : Summable maj := (e.summable_iff).mp (Summable.sum _ hsum_inl hsum_inr)
  have htsum_maj :
      (∑' m : {m : ℤ // m ≠ 0}, maj m) =
        2 * ∑' m : ℕ, (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ) := by
    rw [← e.tsum_eq, Summable.tsum_sum hsum_inl hsum_inr]
    change (∑' m : ℕ, (maj ∘ e ∘ Sum.inl) m) + (∑' m : ℕ, (maj ∘ e ∘ Sum.inr) m) = _
    rw [hmaj_inl, hmaj_inr, two_mul]
  rw [inv_mul_sum_jacobiAngerResidual_uniformCircleAngle hN]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_le hsum_maj).trans_eq htsum_maj)

private theorem tendsto_factorial_tail_zero (x : ℝ) :
    Tendsto
      (fun N : ℕ ↦ 2 * ∑' m : ℕ, (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun k ↦ (|x| / 2) ^ k / (k.factorial : ℝ)
  have hg : Summable g := Real.summable_pow_div_factorial (|x| / 2)
  have htail : Tendsto (fun N : ℕ ↦ 2 * ∑' j : ℕ, g (j + N)) atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add g).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two
    (tsum_nonneg fun _ ↦ by positivity)) ?_ htail
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hinj : Function.Injective (fun m : ℕ ↦ m * N) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right hN h
  have hinj_sum : Function.Injective (fun m : ℕ ↦ m * N + N) := fun _ _ h ↦
    hinj (add_right_cancel h)
  have hcomp :
      (fun m : ℕ ↦ (|x| / 2) ^ ((m + 1) * N) / (((m + 1) * N).factorial : ℝ)) =
        fun m : ℕ ↦ g (m * N + N) := by
    ext m; simp only [g, Nat.succ_mul]
  rw [hcomp]
  exact mul_le_mul_of_nonneg_left
    ((hg.comp_injective hinj_sum).tsum_le_tsum_of_inj (fun m ↦ m * N) hinj
      (fun _ _ ↦ by dsimp only [g]; positivity) (fun _ ↦ le_rfl)
      (hg.comp_injective (add_left_injective N)))
    zero_le_two

/-- The averaged Jacobi–Anger residual over a uniform `N`-antenna circular array converges to `0`
in `ℂ` as `N → ∞`. -/
theorem tendsto_inv_mul_sum_jacobiAngerResidual_uniformCircleAngle (x θ₀ φ : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        ((N : ℂ))⁻¹ * ∑ n : Fin N, jacobiAngerResidual x (uniformCircleAngle N θ₀ n - φ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_factorial_tail_zero x)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact norm_inv_mul_sum_jacobiAngerResidual_uniformCircleAngle_le hN x θ₀ φ

/-- **Large-array residual decay**: along a uniform `N`-antenna circular array,
`N⁻¹ Re(E(r, rStar)) → 0` as `N → ∞`. -/
theorem tendsto_inv_mul_re_imagingResidualE_uniformCircleAngle
    (k θ₀ : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (imagingResidualE k (uniformCircleAngle N θ₀) r rStar).re)
      atTop (𝓝 0) := by
  set x := k * ‖rStar - r‖
  set φ := dispAngle r rStar
  let A : ℕ → ℂ :=
    fun N ↦ ((N : ℂ))⁻¹ * ∑ n : Fin N, jacobiAngerResidual x (uniformCircleAngle N θ₀ n - φ)
  have hA : Tendsto A atTop (𝓝 0) :=
    tendsto_inv_mul_sum_jacobiAngerResidual_uniformCircleAngle x θ₀ φ
  have hre : Tendsto (fun N : ℕ ↦ (A N).re) atTop (𝓝 0) := by
    change Tendsto (Complex.re ∘ A) atTop (𝓝 0)
    simpa using (Complex.continuous_re.tendsto 0).comp hA
  have hlim :
      Tendsto (fun N : ℕ ↦ 2 * Real.besselJ 0 x * (A N).re + ‖A N‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hre.const_mul (2 * Real.besselJ 0 x)).add (hA.norm.pow 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
  rw [re_imagingResidualE_eq]
  set S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (uniformCircleAngle N θ₀ n - φ)
  have hA_re : (A N).re = (N : ℝ)⁻¹ * S.re := by
    change (((N : ℂ))⁻¹ * S).re = _
    rw [show ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have hA_norm : ‖A N‖ ^ 2 = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ‖S‖ ^ 2) := by
    change ‖((N : ℂ))⁻¹ * S‖ ^ 2 = _
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    ring
  rw [hA_re, hA_norm]
  ring

/-- **Large-array continuum convergence**: along a uniform `N`-antenna circular array,
`asympImagingRadicand k (uniformCircleAngle N θ₀) r rStar` converges to `1 - J_0(k ‖rStar - r‖)^2`
as `N → ∞`. -/
theorem tendsto_asympImagingRadicand_uniformCircleAngle
    (k θ₀ : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun N : ℕ ↦ asympImagingRadicand k (uniformCircleAngle N θ₀) r rStar)
      atTop (𝓝 (1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2)) := by
  have hlim := (tendsto_const_nhds (x := 1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2)).sub
    (tendsto_inv_mul_re_imagingResidualE_uniformCircleAngle k θ₀ r rStar)
  rw [sub_zero] at hlim
  exact hlim.congr fun N ↦ (asympImagingRadicand_def k (uniformCircleAngle N θ₀) r rStar).symm

/-- Clockwise large-array residual decay `N⁻¹ Re(E(r, rStar)) → 0` as `N → ∞`. -/
theorem tendsto_inv_mul_re_imagingResidualE_clockwiseCircleAngle
    (k θ₀ : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (imagingResidualE k (clockwiseCircleAngle N θ₀) r rStar).re)
      atTop (𝓝 0) := by
  refine (tendsto_inv_mul_re_imagingResidualE_uniformCircleAngle k θ₀ r rStar).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [imagingResidualE_clockwiseCircleAngle_eq hN]

/-- Clockwise large-array convergence of `asympImagingRadicand` to `1 - J_0(k ‖rStar - r‖)^2`. -/
theorem tendsto_asympImagingRadicand_clockwiseCircleAngle
    (k θ₀ : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun N : ℕ ↦ asympImagingRadicand k (clockwiseCircleAngle N θ₀) r rStar)
      atTop (𝓝 (1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2)) := by
  refine (tendsto_asympImagingRadicand_uniformCircleAngle k θ₀ r rStar).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [asympImagingRadicand_clockwiseCircleAngle_eq hN]

end CircularArrayAndBesselCancellation

/-! ### 2. Unique Determination of Anomaly Location and Grating-Lobe Counterexample -/

section UniqueDetermination

/-- Strict positivity of the continuum (`N → ∞`) radicand `1 - J_0(k ‖rStar - r‖)^2` for
`0 < k` and `r ≠ rStar`. -/
theorem continuumRadicand_pos_of_ne {k : ℝ} (hk : 0 < k)
    {r rStar : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ rStar) :
    0 < 1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 := by
  have harg_ne : k * ‖rStar - r‖ ≠ 0 :=
    mul_ne_zero hk.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hlt := Real.abs_besselJ_zero_lt_one_of_ne_zero harg_ne
  have hsq : Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.besselJ 0 (k * ‖rStar - r‖))]
  linarith

/-- **Global continuum (`N → ∞`) uniqueness**: for `0 < k`, `1 - J_0(k ‖rStar - r‖)^2 = 0` if and
only if `r = rStar`. -/
theorem continuumRadicand_eq_zero_iff {k : ℝ} (hk : 0 < k)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 = 0 ↔ r = rStar := by
  rw [sub_eq_zero, eq_comm, Real.besselJ_zero_sq_eq_one_iff, mul_eq_zero,
    or_iff_right hk.ne', norm_eq_zero, sub_eq_zero, eq_comm]

private theorem lagrange_norm_sq_sub {N : ℕ} (z : Fin N → ℂ) :
    2 * ((N : ℝ) * ∑ n : Fin N, ‖z n‖ ^ 2 - ‖∑ n : Fin N, z n‖ ^ 2) =
      ∑ m : Fin N, ∑ n : Fin N, ‖z m - z n‖ ^ 2 := by
  have hre : ∀ a : Fin N → ℝ,
      2 * ((N : ℝ) * ∑ n : Fin N, a n * a n - (∑ n : Fin N, a n) * (∑ n : Fin N, a n)) =
        ∑ m : Fin N, ∑ n : Fin N, (a m - a n) * (a m - a n) := fun a ↦ by
    have hterm : ∀ m n : Fin N, (a m - a n) * (a m - a n) =
        a m * a m + a n * a n - 2 * (a m * a n) := fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp_rw [hsq, Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    Finset.sum_add_distrib]
  linarith [hre (fun n ↦ (z n).re), hre (fun n ↦ (z n).im)]

/-- **General finite-`N` phase-alignment characterization**: for `1 ≤ N`, `asympImagingRadicand`
vanishes if and only if every pair of antenna directions `(m, n)` has phase difference
`k * ⟪unitDir2D (θ m) - unitDir2D (θ n), rStar - r⟫_ℝ ∈ 2π ℤ`. -/
theorem asympImagingRadicand_eq_zero_iff_phase_aligned {N : ℕ} (hN : 1 ≤ N) (k : ℝ)
    (θ : Fin N → ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k θ r rStar = 0 ↔
      ∀ m n : Fin N, ∃ z : ℤ,
        k * ⟪unitDir2D (θ m) - unitDir2D (θ n), rStar - r⟫_ℝ = 2 * Real.pi * (z : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let z : Fin N → ℂ := fun n ↦
    Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ))
  have hz_norm : ∀ n : Fin N, ‖z n‖ = 1 := fun n ↦ by
    dsimp only [z]
    rw [show Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ) =
      ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hlag : 2 * ((N : ℝ) ^ 2 - ‖∑ n : Fin N, z n‖ ^ 2) =
      ∑ m : Fin N, ∑ n : Fin N, ‖z m - z n‖ ^ 2 := by
    have h := lagrange_norm_sq_sub z
    simp only [hz_norm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← sq] at h
    exact h
  have hrad_eq : asympImagingRadicand k θ r rStar =
      ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 - ‖∑ n : Fin N, z n‖ ^ 2) := by
    rw [asympImagingRadicand_eq_one_sub_norm_sum_sq hN]
    change 1 - ((N : ℝ)⁻¹ * ‖∑ n : Fin N, z n‖) ^ 2 = _
    field_simp [hN_pos.ne']
  rw [hrad_eq, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by norm_num),
    or_iff_right hN_pos.ne']
  have hdiff_zero :
      (N : ℝ) ^ 2 - ‖∑ n : Fin N, z n‖ ^ 2 = 0 ↔ ∀ m n : Fin N, z m = z n := by
    constructor
    · intro h0 m n
      have hsum0 : ∑ m' : Fin N, ∑ n' : Fin N, ‖z m' - z n'‖ ^ 2 = 0 := by
        rw [← hlag, h0, mul_zero]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        at hsum0
      have hm0 := hsum0 m (Finset.mem_univ m)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hm0
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hm0 n (Finset.mem_univ n))))
    · intro hconst
      have hsum0 : ∑ m' : Fin N, ∑ n' : Fin N, ‖z m' - z n'‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ by
          rw [hconst m n, sub_self, norm_zero, zero_pow two_ne_zero]
      linarith
  rw [hdiff_zero]
  refine forall₂_congr fun m n ↦ ?_
  dsimp only [z]
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨w, hw⟩
    have hI : ((k * ⟪unitDir2D (θ m), rStar - r⟫_ℝ : ℝ) : ℂ) * Complex.I =
        (((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ + 2 * Real.pi * (w : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [show ((k * ⟪unitDir2D (θ m), rStar - r⟫_ℝ : ℝ) : ℂ) * Complex.I =
          Complex.I * ((k * ⟪unitDir2D (θ m), rStar - r⟫_ℝ : ℝ) : ℂ) by ring, hw]
      push_cast; ring
    have hreal := Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
    exact ⟨w, by rw [inner_sub_left, mul_sub]; linarith⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [inner_sub_left, mul_sub] at hw
    have hreal : k * ⟪unitDir2D (θ m), rStar - r⟫_ℝ =
        k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ + 2 * Real.pi * (w : ℝ) := by linarith
    have hc := congrArg (fun t : ℝ ↦ Complex.I * (t : ℂ)) hreal
    rw [hc]
    push_cast
    ring

/-- Two planar unit directions `unitDir2D φ₁` and `unitDir2D φ₂` coincide if and only if
`sin((φ₁ - φ₂) / 2) = 0`. -/
theorem unitDir2D_eq_iff_sin_half_sub_eq_zero (φ₁ φ₂ : ℝ) :
    unitDir2D φ₁ = unitDir2D φ₂ ↔ Real.sin ((φ₁ - φ₂) / 2) = 0 := by
  have hnorm_sq : ‖unitDir2D φ₁ - unitDir2D φ₂‖ ^ 2 = 4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
    rw [norm_sub_sq_real, norm_unitDir2D, norm_unitDir2D, inner_unitDir2D_unitDir2D]
    conv_lhs =>
      rw [show φ₁ - φ₂ = 2 * ((φ₁ - φ₂) / 2) by ring, Real.cos_two_mul']
    linear_combination -2 * Real.cos_sq_add_sin_sq ((φ₁ - φ₂) / 2)
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff (a := ‖unitDir2D φ₁ - unitDir2D φ₂‖),
    hnorm_sq, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff]

/-- On `[0, 2π)`, `unitDir2D` is injective. -/
theorem unitDir2D_injOn_Ico : Set.InjOn unitDir2D (Set.Ico 0 (2 * Real.pi)) := by
  rintro α hα β hβ heq
  rw [unitDir2D_eq_iff_sin_half_sub_eq_zero] at heq
  have hlt : -Real.pi < (α - β) / 2 ∧ (α - β) / 2 < Real.pi := by
    rcases hα with ⟨hα0, hα2⟩; rcases hβ with ⟨hβ0, hβ2⟩
    constructor <;> linarith
  rcases lt_trichotomy ((α - β) / 2) 0 with hneg | hzero | hpos
  · have := Real.sin_pos_of_pos_of_lt_pi (x := -((α - β) / 2)) (by linarith) (by linarith)
    rw [Real.sin_neg, heq, neg_zero] at this
    exact False.elim (lt_irrefl 0 this)
  · linarith
  · have := Real.sin_pos_of_pos_of_lt_pi hpos hlt.2
    rw [heq] at this
    exact False.elim (lt_irrefl 0 this)

/-- Any three pairwise distinct points `unitDir2D α`, `unitDir2D β`, `unitDir2D γ` on the unit
circle have linearly independent chord vectors `unitDir2D β - unitDir2D α` and
`unitDir2D γ - unitDir2D α` in `ℝ^2`. -/
theorem linearIndependent_unitDir2D_sub_of_ne {α β γ : ℝ}
    (hαβ : unitDir2D α ≠ unitDir2D β) (hβγ : unitDir2D β ≠ unitDir2D γ)
    (hαγ : unitDir2D α ≠ unitDir2D γ) :
    LinearIndependent ℝ ![unitDir2D β - unitDir2D α, unitDir2D γ - unitDir2D α] := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := unitDir2D β - unitDir2D α
  let v₂ : EuclideanSpace ℝ (Fin 2) := unitDir2D γ - unitDir2D α
  have hs1 := mt (unitDir2D_eq_iff_sin_half_sub_eq_zero β α).mpr hαβ.symm
  have hs2 := mt (unitDir2D_eq_iff_sin_half_sub_eq_zero γ β).mpr hβγ.symm
  have hs3 := mt (unitDir2D_eq_iff_sin_half_sub_eq_zero α γ).mpr hαγ
  have hdet_eq :
      v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 =
        -4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((α - γ) / 2) := by
    simp only [v₁, v₂, PiLp.sub_apply, unitDir2D_zero, unitDir2D_one]
    set A := (β - α) / 2; set B := (γ - β) / 2
    rw [show (α - γ) / 2 = -(A + B) by dsimp [A, B]; ring, Real.sin_neg]
    have htrig :
        (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
          (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
          Real.sin (2 * B) + Real.sin (2 * A) - Real.sin (2 * (A + B)) := by
      have hba : β - α = 2 * A := by dsimp [A]; ring
      have hcb : γ - β = 2 * B := by dsimp [B]; ring
      have hca : γ - α = 2 * (A + B) := by dsimp [A, B]; ring
      rw [← hba, ← hcb, ← hca, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    have hsin_sum :
        Real.sin (2 * B) + Real.sin (2 * A) = 2 * Real.sin (A + B) * Real.cos (B - A) := by
      have h2B : Real.sin (2 * B) =
          Real.sin (A + B) * Real.cos (B - A) + Real.cos (A + B) * Real.sin (B - A) := by
        rw [show 2 * B = (A + B) + (B - A) by ring, Real.sin_add]
      have h2A : Real.sin (2 * A) =
          Real.sin (A + B) * Real.cos (B - A) - Real.cos (A + B) * Real.sin (B - A) := by
        rw [show 2 * A = (A + B) - (B - A) by ring, Real.sin_sub]
      rw [h2B, h2A]; ring
    have hcos_sub : Real.cos (B - A) - Real.cos (A + B) = 2 * Real.sin A * Real.sin B := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [htrig, hsin_sum, Real.sin_two_mul]
    linear_combination 2 * Real.sin (A + B) * hcos_sub
  have hdet_ne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs1) hs2) hs3
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : c 0 * v₁ 0 + c 1 * v₂ 0 = 0 := by
    simpa [Fin.sum_univ_two, v₁, v₂] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
  have h1 : c 0 * v₁ 1 + c 1 * v₂ 1 = 0 := by
    simpa [Fin.sum_univ_two, v₁, v₂] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
  fin_cases i
  · exact (mul_eq_zero.mp (by linear_combination v₂ 1 * h0 - v₂ 0 * h1 :
      (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * c 0 = 0)).resolve_left hdet_ne
  · exact (mul_eq_zero.mp (by linear_combination -v₁ 1 * h0 + v₁ 0 * h1 :
      (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * c 1 = 0)).resolve_left hdet_ne

/-- Any three pairwise distinct angles `α, β, γ ∈ [0, 2π)` yield linearly independent chord
vectors `unitDir2D β - unitDir2D α` and `unitDir2D γ - unitDir2D α` in `ℝ^2`. -/
theorem linearIndependent_unitDir2D_sub_of_mem_Ico {α β γ : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi))
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) :
    LinearIndependent ℝ ![unitDir2D β - unitDir2D α, unitDir2D γ - unitDir2D α] :=
  linearIndependent_unitDir2D_sub_of_ne
    (unitDir2D_injOn_Ico.ne hα hβ hαβ)
    (unitDir2D_injOn_Ico.ne hβ hγ hβγ)
    (unitDir2D_injOn_Ico.ne hα hγ hαγ)

/-- **Sub-half-wavelength ROI uniqueness for non-collinear arrays**: if `1 ≤ N`, `0 < k`, some
three antennas have non-collinear chord vectors `unitDir2D (θ j) - unitDir2D (θ i)` and
`unitDir2D (θ l) - unitDir2D (θ i)`, and `k * ‖r - rStar‖ < π`, then
`asympImagingRadicand k θ r rStar = 0 ↔ r = rStar`. -/
theorem asympImagingRadicand_eq_zero_iff_of_lt_pi {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k)
    {θ : Fin N → ℝ} {i j l : Fin N}
    (hLI : LinearIndependent ℝ ![unitDir2D (θ j) - unitDir2D (θ i),
      unitDir2D (θ l) - unitDir2D (θ i)])
    {r rStar : EuclideanSpace ℝ (Fin 2)} (hROI : k * ‖r - rStar‖ < Real.pi) :
    asympImagingRadicand k θ r rStar = 0 ↔ r = rStar := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact asympImagingRadicand_self k θ r⟩
  have halign := (asympImagingRadicand_eq_zero_iff_phase_aligned hN k θ r rStar).mp h0
  have horth : ∀ m n : Fin N, ⟪unitDir2D (θ m) - unitDir2D (θ n), rStar - r⟫_ℝ = 0 := by
    intro m n
    obtain ⟨z, hz⟩ := halign m n
    have hnorm_le : ‖unitDir2D (θ m) - unitDir2D (θ n)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_unitDir2D, norm_unitDir2D]; norm_num)
    have hcs : |k * ⟪unitDir2D (θ m) - unitDir2D (θ n), rStar - r⟫_ℝ| < 2 * Real.pi := by
      calc |k * ⟪unitDir2D (θ m) - unitDir2D (θ n), rStar - r⟫_ℝ|
          = k * |⟪unitDir2D (θ m) - unitDir2D (θ n), rStar - r⟫_ℝ| := by
            rw [abs_mul, abs_of_pos hk]
        _ ≤ k * (‖unitDir2D (θ m) - unitDir2D (θ n)‖ * ‖rStar - r‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hk.le
        _ ≤ k * (2 * ‖rStar - r‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)) hk.le
        _ = 2 * (k * ‖r - rStar‖) := by rw [norm_sub_rev]; ring
        _ < 2 * Real.pi := by linarith
    rw [hz, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcs
    have hz_abs : |(z : ℝ)| < 1 := by
      have hpi2 : 0 < 2 * Real.pi := by positivity
      nlinarith
    have hz0 : z = 0 := by
      rw [abs_lt] at hz_abs
      have h1 : (-1 : ℤ) < z := by exact_mod_cast hz_abs.1
      have h2 : z < (1 : ℤ) := by exact_mod_cast hz_abs.2
      omega
    rw [hz0, Int.cast_zero, mul_zero, mul_eq_zero] at hz
    exact hz.resolve_left hk.ne'
  let b := ![unitDir2D (θ j) - unitDir2D (θ i), unitDir2D (θ l) - unitDir2D (θ i)]
  have hmem : rStar - r ∈ Submodule.span ℝ (Set.range b) := by
    rw [hLI.span_eq_top_of_card_eq_finrank (by simp)]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hinner0 : ⟪rStar - r, rStar - r⟫_ℝ = 0 := by
    conv_lhs => lhs; rw [← hc]
    rw [Fin.sum_univ_two, inner_add_left, inner_smul_left, inner_smul_left,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
    dsimp only [b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [horth j i, horth l i]
    ring
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)).symm

/-- Sub-half-wavelength ROI uniqueness when some three antenna angles lie in `[0, 2π)` and are
pairwise distinct. -/
theorem asympImagingRadicand_eq_zero_iff_of_three_angles_lt_pi {N : ℕ} (hN : 1 ≤ N)
    {k : ℝ} (hk : 0 < k) {θ : Fin N → ℝ} {i j l : Fin N}
    (hi : θ i ∈ Set.Ico 0 (2 * Real.pi)) (hj : θ j ∈ Set.Ico 0 (2 * Real.pi))
    (hl : θ l ∈ Set.Ico 0 (2 * Real.pi)) (hij : θ i ≠ θ j) (hjl : θ j ≠ θ l) (hil : θ i ≠ θ l)
    {r rStar : EuclideanSpace ℝ (Fin 2)} (hROI : k * ‖r - rStar‖ < Real.pi) :
    asympImagingRadicand k θ r rStar = 0 ↔ r = rStar :=
  asympImagingRadicand_eq_zero_iff_of_lt_pi hN hk
    (linearIndependent_unitDir2D_sub_of_mem_Ico hi hj hl hij hjl hil) hROI

private theorem unitDir2D_add (θ₀ α : ℝ) :
    unitDir2D (θ₀ + α) =
      Real.cos α • unitDir2D θ₀ + Real.sin α • unitDir2D (θ₀ + Real.pi / 2) := by
  ext i
  fin_cases i
  · simp [Real.cos_add]; ring
  · simp [Real.sin_add]; ring

private theorem norm_sq_eq_inner_unitDir2D_add_pi_div_two (θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = ⟪unitDir2D θ₀, v⟫_ℝ ^ 2 + ⟪unitDir2D (θ₀ + Real.pi / 2), v⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, unitDir2D_zero,
    unitDir2D_one, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * (Real.cos_sq_add_sin_sq θ₀).symm

/-- **Global `ℝ²` uniqueness for `8 ∣ N` uniform circular arrays**: without any diameter
restriction on the region of interest,
`asympImagingRadicand k (uniformCircleAngle N θ₀) r rStar = 0` iff `r = rStar`
whenever `1 ≤ N`, `8 ∣ N`, and `0 < k`. -/
theorem asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd {N : ℕ}
    (hN : 1 ≤ N) (h8 : 8 ∣ N) {k : ℝ} (hk : 0 < k) (θ₀ : ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k (uniformCircleAngle N θ₀) r rStar = 0 ↔ r = rStar := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact asympImagingRadicand_self _ _ _⟩
  rcases h8 with ⟨d, hd_eq⟩
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by nlinarith : 0 < d).ne'
  let idx : Fin 8 → Fin N := fun q ↦ ⟨q.val * d, by nlinarith [q.isLt]⟩
  have hθ_idx : ∀ q : Fin 8,
      uniformCircleAngle N θ₀ (idx q) = θ₀ + (q.val : ℝ) * (Real.pi / 4) := fun q ↦ by
    rw [uniformCircleAngle_apply]
    change θ₀ + 2 * Real.pi * ((q.val * d : ℕ) : ℝ) / (N : ℝ) = _
    rw [hd_eq]; push_cast; field_simp [hd_ne]; ring
  let u₀ := unitDir2D θ₀
  let u₁ := unitDir2D (θ₀ + Real.pi / 2)
  have hu0 : unitDir2D (uniformCircleAngle N θ₀ (idx 0)) = u₀ := by
    rw [hθ_idx 0]; simp [u₀]
  have hu1 : unitDir2D (uniformCircleAngle N θ₀ (idx 1)) =
      (Real.sqrt 2 / 2) • u₀ + (Real.sqrt 2 / 2) • u₁ := by
    rw [hθ_idx 1, show ((1 : Fin 8).val : ℝ) * (Real.pi / 4) = Real.pi / 4 by norm_num,
      unitDir2D_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hu2 : unitDir2D (uniformCircleAngle N θ₀ (idx 2)) = u₁ := by
    rw [hθ_idx 2, show ((2 : Fin 8).val : ℝ) * (Real.pi / 4) = Real.pi / 2 by norm_num; ring]
  have hu3 : unitDir2D (uniformCircleAngle N θ₀ (idx 3)) =
      (-(Real.sqrt 2 / 2)) • u₀ + (Real.sqrt 2 / 2) • u₁ := by
    rw [hθ_idx 3, show ((3 : Fin 8).val : ℝ) * (Real.pi / 4) =
        Real.pi / 4 + Real.pi / 2 by norm_num; ring,
      unitDir2D_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hu4 : unitDir2D (uniformCircleAngle N θ₀ (idx 4)) = -u₀ := by
    rw [hθ_idx 4, show θ₀ + ((4 : Fin 8).val : ℝ) * (Real.pi / 4) =
        θ₀ + Real.pi by norm_num; ring, unitDir2D_add_pi]
  have hu5 : unitDir2D (uniformCircleAngle N θ₀ (idx 5)) =
      -unitDir2D (uniformCircleAngle N θ₀ (idx 1)) := by
    rw [hθ_idx 5, hθ_idx 1, show θ₀ + ((5 : Fin 8).val : ℝ) * (Real.pi / 4) =
        (θ₀ + ((1 : Fin 8).val : ℝ) * (Real.pi / 4)) + Real.pi by norm_num; ring, unitDir2D_add_pi]
  have hu6 : unitDir2D (uniformCircleAngle N θ₀ (idx 6)) = -u₁ := by
    rw [hθ_idx 6, show θ₀ + ((6 : Fin 8).val : ℝ) * (Real.pi / 4) =
        (θ₀ + Real.pi / 2) + Real.pi by norm_num; ring, unitDir2D_add_pi]
  have hu7 : unitDir2D (uniformCircleAngle N θ₀ (idx 7)) =
      -unitDir2D (uniformCircleAngle N θ₀ (idx 3)) := by
    rw [hθ_idx 7, hθ_idx 3, show θ₀ + ((7 : Fin 8).val : ℝ) * (Real.pi / 4) =
        (θ₀ + ((3 : Fin 8).val : ℝ) * (Real.pi / 4)) + Real.pi by norm_num; ring, unitDir2D_add_pi]
  set v := rStar - r
  set v₀ := ⟪u₀, v⟫_ℝ
  set v₁ := ⟪u₁, v⟫_ℝ
  have halign := (asympImagingRadicand_eq_zero_iff_phase_aligned hN k
    (uniformCircleAngle N θ₀) r rStar).mp h0
  obtain ⟨z₀, hz₀⟩ := halign (idx 0) (idx 4)
  obtain ⟨z₁, hz₁⟩ := halign (idx 2) (idx 6)
  obtain ⟨z₂, hz₂⟩ := halign (idx 1) (idx 5)
  obtain ⟨z₃, hz₃⟩ := halign (idx 3) (idx 7)
  rw [hu0, hu4, sub_neg_eq_add, ← two_smul ℝ, inner_smul_left] at hz₀
  rw [hu2, hu6, sub_neg_eq_add, ← two_smul ℝ, inner_smul_left] at hz₁
  rw [hu5, sub_neg_eq_add, ← two_smul ℝ, hu1, smul_add, smul_smul, smul_smul, inner_add_left,
    inner_smul_left, inner_smul_left] at hz₂
  rw [hu7, sub_neg_eq_add, ← two_smul ℝ, hu3, smul_add, smul_smul, smul_smul, inner_add_left,
    inner_smul_left, inner_smul_left] at hz₃
  simp only [starRingEnd_apply, star_trivial] at hz₀ hz₁ hz₂ hz₃
  have heq0 : 2 * k * v₀ = 2 * Real.pi * (z₀ : ℝ) := by linear_combination hz₀
  have heq1 : 2 * k * v₁ = 2 * Real.pi * (z₁ : ℝ) := by linear_combination hz₁
  have heq2 : Real.sqrt 2 * (k * v₀ + k * v₁) = 2 * Real.pi * (z₂ : ℝ) := by
    have h2 : 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
    rw [h2] at hz₂
    linear_combination hz₂
  have heq3 : Real.sqrt 2 * (-k * v₀ + k * v₁) = 2 * Real.pi * (z₃ : ℝ) := by
    have h2 : 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 := by ring
    have h2' : 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
    rw [h2, h2'] at hz₃
    linear_combination hz₃
  have hpi2 : 2 * Real.pi ≠ 0 := by positivity
  have hrat_pos : Real.sqrt 2 * ((z₀ + z₁ : ℤ) : ℝ) = ((2 * z₂ : ℤ) : ℝ) := by
    refine mul_left_cancel₀ hpi2 ?_
    calc 2 * Real.pi * (Real.sqrt 2 * ((z₀ + z₁ : ℤ) : ℝ))
        = Real.sqrt 2 * (2 * Real.pi * (z₀ : ℝ) + 2 * Real.pi * (z₁ : ℝ)) := by push_cast; ring
      _ = Real.sqrt 2 * (2 * k * v₀ + 2 * k * v₁) := by rw [heq0, heq1]
      _ = 2 * (Real.sqrt 2 * (k * v₀ + k * v₁)) := by ring
      _ = 2 * Real.pi * ((2 * z₂ : ℤ) : ℝ) := by rw [heq2]; push_cast; ring
  have hrat_neg : Real.sqrt 2 * ((-z₀ + z₁ : ℤ) : ℝ) = ((2 * z₃ : ℤ) : ℝ) := by
    refine mul_left_cancel₀ hpi2 ?_
    calc 2 * Real.pi * (Real.sqrt 2 * ((-z₀ + z₁ : ℤ) : ℝ))
        = Real.sqrt 2 * (-(2 * Real.pi * (z₀ : ℝ)) + 2 * Real.pi * (z₁ : ℝ)) := by push_cast; ring
      _ = Real.sqrt 2 * (-(2 * k * v₀) + 2 * k * v₁) := by rw [heq0, heq1]
      _ = 2 * (Real.sqrt 2 * (-k * v₀ + k * v₁)) := by ring
      _ = 2 * Real.pi * ((2 * z₃ : ℤ) : ℝ) := by rw [heq3]; push_cast; ring
  have hz_add : z₀ + z₁ = 0 := by
    by_contra hne
    exact irrational_sqrt_two.ne_rational (2 * z₂) (z₀ + z₁)
      (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hne) hrat_pos)
  have hz_sub : -z₀ + z₁ = 0 := by
    by_contra hne
    exact irrational_sqrt_two.ne_rational (2 * z₃) (-z₀ + z₁)
      (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hne) hrat_neg)
  have hz0 : z₀ = 0 := by omega
  have hz1 : z₁ = 0 := by omega
  rw [hz0, Int.cast_zero, mul_zero] at heq0
  rw [hz1, Int.cast_zero, mul_zero] at heq1
  have hv0 : v₀ = 0 := (mul_eq_zero.mp heq0).resolve_left (by positivity)
  have hv1 : v₁ = 0 := (mul_eq_zero.mp heq1).resolve_left (by positivity)
  have hnorm_v : ‖v‖ ^ 2 = 0 := by
    rw [norm_sq_eq_inner_unitDir2D_add_pi_div_two θ₀ v]
    change v₀ ^ 2 + v₁ ^ 2 = 0
    rw [hv0, hv1]; ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_v))).symm

/-- Global `ℝ²` uniqueness for clockwise uniform circular arrays (`clockwiseCircleAngle`) whenever
`1 ≤ N`, `8 ∣ N`, and `0 < k` (covering evenly spaced arrays such as `N = 16`). -/
theorem asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd {N : ℕ}
    (hN : 1 ≤ N) (h8 : 8 ∣ N) {k : ℝ} (hk : 0 < k) (θ₀ : ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k (clockwiseCircleAngle N θ₀) r rStar = 0 ↔ r = rStar := by
  rw [asympImagingRadicand_clockwiseCircleAngle_eq hN]
  exact asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd hN h8 hk θ₀ r rStar

/-- Explicit grating-lobe vanishing of `asympImagingRadicand` for a `4`-element uniform circular
array at `r = rStar + (2π / k) unitDir2D θ₀`. -/
theorem asympImagingRadicand_four_alias_eq_zero {k : ℝ} (hk : 0 < k) (θ₀ : ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k (uniformCircleAngle 4 θ₀)
      (rStar + (2 * Real.pi / k) • unitDir2D θ₀) rStar = 0 := by
  rw [asympImagingRadicand_eq_zero_iff_phase_aligned (by norm_num : 1 ≤ 4)]
  have hstep : ∀ m : Fin 4, ∃ zm : ℤ,
      k * ⟪unitDir2D (uniformCircleAngle 4 θ₀ m),
        rStar - (rStar + (2 * Real.pi / k) • unitDir2D θ₀)⟫_ℝ = 2 * Real.pi * (zm : ℝ) := by
    intro m
    rw [sub_add_cancel_left, ← neg_smul, inner_smul_right, inner_unitDir2D_unitDir2D,
      uniformCircleAngle_apply, show θ₀ + 2 * Real.pi * (m.val : ℝ) / ((4 : ℕ) : ℝ) - θ₀ =
        (m.val : ℝ) * (Real.pi / 2) by push_cast; ring,
      show k * (-(2 * Real.pi / k) * Real.cos ((m.val : ℝ) * (Real.pi / 2))) =
        2 * Real.pi * (-Real.cos ((m.val : ℝ) * (Real.pi / 2))) by field_simp [hk.ne']]
    rcases m with ⟨_ | _ | _ | _ | _, hm⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp [Real.cos_pi_div_two]⟩
    · exact ⟨1, by
        rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by norm_num; ring, Real.cos_pi]
        ring⟩
    · exact ⟨0, by
        rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by norm_num; ring,
          Real.cos_add_pi, Real.cos_pi_div_two]; simp⟩
    · omega
  intro m n
  obtain ⟨zm, hzm⟩ := hstep m
  obtain ⟨zn, hzn⟩ := hstep n
  refine ⟨zm - zn, ?_⟩
  rw [inner_sub_left, mul_sub, hzm, hzn]
  push_cast; ring

/-- **Grating-lobe counterexample for `N = 4`**: for every `0 < k`, starting angle
`θ₀`, and target `rStar`, there exists `r ≠ rStar` (at one wavelength `2π / k` along `unitDir2D θ₀`)
where `asympImagingRadicand k (uniformCircleAngle 4 θ₀) r rStar = 0`. -/
theorem exists_alias_zero_asympImagingRadicand_four {k : ℝ} (hk : 0 < k) (θ₀ : ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    ∃ r : EuclideanSpace ℝ (Fin 2), r ≠ rStar ∧
      asympImagingRadicand k (uniformCircleAngle 4 θ₀) r rStar = 0 := by
  refine ⟨rStar + (2 * Real.pi / k) • unitDir2D θ₀, ?_,
    asympImagingRadicand_four_alias_eq_zero hk θ₀ rStar⟩
  intro heq
  have hsmul : (2 * Real.pi / k) • unitDir2D θ₀ = 0 := by simpa using congrArg (· - rStar) heq
  rcases smul_eq_zero.mp hsmul with hc | hu
  · exact (by positivity : 0 < 2 * Real.pi / k).ne' hc
  · exact unitDir2D_ne_zero θ₀ hu

end UniqueDetermination

/-! ### 3. Multiple-Anomaly Imaging Structure and Discrepancy Analysis -/

section MultipleAnomalyStructure

/-- Genuine orthogonal-projection radicand
`1 - ∑_{s=1}^S (J_0(k ‖rStar s - r‖)^2 + N⁻¹ Re(E(r, rStar s)))` governing multiple-anomaly
MUSIC when the steering vectors `asympSteeringVec k θ (rStar s)` are orthonormal. -/
noncomputable def multiAnomalyRadicand {N S : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (rStar : Fin S → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ∑ s : Fin S,
    (Real.besselJ 0 (k * ‖rStar s - r‖) ^ 2 + (N : ℝ)⁻¹ * (imagingResidualE k θ r (rStar s)).re)

/-- Definitional unfolding of `multiAnomalyRadicand`. -/
theorem multiAnomalyRadicand_def {N S : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (rStar : Fin S → EuclideanSpace ℝ (Fin 2)) :
    multiAnomalyRadicand k θ r rStar =
      1 - ∑ s : Fin S,
        (Real.besselJ 0 (k * ‖rStar s - r‖) ^ 2 +
          (N : ℝ)⁻¹ * (imagingResidualE k θ r (rStar s)).re) := by
  rfl

/-- For a single anomaly (`S = 1`), `multiAnomalyRadicand` reduces to `asympImagingRadicand`. -/
theorem multiAnomalyRadicand_fin_one {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (rStar : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    multiAnomalyRadicand k θ r rStar = asympImagingRadicand k θ r (rStar 0) := by
  rw [multiAnomalyRadicand_def, asympImagingRadicand_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  ring

/-- Summed radicand `∑_{s=1}^S (1 - J_0(k ‖rStar s - r‖)^2 - N⁻¹ Re(E(r, rStar s)))` inside
the absolute value of the displayed multi-anomaly imaging formula. -/
noncomputable def paperMultiAnomalySum {N S : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (rStar : Fin S → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ s : Fin S, asympImagingRadicand k θ r (rStar s)

/-- Definitional unfolding of `paperMultiAnomalySum`. -/
theorem paperMultiAnomalySum_def {N S : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (rStar : Fin S → EuclideanSpace ℝ (Fin 2)) :
    paperMultiAnomalySum k θ r rStar = ∑ s : Fin S, asympImagingRadicand k θ r (rStar s) := by
  rfl

/-- **Exact `(S - 1)` discrepancy** relating `paperMultiAnomalySum` and `multiAnomalyRadicand`:
`paperMultiAnomalySum k θ r rStar = (S - 1) + multiAnomalyRadicand k θ r rStar`. -/
theorem paperMultiAnomalySum_eq {N S : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (rStar : Fin S → EuclideanSpace ℝ (Fin 2)) :
    paperMultiAnomalySum k θ r rStar = ((S : ℝ) - 1) + multiAnomalyRadicand k θ r rStar := by
  rw [paperMultiAnomalySum_def, multiAnomalyRadicand_def]
  simp_rw [asympImagingRadicand_def, sub_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- **Repaired multiple-anomaly structure theorem**: for `1 ≤ N` and an orthonormal tuple of
asymptotic steering vectors `s ↦ asympSteeringVec k θ (rStar s)`:
1. `‖noiseProj (fun s ↦ asympSteeringVec k θ (rStar s)) (asympSteeringVec k θ r)‖² =
   multiAnomalyRadicand k θ r rStar`;
2. `0 ≤ multiAnomalyRadicand k θ r rStar ≤ 1`;
3. `multiAnomalyRadicand k θ (rStar s) rStar = 0` at every anomaly location `rStar s`. -/
theorem norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq {N S : ℕ} (hN : 1 ≤ N)
    (k : ℝ) (θ : Fin N → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    {rStar : Fin S → EuclideanSpace ℝ (Fin 2)}
    (hOrtho : Orthonormal ℂ (fun s : Fin S ↦ asympSteeringVec k θ (rStar s))) :
    ‖noiseProj (fun s : Fin S ↦ asympSteeringVec k θ (rStar s))
        (asympSteeringVec k θ r)‖ ^ 2 = multiAnomalyRadicand k θ r rStar ∧
      (0 ≤ multiAnomalyRadicand k θ r rStar ∧ multiAnomalyRadicand k θ r rStar ≤ 1) ∧
      (∀ s : Fin S, multiAnomalyRadicand k θ (rStar s) rStar = 0) := by
  have hformula : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖noiseProj (fun s : Fin S ↦ asympSteeringVec k θ (rStar s))
          (asympSteeringVec k θ x)‖ ^ 2 = multiAnomalyRadicand k θ x rStar := fun x ↦ by
    rw [norm_sq_noiseProj hOrtho, norm_asympSteeringVec hN, one_pow, multiAnomalyRadicand_def]
    simp_rw [norm_sq_inner_asympSteeringVec_eq hN]
  have hmain := hformula r
  refine ⟨hmain, ⟨hmain ▸ sq_nonneg _, ?_⟩, fun s ↦ ?_⟩
  · have hcontr := (norm_noiseProj_le hOrtho (asympSteeringVec k θ r)).trans_eq
      (norm_asympSteeringVec hN k θ r)
    nlinarith [norm_nonneg (noiseProj (fun s : Fin S ↦ asympSteeringVec k θ (rStar s))
      (asympSteeringVec k θ r))]
  · rw [← hformula (rStar s), noiseProj_apply_self hOrtho s, norm_zero, zero_pow two_ne_zero]

/-- **Approximate-orthogonality perturbation bound**: for `1 ≤ N`, if `U : Fin S → ℂ^N` is
orthonormal and approximates `s ↦ asympSteeringVec k θ (rStar s)` within `ε`, then
`|‖noiseProj U (asympSteeringVec k θ r)‖² - multiAnomalyRadicand k θ r rStar| ≤ 2 * S * ε`. -/
theorem abs_norm_sq_noiseProj_sub_multiAnomalyRadicand_le {N S : ℕ} (hN : 1 ≤ N)
    (k : ℝ) (θ : Fin N → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    (rStar : Fin S → EuclideanSpace ℝ (Fin 2))
    {U : Fin S → EuclideanSpace ℂ (Fin N)} (hU : Orthonormal ℂ U)
    {ε : ℝ} (happrox : ∀ s : Fin S, ‖U s - asympSteeringVec k θ (rStar s)‖ ≤ ε) :
    |‖noiseProj U (asympSteeringVec k θ r)‖ ^ 2 - multiAnomalyRadicand k θ r rStar| ≤
      2 * (S : ℝ) * ε := by
  let v := asympSteeringVec k θ r
  let u : Fin S → EuclideanSpace ℂ (Fin N) := fun s ↦ asympSteeringVec k θ (rStar s)
  have hv_norm : ‖v‖ = 1 := norm_asympSteeringVec hN k θ r
  have hproj : ‖noiseProj U v‖ ^ 2 = 1 - ∑ s : Fin S, ‖⟪U s, v⟫_ℂ‖ ^ 2 := by
    rw [norm_sq_noiseProj hU v, hv_norm, one_pow]
  have hrad : multiAnomalyRadicand k θ r rStar = 1 - ∑ s : Fin S, ‖⟪u s, v⟫_ℂ‖ ^ 2 := by
    rw [multiAnomalyRadicand_def]
    simp_rw [← norm_sq_inner_asympSteeringVec_eq hN]
    rfl
  have hdiff :
      ‖noiseProj U v‖ ^ 2 - multiAnomalyRadicand k θ r rStar =
        ∑ s : Fin S, (‖⟪u s, v⟫_ℂ‖ ^ 2 - ‖⟪U s, v⟫_ℂ‖ ^ 2) := by
    rw [hproj, hrad, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  have hterm : ∀ s : Fin S, |‖⟪u s, v⟫_ℂ‖ ^ 2 - ‖⟪U s, v⟫_ℂ‖ ^ 2| ≤ 2 * ε := fun s ↦ by
    have ha_le : ‖⟪u s, v⟫_ℂ‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans_eq (by rw [norm_asympSteeringVec hN, hv_norm, mul_one])
    have hb_le : ‖⟪U s, v⟫_ℂ‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans_eq (by rw [hU.norm_eq_one s, hv_norm, mul_one])
    have hdiff_le : |‖⟪u s, v⟫_ℂ‖ - ‖⟪U s, v⟫_ℂ‖| ≤ ε := by
      calc |‖⟪u s, v⟫_ℂ‖ - ‖⟪U s, v⟫_ℂ‖|
          ≤ ‖⟪u s, v⟫_ℂ - ⟪U s, v⟫_ℂ‖ := abs_norm_sub_norm_le _ _
        _ = ‖⟪u s - U s, v⟫_ℂ‖ := by rw [inner_sub_left]
        _ ≤ ‖u s - U s‖ * ‖v‖ := norm_inner_le_norm _ _
        _ = ‖U s - u s‖ := by rw [hv_norm, mul_one, norm_sub_rev]
        _ ≤ ε := happrox s
    rw [show ‖⟪u s, v⟫_ℂ‖ ^ 2 - ‖⟪U s, v⟫_ℂ‖ ^ 2 =
        (‖⟪u s, v⟫_ℂ‖ + ‖⟪U s, v⟫_ℂ‖) * (‖⟪u s, v⟫_ℂ‖ - ‖⟪U s, v⟫_ℂ‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (‖⟪u s, v⟫_ℂ‖ + ‖⟪U s, v⟫_ℂ‖) * |‖⟪u s, v⟫_ℂ‖ - ‖⟪U s, v⟫_ℂ‖|
        ≤ 2 * |‖⟪u s, v⟫_ℂ‖ - ‖⟪U s, v⟫_ℂ‖| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hdiff_le zero_le_two
  rw [hdiff]
  calc |∑ s : Fin S, (‖⟪u s, v⟫_ℂ‖ ^ 2 - ‖⟪U s, v⟫_ℂ‖ ^ 2)|
      ≤ ∑ s : Fin S, |‖⟪u s, v⟫_ℂ‖ ^ 2 - ‖⟪U s, v⟫_ℂ‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin S, (2 * ε) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = 2 * (S : ℝ) * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Explicit two-vector Gram–Schmidt orthonormalization
`(u₀, (u₁ - ⟪u₀, u₁⟫ u₀) / √(1 - ‖⟪u₀, u₁⟫‖²))` in `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def gramSchmidtPair {N : ℕ} (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    Fin 2 → EuclideanSpace ℂ (Fin N) :=
  let c : ℂ := ⟪u₀, u₁⟫_ℂ
  let t : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  ![u₀, ((t : ℂ)⁻¹) • (u₁ - c • u₀)]

/-- Definitional unfolding of `gramSchmidtPair`. -/
theorem gramSchmidtPair_def {N : ℕ} (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    gramSchmidtPair u₀ u₁ =
      let c : ℂ := ⟪u₀, u₁⟫_ℂ
      let t : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
      ![u₀, ((t : ℂ)⁻¹) • (u₁ - c • u₀)] := by
  rfl

@[simp, grind =]
theorem gramSchmidtPair_zero {N : ℕ} (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    gramSchmidtPair u₀ u₁ 0 = u₀ := by
  rfl

@[simp, grind =]
theorem gramSchmidtPair_one {N : ℕ} (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    gramSchmidtPair u₀ u₁ 1 =
      ((Real.sqrt (1 - ‖⟪u₀, u₁⟫_ℂ‖ ^ 2) : ℂ)⁻¹) • (u₁ - ⟪u₀, u₁⟫_ℂ • u₀) := by
  rfl

/-- For unit vectors `u₀, u₁` with `‖⟪u₀, u₁⟫_ℂ‖ < 1`, `gramSchmidtPair u₀ u₁` is orthonormal. -/
theorem orthonormal_gramSchmidtPair {N : ℕ} {u₀ u₁ : EuclideanSpace ℂ (Fin N)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hc : ‖⟪u₀, u₁⟫_ℂ‖ < 1) :
    Orthonormal ℂ (gramSchmidtPair u₀ u₁) := by
  set c := ⟪u₀, u₁⟫_ℂ
  set t := Real.sqrt (1 - ‖c‖ ^ 2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg c])
  have ht_sq : t ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg c])
  have horth_raw : ⟪u₀, u₁ - c • u₀⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀]; simp [c]
  have horth_c : ⟪c • u₀, u₁ - c • u₀⟫_ℂ = 0 := by rw [inner_smul_left, horth_raw, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • u₀) (u₁ - c • u₀) horth_c
  rw [← sq, ← sq, ← sq, add_sub_cancel, hu₁, norm_smul, hu₀, mul_one, one_pow] at hpyth
  have hnorm_raw : ‖u₁ - c • u₀‖ = t :=
    (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp (by linarith)
  have hnorm1 : ‖gramSchmidtPair u₀ u₁ 1‖ = 1 := by
    rw [gramSchmidtPair_one, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (congrArg (t⁻¹ * ·) hnorm_raw).trans (inv_mul_cancel₀ ht_pos.ne')
  have hinner01 : ⟪gramSchmidtPair u₀ u₁ 0, gramSchmidtPair u₀ u₁ 1⟫_ℂ = 0 := by
    rw [gramSchmidtPair_zero, gramSchmidtPair_one, inner_smul_right]
    change (t : ℂ)⁻¹ * ⟪u₀, u₁ - c • u₀⟫_ℂ = 0
    rw [horth_raw, mul_zero]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [inner_self_eq_norm_sq_to_K, hu₀]
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]; exact hinner01
  · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte]
    rw [← inner_conj_symm, hinner01, map_zero]
  · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte]
    change ⟪gramSchmidtPair u₀ u₁ 1, gramSchmidtPair u₀ u₁ 1⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hnorm1]
    simp

/-- The noise projection of `gramSchmidtPair u₀ u₁` annihilates `u₀`. -/
@[simp]
theorem noiseProj_gramSchmidtPair_left {N : ℕ} {u₀ u₁ : EuclideanSpace ℂ (Fin N)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hc : ‖⟪u₀, u₁⟫_ℂ‖ < 1) :
    noiseProj (gramSchmidtPair u₀ u₁) u₀ = 0 := by
  simpa using noiseProj_apply_self (orthonormal_gramSchmidtPair hu₀ hu₁ hc) 0

/-- The noise projection of `gramSchmidtPair u₀ u₁` annihilates `u₁`. -/
@[simp]
theorem noiseProj_gramSchmidtPair_right {N : ℕ} {u₀ u₁ : EuclideanSpace ℂ (Fin N)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hc : ‖⟪u₀, u₁⟫_ℂ‖ < 1) :
    noiseProj (gramSchmidtPair u₀ u₁) u₁ = 0 := by
  set U := gramSchmidtPair u₀ u₁
  rw [noiseProj_eq_zero_iff_mem_span (orthonormal_gramSchmidtPair hu₀ hu₁ hc)]
  set c := ⟪u₀, u₁⟫_ℂ
  set t := Real.sqrt (1 - ‖c‖ ^ 2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg c])
  have hu1_eq : u₁ = c • U 0 + (t : ℂ) • U 1 := by
    change u₁ = c • u₀ + (t : ℂ) • ((t : ℂ)⁻¹ • (u₁ - c • u₀))
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      one_smul, add_sub_cancel]
  have hmem : u₁ ∈ Submodule.span ℂ (Set.range U) := by
    conv_rhs => rw [hu1_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact hmem

/-- Perturbation bound for two-vector Gram–Schmidt orthonormalization: whenever `‖u₀‖ = 1`,
`‖u₁‖ = 1`, and `‖⟪u₀, u₁⟫_ℂ‖ ≤ δ < 1`, both `U 0` and `U 1` satisfy
`‖U s - ![u₀, u₁] s‖ ≤ 2 * δ`. -/
theorem norm_gramSchmidtPair_sub_le {N : ℕ} {u₀ u₁ : EuclideanSpace ℂ (Fin N)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) {δ : ℝ} (hc : ‖⟪u₀, u₁⟫_ℂ‖ ≤ δ) (hδ : δ < 1)
    (s : Fin 2) :
    ‖gramSchmidtPair u₀ u₁ s - ![u₀, u₁] s‖ ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hc
  set c := ⟪u₀, u₁⟫_ℂ
  set t := Real.sqrt (1 - ‖c‖ ^ 2)
  have hU := orthonormal_gramSchmidtPair hu₀ hu₁ (hc.trans_lt hδ)
  fin_cases s
  · simp [gramSchmidtPair_zero]; linarith
  · have ht_pos : 0 < t := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg c])
    have ht_sq : t ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg c])
    have hu1_eq : u₁ = c • gramSchmidtPair u₀ u₁ 0 + (t : ℂ) • gramSchmidtPair u₀ u₁ 1 := by
      change u₁ = c • u₀ + (t : ℂ) • ((t : ℂ)⁻¹ • (u₁ - c • u₀))
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        one_smul, add_sub_cancel]
    have hdiff : gramSchmidtPair u₀ u₁ 1 - u₁ =
        (-c) • gramSchmidtPair u₀ u₁ 0 + ((1 - t : ℝ) : ℂ) • gramSchmidtPair u₀ u₁ 1 := by
      calc gramSchmidtPair u₀ u₁ 1 - u₁
          = gramSchmidtPair u₀ u₁ 1 -
              (c • gramSchmidtPair u₀ u₁ 0 + (t : ℂ) • gramSchmidtPair u₀ u₁ 1) := by
            conv_lhs => rhs; rw [hu1_eq]
        _ = (-c) • gramSchmidtPair u₀ u₁ 0 + ((1 - t : ℝ) : ℂ) • gramSchmidtPair u₀ u₁ 1 := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, neg_smul]; abel
    have horth : ⟪(-c) • gramSchmidtPair u₀ u₁ 0,
        ((1 - t : ℝ) : ℂ) • gramSchmidtPair u₀ u₁ 1⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hU.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← sq, ← sq, ← sq, ← hdiff, norm_smul, norm_smul, hU.norm_eq_one 0, hU.norm_eq_one 1,
      mul_one, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hpyth
    have hnorm_sq : ‖gramSchmidtPair u₀ u₁ 1 - u₁‖ ^ 2 = 2 * (1 - t) := by
      linear_combination hpyth + ht_sq
    have hbound_sq : ‖gramSchmidtPair u₀ u₁ 1 - u₁‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [hnorm_sq]
      have h1t : 1 - t ≤ ‖c‖ ^ 2 := by nlinarith [ht_sq]
      have hc_sq : ‖c‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hbound_sq

/-- Quantitative two-anomaly synthesis: using `U := gramSchmidtPair (u₀) (u₁)` on
`rStar : Fin 2 → ℝ²` with `‖⟪u₀, u₁⟫_ℂ‖ ≤ δ < 1`, `noiseProj U` vanishes at both `rStar 0` and
`rStar 1` and approximates `multiAnomalyRadicand k θ r rStar` within `8 * δ`. -/
theorem abs_norm_sq_noiseProj_gramSchmidtPair_sub_multiAnomalyRadicand_le {N : ℕ} (hN : 1 ≤ N)
    (k : ℝ) (θ : Fin N → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    (rStar : Fin 2 → EuclideanSpace ℝ (Fin 2)) {δ : ℝ}
    (hc : ‖⟪asympSteeringVec k θ (rStar 0), asympSteeringVec k θ (rStar 1)⟫_ℂ‖ ≤ δ)
    (hδ : δ < 1) :
    let U := gramSchmidtPair (asympSteeringVec k θ (rStar 0)) (asympSteeringVec k θ (rStar 1))
    (∀ s : Fin 2, noiseProj U (asympSteeringVec k θ (rStar s)) = 0) ∧
      |‖noiseProj U (asympSteeringVec k θ r)‖ ^ 2 - multiAnomalyRadicand k θ r rStar| ≤
        8 * δ := by
  intro U
  have hu₀ := norm_asympSteeringVec hN k θ (rStar 0)
  have hu₁ := norm_asympSteeringVec hN k θ (rStar 1)
  have hclt := hc.trans_lt hδ
  have hU := orthonormal_gramSchmidtPair hu₀ hu₁ hclt
  refine ⟨fun s ↦ ?_, ?_⟩
  · fin_cases s
    · exact noiseProj_gramSchmidtPair_left hu₀ hu₁ hclt
    · exact noiseProj_gramSchmidtPair_right hu₀ hu₁ hclt
  · have happrox : ∀ s : Fin 2, ‖U s - asympSteeringVec k θ (rStar s)‖ ≤ 2 * δ := fun s ↦ by
      fin_cases s
      · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using
          norm_gramSchmidtPair_sub_le hu₀ hu₁ hc hδ 0
      · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using
          norm_gramSchmidtPair_sub_le hu₀ hu₁ hc hδ 1
    exact (abs_norm_sq_noiseProj_sub_multiAnomalyRadicand_le hN k θ r rStar hU happrox).trans_eq
      (by ring)

/-- **Strict positivity of `paperMultiAnomalySum` at a true anomaly**: for `S = 2` anomalies,
`paperMultiAnomalySum k θ (rStar 0) rStar` equals `asympImagingRadicand k θ (rStar 0) (rStar 1)`
and is strictly positive at `r = rStar 0` whenever
`0 < asympImagingRadicand k θ (rStar 0) (rStar 1)`. -/
theorem paperMultiAnomalySum_pos_at_anomaly_of_two {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < asympImagingRadicand k θ (rStar 0) (rStar 1)) :
    paperMultiAnomalySum k θ (rStar 0) rStar = asympImagingRadicand k θ (rStar 0) (rStar 1) ∧
      0 < paperMultiAnomalySum k θ (rStar 0) rStar := by
  have heq : paperMultiAnomalySum k θ (rStar 0) rStar =
      asympImagingRadicand k θ (rStar 0) (rStar 1) := by
    rw [paperMultiAnomalySum_def, Fin.sum_univ_two, asympImagingRadicand_self, zero_add]
  exact ⟨heq, heq ▸ hpos⟩

/-- For any `8 ∣ N` uniform circular array (`1 ≤ N`, `0 < k`) and distinct `rStar 0 ≠ rStar 1`,
`paperMultiAnomalySum` is strictly positive at both anomaly locations `rStar 0` and `rStar 1`. -/
theorem paperMultiAnomalySum_pos_at_anomaly_of_eight_dvd {N : ℕ} (hN : 1 ≤ N) (h8 : 8 ∣ N)
    {k : ℝ} (hk : 0 < k) (θ₀ : ℝ) {rStar : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hne : rStar 0 ≠ rStar 1) (s : Fin 2) :
    0 < paperMultiAnomalySum k (uniformCircleAngle N θ₀) (rStar s) rStar := by
  have hpos_of_ne : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
      0 < asympImagingRadicand k (uniformCircleAngle N θ₀) a b := fun a b hab ↦
    lt_of_le_of_ne (asympImagingRadicand_nonneg hN k (uniformCircleAngle N θ₀) a b) fun h0 ↦
      hab ((asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd
        hN h8 hk θ₀ a b).mp h0.symm)
  rw [paperMultiAnomalySum_def, Fin.sum_univ_two]
  rcases s with ⟨_ | _ | _, hs⟩
  · change 0 < asympImagingRadicand k (uniformCircleAngle N θ₀) (rStar 0) (rStar 0) +
      asympImagingRadicand k (uniformCircleAngle N θ₀) (rStar 0) (rStar 1)
    rw [asympImagingRadicand_self, zero_add]
    exact hpos_of_ne (rStar 0) (rStar 1) hne
  · change 0 < asympImagingRadicand k (uniformCircleAngle N θ₀) (rStar 1) (rStar 0) +
      asympImagingRadicand k (uniformCircleAngle N θ₀) (rStar 1) (rStar 1)
    rw [asympImagingRadicand_self, add_zero]
    exact hpos_of_ne (rStar 1) (rStar 0) hne.symm
  · omega

/-- When two anomaly steering vectors are orthonormal, `multiAnomalyRadicand` vanishes at both
true anomaly locations while `paperMultiAnomalySum` equals `1`. -/
theorem paperMultiAnomalySum_eq_one_at_anomaly_of_orthonormal {N : ℕ} (hN : 1 ≤ N)
    (k : ℝ) (θ : Fin N → ℝ) {rStar : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hOrtho : Orthonormal ℂ (fun s : Fin 2 ↦ asympSteeringVec k θ (rStar s))) (s : Fin 2) :
    multiAnomalyRadicand k θ (rStar s) rStar = 0 ∧
      paperMultiAnomalySum k θ (rStar s) rStar = 1 := by
  have hm := (norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq hN k θ (rStar s) hOrtho).2.2 s
  exact ⟨hm, by rw [paperMultiAnomalySum_eq, hm]; norm_num⟩

/-- Concrete nondegenerate `N = 2`, `S = 2` witness satisfying exact steering-vector
orthonormality, where `multiAnomalyRadicand` vanishes at both anomaly locations while
`paperMultiAnomalySum` equals `1`. -/
theorem exists_orthonormal_two_anomaly_paperMultiAnomalySum_eq_one :
    ∃ (θ : Fin 2 → ℝ) (rStar : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      rStar 0 ≠ rStar 1 ∧
      Orthonormal ℂ (fun s : Fin 2 ↦ asympSteeringVec 1 θ (rStar s)) ∧
      ∀ s : Fin 2,
        multiAnomalyRadicand 1 θ (rStar s) rStar = 0 ∧
        paperMultiAnomalySum 1 θ (rStar s) rStar = 1 := by
  let θ : Fin 2 → ℝ := ![0, Real.pi / 2]
  let rStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 Real.pi]
  have hne : rStar 0 ≠ rStar 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [rStar] at h0
    exact Real.pi_ne_zero h0.symm
  have hinner01 :
      ⟪asympSteeringVec 1 θ (rStar 0), asympSteeringVec 1 θ (rStar 1)⟫_ℂ = 0 := by
    rw [inner_asympSteeringVec_eq, Fin.sum_univ_two]
    have h0 : 1 * ⟪unitDir2D (θ 0), rStar 0 - rStar 1⟫_ℝ = -Real.pi := by
      rw [one_mul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [θ, rStar, EuclideanSpace.single]
    have h1 : 1 * ⟪unitDir2D (θ 1), rStar 0 - rStar 1⟫_ℝ = 0 := by
      rw [one_mul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [θ, rStar, EuclideanSpace.single, Real.cos_pi_div_two]
    rw [h0, h1, show Complex.I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * Complex.I) by push_cast; ring]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  have hOrtho : Orthonormal ℂ (fun s : Fin 2 ↦ asympSteeringVec 1 θ (rStar s)) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, norm_asympSteeringVec (by norm_num : 1 ≤ 2)]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]; exact hinner01
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte]
      rw [← inner_conj_symm, hinner01, map_zero]
    · simp [inner_self_eq_norm_sq_to_K, norm_asympSteeringVec (by norm_num : 1 ≤ 2)]
  exact ⟨θ, rStar, hne, hOrtho, fun s ↦
    paperMultiAnomalySum_eq_one_at_anomaly_of_orthonormal (by norm_num) 1 θ hOrtho s⟩

end MultipleAnomalyStructure

end Papers.arxiv_2411_07460
