module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19727.FramePotential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multivariate Gaussian Integrals and Direct Lattice Local Limit Theorem

Self-contained Fourier-analytic machinery supporting Section 2.3 (`sec:clt`) of
*Expressiveness of Commutative Quantum Circuits: A Probabilistic Approach* (`arXiv:2404.19727`),
proved unconditionally under standard Lean axioms:

- Spectral quadratic-form bounds for real positive-definite matrices (`exists_quadForm_bounds`).
- Exact multivariate Gaussian integral (`integral_exp_neg_half_quadForm`).
- Direct Fourier-analytic Local Limit Theorem (`lattice_llt_error_bound`) with `O(t^{-(N/2 + 1)})`
  error bound for finitely supported symmetric random walks on `ℤ^N` generating `ℤ^N` with
  `p(0) > 0`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Elementary Analytic Inequalities -/

private lemma cos_ge_one_sub_sq_div_two (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
    intro x hx
    let f : ℝ → ℝ := fun y ↦ Real.cos y - (1 - y ^ 2 / 2)
    have hderiv : ∀ y, HasDerivAt f (y - Real.sin y) y := fun y ↦ by
      have h1 : HasDerivAt (fun z ↦ Real.cos z) (-Real.sin y) y := Real.hasDerivAt_cos y
      have h2 : HasDerivAt (fun z ↦ 1 - z ^ 2 / 2) (-y) y := by
        have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1
          ring
        convert (hasDerivAt_const y (1 : ℝ)).fun_sub hp using 1
        ring
      convert h1.fun_sub h2 using 1
      ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      rw [(hderiv y).deriv]
      have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
      linarith [Real.sin_le hy0]
    have h0 : f 0 ≤ f x := hmono le_rfl hx hx
    simpa [f] using h0
  rcases le_total 0 u with hu | hu
  · linarith [hnonneg u hu]
  · have h := hnonneg (-u) (by linarith)
    rw [Real.cos_neg, neg_sq] at h
    linarith

private lemma cos_le_one_sub_sq_div_two_add_pow_four (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
    intro x hx
    let g' : ℝ → ℝ := fun y ↦ Real.sin y - y + y ^ 3 / 6
    have hg'_deriv : ∀ y, HasDerivAt g' (Real.cos y - (1 - y ^ 2 / 2)) y := fun y ↦ by
      have h1 : HasDerivAt (fun z ↦ Real.sin z) (Real.cos y) y := Real.hasDerivAt_sin y
      have h2 : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
      have h3 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 6) (y ^ 2 / 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 6 using 1
        ring
      convert (h1.fun_sub h2).fun_add h3 using 1
      ring
    have hg'_nonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ g' y := by
      intro y hy
      have hmono : MonotoneOn g' (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun z _ ↦ (hg'_deriv z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hg'_deriv z).differentiableAt.differentiableWithinAt) fun z _ ↦ by
            rw [(hg'_deriv z).deriv]
            linarith [cos_ge_one_sub_sq_div_two z]
      simpa [g'] using hmono le_rfl hy hy
    let g : ℝ → ℝ := fun y ↦ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y
    have hg_deriv : ∀ y, HasDerivAt g (g' y) y := fun y ↦ by
      have h1 : HasDerivAt (fun z ↦ 1 - z ^ 2 / 2 + z ^ 4 / 24) (-y + y ^ 3 / 6) y := by
        have ha : HasDerivAt (fun z ↦ 1 - z ^ 2 / 2) (-y) y := by
          have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
            convert (hasDerivAt_pow 2 y).div_const 2 using 1
            ring
          convert (hasDerivAt_const y (1 : ℝ)).fun_sub hp using 1
          ring
        have hb : HasDerivAt (fun z ↦ z ^ 4 / 24) (y ^ 3 / 6) y := by
          convert (hasDerivAt_pow 4 y).div_const 24 using 1
          ring
        exact ha.fun_add hb
      convert h1.fun_sub (Real.hasDerivAt_cos y) using 1
      simp only [g']
      ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ ↦ (hg_deriv z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hg_deriv z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
          rw [(hg_deriv z).deriv]
          exact hg'_nonneg z (le_of_lt (by simpa using hz))
    simpa [g] using hmono le_rfl hx hx
  rcases le_total 0 u with hu | hu
  · linarith [hnonneg u hu]
  · have h := hnonneg (-u) (by linarith)
    rw [Real.cos_neg, neg_sq] at h
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    rw [h4] at h
    linarith

private lemma log_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 ≤ Real.log (1 - u) := by
  let h : ℝ → ℝ := fun y ↦ Real.log (1 - y) + y + y ^ 2
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt h ((y * (1 - 2 * y)) / (1 - y)) y := by
    intro y hy
    have hpos : 0 < 1 - y := by linarith [hy.2]
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y) using 1
      ring
    have hlog : HasDerivAt (fun z ↦ Real.log (1 - z)) (-1 / (1 - y)) y :=
      h1.log hpos.ne'
    have h2 : HasDerivAt (fun z : ℝ ↦ z + z ^ 2) (1 + 2 * y) y := by
      convert (hasDerivAt_id' y).fun_add (hasDerivAt_pow 2 y) using 1
      ring
    have hsum : HasDerivAt (fun z ↦ Real.log (1 - z) + (z + z ^ 2))
        (-1 / (1 - y) + (1 + 2 * y)) y := hlog.fun_add h2
    have heq : (fun z ↦ Real.log (1 - z) + (z + z ^ 2)) = h := by
      funext z; simp [h]; ring
    rw [heq] at hsum
    convert hsum using 1
    field_simp [hpos.ne']
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hy
    rw [(hderiv y hy').deriv]
    have hpos : 0 < 1 - y := by linarith [hy'.2]
    have hnum : 0 ≤ y * (1 - 2 * y) := mul_nonneg hy'.1 (by linarith [hy'.2])
    exact div_nonneg hnum hpos.le
  have h0 : h 0 ≤ h u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [h, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  linarith

private lemma abs_exp_sub_one_le (r : ℝ) : |Real.exp r - 1| ≤ |r| * Real.exp |r| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs_of_nonneg (by linarith [Real.add_one_le_exp r])]
    have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
    have h2 : (1 - r) * Real.exp r ≤ 1 := by
      calc
        (1 - r) * Real.exp r ≤ Real.exp (-r) * Real.exp r :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos r).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  · rw [abs_of_nonpos hr]
    have hle : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr
    rw [abs_of_nonpos (by linarith : Real.exp r - 1 ≤ 0)]
    have h1 : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have h2 : -r ≤ (-r) * Real.exp (-r) := by
      have hexp : 1 ≤ Real.exp (-r) := Real.one_le_exp (by linarith)
      nlinarith
    linarith

private lemma exp_neg_mul_le_rpow_neg {α : ℝ} (hα : 0 < α) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → Real.exp (-α * (t : ℝ)) ≤ C * (t : ℝ) ^ (-p) := by
  let m : ℕ := Nat.ceil p
  have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  refine ⟨((Nat.factorial m : ℝ) / α ^ m) + 1, by positivity, fun t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have hpow : (α * (t : ℝ)) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (α * (t : ℝ)) :=
    Real.pow_div_factorial_le_exp (α * (t : ℝ)) (by positivity) m
  have hexp : Real.exp (-α * (t : ℝ)) ≤ (Nat.factorial m : ℝ) / (α * (t : ℝ)) ^ m := by
    rw [show -α * (t : ℝ) = -(α * (t : ℝ)) by ring, Real.exp_neg]
    have hpos_lhs : 0 < (α * (t : ℝ)) ^ m / (Nat.factorial m : ℝ) := by positivity
    calc
      (Real.exp (α * (t : ℝ)))⁻¹ ≤ ((α * (t : ℝ)) ^ m / (Nat.factorial m : ℝ))⁻¹ :=
        inv_anti₀ hpos_lhs hpow
      _ = (Nat.factorial m : ℝ) / (α * (t : ℝ)) ^ m := by rw [inv_div]
  have htm : (t : ℝ) ^ (-(m : ℝ)) ≤ (t : ℝ) ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hcast : ((t : ℝ) ^ m)⁻¹ = (t : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg htpos.le, Real.rpow_natCast]
  calc
    Real.exp (-α * (t : ℝ)) ≤ (Nat.factorial m : ℝ) / (α * (t : ℝ)) ^ m := hexp
    _ = ((Nat.factorial m : ℝ) / α ^ m) * ((t : ℝ) ^ m)⁻¹ := by
      rw [mul_pow]; field_simp
    _ = ((Nat.factorial m : ℝ) / α ^ m) * (t : ℝ) ^ (-(m : ℝ)) := by rw [hcast]
    _ ≤ ((Nat.factorial m : ℝ) / α ^ m) * (t : ℝ) ^ (-p) := by
      gcongr
    _ ≤ (((Nat.factorial m : ℝ) / α ^ m) + 1) * (t : ℝ) ^ (-p) := by
      gcongr; linarith

/-! ### 2. Multivariate Gaussian Integral and Moment Integrals -/

private lemma quadForm_eq_inner_toEuclideanLin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    dotProduct x (A.mulVec x) =
      inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin A (WithLp.toLp 2 x)) := by
  simp only [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.re_to_real, dotProduct,
    Matrix.toLpLin_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Spectral lower and upper quadratic-form bounds for a real positive-definite matrix `Smat`. -/
theorem exists_quadForm_bounds {N : ℕ} {Smat : Matrix (Fin N) (Fin N) ℝ} (hS : Smat.PosDef) :
    ∃ lmin lmax : ℝ, 0 < lmin ∧ 0 < lmax ∧
      ∀ x : Fin N → ℝ,
        lmin * (∑ i : Fin N, x i ^ 2) ≤ dotProduct x (Smat.mulVec x) ∧
        dotProduct x (Smat.mulVec x) ≤ lmax * (∑ i : Fin N, x i ^ 2) := by
  have hH := hS.isHermitian
  by_cases hN : N = 0
  · subst hN
    exact ⟨1, 1, one_pos, one_pos, fun x ↦ by simp [dotProduct]⟩
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    let lmin : ℝ := Finset.univ.inf' hne hH.eigenvalues
    let lmax : ℝ := Finset.univ.sup' hne hH.eigenvalues
    have hmin_pos : 0 < lmin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hS.eigenvalues_pos i
    have hmax_pos : 0 < lmax :=
      lt_of_lt_of_le (hS.eigenvalues_pos ⟨0, Nat.pos_of_ne_zero hN⟩)
        (Finset.le_sup' hH.eigenvalues (Finset.mem_univ _))
    refine ⟨lmin, lmax, hmin_pos, hmax_pos, fun x ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
    let c : Fin N → ℝ := fun j ↦ (hH.eigenvectorBasis.repr v).ofLp j
    have hv_eq : v = ∑ j : Fin N, c j • hH.eigenvectorBasis j := by
      simpa [c] using (hH.eigenvectorBasis.sum_repr v).symm
    have hquad : dotProduct x (Smat.mulVec x) = ∑ j : Fin N, hH.eigenvalues j * c j ^ 2 := by
      rw [quadForm_eq_inner_toEuclideanLin]
      change inner ℝ v (Matrix.toEuclideanLin Smat v) = _
      conv_lhs => rw [hv_eq]
      rw [hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
      simp [Real.norm_eq_abs, sq_abs]
    have hsum_sq : ∑ i : Fin N, x i ^ 2 = ∑ j : Fin N, c j ^ 2 := by
      have h1 : ‖v‖ ^ 2 = ∑ i : Fin N, x i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, Real.norm_eq_abs, sq_abs]
      have h2 : ‖hH.eigenvectorBasis.repr v‖ ^ 2 = ∑ j : Fin N, c j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [c, Real.norm_eq_abs, sq_abs]
      rw [← h1, ← h2, hH.eigenvectorBasis.repr.norm_map]
    rw [hquad, hsum_sq, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ j)) (sq_nonneg _)

/-- Exact multivariate Gaussian integral for any real positive-definite matrix `Smat`:
`∫ x : Fin N → ℝ, exp (-(t / 2) * xᵀ Smat x) = (2π / t)^(N / 2) / √(det Smat)`. -/
theorem integral_exp_neg_half_quadForm {N : ℕ} {Smat : Matrix (Fin N) (Fin N) ℝ} (hS : Smat.PosDef)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : Fin N → ℝ, Real.exp (-(t / 2) * dotProduct x (Smat.mulVec x)) =
      (2 * Real.pi / t) ^ ((N : ℝ) / 2) / Real.sqrt Smat.det := by
  have hH := hS.isHermitian
  let e1 : (Fin N → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin N) := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  let e2 : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis.repr
  let e3 : EuclideanSpace ℝ (Fin N) ≃ᵐ (Fin N → ℝ) := e1.symm
  have hmp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin N)
  have hmp2 : MeasurePreserving e2 volume volume := e2.measurePreserving
  have hmp3 : MeasurePreserving e3 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)
  let φ : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := (e1.trans e2.toHomeomorph.toMeasurableEquiv).trans e3
  have hmp : MeasurePreserving φ volume volume := (hmp3.comp hmp2).comp hmp1
  have hquad_comp : ∀ y : Fin N → ℝ,
      dotProduct (φ.symm y) (Smat.mulVec (φ.symm y)) =
        ∑ j : Fin N, hH.eigenvalues j * (y j) ^ 2 := by
    intro y
    rw [quadForm_eq_inner_toEuclideanLin]
    have hveq : WithLp.toLp 2 (φ.symm y) = ∑ j : Fin N, y j • hH.eigenvectorBasis j := by
      have h1 : WithLp.toLp 2 (φ.symm y) = e2.symm (WithLp.toLp 2 y) := rfl
      rw [h1]
      exact (hH.eigenvectorBasis.sum_repr_symm (WithLp.toLp 2 y)).symm
    rw [hveq, hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    simp [Real.norm_eq_abs, sq_abs]
  have hchange :
      ∫ x : Fin N → ℝ, Real.exp (-(t / 2) * dotProduct x (Smat.mulVec x)) =
      ∫ y : Fin N → ℝ, Real.exp (-(t / 2) * dotProduct (φ.symm y) (Smat.mulVec (φ.symm y))) := by
    exact (hmp.symm.integral_comp'
      (fun x : Fin N → ℝ ↦ Real.exp (-(t / 2) * dotProduct x (Smat.mulVec x)))).symm
  rw [hchange]
  simp_rw [hquad_comp]
  have hprod : ∀ y : Fin N → ℝ,
      Real.exp (-(t / 2) * ∑ j : Fin N, hH.eigenvalues j * y j ^ 2) =
        ∏ j : Fin N, Real.exp (-(t * hH.eigenvalues j / 2) * y j ^ 2) := by
    intro y
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun j u ↦ Real.exp (-(t * hH.eigenvalues j / 2) * u ^ 2))]
  simp_rw [integral_gaussian]
  have hdet : Smat.det = ∏ j : Fin N, hH.eigenvalues j := by
    simpa using hH.det_eq_prod_eigenvalues
  have hdet_pos : 0 < Smat.det := by
    rw [hdet]
    exact Finset.prod_pos fun j _ ↦ hS.eigenvalues_pos j
  have hsqrt_prod :
      ∏ j : Fin N, Real.sqrt (Real.pi / (t * hH.eigenvalues j / 2)) =
        ∏ j : Fin N, (Real.sqrt (2 * Real.pi / t) / Real.sqrt (hH.eigenvalues j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hlj : 0 < hH.eigenvalues j := hS.eigenvalues_pos j
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [ht.ne', hlj.ne']
  rw [hsqrt_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_sqrt : ∏ j : Fin N, Real.sqrt (hH.eigenvalues j) = Real.sqrt Smat.det := by
    rw [hdet, ← Real.sqrt_prod _ (fun j _ ↦ (hS.eigenvalues_pos j).le)]
  rw [hprod_sqrt]
  congr 1
  have hbase : 0 ≤ 2 * Real.pi / t := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  congr 1
  ring

/-- Integrability of `x ^ k * exp (-a * x ^ 2)` on `ℝ` for `a > 0`. -/
private lemma integrable_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ ↦
      ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp (-(a / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  have hpow_exp : ((a / 2) * x ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hxk : |x| ^ k ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp ((a / 2) * x ^ 2) := by
    by_cases hx : |x| ≤ 1
    · calc
        |x| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
        _ = 1 := one_pow k
        _ ≤ 1 * Real.exp ((a / 2) * x ^ 2) := by
          rw [one_mul]; exact Real.one_le_exp (by positivity)
        _ ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp ((a / 2) * x ^ 2) := by
          gcongr; linarith [show 0 ≤ (Nat.factorial k : ℝ) / (a / 2) ^ k by positivity]
    · push Not at hx
      have hsq : |x| ^ k ≤ (x ^ 2) ^ k := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
      have h2 : (x ^ 2) ^ k ≤
          ((Nat.factorial k : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * x ^ 2) := by
        rw [mul_pow] at hpow_exp
        have hpos : 0 < (a / 2) ^ k := by positivity
        have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
        rw [div_le_iff₀ hfac] at hpow_exp
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith
      calc
        |x| ^ k ≤ (x ^ 2) ^ k := hsq
        _ ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * x ^ 2) := h2
        _ ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp ((a / 2) * x ^ 2) := by
          gcongr; linarith
  calc
    |x| ^ k * Real.exp (-a * x ^ 2)
      ≤ (((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp ((a / 2) * x ^ 2)) *
          Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right hxk (Real.exp_pos _).le
    _ = ((Nat.factorial k : ℝ) / (a / 2) ^ k + 1) * Real.exp (-(a / 2) * x ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Scaling identity for 1D Gaussian moments:
`∫ x : ℝ, x ^ k * exp (-a * t * x ^ 2) = t ^ (-(k + 1) / 2) * ∫ y : ℝ, y ^ k * exp (-a * y ^ 2)`. -/
private lemma integral_pow_mul_exp_scaling {a t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ x : ℝ, x ^ k * Real.exp (-a * t * x ^ 2) =
      (t ^ (-(((k : ℝ) + 1) / 2))) * ∫ y : ℝ, y ^ k * Real.exp (-a * y ^ 2) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ ↦ y ^ k * Real.exp (-a * y ^ 2)) (Real.sqrt t)
  simp only [smul_eq_mul, abs_inv, abs_of_pos hs] at hsub
  have hrewrite :
      (fun x : ℝ ↦ (Real.sqrt t * x) ^ k * Real.exp (-a * (Real.sqrt t * x) ^ 2)) =
      fun x : ℝ ↦ (Real.sqrt t) ^ k * (x ^ k * Real.exp (-a * t * x ^ 2)) := by
    funext x
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]
    ring_nf
  rw [hrewrite, integral_const_mul] at hsub
  have hpow_ne : (Real.sqrt t) ^ k ≠ 0 := (pow_pos hs k).ne'
  have heq : ∫ x : ℝ, x ^ k * Real.exp (-a * t * x ^ 2) =
      ((Real.sqrt t) ^ (k + 1))⁻¹ * ∫ y : ℝ, y ^ k * Real.exp (-a * y ^ 2) := by
    rw [pow_succ, mul_inv]
    have := congr_arg (fun z ↦ ((Real.sqrt t) ^ k)⁻¹ * z) hsub
    simp only [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul] at this
    rw [this]
  rw [heq]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
  congr 1
  push_cast
  ring

/-- `N`-dimensional moment integral bound:
`∫ x : Fin N → ℝ, (∑ i, x i ^ 2) ^ 2 * exp (-a * t * ∑ i, x i ^ 2) ≤ C * t ^ (-(N/2 + 2))`. -/
private lemma integral_sum_sq_sq_mul_exp_bound (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      Integrable (fun x : Fin N → ℝ ↦
        (∑ i : Fin N, x i ^ 2) ^ 2 * Real.exp (-a * t * ∑ i : Fin N, x i ^ 2)) ∧
      ∫ x : Fin N → ℝ,
          (∑ i : Fin N, x i ^ 2) ^ 2 * Real.exp (-a * t * ∑ i : Fin N, x i ^ 2) ≤
        C * t ^ (-((N : ℝ) / 2 + 2)) := by
  let I0 := ∫ y : ℝ, y ^ 0 * Real.exp (-a * y ^ 2)
  let I2 := ∫ y : ℝ, y ^ 2 * Real.exp (-a * y ^ 2)
  let I4 := ∫ y : ℝ, y ^ 4 * Real.exp (-a * y ^ 2)
  have hI0 : 0 ≤ I0 := integral_nonneg fun y ↦ by positivity
  have hI2 : 0 ≤ I2 := integral_nonneg fun y ↦ by positivity
  have hI4 : 0 ≤ I4 := integral_nonneg fun y ↦ by positivity
  let M : ℝ := max I0 (max I2 I4)
  have hM0 : 0 ≤ M := le_trans hI0 (le_max_left _ _)
  refine ⟨(N : ℝ) ^ 2 * M ^ N, by positivity, fun t ht ↦ ?_⟩
  have hterm_int : ∀ i j : Fin N,
      Integrable (fun x : Fin N → ℝ ↦
        x i ^ 2 * x j ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2)) := by
    intro i j
    let f : Fin N → ℝ → ℝ := fun k u ↦
      u ^ ((if k = i then 2 else 0) + (if k = j then 2 else 0)) * Real.exp (-a * t * u ^ 2)
    have hfeq : (fun x : Fin N → ℝ ↦
        x i ^ 2 * x j ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2)) =
        fun x : Fin N → ℝ ↦ ∏ k : Fin N, f k (x k) := by
      funext x
      simp only [f, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ k : Fin N, x k ^ ((if k = i then 2 else 0) + (if k = j then 2 else 0)) =
          (if k = i then x k ^ 2 else 1) * (if k = j then x k ^ 2 else 1) := fun k ↦ by
        rw [pow_add]
        split_ifs <;> simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hfeq]
    have hf_int : ∀ k : Fin N, Integrable (f k) := fun k ↦ by
      have hat : 0 < a * t := mul_pos ha ht
      have h := integrable_pow_mul_exp_neg_sq hat
        ((if k = i then 2 else 0) + (if k = j then 2 else 0))
      simpa only [f, neg_mul] using h
    rw [volume_pi]
    exact Integrable.fintype_prod hf_int
  have hexpand :
      (fun x : Fin N → ℝ ↦
        (∑ i : Fin N, x i ^ 2) ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2)) =
      fun x : Fin N → ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        x i ^ 2 * x j ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2) := by
    funext x
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hint_all : Integrable (fun x : Fin N → ℝ ↦
      (∑ i : Fin N, x i ^ 2) ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2)) := by
    rw [hexpand]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j
  refine ⟨hint_all, ?_⟩
  rw [hexpand, MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j]
  have hsum_le :
      ∑ i : Fin N, ∫ x : Fin N → ℝ, ∑ j : Fin N,
          x i ^ 2 * x j ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2) ≤
      ∑ _i : Fin N, ∑ _j : Fin N, M ^ N * t ^ (-((N : ℝ) / 2 + 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let deg : Fin N → ℕ := fun k ↦ (if k = i then 2 else 0) + (if k = j then 2 else 0)
    let f : Fin N → ℝ → ℝ := fun k u ↦ u ^ (deg k) * Real.exp (-a * t * u ^ 2)
    have hfeq : (fun x : Fin N → ℝ ↦
        x i ^ 2 * x j ^ 2 * Real.exp (-a * t * ∑ k : Fin N, x k ^ 2)) =
        fun x : Fin N → ℝ ↦ ∏ k : Fin N, f k (x k) := by
      funext x
      simp only [f, deg, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ k : Fin N, x k ^ ((if k = i then 2 else 0) + (if k = j then 2 else 0)) =
          (if k = i then x k ^ 2 else 1) * (if k = j then x k ^ 2 else 1) := fun k ↦ by
        rw [pow_add]
        split_ifs <;> simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hfeq, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    have hscale : ∀ k : Fin N,
        ∫ u : ℝ, f k u =
          t ^ (-(((deg k : ℝ) + 1) / 2)) * ∫ y : ℝ, y ^ (deg k) * Real.exp (-a * y ^ 2) :=
      fun k ↦ integral_pow_mul_exp_scaling ht (deg k)
    simp_rw [hscale, Finset.prod_mul_distrib]
    have hdeg_sum : ∑ k : Fin N, (deg k : ℝ) = 4 := by
      simp only [deg, Nat.cast_add, Finset.sum_add_distrib, apply_ite Nat.cast,
        Nat.cast_ofNat, Nat.cast_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have hpow_prod : ∏ k : Fin N, t ^ (-(((deg k : ℝ) + 1) / 2)) =
        t ^ (-((N : ℝ) / 2 + 2)) := by
      rw [← Real.rpow_sum_of_pos ht]
      congr 1
      have hsum : ∑ k : Fin N, -(((deg k : ℝ) + 1) / 2) =
          -(∑ k : Fin N, (deg k : ℝ) + ∑ _k : Fin N, (1 : ℝ)) / 2 := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
        ring
      rw [hsum, hdeg_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, mul_one]
      ring
    rw [hpow_prod, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos ht _).le
    calc
      ∏ k : Fin N, ∫ y : ℝ, y ^ (deg k) * Real.exp (-a * y ^ 2)
        ≤ ∏ _k : Fin N, M := by
          refine Finset.prod_le_prod₀ (fun k _ ↦ integral_nonneg fun y ↦ ?_) fun k _ ↦ ?_
          · have heven : Even (deg k) := by
              simp only [deg]
              split_ifs <;> decide
            exact mul_nonneg (heven.pow_nonneg y) (Real.exp_pos _).le
          · simp only [deg]
            split_ifs
            · exact le_trans (le_max_right I2 I4) (le_max_right I0 _)
            · exact le_trans (le_max_left I2 I4) (le_max_right I0 _)
            · exact le_trans (le_max_left I2 I4) (le_max_right I0 _)
            · exact le_max_left I0 _
      _ = M ^ N := by simp
  calc
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, M ^ N * t ^ (-((N : ℝ) / 2 + 2)) := hsum_le
    _ = (N : ℝ) ^ 2 * M ^ N * t ^ (-((N : ℝ) / 2 + 2)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-! ### 3. Direct Lattice Local Limit Theorem on `ℤ^N` -/

/-- Outer compact decay helper for `lattice_llt_error_bound`:
outside any open box `(-δ, δ)^N`, the characteristic function `ψ(θ)` has `|ψ(θ)| ≤ ρ < 1`. -/
private lemma lattice_llt_outer_bound {N : ℕ} (q : PMF (Fin N → ℤ)) (hfin : q.support.Finite)
    (h0 : 0 < (q 0).toReal) (hgen : AddSubgroup.closure q.support = ⊤)
    (hsum_q : ∑ z ∈ hfin.toFinset, (q z).toReal = 1)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ Cout : ℝ, 0 < Cout ∧ ∀ t : ℕ, 1 ≤ t →
      |∫ θ in paramBox N \ (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-δ) δ),
        (∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))) ^ t| ≤
      Cout * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
  let ψ : (Fin N → ℝ) → ℝ := fun θ ↦
    ∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  let B : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-δ) δ
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let Bopen : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (-δ) δ
  have hBopen_open : IsOpen Bopen := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  let Kout : Set (Fin N → ℝ) := paramBox N \ Bopen
  have hKout_compact : IsCompact Kout := (isCompact_paramBox N).diff hBopen_open
  have hψ_lt_one : ∀ θ ∈ Kout, |ψ θ| < 1 := by
    intro θ hθ
    have hθ_box : θ ∈ paramBox N := hθ.1
    have hθ_ne : θ ≠ 0 := by
      intro hzero
      apply hθ.2
      intro j _
      rw [hzero, Pi.zero_apply]
      exact ⟨by linarith, hδ_pos⟩
    have hle1 : |ψ θ| ≤ 1 := by
      calc
        |ψ θ| ≤ ∑ z ∈ hfin.toFinset, |(q z).toReal * Real.cos (∑ j, θ j * (z j : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ hfin.toFinset, (q z).toReal := Finset.sum_le_sum fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.abs_cos_le_one _)
        _ = 1 := hsum_q
    refine lt_of_le_of_ne hle1 fun habs ↦ ?_
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
    · have hdiff0 : ∑ z ∈ hfin.toFinset,
          (q z).toReal * (1 - Real.cos (∑ j, θ j * (z j : ℝ))) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_q]
        change 1 - ψ θ = 0
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg
          (by linarith [Real.cos_le_one (∑ j, θ j * (z j : ℝ))])).mp hdiff0
      have hcos1 : ∀ z ∈ q.support,
          ∃ m : ℤ, ∑ j : Fin N, θ j * (z j : ℝ) = m * (2 * Real.pi) := by
        intro z hz
        have hmem := hfin.mem_toFinset.mpr hz
        have hprod := hall z hmem
        have hqz : 0 < (q z).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hz) (q.apply_ne_top z)
        have hc1 : Real.cos (∑ j, θ j * (z j : ℝ)) = 1 := by
          rcases mul_eq_zero.mp hprod with hq0 | hc0 <;> linarith
        obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc1
        exact ⟨m, hm.symm⟩
      have hsub : ∀ z : Fin N → ℤ,
          ∃ m : ℤ, ∑ j : Fin N, θ j * (z j : ℝ) = m * (2 * Real.pi) := by
        intro z
        have hz : z ∈ AddSubgroup.closure q.support := by rw [hgen]; trivial
        induction hz using AddSubgroup.closure_induction with
        | mem y hy => exact hcos1 y hy
        | zero => exact ⟨0, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨ma, hma⟩ := ha
          obtain ⟨mb, hmb⟩ := hb
          refine ⟨ma + mb, ?_⟩
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, hma, hmb]
          ring
        | neg a _ ha =>
          obtain ⟨ma, hma⟩ := ha
          refine ⟨-ma, ?_⟩
          simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hma]
          ring
      apply hθ_ne
      funext j₀
      obtain ⟨m, hm⟩ := hsub (fun j ↦ if j = j₀ then 1 else 0)
      have hsingle : ∑ j : Fin N, θ j * (((if j = j₀ then (1 : ℤ) else 0) : ℤ) : ℝ) = θ j₀ := by
        simp [apply_ite Int.cast]
      rw [hsingle] at hm
      rw [paramBox_eq] at hθ_box
      have hbounds := hθ_box j₀ (Set.mem_univ j₀)
      rw [hm] at hbounds
      have hm_le : (m : ℝ) ≤ 1 / 2 := by nlinarith [Real.pi_pos, hbounds.2]
      have hm_ge : -(1 / 2 : ℝ) ≤ (m : ℝ) := by nlinarith [Real.pi_pos, hbounds.1]
      have hm0 : m = 0 := by
        have h1 : m < 1 := by exact_mod_cast (by norm_num; linarith : (m : ℝ) < ((1 : ℤ) : ℝ))
        have h2 : -1 < m := by exact_mod_cast (by norm_num; linarith : ((-1 : ℤ) : ℝ) < (m : ℝ))
        omega
      rw [hm, hm0]
      simp
    · have hdiff0 : ∑ z ∈ hfin.toFinset,
          (q z).toReal * (1 + Real.cos (∑ j, θ j * (z j : ℝ))) = 0 := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum_q]
        change 1 + ψ θ = 0
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg
          (by linarith [Real.neg_one_le_cos (∑ j, θ j * (z j : ℝ))])).mp hdiff0
      have h0mem : (0 : Fin N → ℤ) ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset, PMF.mem_support_iff]
        intro hq0
        rw [hq0, ENNReal.toReal_zero] at h0
        exact lt_irrefl _ h0
      have hterm0 := hall 0 h0mem
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Real.cos_zero]
        at hterm0
      linarith
  have hex_rho : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ θ ∈ Kout, |ψ θ| ≤ ρ := by
    by_cases hne : Kout.Nonempty
    · obtain ⟨θ₀, hθ₀, hmax⟩ := hKout_compact.exists_isMaxOn hne hψ_cont.abs.continuousOn
      exact ⟨|ψ θ₀|, abs_nonneg _, hψ_lt_one θ₀ hθ₀, fun θ hθ ↦ hmax hθ⟩
    · refine ⟨0, le_rfl, zero_lt_one, fun θ hθ ↦ absurd ⟨θ, hθ⟩ hne⟩
  obtain ⟨ρ, hρ0, hρ1, hψ_out⟩ := hex_rho
  have hex_Cout : ∃ Cout : ℝ, 0 < Cout ∧ ∀ t : ℕ, 1 ≤ t →
      (2 * Real.pi) ^ N * ρ ^ t ≤ Cout * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
    by_cases hρ_zero : ρ = 0
    · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
      have hne : t ≠ 0 := by omega
      rw [hρ_zero, zero_pow hne, mul_zero]
      positivity
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_zero)
      have hα : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ1)
      obtain ⟨C1, hC1, hbound⟩ := exp_neg_mul_le_rpow_neg hα ((N : ℝ) / 2 + 1)
      refine ⟨(2 * Real.pi) ^ N * C1, by positivity, fun t ht ↦ ?_⟩
      have hρt : ρ ^ t = Real.exp (-(-Real.log ρ) * (t : ℝ)) := by
        rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
      rw [hρt, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
  obtain ⟨Cout, hCout_pos, hCout_bound⟩ := hex_Cout
  refine ⟨Cout, hCout_pos, fun t ht ↦ ?_⟩
  have hψt_int : IntegrableOn (fun θ ↦ (ψ θ) ^ t) (paramBox N) volume :=
    ContinuousOn.integrableOn_compact (isCompact_paramBox N) (hψ_cont.pow t).continuousOn
  have hsub_K : paramBox N \ B ⊆ Kout := by
    intro θ ⟨h1, h2⟩
    refine ⟨h1, fun ho ↦ h2 fun j _ ↦ ?_⟩
    exact Set.Ioo_subset_Icc_self (ho j (Set.mem_univ j))
  have hvol_le : volume.real (paramBox N \ B) ≤ (2 * Real.pi) ^ N := by
    calc
      volume.real (paramBox N \ B) ≤ volume.real (paramBox N) :=
        measureReal_mono Set.sdiff_subset (by rw [volume_paramBox]; exact ENNReal.ofReal_ne_top)
      _ = (2 * Real.pi) ^ N := by
        rw [Measure.real_def, volume_paramBox, ENNReal.toReal_ofReal (by positivity)]
  calc
    |∫ θ in paramBox N \ B, (ψ θ) ^ t|
      ≤ ∫ θ in paramBox N \ B, |(ψ θ) ^ t| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun θ ↦ (ψ θ) ^ t)
    _ ≤ ∫ _θ in paramBox N \ B, ρ ^ t := by
        refine setIntegral_mono_on (hψt_int.mono_set Set.sdiff_subset).abs ?_
          ((measurableSet_paramBox N).diff hB_meas) fun θ hθ ↦ ?_
        · exact integrableOn_const (by
            refine ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) ?_)
            rw [volume_paramBox]
            exact ENNReal.ofReal_lt_top)
        · rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψ_out θ (hsub_K hθ)) t
    _ = volume.real (paramBox N \ B) * ρ ^ t := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2 * Real.pi) ^ N * ρ ^ t :=
        mul_le_mul_of_nonneg_right hvol_le (pow_nonneg hρ0 t)
    _ ≤ Cout * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := hCout_bound t ht

/-- Gaussian tail decay helper for `lattice_llt_error_bound`:
outside `B = [-δ, δ]^N`, the Gaussian tail integral decays as `O(t^{-(N/2 + 1)})`. -/
private lemma lattice_llt_tail_bound {N : ℕ} (Smat : Matrix (Fin N) (Fin N) ℝ)
    {lmin δ : ℝ} (hlmin : 0 < lmin) (hδ_pos : 0 < δ)
    (hQ_lo : ∀ x : Fin N → ℝ, lmin * (∑ i : Fin N, x i ^ 2) ≤ dotProduct x (Smat.mulVec x)) :
    ∃ Ctail : ℝ, 0 < Ctail ∧ ∀ t : ℕ, 1 ≤ t →
      ∫ θ in (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-δ) δ)ᶜ,
        Real.exp (-(t : ℝ) / 2 * dotProduct θ (Smat.mulVec θ)) ≤
      Ctail * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
  let S : (Fin N → ℝ) → ℝ := fun θ ↦ ∑ i : Fin N, θ i ^ 2
  let Q : (Fin N → ℝ) → ℝ := fun θ ↦ dotProduct θ (Smat.mulVec θ)
  let B : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-δ) δ
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hα : 0 < lmin * δ ^ 2 / 4 := by positivity
  obtain ⟨C2, hC2, hbound2⟩ := exp_neg_mul_le_rpow_neg hα 1
  let G0 : ℝ := (4 * Real.pi / lmin) ^ ((N : ℝ) / 2)
  have hG0_pos : 0 < G0 := by positivity
  refine ⟨C2 * G0, by positivity, fun t ht ↦ ?_⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hpoint : ∀ θ ∈ Bᶜ,
      Real.exp (-(t : ℝ) / 2 * Q θ) ≤
        Real.exp (-(lmin * δ ^ 2 / 4) * (t : ℝ)) *
          Real.exp (-(lmin / 4) * (t : ℝ) * S θ) := by
    intro θ hθ
    have hS_ge : δ ^ 2 ≤ S θ := by
      have hnot : ¬ ∀ i : Fin N, θ i ∈ Set.Icc (-δ) δ := fun hall ↦
        hθ (fun i _ ↦ hall i)
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hsq : δ ^ 2 ≤ θ i₀ ^ 2 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi₀
        rcases hi₀ with hlt | hgt <;> nlinarith
      exact le_trans hsq (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i)) (Finset.mem_univ i₀))
    have hQl : lmin * S θ ≤ Q θ := hQ_lo θ
    have h1 : lmin * δ ^ 2 ≤ lmin * S θ := mul_le_mul_of_nonneg_left hS_ge hlmin.le
    have h2 : (t : ℝ) * (lmin * δ ^ 2 / 4 + lmin / 4 * S θ) ≤ (t : ℝ) * (Q θ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) htpos.le
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hprod : (fun θ : Fin N → ℝ ↦ Real.exp (-(lmin / 4) * (t : ℝ) * S θ)) =
      fun θ : Fin N → ℝ ↦ ∏ i : Fin N, Real.exp (-(lmin / 4 * (t : ℝ)) * θ i ^ 2) := by
    funext θ
    dsimp only [S]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ring
  have hint_rhs : Integrable (fun θ : Fin N → ℝ ↦
      Real.exp (-(lmin * δ ^ 2 / 4) * (t : ℝ)) * Real.exp (-(lmin / 4) * (t : ℝ) * S θ)) := by
    refine Integrable.const_mul ?_ _
    rw [hprod, volume_pi]
    exact Integrable.fintype_prod fun _ ↦
      integrable_exp_neg_mul_sq (by positivity : 0 < lmin / 4 * (t : ℝ))
  have hint_lhs :
      IntegrableOn (fun θ : Fin N → ℝ ↦ Real.exp (-(t : ℝ) / 2 * Q θ)) Bᶜ volume := by
    refine hint_rhs.integrableOn.mono' ?_ ?_
    · have hQc : Continuous Q := by
        dsimp only [Q, dotProduct, Matrix.mulVec]
        fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul hQc)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hB_meas.compl] with θ hθ
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpoint θ hθ
  have hfull : ∫ θ : Fin N → ℝ, Real.exp (-(lmin / 4) * (t : ℝ) * S θ) =
      G0 * (t : ℝ) ^ (-((N : ℝ) / 2)) := by
    rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun _ u ↦ Real.exp (-(lmin / 4 * (t : ℝ)) * u ^ 2))]
    simp_rw [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : Real.sqrt (Real.pi / (lmin / 4 * (t : ℝ))) =
        Real.sqrt (4 * Real.pi / lmin) * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        show Real.pi / (lmin / 4 * (t : ℝ)) = (4 * Real.pi / lmin) * (t : ℝ)⁻¹ by
          field_simp [hlmin.ne', htpos.ne'],
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one,
        ← Real.rpow_mul htpos.le]
      congr 2; ring
    rw [h1, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul htpos.le]
    dsimp only [G0]
    congr 1
    · congr 1; ring
    · congr 1; ring
  calc
    ∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ)
      ≤ ∫ θ in Bᶜ, Real.exp (-(lmin * δ ^ 2 / 4) * (t : ℝ)) *
          Real.exp (-(lmin / 4) * (t : ℝ) * S θ) :=
        setIntegral_mono_on hint_lhs hint_rhs.integrableOn hB_meas.compl hpoint
    _ ≤ ∫ θ : Fin N → ℝ, Real.exp (-(lmin * δ ^ 2 / 4) * (t : ℝ)) *
          Real.exp (-(lmin / 4) * (t : ℝ) * S θ) :=
        setIntegral_le_integral hint_rhs (Filter.Eventually.of_forall fun θ ↦ by positivity)
    _ = Real.exp (-(lmin * δ ^ 2 / 4) * (t : ℝ)) * (G0 * (t : ℝ) ^ (-((N : ℝ) / 2))) := by
        rw [integral_const_mul, hfull]
    _ ≤ (C2 * (t : ℝ) ^ (-(1 : ℝ))) * (G0 * (t : ℝ) ^ (-((N : ℝ) / 2))) := by
        gcongr
        exact hbound2 t ht
    _ = C2 * G0 * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
        have hexp : (t : ℝ) ^ (-(1 : ℝ)) * (t : ℝ) ^ (-((N : ℝ) / 2)) =
            (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
          rw [← Real.rpow_add htpos]
          congr 1; ring
        calc
          C2 * (t : ℝ) ^ (-(1 : ℝ)) * (G0 * (t : ℝ) ^ (-((N : ℝ) / 2)))
            = C2 * G0 * ((t : ℝ) ^ (-(1 : ℝ)) * (t : ℝ) ^ (-((N : ℝ) / 2))) := by ring
          _ = C2 * G0 * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by rw [hexp]

/-- Direct Fourier-analytic Local Limit Theorem on `ℤ^N`:
for any finitely supported symmetric `q : PMF (Fin N → ℤ)` with `0 < (q 0).toReal`,
`AddSubgroup.closure q.support = ⊤`, and positive-definite covariance matrix `Smat`,
the `t`-step return probability `(2π)^(-N) ∫_{[-π, π]^N} ψ(θ)^t dθ` satisfies the
`O(t^{-(N/2 + 1)})` approximation bound against `(2π t)^{-N/2} (det Smat)^{-1/2}`. -/
theorem lattice_llt_error_bound {N : ℕ} (q : PMF (Fin N → ℤ)) (hfin : q.support.Finite)
    (h0 : 0 < (q 0).toReal) (hgen : AddSubgroup.closure q.support = ⊤)
    (Smat : Matrix (Fin N) (Fin N) ℝ) (hS : Smat.PosDef)
    (hS_quad : ∀ θ : Fin N → ℝ,
      dotProduct θ (Smat.mulVec θ) =
        ∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j : Fin N, θ j * (z j : ℝ)) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t →
      |((2 * Real.pi) ^ N)⁻¹ *
          (∫ θ in paramBox N,
            (∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))) ^ t) -
        ((2 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * Real.sqrt Smat.det)⁻¹| <
        c * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
  let ψ : (Fin N → ℝ) → ℝ := fun θ ↦
    ∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))
  let S : (Fin N → ℝ) → ℝ := fun θ ↦ ∑ i : Fin N, θ i ^ 2
  let Q : (Fin N → ℝ) → ℝ := fun θ ↦ dotProduct θ (Smat.mulVec θ)
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hsum_q : ∑ z ∈ hfin.toFinset, (q z).toReal = 1 := by
    have hts := q.tsum_coe
    have hfin_sum : ∑ z ∈ hfin.toFinset, q z = 1 := by
      rw [← hts]
      symm
      refine tsum_eq_sum fun z hz ↦ ?_
      by_contra hne
      exact hz (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    have hto := congr_arg ENNReal.toReal hfin_sum
    rw [ENNReal.toReal_sum (fun z _ ↦ q.apply_ne_top z), ENNReal.toReal_one] at hto
    exact hto
  obtain ⟨lmin, lmax, hlmin, hlmax, hQ_bounds⟩ := exists_quadForm_bounds hS
  let C4 : ℝ := (∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j : Fin N, (z j : ℝ) ^ 2) ^ 2) / 24
  have hC4_nn : 0 ≤ C4 := by
    dsimp only [C4]
    exact div_nonneg (Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (by norm_num)
  have hψ_bounds : ∀ θ : Fin N → ℝ,
      1 - Q θ / 2 ≤ ψ θ ∧ ψ θ ≤ 1 - Q θ / 2 + C4 * (S θ) ^ 2 := by
    intro θ
    have hlow : 1 - Q θ / 2 ≤ ψ θ := by
      dsimp only [ψ, Q]
      rw [hS_quad θ]
      calc
        1 - (∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j, θ j * (z j : ℝ)) ^ 2) / 2
          = ∑ z ∈ hfin.toFinset, (q z).toReal * (1 - (∑ j, θ j * (z j : ℝ)) ^ 2 / 2) := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_q]
            congr 1
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ ∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j, θ j * (z j : ℝ)) :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (cos_ge_one_sub_sq_div_two _) ENNReal.toReal_nonneg
    have hhigh : ψ θ ≤ 1 - Q θ / 2 + C4 * (S θ) ^ 2 := by
      dsimp only [ψ, Q, C4, S]
      rw [hS_quad θ]
      have hcs : ∀ z : Fin N → ℤ,
          (∑ j : Fin N, θ j * (z j : ℝ)) ^ 4 ≤
            (∑ j : Fin N, θ j ^ 2) ^ 2 * (∑ j : Fin N, (z j : ℝ) ^ 2) ^ 2 := by
        intro z
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θ (fun j : Fin N ↦ (z j : ℝ))
        have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        rw [mul_pow] at h4
        linarith [show ((∑ j : Fin N, θ j * (z j : ℝ)) ^ 2) ^ 2 =
          (∑ j : Fin N, θ j * (z j : ℝ)) ^ 4 by ring]
      calc
        ∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j, θ j * (z j : ℝ))
          ≤ ∑ z ∈ hfin.toFinset, (q z).toReal *
              (1 - (∑ j, θ j * (z j : ℝ)) ^ 2 / 2 + (∑ j, θ j * (z j : ℝ)) ^ 4 / 24) :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (cos_le_one_sub_sq_div_two_add_pow_four _)
                ENNReal.toReal_nonneg
        _ ≤ ∑ z ∈ hfin.toFinset, (q z).toReal *
              (1 - (∑ j, θ j * (z j : ℝ)) ^ 2 / 2 +
                (∑ j, θ j ^ 2) ^ 2 * (∑ j, (z j : ℝ) ^ 2) ^ 2 / 24) := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have := hcs z
            linarith
        _ = 1 - (∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j, θ j * (z j : ℝ)) ^ 2) / 2 +
              (∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j, (z j : ℝ) ^ 2) ^ 2) / 24 *
                (∑ j, θ j ^ 2) ^ 2 := by
            simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              hsum_q]
            have hA : ∑ z ∈ hfin.toFinset, (q z).toReal * ((∑ j, θ j * (z j : ℝ)) ^ 2 / 2) =
                (∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j, θ j * (z j : ℝ)) ^ 2) / 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun z _ ↦ by ring
            have hB : ∑ z ∈ hfin.toFinset, (q z).toReal *
                  ((∑ j, θ j ^ 2) ^ 2 * (∑ j, (z j : ℝ) ^ 2) ^ 2 / 24) =
                (∑ z ∈ hfin.toFinset, (q z).toReal * (∑ j, (z j : ℝ) ^ 2) ^ 2) / 24 *
                  (∑ j, θ j ^ 2) ^ 2 := by
              rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun z _ ↦ by ring
            rw [hA, hB]
    exact ⟨hlow, hhigh⟩
  let Cerr : ℝ := C4 + lmax ^ 2 / 4
  have hCerr_pos : 0 < Cerr := by positivity
  let R2 : ℝ := min (1 / lmax) (lmin / (4 * Cerr))
  have hR2_pos : 0 < R2 := lt_min (by positivity) (by positivity)
  let δ : ℝ := min (Real.pi / 2) (Real.sqrt (R2 / ((N : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ_le_pi : δ ≤ Real.pi := le_trans (min_le_left _ _) (by linarith [Real.pi_pos])
  let B : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-δ) δ
  have hB_sub : B ⊆ paramBox N := by
    rw [paramBox_eq]
    intro θ hθ j _
    have hj := hθ j (Set.mem_univ j)
    exact ⟨by linarith [hj.1, hδ_le_pi], by linarith [hj.2, hδ_le_pi]⟩
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_S : ∀ θ ∈ B, S θ ≤ R2 := by
    intro θ hθ
    have hδ2 : δ ^ 2 ≤ R2 / ((N : ℝ) + 1) := by
      have hle : δ ≤ Real.sqrt (R2 / ((N : ℝ) + 1)) := min_le_right _ _
      calc
        δ ^ 2 ≤ (Real.sqrt (R2 / ((N : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
        _ = R2 / ((N : ℝ) + 1) := Real.sq_sqrt (by positivity)
    calc
      S θ = ∑ i : Fin N, θ i ^ 2 := rfl
      _ ≤ ∑ _i : Fin N, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi := hθ i (Set.mem_univ i)
        nlinarith [hi.1, hi.2]
      _ = (N : ℝ) * δ ^ 2 := by simp
      _ ≤ ((N : ℝ) + 1) * (R2 / ((N : ℝ) + 1)) := by
        have h1 : (N : ℝ) * δ ^ 2 ≤ ((N : ℝ) + 1) * δ ^ 2 := by nlinarith [sq_nonneg δ]
        exact le_trans h1 (mul_le_mul_of_nonneg_left hδ2 (by positivity))
      _ = R2 := mul_div_cancel₀ R2 (by positivity)
  have hlocal : ∀ t : ℕ, 1 ≤ t → ∀ θ ∈ B,
      |(ψ θ) ^ t - Real.exp (-(t : ℝ) / 2 * Q θ)| ≤
        (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ) := by
    intro t _ht θ hθ
    have hS_le : S θ ≤ R2 := hB_S θ hθ
    have hS_nn : 0 ≤ S θ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (θ i)
    have ⟨hQ_lo, hQ_hi⟩ := hQ_bounds θ
    have hQ_nn : 0 ≤ Q θ := le_trans (mul_nonneg hlmin.le hS_nn) hQ_lo
    have hQ_le_1 : Q θ ≤ 1 := by
      calc
        Q θ ≤ lmax * S θ := hQ_hi
        _ ≤ lmax * (1 / lmax) :=
          mul_le_mul_of_nonneg_left (le_trans hS_le (min_le_left _ _)) hlmax.le
        _ = 1 := mul_one_div_cancel hlmax.ne'
    have hCerr_S : Cerr * S θ ≤ lmin / 4 := by
      calc
        Cerr * S θ ≤ Cerr * (lmin / (4 * Cerr)) :=
          mul_le_mul_of_nonneg_left (le_trans hS_le (min_le_right _ _)) hCerr_pos.le
        _ = lmin / 4 := by field_simp [hCerr_pos.ne']
    have ⟨hψ_lo, hψ_hi⟩ := hψ_bounds θ
    have hψ_le_1 : ψ θ ≤ 1 := by
      calc
        ψ θ = ∑ z ∈ hfin.toFinset, (q z).toReal * Real.cos (∑ j, θ j * (z j : ℝ)) := rfl
        _ ≤ ∑ z ∈ hfin.toFinset, (q z).toReal * 1 :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (Real.cos_le_one _)
            ENNReal.toReal_nonneg
        _ = 1 := by simp [hsum_q]
    have hψ_pos : 0 < ψ θ := by linarith
    let u : ℝ := 1 - ψ θ
    have hu0 : 0 ≤ u := by linarith
    have hu_le : u ≤ Q θ / 2 := by linarith
    have hu_half : u ≤ 1 / 2 := by linarith
    have hlog_hi : Real.log (ψ θ) ≤ -(Q θ / 2) + C4 * (S θ) ^ 2 := by
      have h1 : Real.log (ψ θ) ≤ ψ θ - 1 := Real.log_le_sub_one_of_pos hψ_pos
      linarith
    have hlog_lo : -(Q θ / 2) - (lmax ^ 2 / 4) * (S θ) ^ 2 ≤ Real.log (ψ θ) := by
      have h1 : -u - u ^ 2 ≤ Real.log (1 - u) := log_one_sub_ge hu0 hu_half
      have h1u : 1 - u = ψ θ := by ring
      rw [h1u] at h1
      have hu_sq : u ^ 2 ≤ (Q θ / 2) ^ 2 := pow_le_pow_left₀ hu0 hu_le 2
      have hQ_sq : (Q θ / 2) ^ 2 ≤ (lmax ^ 2 / 4) * (S θ) ^ 2 := by
        have h2 : (Q θ) ^ 2 ≤ (lmax * S θ) ^ 2 := pow_le_pow_left₀ hQ_nn hQ_hi 2
        nlinarith
      linarith
    let rem : ℝ := Real.log (ψ θ) + Q θ / 2
    have hrem_abs : |rem| ≤ Cerr * (S θ) ^ 2 := by
      rw [abs_le]
      constructor <;> dsimp only [rem, Cerr] <;> nlinarith [sq_nonneg (S θ)]
    have hrem_Q : |rem| ≤ Q θ / 4 := by
      calc
        |rem| ≤ Cerr * (S θ) ^ 2 := hrem_abs
        _ = (Cerr * S θ) * S θ := by ring
        _ ≤ (lmin / 4) * S θ := mul_le_mul_of_nonneg_right hCerr_S hS_nn
        _ ≤ Q θ / 4 := by linarith
    have hpow_exp : (ψ θ) ^ t = Real.exp (-(t : ℝ) / 2 * Q θ) * Real.exp ((t : ℝ) * rem) := by
      rw [← Real.exp_log hψ_pos, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; dsimp only [rem]; ring
    rw [hpow_exp]
    have hfactor : Real.exp (-(t : ℝ) / 2 * Q θ) * Real.exp ((t : ℝ) * rem) -
        Real.exp (-(t : ℝ) / 2 * Q θ) =
        Real.exp (-(t : ℝ) / 2 * Q θ) * (Real.exp ((t : ℝ) * rem) - 1) := by ring
    rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have habs_tr : |(t : ℝ) * rem| = (t : ℝ) * |rem| := by
      rw [abs_mul, abs_of_nonneg ht_nn]
    calc
      Real.exp (-(t : ℝ) / 2 * Q θ) * |Real.exp ((t : ℝ) * rem) - 1|
        ≤ Real.exp (-(t : ℝ) / 2 * Q θ) * (((t : ℝ) * |rem|) * Real.exp ((t : ℝ) * |rem|)) := by
          gcongr
          simpa only [habs_tr] using abs_exp_sub_one_le ((t : ℝ) * rem)
      _ ≤ Real.exp (-(t : ℝ) / 2 * Q θ) *
            (((t : ℝ) * (Cerr * (S θ) ^ 2)) * Real.exp ((t : ℝ) * (Q θ / 4))) := by
          gcongr
      _ = (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(t : ℝ) / 4 * Q θ) := by
          have hex : Real.exp (-(t : ℝ) / 2 * Q θ) * Real.exp ((t : ℝ) * (Q θ / 4)) =
              Real.exp (-(t : ℝ) / 4 * Q θ) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            Real.exp (-(t : ℝ) / 2 * Q θ) *
                ((t : ℝ) * (Cerr * (S θ) ^ 2) * Real.exp ((t : ℝ) * (Q θ / 4)))
              = (t : ℝ) * Cerr * (S θ) ^ 2 *
                  (Real.exp (-(t : ℝ) / 2 * Q θ) * Real.exp ((t : ℝ) * (Q θ / 4))) := by ring
            _ = (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(t : ℝ) / 4 * Q θ) := by rw [hex]
      _ ≤ (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          dsimp only [Q, S]
          nlinarith
  obtain ⟨Cmom, hCmom_nn, hmom⟩ :=
    integral_sum_sq_sq_mul_exp_bound N (by positivity : 0 < lmin / 4)
  obtain ⟨Cout, hCout_pos, houter_err⟩ := lattice_llt_outer_bound q hfin h0 hgen hsum_q hδ_pos
  obtain ⟨Ctail, hCtail_pos, hCtail_bound⟩ :=
    lattice_llt_tail_bound Smat hlmin hδ_pos (fun x ↦ (hQ_bounds x).1)
  let c : ℝ := ((2 * Real.pi) ^ N)⁻¹ * (Cerr * Cmom + Cout + Ctail) + 1
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hgauss :
      ((2 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * Real.sqrt Smat.det)⁻¹ =
      ((2 * Real.pi) ^ N)⁻¹ * ∫ θ : Fin N → ℝ, Real.exp (-(t : ℝ) / 2 * Q θ) := by
    have hgi := integral_exp_neg_half_quadForm hS htpos
    have harg : (fun θ : Fin N → ℝ ↦ Real.exp (-(t : ℝ) / 2 * Q θ)) =
        fun θ : Fin N → ℝ ↦ Real.exp (-((t : ℝ) / 2) * dotProduct θ (Smat.mulVec θ)) := by
      funext θ; congr 1; ring
    rw [harg, hgi]
    have hdet_pos : 0 < Real.sqrt Smat.det := Real.sqrt_pos.mpr hS.det_pos
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hpow1 : (2 * Real.pi) ^ N =
        (2 * Real.pi) ^ ((N : ℝ) / 2) * (2 * Real.pi) ^ ((N : ℝ) / 2) := by
      rw [← Real.rpow_add h2pi_pos, add_halves, Real.rpow_natCast]
    have hpow2 : (2 * Real.pi / (t : ℝ)) ^ ((N : ℝ) / 2) =
        (2 * Real.pi) ^ ((N : ℝ) / 2) / (t : ℝ) ^ ((N : ℝ) / 2) :=
      Real.div_rpow h2pi_pos.le htpos.le _
    have hpow3 : (2 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) =
        (2 * Real.pi) ^ ((N : ℝ) / 2) * (t : ℝ) ^ ((N : ℝ) / 2) :=
      Real.mul_rpow h2pi_pos.le htpos.le
    rw [hpow1, hpow2, hpow3]
    have hne1 : (2 * Real.pi) ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi_pos _).ne'
    have hne2 : (t : ℝ) ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
    field_simp [hne1, hne2, hdet_pos.ne']
  rw [hgauss, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ((2 * Real.pi) ^ N)⁻¹)]
  have hψt_int : IntegrableOn (fun θ ↦ (ψ θ) ^ t) (paramBox N) volume :=
    ContinuousOn.integrableOn_compact (isCompact_paramBox N) (hψ_cont.pow t).continuousOn
  have hG_int : Integrable (fun θ : Fin N → ℝ ↦ Real.exp (-(t : ℝ) / 2 * Q θ)) := by
    have hdom : Integrable (fun θ : Fin N → ℝ ↦ Real.exp (-(lmin / 2) * (t : ℝ) * S θ)) := by
      have hprod : (fun θ : Fin N → ℝ ↦ Real.exp (-(lmin / 2) * (t : ℝ) * S θ)) =
          fun θ : Fin N → ℝ ↦ ∏ i : Fin N, Real.exp (-(lmin / 2 * (t : ℝ)) * θ i ^ 2) := by
        funext θ; dsimp only [S]; rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; ring
      rw [hprod, volume_pi]
      exact Integrable.fintype_prod fun _ ↦
        integrable_exp_neg_mul_sq (by positivity : 0 < lmin / 2 * (t : ℝ))
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun θ ↦ ?_)
    · have hQc : Continuous Q := by dsimp only [Q, dotProduct, Matrix.mulVec]; fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul hQc)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [Q, S]
      nlinarith [(hQ_bounds θ).1]
  have hsplit_ψ :
      ∫ θ in paramBox N, (ψ θ) ^ t =
        (∫ θ in B, (ψ θ) ^ t) + ∫ θ in paramBox N \ B, (ψ θ) ^ t := by
    have hu : B ∪ (paramBox N \ B) = paramBox N := Set.union_sdiff_cancel hB_sub
    have hdisj : Disjoint B (paramBox N \ B) := disjoint_sdiff_self_right
    conv_lhs => rw [← hu]
    exact setIntegral_union hdisj ((measurableSet_paramBox N).diff hB_meas)
      (hψt_int.mono_set hB_sub) (hψt_int.mono_set Set.sdiff_subset)
  have hsplit_G :
      ∫ θ : Fin N → ℝ, Real.exp (-(t : ℝ) / 2 * Q θ) =
        (∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)) +
        ∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ) :=
    (integral_add_compl hB_meas hG_int).symm
  rw [hsplit_ψ, hsplit_G]
  have hrearr :
      ((∫ θ in B, (ψ θ) ^ t) + ∫ θ in paramBox N \ B, (ψ θ) ^ t) -
      ((∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)) + ∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ)) =
      ((∫ θ in B, (ψ θ) ^ t) - ∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)) +
      (∫ θ in paramBox N \ B, (ψ θ) ^ t) -
      ∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ) := by ring
  rw [hrearr]
  have hinner_err :
      |(∫ θ in B, (ψ θ) ^ t) - ∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)| ≤
        Cerr * Cmom * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
    rw [← integral_sub (hψt_int.mono_set hB_sub) hG_int.integrableOn]
    obtain ⟨hmom_int, hmom_le⟩ := hmom (t : ℝ) htpos
    have hrew : (fun θ : Fin N → ℝ ↦
        (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ)) =
        fun θ : Fin N → ℝ ↦ ((t : ℝ) * Cerr) *
          ((S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ)) := by
      funext θ; ring
    calc
      |∫ θ in B, ((ψ θ) ^ t - Real.exp (-(t : ℝ) / 2 * Q θ))|
        ≤ ∫ θ in B, |(ψ θ) ^ t - Real.exp (-(t : ℝ) / 2 * Q θ)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun θ ↦ (ψ θ) ^ t - Real.exp (-(t : ℝ) / 2 * Q θ))
      _ ≤ ∫ θ in B, (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ) := by
          refine setIntegral_mono_on ?_ ?_ hB_meas (fun θ hθ ↦ hlocal t ht θ hθ)
          · exact ((hψt_int.mono_set hB_sub).sub hG_int.integrableOn).abs
          · rw [hrew]
            exact (hmom_int.const_mul _).integrableOn
      _ ≤ ∫ θ : Fin N → ℝ,
            (t : ℝ) * Cerr * (S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ) := by
          rw [hrew]
          exact setIntegral_le_integral (hmom_int.const_mul _)
            (Filter.Eventually.of_forall fun θ ↦ by positivity)
      _ = ((t : ℝ) * Cerr) *
            ∫ θ : Fin N → ℝ, (S θ) ^ 2 * Real.exp (-(lmin / 4) * (t : ℝ) * S θ) := by
          rw [hrew, integral_const_mul]
      _ ≤ ((t : ℝ) * Cerr) * (Cmom * (t : ℝ) ^ (-((N : ℝ) / 2 + 2))) := by
          gcongr
      _ = Cerr * Cmom * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
          have hexp : (t : ℝ) * (t : ℝ) ^ (-((N : ℝ) / 2 + 2)) =
              (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (t : ℝ)]
            rw [← Real.rpow_add htpos]
            congr 1; ring
          calc
            (t : ℝ) * Cerr * (Cmom * (t : ℝ) ^ (-((N : ℝ) / 2 + 2)))
              = Cerr * Cmom * ((t : ℝ) * (t : ℝ) ^ (-((N : ℝ) / 2 + 2))) := by ring
            _ = Cerr * Cmom * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by rw [hexp]
  have houter := houter_err t ht
  have htail_err :
      |∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ)| ≤ Ctail * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
    rw [abs_of_nonneg (setIntegral_nonneg hB_meas.compl fun _ _ ↦ (Real.exp_pos _).le)]
    exact hCtail_bound t ht
  have htri :
      |((∫ θ in B, (ψ θ) ^ t) - ∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)) +
        (∫ θ in paramBox N \ B, (ψ θ) ^ t) -
        ∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ)| ≤
      (Cerr * Cmom + Cout + Ctail) * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
    have h1 := abs_sub
      (((∫ θ in B, (ψ θ) ^ t) - ∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)) +
        ∫ θ in paramBox N \ B, (ψ θ) ^ t)
      (∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ))
    have h2 := abs_add_le
      ((∫ θ in B, (ψ θ) ^ t) - ∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ))
      (∫ θ in paramBox N \ B, (ψ θ) ^ t)
    linarith
  have hrpow_pos : 0 < (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := Real.rpow_pos_of_pos htpos _
  calc
    ((2 * Real.pi) ^ N)⁻¹ *
        |((∫ θ in B, (ψ θ) ^ t) - ∫ θ in B, Real.exp (-(t : ℝ) / 2 * Q θ)) +
          (∫ θ in paramBox N \ B, (ψ θ) ^ t) -
          ∫ θ in Bᶜ, Real.exp (-(t : ℝ) / 2 * Q θ)|
      ≤ ((2 * Real.pi) ^ N)⁻¹ *
          ((Cerr * Cmom + Cout + Ctail) * (t : ℝ) ^ (-((N : ℝ) / 2 + 1))) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (((2 * Real.pi) ^ N)⁻¹ * (Cerr * Cmom + Cout + Ctail)) *
          (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by ring
    _ < c * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
        dsimp only [c]
        nlinarith

end Papers.arxiv_2404_19727
