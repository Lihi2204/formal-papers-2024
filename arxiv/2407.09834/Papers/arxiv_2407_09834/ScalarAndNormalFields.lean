module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09834.TensorFields
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Normal

/-!
# Elliptic Scalar, Normal, and Hermitian Material Fields

This module formalizes the theory of elliptic scalar fields and normal/Hermitian tensor fields on
three-dimensional Euclidean space `Euclid3` with respect to an arbitrary measure `μ` (and its
specialization `volume.restrict D` on subsets $D \subseteq \mathbb{R}^3$), bridging directly to
the general $d \times d$ tensor framework of `Papers.arxiv_2407_09834.TensorFields`. All results
are proved in Lean with standard axioms.

## Main declarations

* Scalar $L^\infty$ and ellipticity: `MemScalarLInfOn`, `scalarLInfNormOn`, `scalarEssInfOn`,
  `IsScalarPolarRepOn`, `IsEllipticScalarWithOn`, `IsEllipticScalarDirOn`, `IsEllipticScalarOn`,
  `thetaSetScalarOn` (plus `volume.restrict D` abbreviations), with $1 \times 1$ tensor bridges
  `isEllipticScalarOn_iff_tensor_one` and `thetaSetScalarOn_eq_thetaSetOn`.
* Angular sector & $\Theta$-set formulas: `ellipticScalarOn_iff_essInf_and_angle`,
  `ellipticScalarOn_eta_arbitrarily_small`, `ellipticScalarOn_of_phase_bounds`,
  `isEllipticScalarDirOn_of_phase_bounds`, `not_isEllipticScalarDirOn_of_ess_phase_bounds`,
  `not_isEllipticScalarDir_of_continuousOn`, and `thetaSetScalarOn_case1`–`thetaSetScalarOn_case3`.
* Normal & Hermitian tensor characterizations:
  `isEllipticityDirectionWithOn_iff_normal_eigenvalues`, `prop_3_11_counterexample`,
  `ellipticNormalTensorOn_iff_eigenvalue_lower_bound_and_angle`,
  `isEllipticTensorOn_normal_of_phase_bounds`, `isEllipticityDirectionOn_normal_of_phase_bounds`,
  `not_isEllipticityDirectionOn_outside_normal`, `ellipticHermitianOn_iff`,
  `thetaSetOn_hermitian_pos`, and `thetaSetOn_hermitian_neg`.

## Source correspondence

Corresponds to `3_fields.tex`:
* Section 3.2 (`3_fields.tex` lines 60–345): Definition 3.5, Propositions 3.6–3.8, Corollary 3.9,
  and the real, imaginary, and first-quadrant $\Theta$-set examples.
* Section 3.3.1 (`3_fields.tex` lines 351–424): Definition 3.10, Proposition 3.11(a)–(c), and
  Proposition 3.12 on normal and Hermitian elliptic tensor fields.

## Formalization Notes

* Proposition 3.11(a)–(b) (`3_fields.tex` lines 390–403): the stated hypothesis
  $\inf_{\mathbf{x} \in D} |\mathbb{E}(\mathbf{x})| > 0$ on the operator norm is insufficient for
  matrix dimension $d \ge 2$, because a degenerate diagonal field such as
  $\mathrm{diag}(1, 0, 0)$ on the unit ball has unit operator norm everywhere and eigenvalue phases
  $0 \in [0, 0]$, yet is not elliptic (`prop_3_11_counterexample`). The repaired statements replace
  this norm condition with a uniform positive essential lower bound on all eigenvalue moduli
  $\min_i |\lambda_i(\mathbf{x})|$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal Topology

section AngularHelpers

private lemma exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp

private lemma exp_I_mul_neg_pi_div_two :
    Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_div]; simp

private lemma re_exp_I_mul_polar (r θ φ : ℝ) :
    Complex.re (Complex.exp (Complex.I * θ) * ((r : ℂ) * Complex.exp (Complex.I * φ))) =
      r * Real.cos (θ + φ) := by
  have h1 : Complex.exp (Complex.I * θ) * ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      (r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_comm (Complex.exp (Complex.I * θ)), mul_assoc, ← Complex.exp_add, Complex.ofReal_add,
      add_mul, mul_comm Complex.I (θ : ℂ), mul_comm Complex.I (φ : ℂ)]; congr 2; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma abs_le_of_cos_le_cos_of_abs_le_pi {ψ δ : ℝ}
    (hψ : ψ ∈ Set.Icc (-Real.pi) Real.pi) (hδ : δ ∈ Set.Icc 0 Real.pi)
    (hcos : Real.cos δ ≤ Real.cos ψ) : ψ ∈ Set.Icc (-δ) δ := by
  rcases le_total 0 ψ with h0 | h0
  · exact ⟨(neg_nonpos.mpr hδ.1).trans h0, (Real.strictAntiOn_cos.le_iff_ge hδ ⟨h0, hψ.2⟩).mp hcos⟩
  · have hle := (Real.strictAntiOn_cos.le_iff_ge hδ
      ⟨neg_nonneg.mpr h0, by linarith [hψ.1]⟩).mp (by simpa [Real.cos_neg] using hcos)
    exact ⟨by linarith, h0.trans hδ.1⟩

private lemma cos_ge_of_mem_sector {ψ η : ℝ} (hη : η ∈ Set.Ioc 0 (Real.pi / 2))
    (hψ : ∃ n : ℤ, ψ ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
      (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η))) :
    Real.sin η ≤ Real.cos ψ := by
  obtain ⟨n, hn1, hn2⟩ := hψ; let ψ' : ℝ := ψ - 2 * (n : ℝ) * Real.pi
  have hψ'_abs : |ψ'| ≤ Real.pi / 2 - η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hper : Real.cos ψ = Real.cos |ψ'| := by
    rw [Real.cos_abs, show ψ = ψ' + (n : ℝ) * (2 * Real.pi) by dsimp [ψ']; ring,
      Real.cos_add_int_mul_two_pi]
  have hm1 : |ψ'| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, hψ'_abs.trans (by linarith [hη.1, Real.pi_pos])⟩
  have hm2 : Real.pi / 2 - η ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hη.2], by linarith [hη.1, Real.pi_pos]⟩
  rw [hper, ← Real.cos_pi_div_two_sub]; exact (Real.strictAntiOn_cos.le_iff_ge hm2 hm1).mpr hψ'_abs

private lemma mem_sector_of_cos_ge {ψ η : ℝ} (hη : η ∈ Set.Ioc 0 (Real.pi / 2))
    (hcos : Real.sin η ≤ Real.cos ψ) :
    ∃ n : ℤ, ψ ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
      (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  obtain ⟨m, hm⟩ := exists_mem_Icc_pi_sub_add_two_pi_mul_int ψ; let n : ℤ := -m
  have hψ_eq : ψ - 2 * (n : ℝ) * Real.pi = ψ + 2 * Real.pi * (m : ℝ) := by
    dsimp [n]; push_cast; ring
  have hper : Real.cos (ψ - 2 * (n : ℝ) * Real.pi) = Real.cos ψ := by
    rw [show ψ - 2 * (n : ℝ) * Real.pi = ψ - (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  have hm2 : Real.pi / 2 - η ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hη.2], by linarith [hη.1, Real.pi_pos]⟩
  have hIcc := abs_le_of_cos_le_cos_of_abs_le_pi (by rwa [← hψ_eq] at hm) hm2
    (by rw [Real.cos_pi_div_two_sub, hper]; exact hcos)
  exact ⟨n, by constructor <;> linarith [hIcc.1, hIcc.2]⟩

private lemma arcsin_div_pow_mem_Ioc {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) (k : ℕ) :
    Real.arcsin ((c / 2 ^ k) / M) ∈ Set.Ioc 0 (Real.pi / 2) :=
  ⟨Real.arcsin_pos.mpr (div_pos (div_pos hc (by positivity)) (hc.trans_le hcM)),
    Real.arcsin_le_pi_div_two _⟩

private lemma sector_of_cos_bound {c M v θ φ : ℝ} (hc : 0 < c) (hcM : c ≤ M) (hv : 0 ≤ v)
    (hvM : v ≤ M) (hcos : c ≤ v * Real.cos (θ + φ)) (k : ℕ) :
    let η : ℝ := Real.arcsin ((c / 2 ^ k) / M)
    ∃ n : ℤ, θ + φ ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
      (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  intro η; have hM : 0 < M := hc.trans_le hcM
  have hv_pos : 0 < v := hc.trans_le (hcos.trans (mul_le_of_le_one_right hv (Real.cos_le_one _)))
  have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hu_le : (c / 2 ^ k) / M ≤ 1 := (div_le_one hM).mpr ((div_le_self hc.le hpow).trans hcM)
  have hcos_ge : (c / 2 ^ k) / M ≤ Real.cos (θ + φ) :=
    (div_le_div_of_nonneg_left (div_nonneg hc.le (by positivity)) hv_pos hvM).trans
      ((div_le_iff₀ hv_pos).mpr (by linarith [div_le_self hc.le hpow]))
  have hu_pos : 0 ≤ (c / 2 ^ k) / M := div_nonneg (div_nonneg hc.le (by positivity)) hM.le
  have hsin : Real.sin η = (c / 2 ^ k) / M := Real.sin_arcsin (by linarith) hu_le
  exact mem_sector_of_cos_ge (arcsin_div_pow_mem_Ioc hc hcM k) (by rwa [hsin])

private lemma exists_arcsin_div_pow_lt (c M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, Real.arcsin ((c / 2 ^ k) / M) < δ := by
  have htend : Tendsto (fun k : ℕ ↦ (c / M) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (c / M)
  have hsin : Tendsto (fun k : ℕ ↦ Real.arcsin ((c / 2 ^ k) / M)) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ Real.arcsin ((c / 2 ^ k) / M)) =
        Real.arcsin ∘ (fun k : ℕ ↦ (c / M) * (1 / 2 : ℝ) ^ k) from
      funext fun k ↦ by dsimp only [Function.comp_def]; congr 1; simp [div_eq_mul_inv]; ring]
    simpa [Real.arcsin_zero] using (Real.continuousAt_arcsin (x := 0)).tendsto.comp htend
  exact (hsin.eventually (gt_mem_nhds hδ)).exists

private lemma sector_margin_of_mem_iUnion {a b θ : ℝ}
    (hθ : θ ∈ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - a)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - b)) :
    ∃ η ∈ Set.Ioc 0 (Real.pi / 2), ∀ φ ∈ Set.Icc a b, Real.sin η ≤ Real.cos (θ + φ) := by
  obtain ⟨n, hn1, hn2⟩ := Set.mem_iUnion.mp hθ
  let η : ℝ := min (min (θ - (2 * (n : ℝ) * Real.pi - Real.pi / 2 - a))
    ((2 * (n : ℝ) * Real.pi + Real.pi / 2 - b) - θ)) (Real.pi / 2)
  have hη : η ∈ Set.Ioc 0 (Real.pi / 2) :=
    ⟨lt_min (lt_min (sub_pos.mpr hn1) (sub_pos.mpr hn2)) Real.pi_div_two_pos, min_le_right _ _⟩
  have hη1 : η ≤ θ - (2 * (n : ℝ) * Real.pi - Real.pi / 2 - a) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (2 * (n : ℝ) * Real.pi + Real.pi / 2 - b) - θ :=
    (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨η, hη, fun φ ⟨hlo, hhi⟩ ↦ cos_ge_of_mem_sector hη ⟨n, by linarith, by linarith⟩⟩

private lemma false_of_outside_angle_range {θ a b η φ₁ φ₂ : ℝ} (hdiff : b - a < Real.pi)
    (hθ : θ ∉ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - a)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - b))
    (hφ₁ : a ≤ φ₁ ∧ φ₁ < a + η / 2) (hφ₂ : b - η / 2 < φ₂ ∧ φ₂ ≤ b)
    (hs₁ : ∃ m : ℤ, θ + φ₁ ∈ Set.Icc (2 * (m : ℝ) * Real.pi - (Real.pi / 2 - η))
      (2 * (m : ℝ) * Real.pi + (Real.pi / 2 - η)))
    (hs₂ : ∃ m : ℤ, θ + φ₂ ∈ Set.Icc (2 * (m : ℝ) * Real.pi - (Real.pi / 2 - η))
      (2 * (m : ℝ) * Real.pi + (Real.pi / 2 - η))) : False := by
  have hη_pos : 0 < η := by linarith [hφ₁.1, hφ₁.2]
  obtain ⟨k, hk1, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (Real.pi / 2 - b)
  rw [zsmul_eq_mul, mul_comm (k : ℝ) (2 * Real.pi)] at hk1; rcases hk1 with ⟨hk1_lo, hk1_hi⟩
  let θ' : ℝ := θ + 2 * Real.pi * (k : ℝ)
  have hθ'_le : θ' ≤ 3 * Real.pi / 2 - a := by
    by_contra hgt; push Not at hgt
    exact hθ (Set.mem_iUnion.mpr ⟨1 - k, by push_cast; constructor <;> linarith⟩)
  dsimp only [θ'] at hθ'_le
  obtain ⟨m₁, hm₁_lo, hm₁_hi⟩ := hs₁; obtain ⟨m₂, hm₂_lo, hm₂_hi⟩ := hs₂
  have hm_minus_eq : m₁ + k = 0 := by
    have h1 : ((m₁ + k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.pi_pos, hη_pos, hm₁_lo, hθ'_le, hφ₁.2]
    have h2 : ((-1 : ℤ) : ℝ) < ((m₁ + k : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.pi_pos, hm₁_hi, hk1_lo, hφ₁.1, hdiff, hη_pos]
    have := Int.cast_lt.mp h1; have := Int.cast_lt.mp h2; omega
  have hm_plus_eq : m₂ + k = 1 := by
    have h1 : ((0 : ℤ) : ℝ) < ((m₂ + k : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.pi_pos, hη_pos, hm₂_hi, hk1_lo, hφ₂.1]
    have h2 : ((m₂ + k : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.pi_pos, hm₂_lo, hθ'_le, hφ₂.2, hdiff, hη_pos]
    have := Int.cast_lt.mp h1; have := Int.cast_lt.mp h2; omega
  have h₁ : (m₁ : ℝ) = -(k : ℝ) := by exact_mod_cast eq_neg_of_add_eq_zero_left hm_minus_eq
  have h₂ : (m₂ : ℝ) = 1 - (k : ℝ) := by exact_mod_cast (by omega : m₂ = 1 - k)
  rw [h₁] at hm₁_hi; rw [h₂] at hm₂_lo; linarith [hη_pos, hdiff, hφ₁.1, hφ₂.2]

private lemma false_of_ess_phase_bounds {μ : Measure Euclid3} {ι : Type*} {β : Euclid3 → ι → ℝ}
    {a b θ η : ℝ} (hdiff : b - a < Real.pi) (hη : η ∈ Set.Ioc 0 (Real.pi / 2))
    (hθ : θ ∉ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - a)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - b))
    (hbounds : ∀ᵐ x ∂μ, ∀ i : ι, β x i ∈ Set.Icc a b)
    (hsec : ∀ᵐ x ∂μ, ∀ i : ι, ∃ m : ℤ, θ + β x i ∈ Set.Icc (2 * (m : ℝ) * Real.pi -
      (Real.pi / 2 - η)) (2 * (m : ℝ) * Real.pi + (Real.pi / 2 - η)))
    (hmin : ∀ ε > 0, μ {x | ∃ i : ι, β x i < a + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | ∃ i : ι, b - ε < β x i} ≠ 0) : False := by
  have hfull := ae_iff.mp (hbounds.and hsec)
  have hex₁ : ∃ x i, β x i < a + η / 2 ∧ β x i ∈ Set.Icc a b ∧ ∃ m : ℤ,
      θ + β x i ∈ Set.Icc (2 * (m : ℝ) * Real.pi - (Real.pi / 2 - η))
        (2 * (m : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
    by_contra hno; push Not at hno
    refine hmin (η / 2) (half_pos hη.1) (measure_mono_null ?_ hfull)
    rintro x ⟨i, hi⟩ hf; obtain ⟨m, hm⟩ := hf.2 i; exact hno x i hi (hf.1 i) m hm
  have hex₂ : ∃ x i, b - η / 2 < β x i ∧ β x i ∈ Set.Icc a b ∧ ∃ m : ℤ,
      θ + β x i ∈ Set.Icc (2 * (m : ℝ) * Real.pi - (Real.pi / 2 - η))
        (2 * (m : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
    by_contra hno; push Not at hno
    refine hmax (η / 2) (half_pos hη.1) (measure_mono_null ?_ hfull)
    rintro x ⟨i, hi⟩ hf; obtain ⟨m, hm⟩ := hf.2 i; exact hno x i hi (hf.1 i) m hm
  obtain ⟨_, _, h₁, ⟨h₁', _⟩, s₁⟩ := hex₁; obtain ⟨_, _, h₂, ⟨_, h₂'⟩, s₂⟩ := hex₂
  exact false_of_outside_angle_range hdiff hθ ⟨h₁', h₁⟩ ⟨h₂, h₂'⟩ s₁ s₂

private lemma ess_attain_lt_of_isOpen_continuousOn {D : Set Euclid3} {f : Euclid3 → ℝ}
    (hD : IsOpen D) (hcont : ContinuousOn f D) {x₀ : Euclid3} (hx₀ : x₀ ∈ D) :
    ∀ ε > 0, volume.restrict D {x | f x < f x₀ + ε} ≠ 0 := by
  intro ε hε
  have hmem : D ∩ {x | f x < f x₀ + ε} ∈ 𝓝 x₀ := Filter.inter_mem (hD.mem_nhds hx₀)
    ((hcont.continuousAt (hD.mem_nhds hx₀)).preimage_mem_nhds (Iio_mem_nhds (by linarith)))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
  have hpos : 0 < volume.restrict D (Metric.ball x₀ r) := by
    rw [Measure.restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr (hsub.trans Set.inter_subset_left)]
    exact Metric.measure_ball_pos volume x₀ hr
  exact ne_of_gt (hpos.trans_le (measure_mono (hsub.trans Set.inter_subset_right)))

private lemma ess_attain_gt_of_isOpen_continuousOn {D : Set Euclid3} {f : Euclid3 → ℝ}
    (hD : IsOpen D) (hcont : ContinuousOn f D) {x₀ : Euclid3} (hx₀ : x₀ ∈ D) :
    ∀ ε > 0, volume.restrict D {x | f x₀ - ε < f x} ≠ 0 := by
  intro ε hε
  have hsub : {x | f x₀ - ε < f x} = {x | -f x < -f x₀ + ε} := by
    ext x; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsub]; exact ess_attain_lt_of_isOpen_continuousOn hD hcont.neg hx₀ ε hε

private lemma cos_pos_iff_of_mem_Icc_pi {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    0 < Real.cos θ ↔ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  refine ⟨fun hcos ↦ ?_, fun h ↦ Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using h)⟩
  by_contra hnot; rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · have := Real.cos_nonneg_of_mem_Icc (show θ + Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
      from ⟨by linarith [hθ.1], by linarith⟩)
    rw [Real.cos_add_pi] at this; linarith
  · have := Real.cos_nonneg_of_mem_Icc (show Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
      from ⟨by linarith [hθ.2], by linarith⟩)
    rw [Real.cos_pi_sub] at this; linarith

private lemma cos_neg_iff_of_mem_Icc_pi {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.cos θ < 0 ↔
      θ ∈ Set.Ico (-Real.pi) (-Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi := by
  constructor
  · intro hcos; by_contra hnot
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_or, not_and_or, not_le, not_lt] at hnot
    have h1 : -(Real.pi / 2) ≤ θ := by
      have : -Real.pi / 2 ≤ θ := hnot.1.elim (fun h ↦ absurd hθ.1 (not_le.mpr h)) id; linarith
    linarith [Real.cos_nonneg_of_mem_Icc
      ⟨h1, hnot.2.elim id (fun h ↦ absurd hθ.2 (not_le.mpr h))⟩]
  · rintro (h | h)
    · have hp := Real.cos_pos_of_mem_Ioo (show θ + Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
        from ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2]⟩)
      rw [Real.cos_add_pi] at hp; linarith
    · have hp := Real.cos_pos_of_mem_Ioo (show Real.pi - θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
        from ⟨by linarith [h.2, Real.pi_pos], by linarith [h.1]⟩)
      rw [Real.cos_pi_sub] at hp; linarith

end AngularHelpers

section EllipticScalarFields

/-- A complex scalar field belongs to $L^\infty(\mu)$ when a.e. strongly measurable with
finite essential supremum. -/
def MemScalarLInfOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : Prop :=
  AEStronglyMeasurable ξ μ ∧ essSup (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ < ⊤

/-- Specialization of `MemScalarLInfOn` to `volume.restrict D`. -/
abbrev MemScalarLInf (D : Set Euclid3) (ξ : Euclid3 → ℂ) : Prop :=
  MemScalarLInfOn (volume.restrict D) ξ

/-- Essential-supremum $L^\infty(\mu)$ norm of a complex scalar field. -/
def scalarLInfNormOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : ℝ :=
  (essSup (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ).toReal

/-- Specialization of `scalarLInfNormOn` to `volume.restrict D`. -/
abbrev scalarLInfNorm (D : Set Euclid3) (ξ : Euclid3 → ℂ) : ℝ :=
  scalarLInfNormOn (volume.restrict D) ξ

/-- Essential infimum of the modulus of a complex scalar field with respect to `μ`. -/
def scalarEssInfOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : ℝ≥0∞ :=
  essInf (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ

/-- Specialization of `scalarEssInfOn` to `volume.restrict D`. -/
abbrev scalarEssInf (D : Set Euclid3) (ξ : Euclid3 → ℂ) : ℝ≥0∞ :=
  scalarEssInfOn (volume.restrict D) ξ

/-- Unfolding lemma for `MemScalarLInfOn`. -/
lemma memScalarLInfOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : MemScalarLInfOn μ ξ ↔
    AEStronglyMeasurable ξ μ ∧ essSup (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ < ⊤ := Iff.rfl

/-- Unfolding lemma for `MemScalarLInf`. -/
lemma memScalarLInf_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) :
    MemScalarLInf D ξ ↔ MemScalarLInfOn (volume.restrict D) ξ := Iff.rfl

/-- Unfolding lemma for `scalarLInfNormOn`. -/
lemma scalarLInfNormOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    scalarLInfNormOn μ ξ = (essSup (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ).toReal := rfl

/-- Unfolding lemma for `scalarLInfNorm`. -/
lemma scalarLInfNorm_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) :
    scalarLInfNorm D ξ = scalarLInfNormOn (volume.restrict D) ξ := rfl

/-- Unfolding lemma for `scalarEssInfOn`. -/
lemma scalarEssInfOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    scalarEssInfOn μ ξ = essInf (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ := rfl

/-- Unfolding lemma for `scalarEssInf`. -/
lemma scalarEssInf_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) :
    scalarEssInf D ξ = scalarEssInfOn (volume.restrict D) ξ := rfl

/-- Equivalence between scalar $L^\infty(\mu)$ and $1 \times 1$ tensor $L^\infty(\mu)$. -/
lemma memScalarLInfOn_iff_tensor_one (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    MemScalarLInfOn μ ξ ↔ MemTensorLInfOn μ (fun x (_ _ : Fin 1) ↦ ξ x) :=
  (memTensorLInfOn_one_iff (fun x (_ _ : Fin 1) ↦ ξ x)).symm

/-- Equality between `scalarLInfNormOn` and the $1 \times 1$ `tensorLInfNormOn`. -/
lemma scalarLInfNormOn_eq_tensorLInfNormOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    scalarLInfNormOn μ ξ = tensorLInfNormOn μ (fun x (_ _ : Fin 1) ↦ ξ x) :=
  (tensorLInfNormOn_one (fun x (_ _ : Fin 1) ↦ ξ x)).symm

/-- Nonnegativity of `scalarLInfNormOn`. -/
lemma scalarLInfNormOn_nonneg (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    0 ≤ scalarLInfNormOn μ ξ := ENNReal.toReal_nonneg

/-- Pointwise modulus bound by `scalarLInfNormOn` almost everywhere for `MemScalarLInfOn`. -/
lemma ae_norm_le_scalarLInfNormOn {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    (hξ : MemScalarLInfOn μ ξ) : ∀ᵐ x ∂μ, ‖ξ x‖ ≤ scalarLInfNormOn μ ξ := by
  filter_upwards [ENNReal.ae_le_essSup (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) (μ := μ)] with x hx
  simpa [scalarLInfNormOn] using ENNReal.toReal_mono hξ.2.ne hx

/-- If `μ ≠ 0` and `ξ ∈ L^\infty(\mu)`, any a.e. lower bound `c ≤ ‖ξ x‖` satisfies
`c ≤ scalarLInfNormOn μ ξ`. -/
lemma le_scalarLInfNormOn_of_ae_ge {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hξ : MemScalarLInfOn μ ξ) {c : ℝ} (hc : ∀ᵐ x ∂μ, c ≤ ‖ξ x‖) :
    c ≤ scalarLInfNormOn μ ξ := by
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hcx, hnx⟩ := (hc.and (ae_norm_le_scalarLInfNormOn hξ)).exists; exact hcx.trans hnx

/-- Strict positivity of `scalarEssInfOn μ ξ` is equivalent to a positive a.e. lower bound. -/
lemma scalarEssInfOn_pos_iff (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    0 < scalarEssInfOn μ ξ ↔ ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, ξ_inf ≤ ‖ξ x‖ := by
  constructor
  · intro hpos; let a : ℝ≥0∞ := min (scalarEssInfOn μ ξ) 1
    refine ⟨a.toReal, ENNReal.toReal_pos (lt_min hpos zero_lt_one).ne'
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne, ?_⟩
    filter_upwards [ae_essInf_le (μ := μ) (f := fun x ↦ (‖ξ x‖₊ : ℝ≥0∞))] with x hx
    have hle : a ≤ (‖ξ x‖₊ : ℝ≥0∞) := (min_le_left _ _).trans hx
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
  · rintro ⟨ξ_inf, hpos, hae⟩
    exact (ENNReal.ofReal_pos.mpr hpos).trans_le (le_essInf_of_ae_le _ (hae.mono fun _ hx ↦ by
      simpa [eNorm_eq_nnNorm] using ENNReal.ofReal_le_ofReal hx))

/-- Almost-everywhere polar representation `ξ x = ‖ξ x‖ * exp (I * φ x)`. -/
def IsScalarPolarRepOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (φ : Euclid3 → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ξ x = (‖ξ x‖ : ℂ) * Complex.exp (Complex.I * φ x)

/-- Specialization of `IsScalarPolarRepOn` to `volume.restrict D`. -/
abbrev IsScalarPolarRep (D : Set Euclid3) (ξ : Euclid3 → ℂ) (φ : Euclid3 → ℝ) : Prop :=
  IsScalarPolarRepOn (volume.restrict D) ξ φ

/-- Unfolding lemma for `IsScalarPolarRepOn`. -/
lemma isScalarPolarRepOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (φ : Euclid3 → ℝ) :
    IsScalarPolarRepOn μ ξ φ ↔
      ∀ᵐ x ∂μ, ξ x = (‖ξ x‖ : ℂ) * Complex.exp (Complex.I * φ x) := Iff.rfl

/-- Unfolding lemma for `IsScalarPolarRep`. -/
lemma isScalarPolarRep_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) (φ : Euclid3 → ℝ) :
    IsScalarPolarRep D ξ φ ↔ IsScalarPolarRepOn (volume.restrict D) ξ φ := Iff.rfl

/-- Canonical polar phase given by `Complex.arg ∘ ξ`. -/
lemma isScalarPolarRepOn_arg (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    IsScalarPolarRepOn μ ξ (fun x ↦ Complex.arg (ξ x)) := ae_of_all _ fun x ↦ by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ξ x)]
  rw [mul_comm (Complex.arg (ξ x) : ℂ) Complex.I]

/-- `θ` is a scalar ellipticity direction of `ξ` with coercivity `ξ_minus > 0` a.e. -/
def IsEllipticScalarWithOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (θ ξ_minus : ℝ) : Prop :=
  0 < ξ_minus ∧ ∀ᵐ x ∂μ, ξ_minus ≤ Complex.re (Complex.exp (Complex.I * θ) * ξ x)

/-- Specialization of `IsEllipticScalarWithOn` to `volume.restrict D`. -/
abbrev IsEllipticScalarWith (D : Set Euclid3) (ξ : Euclid3 → ℂ) (θ ξ_minus : ℝ) : Prop :=
  IsEllipticScalarWithOn (volume.restrict D) ξ θ ξ_minus

/-- `θ` is an ellipticity direction of `ξ` with respect to `μ`. -/
def IsEllipticScalarDirOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (θ : ℝ) : Prop :=
  ∃ ξ_minus : ℝ, IsEllipticScalarWithOn μ ξ θ ξ_minus

/-- Specialization of `IsEllipticScalarDirOn` to `volume.restrict D`. -/
abbrev IsEllipticScalarDir (D : Set Euclid3) (ξ : Euclid3 → ℂ) (θ : ℝ) : Prop :=
  IsEllipticScalarDirOn (volume.restrict D) ξ θ

/-- `ξ` is elliptic w.r.t. `μ` when `ξ ∈ L^\infty(\mu)` and admits an ellipticity direction. -/
def IsEllipticScalarOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : Prop :=
  MemScalarLInfOn μ ξ ∧ ∃ θ : ℝ, IsEllipticScalarDirOn μ ξ θ

/-- Specialization of `IsEllipticScalarOn` to `volume.restrict D`. -/
abbrev IsEllipticScalar (D : Set Euclid3) (ξ : Euclid3 → ℂ) : Prop :=
  IsEllipticScalarOn (volume.restrict D) ξ

/-- The $\Theta$-set of `ξ` w.r.t. `μ`: all ellipticity directions in `[-π, π]`. -/
def thetaSetScalarOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : Set ℝ :=
  {θ ∈ Set.Icc (-Real.pi) Real.pi | IsEllipticScalarDirOn μ ξ θ}

/-- Specialization of `thetaSetScalarOn` to `volume.restrict D`. -/
abbrev thetaSetScalar (D : Set Euclid3) (ξ : Euclid3 → ℂ) : Set ℝ :=
  thetaSetScalarOn (volume.restrict D) ξ

/-- Unfolding lemma for `IsEllipticScalarWithOn`. -/
lemma isEllipticScalarWithOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (θ ξ_minus : ℝ) :
    IsEllipticScalarWithOn μ ξ θ ξ_minus ↔
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ξ_minus ≤ Complex.re (Complex.exp (Complex.I * θ) * ξ x) := Iff.rfl

/-- Unfolding lemma for `IsEllipticScalarWith`. -/
lemma isEllipticScalarWith_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) (θ ξ_minus : ℝ) :
    IsEllipticScalarWith D ξ θ ξ_minus ↔
      IsEllipticScalarWithOn (volume.restrict D) ξ θ ξ_minus := Iff.rfl

/-- Unfolding lemma for `IsEllipticScalarDirOn`. -/
lemma isEllipticScalarDirOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (θ : ℝ) :
    IsEllipticScalarDirOn μ ξ θ ↔ ∃ ξ_minus : ℝ, IsEllipticScalarWithOn μ ξ θ ξ_minus := Iff.rfl

/-- Unfolding lemma for `IsEllipticScalarDir`. -/
lemma isEllipticScalarDir_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) (θ : ℝ) :
    IsEllipticScalarDir D ξ θ ↔ IsEllipticScalarDirOn (volume.restrict D) ξ θ := Iff.rfl

/-- Unfolding lemma for `IsEllipticScalarOn`. -/
lemma isEllipticScalarOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) : IsEllipticScalarOn μ ξ ↔
    MemScalarLInfOn μ ξ ∧ ∃ θ : ℝ, IsEllipticScalarDirOn μ ξ θ := Iff.rfl

/-- Unfolding lemma for `IsEllipticScalar`. -/
lemma isEllipticScalar_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) :
    IsEllipticScalar D ξ ↔ IsEllipticScalarOn (volume.restrict D) ξ := Iff.rfl

/-- Unfolding lemma for `thetaSetScalarOn`. -/
lemma thetaSetScalarOn_def (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    thetaSetScalarOn μ ξ = {θ ∈ Set.Icc (-Real.pi) Real.pi | IsEllipticScalarDirOn μ ξ θ} := rfl

/-- Unfolding lemma for `thetaSetScalar`. -/
lemma thetaSetScalar_def (D : Set Euclid3) (ξ : Euclid3 → ℂ) :
    thetaSetScalar D ξ = thetaSetScalarOn (volume.restrict D) ξ := rfl

/-- Membership characterization for `thetaSetScalarOn`. -/
@[simp, grind =] lemma mem_thetaSetScalarOn_iff {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {θ : ℝ} :
    θ ∈ thetaSetScalarOn μ ξ ↔
      θ ∈ Set.Icc (-Real.pi) Real.pi ∧ IsEllipticScalarDirOn μ ξ θ := Iff.rfl

/-- Membership characterization for `thetaSetScalar`. -/
@[grind =] lemma mem_thetaSetScalar_iff {D : Set Euclid3} {ξ : Euclid3 → ℂ} {θ : ℝ} :
    θ ∈ thetaSetScalar D ξ ↔ θ ∈ Set.Icc (-Real.pi) Real.pi ∧ IsEllipticScalarDir D ξ θ := Iff.rfl

/-- Equivalence between scalar ellipticity with `(θ, ξ_minus)` and $1 \times 1$ tensor ellipticity
of `fun x _ _ ↦ ξ x`. -/
lemma isEllipticScalarWithOn_iff_tensor_one (μ : Measure Euclid3) (ξ : Euclid3 → ℂ)
    (θ ξ_minus : ℝ) : IsEllipticScalarWithOn μ ξ θ ξ_minus ↔
      IsEllipticityDirectionWithOn μ (fun x (_ _ : Fin 1) ↦ ξ x) θ ξ_minus :=
  (isEllipticityDirectionWithOn_one_iff (fun x (_ _ : Fin 1) ↦ ξ x) θ ξ_minus).symm

/-- Equivalence between scalar ellipticity direction and $1 \times 1$ tensor ellipticity. -/
lemma isEllipticScalarDirOn_iff_tensor_one (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) (θ : ℝ) :
    IsEllipticScalarDirOn μ ξ θ ↔ IsEllipticityDirectionOn μ (fun x (_ _ : Fin 1) ↦ ξ x) θ :=
  exists_congr fun _ ↦ isEllipticScalarWithOn_iff_tensor_one μ ξ θ _

/-- Equivalence between scalar ellipticity and $1 \times 1$ tensor ellipticity. -/
lemma isEllipticScalarOn_iff_tensor_one (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    IsEllipticScalarOn μ ξ ↔ IsEllipticTensorOn μ (fun x (_ _ : Fin 1) ↦ ξ x) :=
  and_congr (memScalarLInfOn_iff_tensor_one μ ξ)
    (exists_congr fun θ ↦ isEllipticScalarDirOn_iff_tensor_one μ ξ θ)

/-- Equality between the scalar $\Theta$-set of `ξ` and the $1 \times 1$ tensor $\Theta$-set. -/
lemma thetaSetScalarOn_eq_thetaSetOn (μ : Measure Euclid3) (ξ : Euclid3 → ℂ) :
    thetaSetScalarOn μ ξ = thetaSetOn μ (fun x (_ _ : Fin 1) ↦ ξ x) := by
  ext θ; exact and_congr_right fun _ ↦ isEllipticScalarDirOn_iff_tensor_one μ ξ θ

/-- Polar characterization of `IsEllipticScalarWithOn` under an a.e. polar representation. -/
lemma isEllipticScalarWithOn_iff_polar {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hφ : IsScalarPolarRepOn μ ξ φ) (θ ξ_minus : ℝ) :
    IsEllipticScalarWithOn μ ξ θ ξ_minus ↔
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ξ_minus ≤ ‖ξ x‖ * Real.cos (θ + φ x) := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [h, hφ] with x hx hpx <;>
    have heq : Complex.re (Complex.exp (Complex.I * θ) * ξ x) = ‖ξ x‖ * Real.cos (θ + φ x) := by
      conv_lhs => rw [hpx]; exact re_exp_I_mul_polar ‖ξ x‖ θ (φ x)
  · rwa [← heq]
  · rwa [heq]

/-- Polar characterization of `IsEllipticScalarDirOn` under an a.e. polar representation. -/
lemma isEllipticScalarDirOn_iff_polar {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hφ : IsScalarPolarRepOn μ ξ φ) (θ : ℝ) :
    IsEllipticScalarDirOn μ ξ θ ↔
      ∃ ξ_minus : ℝ, 0 < ξ_minus ∧ ∀ᵐ x ∂μ, ξ_minus ≤ ‖ξ x‖ * Real.cos (θ + φ x) :=
  exists_congr fun _ ↦ isEllipticScalarWithOn_iff_polar hφ θ _

/-- Invariance of `IsEllipticScalarDirOn` under shifts by integer multiples of $2\pi$. -/
lemma isEllipticScalarDirOn_add_two_pi_mul_int_iff {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {θ : ℝ} (m : ℤ) :
    IsEllipticScalarDirOn μ ξ (θ + 2 * Real.pi * (m : ℝ)) ↔ IsEllipticScalarDirOn μ ξ θ := by
  simp_rw [isEllipticScalarDirOn_iff_tensor_one]
  exact isEllipticityDirectionOn_add_two_pi_mul_int_iff m

private lemma scalar_sector_of_ellipticWith {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hmem : MemScalarLInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ)
    {θ ξ_minus : ℝ} (hwith : IsEllipticScalarWithOn μ ξ θ ξ_minus) (k : ℕ) :
    let η : ℝ := Real.arcsin ((ξ_minus / 2 ^ k) / scalarLInfNormOn μ ξ)
    η ∈ Set.Ioc 0 (Real.pi / 2) ∧ ∀ᵐ x ∂μ, ∃ n : ℤ,
      θ + φ x ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
        (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  have hpol := (isEllipticScalarWithOn_iff_polar hφ θ ξ_minus).mp hwith
  have hle_sup := le_scalarLInfNormOn_of_ae_ge hμ hmem
    (hpol.2.mono fun _ hx ↦ hx.trans (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)))
  refine ⟨arcsin_div_pow_mem_Ioc hpol.1 hle_sup k, ?_⟩
  filter_upwards [hpol.2, ae_norm_le_scalarLInfNormOn hmem] with x hx hnx
  exact sector_of_cos_bound hpol.1 hle_sup (norm_nonneg _) hnx hx k

/-- Characterization of scalar ellipticity via strictly positive essential infimum and uniform
angular containment in a closed half-plane not containing the origin. -/
theorem ellipticScalarOn_iff_essInf_and_angle {μ : Measure Euclid3} (hμ : μ ≠ 0)
    {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ} (hmem : MemScalarLInfOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) :
    IsEllipticScalarOn μ ξ ↔
      0 < scalarEssInfOn μ ξ ∧ ∃ θ : ℝ, ∃ η ∈ Set.Ioc 0 (Real.pi / 2), ∀ᵐ x ∂μ, ∃ n : ℤ,
        θ + φ x ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
          (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  constructor
  · rintro ⟨_, θ, ξ_minus, hwith⟩
    have hpol := (isEllipticScalarWithOn_iff_polar hφ θ ξ_minus).mp hwith
    have hess : 0 < scalarEssInfOn μ ξ := (scalarEssInfOn_pos_iff μ ξ).mpr ⟨ξ_minus, hpol.1,
      hpol.2.mono fun _ hx ↦ hx.trans (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _))⟩
    obtain ⟨hη, hsec⟩ := scalar_sector_of_ellipticWith hμ hmem hφ hwith 0
    exact ⟨hess, θ, _, hη, hsec⟩
  · rintro ⟨hess, θ, η, hη, hsec⟩
    obtain ⟨ξ_inf, hξ_pos, hξ_ae⟩ := (scalarEssInfOn_pos_iff μ ξ).mp hess
    have hsin_pos : 0 < Real.sin η :=
      Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans_lt (by linarith [Real.pi_pos]))
    refine ⟨hmem, θ, ξ_inf * Real.sin η, (isEllipticScalarWithOn_iff_polar hφ θ _).mpr
      ⟨mul_pos hξ_pos hsin_pos, ?_⟩⟩
    filter_upwards [hξ_ae, hsec] with x hx hnx
    exact mul_le_mul hx (cos_ge_of_mem_sector hη hnx) hsin_pos.le (norm_nonneg _)

/-- For any elliptic scalar field and any `δ > 0`, the half-plane angular margin `η` can be chosen
strictly inside `(0, min δ (π / 2))`. -/
theorem ellipticScalarOn_eta_arbitrarily_small {μ : Measure Euclid3} (hμ : μ ≠ 0)
    {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ} (hEll : IsEllipticScalarOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, ∃ η ∈ Set.Ioo 0 (min δ (Real.pi / 2)), ∀ᵐ x ∂μ, ∃ n : ℤ,
      θ + φ x ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
        (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  obtain ⟨hmem, θ, ξ_minus, hwith⟩ := hEll
  obtain ⟨k, hk⟩ :=
    exists_arcsin_div_pow_lt ξ_minus (scalarLInfNormOn μ ξ) (lt_min hδ Real.pi_div_two_pos)
  obtain ⟨hη, hsec⟩ := scalar_sector_of_ellipticWith hμ hmem hφ hwith k
  exact ⟨θ, _, ⟨hη.1, hk⟩, hsec⟩

/-- Every angle in the open intervals `⋃ n : ℤ, (2nπ - π/2 - φ_-, 2nπ + π/2 - φ_+)` is an
ellipticity direction when `0 < scalarEssInfOn μ ξ` and `φ x ∈ [φ_-, φ_+]` a.e. -/
theorem isEllipticScalarDirOn_of_phase_bounds {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hess : 0 < scalarEssInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ)
    {φ_minus φ_plus : ℝ} (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus)
    {θ : ℝ} (hθ : θ ∈ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - φ_minus)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - φ_plus)) :
    IsEllipticScalarDirOn μ ξ θ := by
  obtain ⟨η, hη, hcos⟩ := sector_margin_of_mem_iUnion hθ
  obtain ⟨ξ_inf, hξ_pos, hξ_ae⟩ := (scalarEssInfOn_pos_iff μ ξ).mp hess
  have hsin_pos : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans_lt (by linarith [Real.pi_pos]))
  refine ⟨ξ_inf * Real.sin η, (isEllipticScalarWithOn_iff_polar hφ θ _).mpr
    ⟨mul_pos hξ_pos hsin_pos, ?_⟩⟩
  filter_upwards [hξ_ae, hbounds] with x hx hbx
  exact mul_le_mul hx (hcos (φ x) hbx) hsin_pos.le (norm_nonneg _)

/-- A scalar field `ξ ∈ L^\infty(\mu)` with `0 < scalarEssInfOn μ ξ` and a.e. phase in
`[φ_-, φ_+]` with `φ_+ - φ_- < π` is elliptic. -/
theorem ellipticScalarOn_of_phase_bounds {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hmem : MemScalarLInfOn μ ξ) (hess : 0 < scalarEssInfOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus) (hdiff : φ_plus - φ_minus < Real.pi) :
    IsEllipticScalarOn μ ξ :=
  ⟨hmem, -(φ_minus + φ_plus) / 2, isEllipticScalarDirOn_of_phase_bounds hess hφ hbounds
    (Set.mem_iUnion.mpr ⟨0, by push_cast; constructor <;> linarith⟩)⟩

/-- Under essential attainment of `φ_-` and `φ_+`, there is no scalar ellipticity direction
outside `⋃ n : ℤ, (2nπ - π/2 - φ_-, 2nπ + π/2 - φ_+)`. -/
theorem not_isEllipticScalarDirOn_of_ess_phase_bounds {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hmem : MemScalarLInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ)
    {φ_minus φ_plus : ℝ} (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus)
    (hdiff : φ_plus - φ_minus < Real.pi)
    (hmin : ∀ ε > 0, μ {x | φ x < φ_minus + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | φ_plus - ε < φ x} ≠ 0)
    {θ : ℝ} (hθ : θ ∉ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - φ_minus)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - φ_plus)) :
    ¬ IsEllipticScalarDirOn μ ξ θ := by
  intro ⟨ξ_minus, hwith⟩; have hμ : μ ≠ 0 := fun h0 ↦ hmin 1 zero_lt_one (by simp [h0])
  obtain ⟨hη, hsec⟩ := scalar_sector_of_ellipticWith hμ hmem hφ hwith 0
  refine false_of_ess_phase_bounds (ι := Unit) (β := fun x _ ↦ φ x) hdiff hη hθ
    (hbounds.mono fun _ h _ ↦ h) (hsec.mono fun _ h _ ↦ h) ?_ ?_
  · intro ε hε hz; refine hmin ε hε (measure_mono_null ?_ hz); exact fun x hx ↦ ⟨(), hx⟩
  · intro ε hε hz; refine hmax ε hε (measure_mono_null ?_ hz); exact fun x hx ↦ ⟨(), hx⟩

/-- Continuous-phase corollary on an open domain `D`: if `φ` is continuous on `D` and attains
`φ_-` and `φ_+` at points of `D`, there is no scalar ellipticity direction outside
`⋃ n : ℤ, (2nπ - π/2 - φ_-, 2nπ + π/2 - φ_+)`. -/
theorem not_isEllipticScalarDir_of_continuousOn {D : Set Euclid3} (hD : IsOpen D)
    {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ} (hmem : MemScalarLInf D ξ)
    (hφ : IsScalarPolarRep D ξ φ) (hcont : ContinuousOn φ D) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂(volume.restrict D), φ x ∈ Set.Icc φ_minus φ_plus)
    (hdiff : φ_plus - φ_minus < Real.pi)
    (hx_minus : ∃ x_minus ∈ D, φ x_minus = φ_minus) (hx_plus : ∃ x_plus ∈ D, φ x_plus = φ_plus)
    {θ : ℝ} (hθ : θ ∉ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - φ_minus)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - φ_plus)) :
    ¬ IsEllipticScalarDir D ξ θ := by
  obtain ⟨x_minus, hx_minus_mem, rfl⟩ := hx_minus; obtain ⟨x_plus, hx_plus_mem, rfl⟩ := hx_plus
  exact not_isEllipticScalarDirOn_of_ess_phase_bounds hmem hφ hbounds hdiff
    (ess_attain_lt_of_isOpen_continuousOn hD hcont hx_minus_mem)
    (ess_attain_gt_of_isOpen_continuousOn hD hcont hx_plus_mem) hθ

/-- Case 1 inclusion for the scalar $\Theta$-set when `φ_- ∈ (-3π/2, π/2]` and
`φ_+ ∈ [-π/2, 3π/2)`. -/
theorem thetaSetScalarOn_case1 {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ}
    (hess : 0 < scalarEssInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus)
    (hlo : φ_minus ∈ Set.Ioc (-3 * Real.pi / 2) (Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2)) :
    Set.Ioo (-Real.pi / 2 - φ_minus) (Real.pi / 2 - φ_plus) ⊆ thetaSetScalarOn μ ξ := fun θ hθ ↦
  ⟨⟨by linarith [hlo.2, hθ.1], by linarith [hhi.1, hθ.2]⟩, isEllipticScalarDirOn_of_phase_bounds
    hess hφ hbounds (Set.mem_iUnion.mpr ⟨0, by push_cast; constructor <;> linarith [hθ.1, hθ.2]⟩)⟩

/-- Case 1 equality for the scalar $\Theta$-set under essential attainment of `φ_-` and `φ_+`. -/
theorem thetaSetScalarOn_case1_eq {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ}
    (hmem : MemScalarLInfOn μ ξ) (hess : 0 < scalarEssInfOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus) (hdiff : φ_plus - φ_minus < Real.pi)
    (hlo : φ_minus ∈ Set.Ioc (-3 * Real.pi / 2) (Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2))
    (hmin : ∀ ε > 0, μ {x | φ x < φ_minus + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | φ_plus - ε < φ x} ≠ 0) :
    thetaSetScalarOn μ ξ = Set.Ioo (-Real.pi / 2 - φ_minus) (Real.pi / 2 - φ_plus) := by
  refine subset_antisymm ?_ (thetaSetScalarOn_case1 hess hφ hbounds hlo hhi)
  intro θ ⟨⟨hθ_lo, hθ_hi⟩, hdir⟩; by_contra hnot
  apply not_isEllipticScalarDirOn_of_ess_phase_bounds hmem hφ hbounds hdiff hmin hmax _ hdir
  rintro ⟨_, ⟨n, rfl⟩, hn1, hn2⟩; rcases lt_trichotomy n 0 with hn | rfl | hn
  · nlinarith [Real.pi_pos, hhi.1, show (n : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hn]
  · push_cast at hn1 hn2; exact hnot ⟨by linarith, by linarith⟩
  · nlinarith [Real.pi_pos, hlo.2, show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-- Case 2 inclusion for the scalar $\Theta$-set when `φ_-, φ_+ ∈ (-3π/2, -π/2)`. -/
theorem thetaSetScalarOn_case2 {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ}
    (hess : 0 < scalarEssInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus)
    (hlo : φ_minus ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2)) :
    Set.Ico (-Real.pi) (-3 * Real.pi / 2 - φ_plus) ∪
      Set.Ioc (-Real.pi / 2 - φ_minus) Real.pi ⊆ thetaSetScalarOn μ ξ := by
  rintro θ (⟨hθ₁, hθ₂⟩ | ⟨hθ₁, hθ₂⟩)
  · exact ⟨⟨hθ₁, by linarith [hhi.1, Real.pi_pos]⟩, isEllipticScalarDirOn_of_phase_bounds hess
      hφ hbounds (Set.mem_iUnion.mpr ⟨-1, by push_cast; constructor <;> linarith [hlo.1]⟩)⟩
  · exact ⟨⟨by linarith [hlo.2, Real.pi_pos], hθ₂⟩, isEllipticScalarDirOn_of_phase_bounds hess
      hφ hbounds (Set.mem_iUnion.mpr ⟨0, by push_cast; constructor <;> linarith [hhi.2]⟩)⟩

/-- Case 2 equality for the scalar $\Theta$-set under essential attainment of `φ_-` and `φ_+`. -/
theorem thetaSetScalarOn_case2_eq {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ}
    (hmem : MemScalarLInfOn μ ξ) (hess : 0 < scalarEssInfOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus) (hdiff : φ_plus - φ_minus < Real.pi)
    (hlo : φ_minus ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2))
    (hmin : ∀ ε > 0, μ {x | φ x < φ_minus + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | φ_plus - ε < φ x} ≠ 0) :
    thetaSetScalarOn μ ξ = Set.Ico (-Real.pi) (-3 * Real.pi / 2 - φ_plus) ∪
      Set.Ioc (-Real.pi / 2 - φ_minus) Real.pi := by
  refine subset_antisymm ?_ (thetaSetScalarOn_case2 hess hφ hbounds hlo hhi)
  intro θ ⟨⟨hθ_lo, hθ_hi⟩, hdir⟩; by_contra hnot
  apply not_isEllipticScalarDirOn_of_ess_phase_bounds hmem hφ hbounds hdiff hmin hmax _ hdir
  rintro ⟨_, ⟨n, rfl⟩, hn1, hn2⟩; rcases lt_or_ge n (-1) with hn_lt | hn_ge
  · nlinarith [Real.pi_pos, hhi.1, show (n : ℝ) ≤ -2 by exact_mod_cast Int.le_sub_one_of_lt hn_lt]
  · rcases eq_or_lt_of_le hn_ge with rfl | hn_gt
    · push_cast at hn1 hn2; exact hnot (Or.inl ⟨hθ_lo, by linarith⟩)
    · rcases eq_or_lt_of_le (by omega : 0 ≤ n) with hn0 | hn_pos
      · rw [← hn0] at hn1 hn2; push_cast at hn1 hn2; exact hnot (Or.inr ⟨by linarith, hθ_hi⟩)
      · nlinarith [Real.pi_pos, hlo.2, show (1 : ℝ) ≤ n by exact_mod_cast hn_pos]

/-- Case 3 inclusion for the scalar $\Theta$-set when `φ_-, φ_+ ∈ (π/2, 3π/2)`. -/
theorem thetaSetScalarOn_case3 {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ}
    (hess : 0 < scalarEssInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus)
    (hlo : φ_minus ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) :
    Set.Ico (-Real.pi) (Real.pi / 2 - φ_plus) ∪
      Set.Ioc (3 * Real.pi / 2 - φ_minus) Real.pi ⊆ thetaSetScalarOn μ ξ := by
  rintro θ (⟨hθ₁, hθ₂⟩ | ⟨hθ₁, hθ₂⟩)
  · exact ⟨⟨hθ₁, by linarith [hhi.1, Real.pi_pos]⟩, isEllipticScalarDirOn_of_phase_bounds hess
      hφ hbounds (Set.mem_iUnion.mpr ⟨0, by push_cast; constructor <;> linarith [hlo.1]⟩)⟩
  · exact ⟨⟨by linarith [hlo.2, Real.pi_pos], hθ₂⟩, isEllipticScalarDirOn_of_phase_bounds hess
      hφ hbounds (Set.mem_iUnion.mpr ⟨1, by push_cast; constructor <;> linarith [hhi.2]⟩)⟩

/-- Case 3 equality for the scalar $\Theta$-set under essential attainment of `φ_-` and `φ_+`. -/
theorem thetaSetScalarOn_case3_eq {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ}
    (hmem : MemScalarLInfOn μ ξ) (hess : 0 < scalarEssInfOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) {φ_minus φ_plus : ℝ}
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc φ_minus φ_plus) (hdiff : φ_plus - φ_minus < Real.pi)
    (hlo : φ_minus ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hmin : ∀ ε > 0, μ {x | φ x < φ_minus + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | φ_plus - ε < φ x} ≠ 0) :
    thetaSetScalarOn μ ξ = Set.Ico (-Real.pi) (Real.pi / 2 - φ_plus) ∪
      Set.Ioc (3 * Real.pi / 2 - φ_minus) Real.pi := by
  refine subset_antisymm ?_ (thetaSetScalarOn_case3 hess hφ hbounds hlo hhi)
  intro θ ⟨⟨hθ_lo, hθ_hi⟩, hdir⟩; by_contra hnot
  apply not_isEllipticScalarDirOn_of_ess_phase_bounds hmem hφ hbounds hdiff hmin hmax _ hdir
  rintro ⟨_, ⟨n, rfl⟩, hn1, hn2⟩; rcases lt_or_ge n 0 with hn_lt | hn_ge
  · nlinarith [Real.pi_pos, hhi.1, show (n : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hn_lt]
  · rcases eq_or_lt_of_le hn_ge with rfl | hn_gt
    · push_cast at hn1 hn2; exact hnot (Or.inl ⟨hθ_lo, by linarith⟩)
    · rcases eq_or_lt_of_le (by omega : 1 ≤ n) with hn1' | hn_gt1
      · rw [← hn1'] at hn1 hn2; push_cast at hn1 hn2; exact hnot (Or.inr ⟨by linarith, hθ_hi⟩)
      · nlinarith [Real.pi_pos, hlo.2, show (2 : ℝ) ≤ n by exact_mod_cast hn_gt1]

/-- Continuous-phase open-domain equality for Case 1 of the scalar $\Theta$-set. -/
theorem thetaSetScalar_case1_eq_of_continuousOn {D : Set Euclid3} (hD : IsOpen D)
    {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ} (hmem : MemScalarLInf D ξ)
    (hess : 0 < scalarEssInf D ξ) (hφ : IsScalarPolarRep D ξ φ) (hcont : ContinuousOn φ D)
    {φ_minus φ_plus : ℝ} (hbounds : ∀ᵐ x ∂(volume.restrict D), φ x ∈ Set.Icc φ_minus φ_plus)
    (hdiff : φ_plus - φ_minus < Real.pi)
    (hlo : φ_minus ∈ Set.Ioc (-3 * Real.pi / 2) (Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2))
    (hx_minus : ∃ x_minus ∈ D, φ x_minus = φ_minus) (hx_plus : ∃ x_plus ∈ D, φ x_plus = φ_plus) :
    thetaSetScalar D ξ = Set.Ioo (-Real.pi / 2 - φ_minus) (Real.pi / 2 - φ_plus) := by
  obtain ⟨_, hm, rfl⟩ := hx_minus; obtain ⟨_, hp, rfl⟩ := hx_plus
  exact thetaSetScalarOn_case1_eq hmem hess hφ hbounds hdiff hlo hhi
    (ess_attain_lt_of_isOpen_continuousOn hD hcont hm)
    (ess_attain_gt_of_isOpen_continuousOn hD hcont hp)

/-- Continuous-phase open-domain equality for Case 2 of the scalar $\Theta$-set. -/
theorem thetaSetScalar_case2_eq_of_continuousOn {D : Set Euclid3} (hD : IsOpen D)
    {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ} (hmem : MemScalarLInf D ξ)
    (hess : 0 < scalarEssInf D ξ) (hφ : IsScalarPolarRep D ξ φ) (hcont : ContinuousOn φ D)
    {φ_minus φ_plus : ℝ} (hbounds : ∀ᵐ x ∂(volume.restrict D), φ x ∈ Set.Icc φ_minus φ_plus)
    (hdiff : φ_plus - φ_minus < Real.pi)
    (hlo : φ_minus ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2))
    (hx_minus : ∃ x_minus ∈ D, φ x_minus = φ_minus) (hx_plus : ∃ x_plus ∈ D, φ x_plus = φ_plus) :
    thetaSetScalar D ξ = Set.Ico (-Real.pi) (-3 * Real.pi / 2 - φ_plus) ∪
      Set.Ioc (-Real.pi / 2 - φ_minus) Real.pi := by
  obtain ⟨_, hm, rfl⟩ := hx_minus; obtain ⟨_, hp, rfl⟩ := hx_plus
  exact thetaSetScalarOn_case2_eq hmem hess hφ hbounds hdiff hlo hhi
    (ess_attain_lt_of_isOpen_continuousOn hD hcont hm)
    (ess_attain_gt_of_isOpen_continuousOn hD hcont hp)

/-- Continuous-phase open-domain equality for Case 3 of the scalar $\Theta$-set. -/
theorem thetaSetScalar_case3_eq_of_continuousOn {D : Set Euclid3} (hD : IsOpen D)
    {ξ : Euclid3 → ℂ} {φ : Euclid3 → ℝ} (hmem : MemScalarLInf D ξ)
    (hess : 0 < scalarEssInf D ξ) (hφ : IsScalarPolarRep D ξ φ) (hcont : ContinuousOn φ D)
    {φ_minus φ_plus : ℝ} (hbounds : ∀ᵐ x ∂(volume.restrict D), φ x ∈ Set.Icc φ_minus φ_plus)
    (hdiff : φ_plus - φ_minus < Real.pi)
    (hlo : φ_minus ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hhi : φ_plus ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hx_minus : ∃ x_minus ∈ D, φ x_minus = φ_minus) (hx_plus : ∃ x_plus ∈ D, φ x_plus = φ_plus) :
    thetaSetScalar D ξ = Set.Ico (-Real.pi) (Real.pi / 2 - φ_plus) ∪
      Set.Ioc (3 * Real.pi / 2 - φ_minus) Real.pi := by
  obtain ⟨_, hm, rfl⟩ := hx_minus; obtain ⟨_, hp, rfl⟩ := hx_plus
  exact thetaSetScalarOn_case3_eq hmem hess hφ hbounds hdiff hlo hhi
    (ess_attain_lt_of_isOpen_continuousOn hD hcont hm)
    (ess_attain_gt_of_isOpen_continuousOn hD hcont hp)

/-- A purely real scalar field in $L^\infty(\mu)$ (for `μ ≠ 0`) is elliptic if and only if its
real part is either uniformly strictly positive or uniformly strictly negative a.e. -/
theorem ellipticScalarOn_of_real_iff {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hmem : MemScalarLInfOn μ ξ) (hreal : ∀ᵐ x ∂μ, (ξ x).im = 0) :
    IsEllipticScalarOn μ ξ ↔ ∃ ξ_inf : ℝ, 0 < ξ_inf ∧
      ((∀ᵐ x ∂μ, ξ_inf ≤ (ξ x).re) ∨ (∀ᵐ x ∂μ, (ξ x).re ≤ -ξ_inf)) := by
  constructor
  · rintro ⟨_, θ, ξ_minus, hpos, hae⟩
    have hae_re : ∀ᵐ x ∂μ, ξ_minus ≤ (ξ x).re * Real.cos θ := by
      filter_upwards [hae, hreal] with x hx him
      have hre : Complex.re (Complex.exp (Complex.I * θ) * ξ x) = (ξ x).re * Real.cos θ := by
        rw [show ξ x = ((ξ x).re : ℂ) by apply Complex.ext <;> simp [him], mul_comm Complex.I,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      rwa [← hre]
    have : NeZero μ := ⟨hμ⟩; rcases lt_trichotomy (Real.cos θ) 0 with hcos | hcos | hcos
    · refine ⟨ξ_minus / (-Real.cos θ), div_pos hpos (neg_pos.mpr hcos), Or.inr ?_⟩
      filter_upwards [hae_re] with x hx
      exact le_neg.mp ((div_le_iff₀ (neg_pos.mpr hcos)).mpr (by linarith))
    · obtain ⟨x, hx⟩ := hae_re.exists; rw [hcos, mul_zero] at hx; linarith
    · exact ⟨ξ_minus / Real.cos θ, div_pos hpos hcos,
        Or.inl (hae_re.mono fun x hx ↦ (div_le_iff₀ hcos).mpr (by linarith))⟩
  · rintro ⟨ξ_inf, hpos, hsign | hsign⟩
    · exact ⟨hmem, 0, ξ_inf, hpos, hsign.mono fun x hx ↦ by simpa using hx⟩
    · exact ⟨hmem, Real.pi, ξ_inf, hpos, hsign.mono fun x hx ↦ by
        simpa [exp_I_mul_pi] using neg_le_neg hx⟩

private lemma thetaSetScalarOn_const_case1_eq {μ : Measure Euclid3} (hμ : μ ≠ 0)
    {ξ : Euclid3 → ℂ} (hmem : MemScalarLInfOn μ ξ) (hess : 0 < scalarEssInfOn μ ξ) {c : ℝ}
    (hφ : IsScalarPolarRepOn μ ξ (fun _ ↦ c))
    (hc₁ : c ∈ Set.Ioc (-3 * Real.pi / 2) (Real.pi / 2))
    (hc₂ : c ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2)) :
    thetaSetScalarOn μ ξ = Set.Ioo (-Real.pi / 2 - c) (Real.pi / 2 - c) :=
  thetaSetScalarOn_case1_eq hmem hess hφ (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (by linarith [Real.pi_pos]) hc₁ hc₂
    (fun ε hε ↦ by simpa [hε] using hμ) (fun ε hε ↦ by simpa [hε] using hμ)

/-- A purely real scalar field that is uniformly positive a.e. has
`thetaSetScalarOn μ ξ = Set.Ioo (-π / 2) (π / 2)`. -/
theorem thetaSetScalarOn_real_pos {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hmem : MemScalarLInfOn μ ξ) (hreal : ∀ᵐ x ∂μ, (ξ x).im = 0)
    (hpos : ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, ξ_inf ≤ (ξ x).re) :
    thetaSetScalarOn μ ξ = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  obtain ⟨ξ_inf, hξ_pos, hae⟩ := hpos
  have hφ : IsScalarPolarRepOn μ ξ (fun _ ↦ 0) := (hreal.and hae).mono fun x ⟨him, hre⟩ ↦ by
    have hx : ξ x = ((ξ x).re : ℂ) := by apply Complex.ext <;> simp [him]
    have hnorm : ‖ξ x‖ = (ξ x).re := by
      conv_lhs => rw [hx, Complex.norm_real, Real.norm_of_nonneg (hξ_pos.le.trans hre)]
    apply Complex.ext <;> simp [hnorm, him]
  have hess : 0 < scalarEssInfOn μ ξ := (scalarEssInfOn_pos_iff μ ξ).mpr
    ⟨ξ_inf, hξ_pos, hae.mono fun _ hx ↦ hx.trans (Complex.re_le_norm _)⟩
  simpa using thetaSetScalarOn_const_case1_eq hμ hmem hess hφ
    ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- A purely real scalar field that is uniformly negative a.e. has
`thetaSetScalarOn μ ξ = Set.Ico (-π) (-π / 2) ∪ Set.Ioc (π / 2) π`. -/
theorem thetaSetScalarOn_real_neg {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hmem : MemScalarLInfOn μ ξ) (hreal : ∀ᵐ x ∂μ, (ξ x).im = 0)
    (hneg : ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, (ξ x).re ≤ -ξ_inf) :
    thetaSetScalarOn μ ξ = Set.Ico (-Real.pi) (-Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi := by
  obtain ⟨ξ_inf, hξ_pos, hae⟩ := hneg
  have hφ : IsScalarPolarRepOn μ ξ (fun _ ↦ Real.pi) := (hreal.and hae).mono fun x ⟨him, hre⟩ ↦ by
    have hx : ξ x = ((ξ x).re : ℂ) := by apply Complex.ext <;> simp [him]
    have hnorm : ‖ξ x‖ = -(ξ x).re := by
      conv_lhs => rw [hx, Complex.norm_real,
        Real.norm_of_nonpos (hre.trans (neg_nonpos.mpr hξ_pos.le))]
    apply Complex.ext <;> simp [exp_I_mul_pi, hnorm, him]
  have hess : 0 < scalarEssInfOn μ ξ := (scalarEssInfOn_pos_iff μ ξ).mpr ⟨ξ_inf, hξ_pos,
    hae.mono fun _ hx ↦ (by linarith : ξ_inf ≤ -(ξ _).re).trans
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _))⟩
  have heq := thetaSetScalarOn_case3_eq hmem hess hφ (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (by linarith [Real.pi_pos]) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (fun ε hε ↦ by simpa [hε] using hμ) (fun ε hε ↦ by simpa [hε] using hμ)
  convert heq using 2 <;> ring_nf

/-- A purely imaginary scalar field in $L^\infty(\mu)$ (for `μ ≠ 0`) is elliptic if and only if
its imaginary part is either uniformly strictly positive or uniformly strictly negative a.e. -/
theorem ellipticScalarOn_of_imag_iff {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hmem : MemScalarLInfOn μ ξ) (himag : ∀ᵐ x ∂μ, (ξ x).re = 0) :
    IsEllipticScalarOn μ ξ ↔ ∃ ξ_inf : ℝ, 0 < ξ_inf ∧
      ((∀ᵐ x ∂μ, ξ_inf ≤ (ξ x).im) ∨ (∀ᵐ x ∂μ, (ξ x).im ≤ -ξ_inf)) := by
  constructor
  · rintro ⟨_, θ, ξ_minus, hpos, hae⟩
    have hae_im : ∀ᵐ x ∂μ, ξ_minus ≤ -(ξ x).im * Real.sin θ := by
      filter_upwards [hae, himag] with x hx hre
      have him : Complex.re (Complex.exp (Complex.I * θ) * ξ x) = -(ξ x).im * Real.sin θ := by
        rw [show ξ x = ((ξ x).im : ℂ) * Complex.I by
            apply Complex.ext <;> simp [hre, Complex.mul_re, Complex.mul_im],
          mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rwa [← him]
    have : NeZero μ := ⟨hμ⟩; rcases lt_trichotomy (Real.sin θ) 0 with hsin | hsin | hsin
    · exact ⟨ξ_minus / (-Real.sin θ), div_pos hpos (neg_pos.mpr hsin),
        Or.inl (hae_im.mono fun x hx ↦ (div_le_iff₀ (neg_pos.mpr hsin)).mpr (by linarith))⟩
    · obtain ⟨x, hx⟩ := hae_im.exists; rw [hsin, mul_zero] at hx; linarith
    · refine ⟨ξ_minus / Real.sin θ, div_pos hpos hsin,
        Or.inr (hae_im.mono fun x hx ↦ le_neg.mp ((div_le_iff₀ hsin).mpr (by linarith)))⟩
  · rintro ⟨ξ_inf, hpos, hsign | hsign⟩
    · refine ⟨hmem, -Real.pi / 2, ξ_inf, hpos, ?_⟩
      filter_upwards [hsign, himag] with x hx hre
      rw [show ((-Real.pi / 2 : ℝ) : ℂ) = ((-Real.pi / 2 : ℝ) : ℂ) from rfl,
        exp_I_mul_neg_pi_div_two]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg]; exact hx
    · refine ⟨hmem, Real.pi / 2, ξ_inf, hpos, ?_⟩
      filter_upwards [hsign, himag] with x hx hre
      rw [exp_I_mul_pi_div_two]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; linarith

private lemma polar_of_const_exp {μ : Measure Euclid3} {ξ : Euclid3 → ℂ} {c : ℝ}
    (hc : ∀ᵐ x ∂μ, Complex.exp (Complex.I * c) * ((‖ξ x‖ : ℝ) : ℂ) = ξ x) :
    IsScalarPolarRepOn μ ξ (fun _ ↦ c) := hc.mono fun _ h ↦ by rw [mul_comm]; exact h.symm

/-- A purely imaginary scalar field with uniformly positive imaginary part a.e. has
`thetaSetScalarOn μ ξ = Set.Ioo (-π) 0`. -/
theorem thetaSetScalarOn_imag_pos {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hmem : MemScalarLInfOn μ ξ) (himag : ∀ᵐ x ∂μ, (ξ x).re = 0)
    (hpos : ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, ξ_inf ≤ (ξ x).im) :
    thetaSetScalarOn μ ξ = Set.Ioo (-Real.pi) 0 := by
  obtain ⟨ξ_inf, hξ_pos, hae⟩ := hpos
  have hφ : IsScalarPolarRepOn μ ξ (fun _ ↦ Real.pi / 2) :=
    polar_of_const_exp ((himag.and hae).mono fun x ⟨hre, him⟩ ↦ by
      have hx : ξ x = ((ξ x).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre, Complex.mul_re, Complex.mul_im]
      rw [exp_I_mul_pi_div_two, hx, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (hξ_pos.le.trans him), mul_comm])
  have hess : 0 < scalarEssInfOn μ ξ := (scalarEssInfOn_pos_iff μ ξ).mpr
    ⟨ξ_inf, hξ_pos, hae.mono fun _ hx ↦ hx.trans (Complex.im_le_norm _)⟩
  have heq := thetaSetScalarOn_const_case1_eq hμ hmem hess hφ ⟨by linarith [Real.pi_pos], le_rfl⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  convert heq using 2 <;> ring_nf

/-- A purely imaginary scalar field with uniformly negative imaginary part a.e. has
`thetaSetScalarOn μ ξ = Set.Ioo 0 π`. -/
theorem thetaSetScalarOn_imag_neg {μ : Measure Euclid3} (hμ : μ ≠ 0) {ξ : Euclid3 → ℂ}
    (hmem : MemScalarLInfOn μ ξ) (himag : ∀ᵐ x ∂μ, (ξ x).re = 0)
    (hneg : ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, (ξ x).im ≤ -ξ_inf) :
    thetaSetScalarOn μ ξ = Set.Ioo 0 Real.pi := by
  obtain ⟨ξ_inf, hξ_pos, hae⟩ := hneg
  have hφ : IsScalarPolarRepOn μ ξ (fun _ ↦ -Real.pi / 2) :=
    polar_of_const_exp ((himag.and hae).mono fun x ⟨hre, him⟩ ↦ by
      have hx : ξ x = ((ξ x).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre, Complex.mul_re, Complex.mul_im]
      rw [exp_I_mul_neg_pi_div_two, hx, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonpos (him.trans (neg_nonpos.mpr hξ_pos.le))]; push_cast; ring)
  have hess : 0 < scalarEssInfOn μ ξ := (scalarEssInfOn_pos_iff μ ξ).mpr ⟨ξ_inf, hξ_pos,
    hae.mono fun _ hx ↦ (by linarith : ξ_inf ≤ -(ξ _).im).trans
      ((neg_le_abs _).trans (Complex.abs_im_le_norm _))⟩
  have heq := thetaSetScalarOn_const_case1_eq hμ hmem hess hφ
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨le_of_eq (by ring), by linarith [Real.pi_pos]⟩
  convert heq using 2 <;> ring_nf

/-- For a scalar field with phase in `[0, π / 2]` a.e., `Set.Ioo (-π / 2) 0 ⊆ thetaSetScalarOn`. -/
theorem thetaSetScalarOn_first_quadrant {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hess : 0 < scalarEssInfOn μ ξ) (hφ : IsScalarPolarRepOn μ ξ φ)
    (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc 0 (Real.pi / 2)) :
    Set.Ioo (-Real.pi / 2) 0 ⊆ thetaSetScalarOn μ ξ := by
  simpa using thetaSetScalarOn_case1 hess hφ hbounds
    ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Under essential attainment of `0` and `π / 2`, a first-quadrant scalar field has
`thetaSetScalarOn μ ξ = Set.Ioo (-π / 2) 0`. -/
theorem thetaSetScalarOn_first_quadrant_eq {μ : Measure Euclid3} {ξ : Euclid3 → ℂ}
    {φ : Euclid3 → ℝ} (hmem : MemScalarLInfOn μ ξ) (hess : 0 < scalarEssInfOn μ ξ)
    (hφ : IsScalarPolarRepOn μ ξ φ) (hbounds : ∀ᵐ x ∂μ, φ x ∈ Set.Icc 0 (Real.pi / 2))
    (hmin : ∀ ε > 0, μ {x | φ x < 0 + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | Real.pi / 2 - ε < φ x} ≠ 0) :
    thetaSetScalarOn μ ξ = Set.Ioo (-Real.pi / 2) 0 := by
  simpa using thetaSetScalarOn_case1_eq hmem hess hφ hbounds (by linarith [Real.pi_pos])
    ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hmin hmax

end EllipticScalarFields

section NormalAndHermitianFields

/-- Quadratic form identity for any unitarily diagonalized matrix `star U * A * U = diagonal eig`,
rewriting `Re (exp (I * θ) * ⟪z, A z⟫)` in the orthonormal eigenbasis `w = toVecC (star U *ᵥ z)`. -/
theorem re_exp_mul_inner_mulVec_of_unitary_diagonal {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eig : Fin d → ℂ} (hdiag : star U * A * U = Matrix.diagonal eig) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    let w : EuclideanSpace ℂ (Fin d) := toVecC (star U *ᵥ z.ofLp)
    ‖w‖ = ‖z‖ ∧
      Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ) =
        ∑ i : Fin d, ‖w i‖ ^ 2 * Complex.re (Complex.exp (Complex.I * θ) * eig i) := by
  intro w; let eU := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  have hU_mul : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have heU_w : eU w = z := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective
    simp [w, toVecC_def, Matrix.mulVec_mulVec, hU_mul]
  have hAU : A * U = U * Matrix.diagonal eig := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  have hact : toVecC (A *ᵥ z.ofLp) = eU (toVecC (Matrix.diagonal eig *ᵥ w.ofLp)) := by
    have hz_of : z.ofLp = U *ᵥ w.ofLp := by
      rw [← heU_w, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective
    simp [toVecC_def, hz_of, Matrix.mulVec_mulVec, hAU]
  have hinner : ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ = ∑ i : Fin d, ((‖w i‖ ^ 2 : ℝ) : ℂ) * eig i := by
    calc ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ
        = ⟪eU w, eU (toVecC (Matrix.diagonal eig *ᵥ w.ofLp))⟫_ℂ := by rw [heU_w, hact]
      _ = ⟪w, toVecC (Matrix.diagonal eig *ᵥ w.ofLp)⟫_ℂ := eU.inner_map_map _ _
      _ = ∑ i : Fin d, star (w i) * (Matrix.diagonal eig *ᵥ w.ofLp) i := by
          rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
      _ = ∑ i : Fin d, ((‖w i‖ ^ 2 : ℝ) : ℂ) * eig i := Finset.sum_congr rfl fun i _ ↦ by
          rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm (star (w i)) (eig i), mul_assoc,
            Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
            mul_comm]
  refine ⟨(eU.norm_map w).symm.trans (by rw [heU_w]), ?_⟩
  rw [hinner, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show Complex.exp (Complex.I * θ) * (((‖w i‖ ^ 2 : ℝ) : ℂ) * eig i) =
      ((‖w i‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) * eig i) by ring,
      Complex.re_ofReal_mul]

/-- Every diagonal eigenvalue under unitary diagonalization is bounded in modulus by `‖A‖`. -/
lemma norm_eig_le_opNorm_of_unitary_diagonal {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {eig : Fin d → ℂ}
    (hdiag : star U * A * U = Matrix.diagonal eig) (i : Fin d) : ‖eig i‖ ≤ ‖A‖ := by
  let eU := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  let w : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i 1
  let z : EuclideanSpace ℂ (Fin d) := eU w
  have hw_norm : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
  have hU_mul : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hAU : A * U = U * Matrix.diagonal eig := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  have hact : toVecC (A *ᵥ z.ofLp) = eU (eig i • w) := by
    have hdiag_w : Matrix.diagonal eig *ᵥ w.ofLp = eig i • w.ofLp := by
      ext j; simp [w, Matrix.mulVec_diagonal]; grind
    have hz_of : z.ofLp = U *ᵥ w.ofLp := by
      dsimp [z, eU]; rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective
    simp only [toVecC_def, WithLp.ofLp_toLp, WithLp.ofLp_smul]
    rw [hz_of, Matrix.mulVec_mulVec, hAU, ← Matrix.mulVec_mulVec, hdiag_w]
  calc ‖eig i‖ = ‖eU (eig i • w)‖ := by rw [eU.norm_map, norm_smul, hw_norm, mul_one]
    _ = ‖toVecC (A *ᵥ z.ofLp)‖ := by rw [hact]
    _ ≤ ‖A‖ * ‖z‖ := norm_toVecC_mulVec_le A z
    _ = ‖A‖ := by rw [show ‖z‖ = 1 from by simp [z, eU.norm_map, hw_norm], mul_one]

/-- Existence of an almost-everywhere unitary diagonalization and polar phase representation for
any a.e. normal matrix field. -/
lemma exists_ae_unitary_diagonalization_of_isStarNormal {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hnorm : ∀ᵐ x ∂μ, IsStarNormal (Ξ x)) :
    ∃ (eig : Euclid3 → Fin d → ℂ) (β : Euclid3 → Fin d → ℝ),
      (∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
        star U * Ξ x * U = Matrix.diagonal (eig x)) ∧
      (∀ᵐ x ∂μ, ∀ i : Fin d, eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i)) := by
  classical
  let eig : Euclid3 → Fin d → ℂ := fun x ↦ if hx : IsStarNormal (Ξ x) then
    (@Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal
      (Fin d) _ _ (Ξ x) hx).choose_spec.2.choose else 0
  refine ⟨eig, fun x i ↦ Complex.arg (eig x i), ?_, ae_of_all _ fun x i ↦ by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (eig x i)]
    rw [mul_comm (Complex.arg (eig x i) : ℂ) Complex.I]⟩
  filter_upwards [hnorm] with x hx
  have hspec :=
    (@Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (Fin d) _ _ (Ξ x) hx).choose_spec
  exact ⟨_, hspec.1, by simpa [eig, hx] using hspec.2.choose_spec⟩

/-- Characterization of `IsEllipticityDirectionWithOn` for normal tensor fields via eigenvalue
moduli and cosines of shifted phases. -/
theorem isEllipticityDirectionWithOn_iff_normal_eigenvalues {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {eig : Euclid3 → Fin d → ℂ}
    {β : Euclid3 → Fin d → ℝ}
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i)) (θ ξ_minus : ℝ) :
    IsEllipticityDirectionWithOn μ Ξ θ ξ_minus ↔
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, ξ_minus ≤ ‖eig x i‖ * Real.cos (θ + β x i) := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hdiag, hpolar] with x hx ⟨U, hU, hUd⟩ hpx i
    let z : EuclideanSpace ℂ (Fin d) :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩ (EuclideanSpace.single i 1)
    obtain ⟨hw_norm, hquad⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal hU hUd θ z
    have hU_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have hz_of : z.ofLp = U *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp := by
      dsimp [z]; rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
    have hw_eq : toVecC (star U *ᵥ z.ofLp) = EuclideanSpace.single i 1 := by
      apply WithLp.ofLp_injective; simp only [toVecC_def, WithLp.ofLp_toLp]
      rw [hz_of, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    have hzx := hx z
    rw [show ‖z‖ = 1 by rw [← hw_norm, hw_eq]; simp [PiLp.norm_single], one_pow, mul_one, hquad,
      hw_eq] at hzx
    have hsum : ∑ j : Fin d, ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin d)) j‖ ^ 2 *
        Complex.re (Complex.exp (Complex.I * θ) * eig x j) =
        Complex.re (Complex.exp (Complex.I * θ) * eig x i) := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]; simp
    rwa [hsum, hpx i, re_exp_I_mul_polar] at hzx
  · filter_upwards [h, hdiag, hpolar] with x hx ⟨U, hU, hUd⟩ hpx z
    obtain ⟨hw_norm, hquad⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal hU hUd θ z
    rw [hquad]; let w : EuclideanSpace ℂ (Fin d) := toVecC (star U *ᵥ z.ofLp)
    calc ξ_minus * ‖z‖ ^ 2 = ∑ i : Fin d, ‖w i‖ ^ 2 * ξ_minus := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq w, hw_norm, mul_comm]
      _ ≤ ∑ i : Fin d, ‖w i‖ ^ 2 * Complex.re (Complex.exp (Complex.I * θ) * eig x i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by rw [hpx i, re_exp_I_mul_polar]; exact hx i) (sq_nonneg _)

/-- Degenerate diagonal $3 \times 3$ tensor field `diag(1, 0, 0)` used to refute the literal
pointwise operator-norm lower-bound hypothesis for `d ≥ 2`. -/
def counterexampleTensor3x3 : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun _ ↦ Matrix.diagonal ![1, 0, 0]

/-- Unfolding lemma for `counterexampleTensor3x3`. -/
lemma counterexampleTensor3x3_def :
    counterexampleTensor3x3 = fun _ ↦ Matrix.diagonal ![1, 0, 0] := rfl

/-- Pointwise evaluation of `counterexampleTensor3x3`. -/
@[simp, grind =] lemma counterexampleTensor3x3_apply (x : Euclid3) :
    counterexampleTensor3x3 x = Matrix.diagonal ![1, 0, 0] := rfl

/-- Explicit counterexample showing that for $d \ge 2$, having `Ξ ∈ L^\infty(D)`, Hermitian/normal
values, `essInf ‖Ξ x‖ = 1 > 0` (and `‖Ξ x‖ = 1` everywhere), and eigenvalue phases `0 ∈ [0, 0]`
does not imply ellipticity. -/
theorem prop_3_11_counterexample :
    let D : Set Euclid3 := Metric.ball (0 : Euclid3) 1
    let eig : Fin 3 → ℂ := ![1, 0, 0]
    MemTensorLInf D counterexampleTensor3x3 ∧
      (∀ x, (counterexampleTensor3x3 x).IsHermitian ∧ IsStarNormal (counterexampleTensor3x3 x)) ∧
      tensorLInfNorm D counterexampleTensor3x3 = 1 ∧ (∀ x, ‖counterexampleTensor3x3 x‖ = 1) ∧
      essInf (fun x ↦ (‖counterexampleTensor3x3 x‖₊ : ℝ≥0∞)) (volume.restrict D) = 1 ∧
      (∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
        star U * counterexampleTensor3x3 0 * U = Matrix.diagonal eig) ∧
      (∀ i : Fin 3, eig i = (‖eig i‖ : ℂ) * Complex.exp (Complex.I * (0 : ℝ))) ∧
      ¬ IsEllipticTensor D counterexampleTensor3x3 := by
  intro D eig
  have hD_ne : volume.restrict D ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume (0 : Euclid3) zero_lt_one).ne'
  have hnorm_eig : ‖eig‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [eig])
    (by simpa [eig] using norm_le_pi_norm eig 0)
  have hnorm_pt : ∀ x, ‖counterexampleTensor3x3 x‖ = 1 := fun _ ↦ by
    rw [counterexampleTensor3x3_apply, Matrix.l2_opNorm_diagonal]; exact hnorm_eig
  have hherm : ∀ x, (counterexampleTensor3x3 x).IsHermitian := fun _ ↦ by
    rw [counterexampleTensor3x3_apply, Matrix.isHermitian_diagonal_iff]
    intro i; fin_cases i <;> simp
  refine ⟨memTensorLInfOn_const _ _, fun x ↦ ⟨hherm x,
    ⟨by rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, hherm x]⟩⟩, ?_, hnorm_pt, ?_,
    ⟨1, one_mem _, by simp [eig]⟩,
    fun i ↦ by fin_cases i <;> simp [eig], ?_⟩
  · rw [counterexampleTensor3x3_def, tensorLInfNorm_def, tensorLInfNormOn_const hD_ne]
    simpa using hnorm_pt 0
  · rw [show (fun x ↦ (‖counterexampleTensor3x3 x‖₊ : ℝ≥0∞)) = fun _ ↦ (1 : ℝ≥0∞) from
      funext fun x ↦ by rw [← ENNReal.coe_one]; congr 1; exact NNReal.eq (hnorm_pt x),
      essInf_const 1 hD_ne]
  · intro hEll; have : NeZero (volume.restrict D) := ⟨hD_ne⟩
    obtain ⟨x, hx⟩ := (ae_isUnit_of_isEllipticTensorOn hEll).exists
    have hdet : (counterexampleTensor3x3 x).det = 0 := by
      rw [counterexampleTensor3x3_apply, Matrix.det_diagonal, Fin.prod_univ_three]; simp
    exact not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hx)

private lemma normal_sector_of_ellipticWith {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {eig : Euclid3 → Fin d → ℂ}
    {β : Euclid3 → Fin d → ℝ} (hmem : MemTensorLInfOn μ Ξ)
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i))
    {θ ξ_minus : ℝ} (hdir : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) (k : ℕ) :
    let η : ℝ := Real.arcsin ((ξ_minus / 2 ^ k) / tensorLInfNormOn μ Ξ)
    η ∈ Set.Ioc 0 (Real.pi / 2) ∧ (∀ᵐ x ∂μ, ∀ i : Fin d, ξ_minus ≤ ‖eig x i‖) ∧
      ∀ᵐ x ∂μ, ∀ i : Fin d, ∃ n : ℤ,
        θ + β x i ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
          (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  have hpol := (isEllipticityDirectionWithOn_iff_normal_eigenvalues hdiag hpolar θ ξ_minus).mp hdir
  have hle_sup := le_tensorLInfNormOn_of_isEllipticityDirectionWithOn hμ hd hmem hdir
  refine ⟨arcsin_div_pow_mem_Ioc hpol.1 hle_sup k,
    hpol.2.mono fun _ hx i ↦ (hx i).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Real.cos_le_one _)), ?_⟩
  filter_upwards [hpol.2, hdiag, ae_norm_le_tensorLInfNormOn hmem] with x hx ⟨U, hU, hUd⟩ hnx i
  exact sector_of_cos_bound hpol.1 hle_sup (norm_nonneg _)
    ((norm_eig_le_opNorm_of_unitary_diagonal hU hUd i).trans hnx) (hx i) k

/-- Repaired characterization of normal tensor ellipticity: `Ξ` is elliptic if and only if all
eigenvalues share a uniform strictly positive essential lower bound and their phases lie a.e. in a
closed half-plane not containing the origin. -/
theorem ellipticNormalTensorOn_iff_eigenvalue_lower_bound_and_angle {μ : Measure Euclid3}
    (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    {eig : Euclid3 → Fin d → ℂ} {β : Euclid3 → Fin d → ℝ} (hmem : MemTensorLInfOn μ Ξ)
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i)) :
    IsEllipticTensorOn μ Ξ ↔
      (∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, ξ_inf ≤ ‖eig x i‖) ∧
        ∃ θ : ℝ, ∃ η ∈ Set.Ioc 0 (Real.pi / 2), ∀ᵐ x ∂μ, ∀ i : Fin d, ∃ n : ℤ,
          θ + β x i ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
            (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  constructor
  · rintro ⟨_, θ, ξ_minus, hdir⟩
    obtain ⟨hη, hmod_ge, hsec⟩ := normal_sector_of_ellipticWith hμ hd hmem hdiag hpolar hdir 0
    exact ⟨⟨ξ_minus, hdir.1, hmod_ge⟩, θ, _, hη, hsec⟩
  · rintro ⟨⟨ξ_inf, hξ_pos, hmod_ge⟩, θ, η, hη, hsec⟩
    have hsin : 0 < Real.sin η :=
      Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans_lt (by linarith [Real.pi_pos]))
    refine ⟨hmem, θ, ξ_inf * Real.sin η,
      (isEllipticityDirectionWithOn_iff_normal_eigenvalues hdiag hpolar θ _).mpr
        ⟨mul_pos hξ_pos hsin, ?_⟩⟩
    filter_upwards [hmod_ge, hsec] with x hx hnx i
    exact mul_le_mul (hx i) (cos_ge_of_mem_sector hη (hnx i)) hsin.le (norm_nonneg _)

/-- For any normal elliptic tensor field and any `δ > 0`, the half-plane angular margin `η` can
be chosen inside `(0, min δ (π / 2))`. -/
theorem ellipticNormalTensorOn_eta_arbitrarily_small {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    {eig : Euclid3 → Fin d → ℂ} {β : Euclid3 → Fin d → ℝ} (hEll : IsEllipticTensorOn μ Ξ)
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, ∃ η ∈ Set.Ioo 0 (min δ (Real.pi / 2)), ∀ᵐ x ∂μ, ∀ i : Fin d, ∃ n : ℤ,
      θ + β x i ∈ Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
        (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  obtain ⟨hmem, θ, ξ_minus, hdir⟩ := hEll
  obtain ⟨k, hk⟩ :=
    exists_arcsin_div_pow_lt ξ_minus (tensorLInfNormOn μ Ξ) (lt_min hδ Real.pi_div_two_pos)
  obtain ⟨hη, -, hsec⟩ := normal_sector_of_ellipticWith hμ hd hmem hdiag hpolar hdir k
  exact ⟨θ, _, ⟨hη.1, hk⟩, hsec⟩

/-- For a normal tensor field with a uniform positive eigenvalue lower bound and a.e. eigenvalue
phases in `[β_-, β_+]`, every angle in `⋃ n : ℤ, (2nπ - π/2 - β_-, 2nπ + π/2 - β_+)` is an
ellipticity direction. -/
theorem isEllipticityDirectionOn_normal_of_phase_bounds {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {eig : Euclid3 → Fin d → ℂ}
    {β : Euclid3 → Fin d → ℝ}
    (hlow : ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, ξ_inf ≤ ‖eig x i‖)
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i))
    {β_minus β_plus : ℝ} (hbounds : ∀ᵐ x ∂μ, ∀ i : Fin d, β x i ∈ Set.Icc β_minus β_plus)
    {θ : ℝ} (hθ : θ ∈ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - β_minus)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - β_plus)) :
    IsEllipticityDirectionOn μ Ξ θ := by
  obtain ⟨η, hη, hcos⟩ := sector_margin_of_mem_iUnion hθ; obtain ⟨ξ_inf, hξ_pos, hmod_ge⟩ := hlow
  have hsin_pos : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans_lt (by linarith [Real.pi_pos]))
  refine ⟨ξ_inf * Real.sin η,
    (isEllipticityDirectionWithOn_iff_normal_eigenvalues hdiag hpolar θ _).mpr
      ⟨mul_pos hξ_pos hsin_pos, ?_⟩⟩
  filter_upwards [hmod_ge, hbounds] with x hx hbx i
  exact mul_le_mul (hx i) (hcos (β x i) (hbx i)) hsin_pos.le (norm_nonneg _)

/-- A normal tensor field `Ξ ∈ L^\infty(\mu)` whose eigenvalues satisfy a uniform positive modulus
lower bound and have phases in `[β_-, β_+]` a.e. with `β_+ - β_- < π` is elliptic. -/
theorem isEllipticTensorOn_normal_of_phase_bounds {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {eig : Euclid3 → Fin d → ℂ}
    {β : Euclid3 → Fin d → ℝ} (hmem : MemTensorLInfOn μ Ξ)
    (hlow : ∃ ξ_inf : ℝ, 0 < ξ_inf ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, ξ_inf ≤ ‖eig x i‖)
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i))
    {β_minus β_plus : ℝ} (hbounds : ∀ᵐ x ∂μ, ∀ i : Fin d, β x i ∈ Set.Icc β_minus β_plus)
    (hdiff : β_plus - β_minus < Real.pi) :
    IsEllipticTensorOn μ Ξ :=
  ⟨hmem, -(β_minus + β_plus) / 2, isEllipticityDirectionOn_normal_of_phase_bounds hlow hdiag
    hpolar hbounds (Set.mem_iUnion.mpr ⟨0, by push_cast; constructor <;> linarith⟩)⟩

/-- Under essential attainment of the phase extrema `β_-` and `β_+` among the eigenvalues of a
normal tensor field, no ellipticity direction lies outside
`⋃ n : ℤ, (2nπ - π/2 - β_-, 2nπ + π/2 - β_+)`. -/
theorem not_isEllipticityDirectionOn_outside_normal {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {eig : Euclid3 → Fin d → ℂ}
    {β : Euclid3 → Fin d → ℝ} (hmem : MemTensorLInfOn μ Ξ)
    (hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i))
    {β_minus β_plus : ℝ} (hbounds : ∀ᵐ x ∂μ, ∀ i : Fin d, β x i ∈ Set.Icc β_minus β_plus)
    (hdiff : β_plus - β_minus < Real.pi)
    (hmin : ∀ ε > 0, μ {x | ∃ i : Fin d, β x i < β_minus + ε} ≠ 0)
    (hmax : ∀ ε > 0, μ {x | ∃ i : Fin d, β_plus - ε < β x i} ≠ 0)
    {θ : ℝ} (hθ : θ ∉ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - β_minus)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - β_plus)) :
    ¬ IsEllipticityDirectionOn μ Ξ θ := by
  intro ⟨ξ_minus, hdir⟩; have hμ : μ ≠ 0 := fun h0 ↦ hmin 1 zero_lt_one (by simp [h0])
  obtain ⟨hη, -, hsec⟩ := normal_sector_of_ellipticWith hμ hd hmem hdiag hpolar hdir 0
  exact false_of_ess_phase_bounds hdiff hη hθ hbounds hsec hmin hmax

/-- Continuous-phase open-domain corollary for normal tensors: if the eigenvalue phases `β · i`
are continuous on an open domain `D` and attain `β_-` and `β_+` at some `(x_-, i_-)` and
`(x_+, i_+)`, no ellipticity direction lies outside
`⋃ n : ℤ, (2nπ - π/2 - β_-, 2nπ + π/2 - β_+)`. -/
theorem not_isEllipticityDirection_outside_normal_of_continuousOn {D : Set Euclid3} (hD : IsOpen D)
    {d : ℕ} (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    {eig : Euclid3 → Fin d → ℂ} {β : Euclid3 → Fin d → ℝ} (hmem : MemTensorLInf D Ξ)
    (hdiag : ∀ᵐ x ∂(volume.restrict D), ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x))
    (hpolar : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i))
    (hcont : ∀ i : Fin d, ContinuousOn (fun x ↦ β x i) D) {β_minus β_plus : ℝ}
    (hbounds : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin d, β x i ∈ Set.Icc β_minus β_plus)
    (hdiff : β_plus - β_minus < Real.pi)
    (hx_minus : ∃ x_minus ∈ D, ∃ i_minus : Fin d, β x_minus i_minus = β_minus)
    (hx_plus : ∃ x_plus ∈ D, ∃ i_plus : Fin d, β x_plus i_plus = β_plus)
    {θ : ℝ} (hθ : θ ∉ ⋃ n : ℤ, Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - β_minus)
      (2 * (n : ℝ) * Real.pi + Real.pi / 2 - β_plus)) :
    ¬ IsEllipticityDirection D Ξ θ := by
  obtain ⟨_, hm, i_minus, rfl⟩ := hx_minus; obtain ⟨_, hp, i_plus, rfl⟩ := hx_plus
  refine not_isEllipticityDirectionOn_outside_normal hd hmem hdiag hpolar hbounds hdiff ?_ ?_ hθ
  · intro ε hε hz; refine ess_attain_lt_of_isOpen_continuousOn hD (hcont i_minus) hm ε hε
      (measure_mono_null ?_ hz); exact fun x hx ↦ ⟨i_minus, hx⟩
  · intro ε hε hz; refine ess_attain_gt_of_isOpen_continuousOn hD (hcont i_plus) hp ε hε
      (measure_mono_null ?_ hz); exact fun x hx ↦ ⟨i_plus, hx⟩

private lemma hermitian_diag_eigenvectorUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * A *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
    hA.conjStarAlgAut_star_eigenvectorUnitary

private lemma isEllipticityDirectionWithOn_iff_hermitian_eigenvalues_ae {μ : Measure Euclid3}
    {d : ℕ} {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ᵐ x ∂μ, (Ξ x).IsHermitian) (θ ξ_minus : ℝ) :
    IsEllipticityDirectionWithOn μ Ξ θ ξ_minus ↔ 0 < ξ_minus ∧
      ∀ᵐ x ∂μ, ∀ h : (Ξ x).IsHermitian, ∀ i : Fin d, ξ_minus ≤ h.eigenvalues i * Real.cos θ := by
  classical
  let eig : Euclid3 → Fin d → ℂ := fun x i ↦
    if h : (Ξ x).IsHermitian then (h.eigenvalues i : ℂ) else 0
  let β : Euclid3 → Fin d → ℝ := fun x i ↦
    if h : (Ξ x).IsHermitian then if 0 ≤ h.eigenvalues i then 0 else Real.pi else 0
  have hdiag : ∀ᵐ x ∂μ, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      star U * Ξ x * U = Matrix.diagonal (eig x) := by
    filter_upwards [hH] with x hx; refine ⟨_, hx.eigenvectorUnitary.2, ?_⟩
    convert hermitian_diag_eigenvectorUnitary hx using 2; ext i; simp [eig, hx]
  have hpolar : ∀ᵐ x ∂μ, ∀ i : Fin d,
      eig x i = (‖eig x i‖ : ℂ) * Complex.exp (Complex.I * β x i) := by
    filter_upwards [hH] with x hx i; simp only [eig, β, hx, dite_true]; split_ifs with hnn
    · simp [Real.norm_of_nonneg hnn]
    · simp [exp_I_mul_pi, Real.norm_of_nonpos (le_of_not_ge hnn)]
  rw [isEllipticityDirectionWithOn_iff_normal_eigenvalues hdiag hpolar]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hH, h] with x hx hxi h' i
    have hval := hxi i; simp only [eig, β, hx, dite_true] at hval; split_ifs at hval with hnn
    · simpa [Subsingleton.elim h' hx, abs_of_nonneg hnn] using hval
    · simpa [Subsingleton.elim h' hx, abs_of_nonpos (le_of_not_ge hnn), Real.cos_add_pi,
        mul_neg] using hval
  · filter_upwards [hH, h] with x hx hxi i
    have hval := hxi hx i; simp only [eig, β, hx, dite_true]; split_ifs with hnn
    · simpa [abs_of_nonneg hnn] using hval
    · simpa [abs_of_nonpos (le_of_not_ge hnn), Real.cos_add_pi, mul_neg] using hval

/-- Characterization of `IsEllipticityDirectionWithOn` for pointwise Hermitian tensor fields via
their real eigenvalues `h.eigenvalues i`. -/
lemma isEllipticityDirectionWithOn_iff_hermitian_eigenvalues {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ x, (Ξ x).IsHermitian) (θ ξ_minus : ℝ) :
    IsEllipticityDirectionWithOn μ Ξ θ ξ_minus ↔
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, ξ_minus ≤ (hH x).eigenvalues i * Real.cos θ := by
  rw [isEllipticityDirectionWithOn_iff_hermitian_eigenvalues_ae (ae_of_all _ hH)]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.mono fun x hx i ↦ hx (hH x) i,
    fun h ↦ h.mono fun x hx h' i ↦ by simpa [Subsingleton.elim h' (hH x)] using hx i⟩

/-- Almost-everywhere Hermitian version of the spectral characterization of Hermitian elliptic
tensor fields. -/
theorem ellipticHermitianOn_iff_ae {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hmem : MemTensorLInfOn μ Ξ)
    (hH : ∀ᵐ x ∂μ, (Ξ x).IsHermitian) :
    IsEllipticTensorOn μ Ξ ↔ ∃ ξ_minus ξ_plus : ℝ, 0 < ξ_minus ∧ ξ_minus ≤ ξ_plus ∧
      ((∀ᵐ x ∂μ, ∀ h : (Ξ x).IsHermitian, ∀ i : Fin d,
        ξ_minus ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ ξ_plus) ∨
       (∀ᵐ x ∂μ, ∀ h : (Ξ x).IsHermitian, ∀ i : Fin d,
        -ξ_plus ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ -ξ_minus)) := by
  have : NeZero μ := ⟨hμ⟩; have hfin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; constructor
  · rintro ⟨_, θ, ξ_minus, hdir⟩
    have hcos := (isEllipticityDirectionWithOn_iff_hermitian_eigenvalues_ae hH θ ξ_minus).mp hdir
    have hsup_ge := le_tensorLInfNormOn_of_isEllipticityDirectionWithOn hμ hd hmem hdir
    have hbd : ∀ᵐ x ∂μ, ∀ h : (Ξ x).IsHermitian, ∀ i : Fin d,
        |h.eigenvalues i| ≤ tensorLInfNormOn μ Ξ := by
      filter_upwards [hH, ae_norm_le_tensorLInfNormOn hmem] with x _ hnx h' i
      simpa [Complex.norm_real] using (norm_eig_le_opNorm_of_unitary_diagonal
        h'.eigenvectorUnitary.2 (hermitian_diag_eigenvectorUnitary h') i).trans hnx
    rcases lt_trichotomy (Real.cos θ) 0 with hc | hc | hc
    · refine ⟨ξ_minus, tensorLInfNormOn μ Ξ, hcos.1, hsup_ge, Or.inr ?_⟩
      filter_upwards [hcos.2, hbd] with x hx hxb h' i
      have : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
      exact ⟨(abs_le.mp (hxb h' i)).1, by nlinarith [hx h' i, hcos.1]⟩
    · obtain ⟨_, hx⟩ := (hH.and hcos.2).exists
      linarith [hcos.1, show ξ_minus ≤ 0 by simpa [hc] using hx.2 hx.1 hfin.some]
    · refine ⟨ξ_minus, tensorLInfNormOn μ Ξ, hcos.1, hsup_ge, Or.inl ?_⟩
      filter_upwards [hcos.2, hbd] with x hx hxb h' i
      exact ⟨by nlinarith [hx h' i, hcos.1, Real.cos_le_one θ], (abs_le.mp (hxb h' i)).2⟩
  · rintro ⟨ξ_minus, _, hpos, _, hpos_eigs | hneg_eigs⟩
    · exact ⟨hmem, 0, ξ_minus,
        (isEllipticityDirectionWithOn_iff_hermitian_eigenvalues_ae hH 0 _).mpr
          ⟨hpos, hpos_eigs.mono fun _ hx h' i ↦ by simpa using (hx h' i).1⟩⟩
    · exact ⟨hmem, Real.pi, ξ_minus,
        (isEllipticityDirectionWithOn_iff_hermitian_eigenvalues_ae hH Real.pi _).mpr
          ⟨hpos, hneg_eigs.mono fun _ hx h' i ↦ by simpa using neg_le_neg (hx h' i).2⟩⟩

/-- Spectral characterization of Hermitian elliptic tensor fields: `Ξ` is elliptic if and only if
all eigenvalues lie either in `[ξ_-, ξ_+]` a.e. or in `[-ξ_+, -ξ_-]` a.e. (`0 < ξ_- ≤ ξ_+`). -/
theorem ellipticHermitianOn_iff {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hmem : MemTensorLInfOn μ Ξ)
    (hH : ∀ x, (Ξ x).IsHermitian) :
    IsEllipticTensorOn μ Ξ ↔ ∃ ξ_minus ξ_plus : ℝ, 0 < ξ_minus ∧ ξ_minus ≤ ξ_plus ∧
      ((∀ᵐ x ∂μ, ∀ i : Fin d, ξ_minus ≤ (hH x).eigenvalues i ∧ (hH x).eigenvalues i ≤ ξ_plus) ∨
       (∀ᵐ x ∂μ, ∀ i : Fin d,
         -ξ_plus ≤ (hH x).eigenvalues i ∧ (hH x).eigenvalues i ≤ -ξ_minus)) := by
  rw [ellipticHermitianOn_iff_ae hμ hd hmem (ae_of_all _ hH)]
  refine exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
    exact ⟨fun h ↦ h.mono fun x hx i ↦ hx (hH x) i,
      fun h ↦ h.mono fun x hx h' i ↦ by simpa [Subsingleton.elim h' (hH x)] using hx i⟩

/-- For a Hermitian tensor field with uniformly positive eigenvalues a.e.,
`thetaSetOn μ Ξ = Set.Ioo (-π / 2) (π / 2)`. -/
theorem thetaSetOn_hermitian_pos {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ x, (Ξ x).IsHermitian) (hpos : ∃ ξ_minus : ℝ,
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, ξ_minus ≤ (hH x).eigenvalues i) :
    thetaSetOn μ Ξ = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have : NeZero μ := ⟨hμ⟩; have hfin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨ξ_minus, hξ_pos, hae⟩ := hpos; ext θ; rw [mem_thetaSetOn_iff]; constructor
  · rintro ⟨hθ, c, hc_dir⟩
    obtain ⟨x, hx₁, hx₂⟩ := (hae.and ((isEllipticityDirectionWithOn_iff_hermitian_eigenvalues hH θ
      c).mp hc_dir).2).exists
    exact (cos_pos_iff_of_mem_Icc_pi hθ).mp
      (by nlinarith [hx₁ hfin.some, hx₂ hfin.some, hc_dir.1, hξ_pos])
  · intro hθ; have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using hθ)
    refine ⟨⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩,
      ξ_minus * Real.cos θ, (isEllipticityDirectionWithOn_iff_hermitian_eigenvalues hH θ _).mpr
        ⟨mul_pos hξ_pos hcos, hae.mono fun _ hx i ↦ mul_le_mul_of_nonneg_right (hx i) hcos.le⟩⟩

/-- For a Hermitian tensor field with uniformly negative eigenvalues a.e.,
`thetaSetOn μ Ξ = Set.Ico (-π) (-π / 2) ∪ Set.Ioc (π / 2) π`. -/
theorem thetaSetOn_hermitian_neg {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ x, (Ξ x).IsHermitian) (hneg : ∃ ξ_minus : ℝ,
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ∀ i : Fin d, (hH x).eigenvalues i ≤ -ξ_minus) :
    thetaSetOn μ Ξ = Set.Ico (-Real.pi) (-Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi := by
  have : NeZero μ := ⟨hμ⟩; have hfin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨ξ_minus, hξ_pos, hae⟩ := hneg; ext θ; rw [mem_thetaSetOn_iff]; constructor
  · rintro ⟨hθ, c, hc_dir⟩
    obtain ⟨x, hx₁, hx₂⟩ := (hae.and ((isEllipticityDirectionWithOn_iff_hermitian_eigenvalues hH θ
      c).mp hc_dir).2).exists
    exact (cos_neg_iff_of_mem_Icc_pi hθ).mp
      (by nlinarith [hx₁ hfin.some, hx₂ hfin.some, hc_dir.1, hξ_pos])
  · intro hθ
    have hθ_Icc : θ ∈ Set.Icc (-Real.pi) Real.pi := hθ.elim
      (fun h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩)
      (fun h ↦ ⟨by linarith [h.1, Real.pi_pos], h.2⟩)
    have hcos_neg : Real.cos θ < 0 := (cos_neg_iff_of_mem_Icc_pi hθ_Icc).mpr hθ
    refine ⟨hθ_Icc, ξ_minus * (-Real.cos θ),
      (isEllipticityDirectionWithOn_iff_hermitian_eigenvalues hH θ _).mpr
        ⟨mul_pos hξ_pos (neg_pos.mpr hcos_neg),
          hae.mono fun _ hx i ↦ by nlinarith [hx i, hcos_neg]⟩⟩

/-- For an elliptic Hermitian tensor field with strictly positive eigenvalues a.e.,
`thetaSetOn μ Ξ = Set.Ioo (-π / 2) (π / 2)`. -/
theorem thetaSetOn_hermitian_pos_of_isEllipticTensorOn {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ x, (Ξ x).IsHermitian)
    (hEll : IsEllipticTensorOn μ Ξ) (hpos : ∀ᵐ x ∂μ, ∀ i : Fin d, 0 < (hH x).eigenvalues i) :
    thetaSetOn μ Ξ = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have : NeZero μ := ⟨hμ⟩; have hfin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨ξ_minus, _, hξ_pos, _, hpos_eigs | hneg_eigs⟩ :=
    (ellipticHermitianOn_iff hμ hd hEll.1 hH).mp hEll
  · exact thetaSetOn_hermitian_pos hμ hd hH ⟨ξ_minus, hξ_pos, hpos_eigs.mono fun _ h i ↦ (h i).1⟩
  · obtain ⟨x, hx₁, hx₂⟩ := (hpos.and hneg_eigs).exists
    linarith [hx₁ hfin.some, (hx₂ hfin.some).2, hξ_pos]

/-- For an elliptic Hermitian tensor field with strictly negative eigenvalues a.e.,
`thetaSetOn μ Ξ = Set.Ico (-π) (-π / 2) ∪ Set.Ioc (π / 2) π`. -/
theorem thetaSetOn_hermitian_neg_of_isEllipticTensorOn {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ x, (Ξ x).IsHermitian)
    (hEll : IsEllipticTensorOn μ Ξ) (hneg : ∀ᵐ x ∂μ, ∀ i : Fin d, (hH x).eigenvalues i < 0) :
    thetaSetOn μ Ξ = Set.Ico (-Real.pi) (-Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi := by
  have : NeZero μ := ⟨hμ⟩; have hfin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨ξ_minus, _, hξ_pos, _, hpos_eigs | hneg_eigs⟩ :=
    (ellipticHermitianOn_iff hμ hd hEll.1 hH).mp hEll
  · obtain ⟨x, hx₁, hx₂⟩ := (hneg.and hpos_eigs).exists
    linarith [hx₁ hfin.some, (hx₂ hfin.some).1, hξ_pos]
  · exact thetaSetOn_hermitian_neg hμ hd hH ⟨ξ_minus, hξ_pos, hneg_eigs.mono fun _ h i ↦ (h i).2⟩

end NormalAndHermitianFields

end Papers.arxiv_2407_09834
