module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BlaschkePetkantschin.SpecialFunctions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Sections 5 & 6: Closed-Form Densities, Expectations, Asymptotics, and Errata

Formalization of the explicit formulas, high-dimensional Stirling asymptotics, odd-dimension
symmetry families, and source discrepancies from Sections 5 and 6 of Emil Dare, Markus Kiderlen, and
Christoph Thäle, *A Blaschke–Petkantschin formula for linear and affine subspaces with application
to intersection probabilities* (`arXiv:2404.14253`, `EmilMarkusChristoph.tex:628–703, 867–881`):

1. **High-dimensional Stirling asymptotics**:
   - `unitBallInterProb_eq_gamma_ratio`, `tendsto_unitBallInterProb_asymptotic`, and
     `tendsto_unitBallInterProb_gamma_asymptotic` (`EmilMarkusChristoph.tex:628–636`).
   - `tendsto_tangentSphereExpectation_div_sqrt` (`EmilMarkusChristoph.tex:877–881`).
2. **Odd-dimensional $p_{n,q,\gamma} = 1/2$ families (`EmilMarkusChristoph.tex:701`)**:
   - `unitBallInterProb_odd_half_mid` and `unitBallInterProb_odd_half_top`.
3. **Explicit closed-form densities, hitting probabilities, and expectations
   (`EmilMarkusChristoph.tex:651–698`)**:
   - `rawUnitBallDensity` and exact evaluations for $(n, q, \gamma) \in \{(2, 1, 0), (3, 2, 1),
     (3, 1, 0), (8, 5, 2), (9, 5, 3), (9, 6, 1)\}$.
4. **Source discrepancies refutations**:
   - `not_published_unitBallInterProb_asymptotic` (`EmilMarkusChristoph.tex:634`),
     `not_published_f_3_2_1` (`EmilMarkusChristoph.tex:661`),
     `not_published_f_9_6_1_le_one` (`EmilMarkusChristoph.tex:693`),
     `not_published_f_9_6_1_gt_one` (`EmilMarkusChristoph.tex:694`), and
     `not_published_corollary_6_3_second_eq` (`EmilMarkusChristoph.tex:871–874`).
-/

public section

namespace Papers.arxiv_2404_14253

open Filter MeasureTheory Set
open scoped ENNReal Topology

section HighDimensionalAsymptotics

/-- Gamma-function representation of the unit-ball intersection probability $p_{n,q,\gamma}$ for
$0 \le \gamma < q < n$. -/
theorem unitBallInterProb_eq_gamma_ratio {n q γ : ℕ} (hγq : γ < q) (hqn : q < n) :
    (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n + 1)) /
        (EuclideanSpace.sphereArea (q + 1) *
          EuclideanSpace.sphereArea (n - (q - γ) + 1)) =
      (Real.Gamma (((q + 1 : ℕ) : ℝ) / 2) *
          Real.Gamma (((n - (q - γ) + 1 : ℕ) : ℝ) / 2)) /
        (Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2)) := by
  have hGγ : Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGq : Real.Gamma (((q + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGn : Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsub_pos : 0 < n - (q - γ) + 1 := by omega
  have hGsub : Real.Gamma (((n - (q - γ) + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_eq :
      Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) =
        Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) *
          Real.pi ^ (((n - (q - γ) + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    congr 1
    have hidx : n - (q - γ) + 1 + q = n + 1 + γ := by omega
    have hcast : ((n - (q - γ) + 1 + q : ℕ) : ℝ) = ((n + 1 + γ : ℕ) : ℝ) := by exact_mod_cast hidx
    push_cast at hcast ⊢
    linarith
  have hpγ : Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpq : Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpn : Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpsub : Real.pi ^ (((n - (q - γ) + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [EuclideanSpace.sphereArea_def, EuclideanSpace.sphereArea_def,
    EuclideanSpace.sphereArea_def, EuclideanSpace.sphereArea_def]
  calc
    (2 * Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2) *
          (2 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2))) /
        (2 * Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((q + 1 : ℕ) : ℝ) / 2) *
          (2 * Real.pi ^ (((n - (q - γ) + 1 : ℕ) : ℝ) / 2) /
            Real.Gamma (((n - (q - γ) + 1 : ℕ) : ℝ) / 2)))
      = (4 * (Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            (Real.Gamma (((q + 1 : ℕ) : ℝ) / 2) *
              Real.Gamma (((n - (q - γ) + 1 : ℕ) : ℝ) / 2))) /
          (4 * (Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) *
              Real.pi ^ (((n - (q - γ) + 1 : ℕ) : ℝ) / 2)) *
            (Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2))) := by
          field_simp [hGγ, hGq, hGn, hGsub, hpγ, hpq, hpn, hpsub]
    _ = _ := by
          rw [hpi_eq]
          field_simp [hGγ, hGq, hGn, hGsub, hpq, hpsub]

/-- High-dimensional Stirling asymptotic for $p_{n,q,\gamma}$ in sphere-area form: for fixed
$0 \le \gamma < q$, $p_{n,q,\gamma} / \bigl((\omega_{\gamma+1}/\omega_{q+1})
(2\pi/n)^{(q-\gamma)/2}\bigr) \to 1$ as $n \to \infty$. -/
theorem tendsto_unitBallInterProb_asymptotic {q γ : ℕ} (hγq : γ < q) :
    Tendsto
      (fun n : ℕ ↦
        ((EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n + 1)) /
            (EuclideanSpace.sphereArea (q + 1) *
              EuclideanSpace.sphereArea (n - (q - γ) + 1))) /
          ((EuclideanSpace.sphereArea (γ + 1) / EuclideanSpace.sphereArea (q + 1)) *
            (2 * Real.pi / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2)))
      atTop (𝓝 1) := by
  have _ := hγq
  refine (EuclideanSpace.tendsto_sphereArea_succ_div_sphereArea_sub_div_rpow (q - γ)).congr' ?_
  filter_upwards [eventually_ge_atTop (max q 1)] with n hn
  have hqn : q ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hωγ : EuclideanSpace.sphereArea (γ + 1) ≠ 0 :=
    EuclideanSpace.sphereArea_ne_zero (Nat.succ_pos γ)
  have hωq : EuclideanSpace.sphereArea (q + 1) ≠ 0 :=
    EuclideanSpace.sphereArea_ne_zero (Nat.succ_pos q)
  have hωsub : EuclideanSpace.sphereArea (n + 1 - (q - γ)) ≠ 0 :=
    EuclideanSpace.sphereArea_ne_zero (by omega)
  have hpow : (2 * Real.pi / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hidx : n - (q - γ) + 1 = n + 1 - (q - γ) := by omega
  rw [hidx]
  field_simp [hωγ, hωq, hωsub, hpow]

/-- High-dimensional Stirling asymptotic for $p_{n,q,\gamma}$ in Gamma-function form: for fixed
$0 \le \gamma < q$, $p_{n,q,\gamma} / \bigl((\Gamma((q+1)/2)/\Gamma((\gamma+1)/2))
(2/n)^{(q-\gamma)/2}\bigr) \to 1$ as $n \to \infty$. -/
theorem tendsto_unitBallInterProb_gamma_asymptotic {q γ : ℕ} (hγq : γ < q) :
    Tendsto
      (fun n : ℕ ↦
        ((EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n + 1)) /
            (EuclideanSpace.sphereArea (q + 1) *
              EuclideanSpace.sphereArea (n - (q - γ) + 1))) /
          ((Real.Gamma (((q + 1 : ℕ) : ℝ) / 2) /
              Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2)) *
            (2 / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2)))
      atTop (𝓝 1) := by
  refine (tendsto_unitBallInterProb_asymptotic hγq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hGγ : Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGq : Real.Gamma (((q + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpγ : Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpq : Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpd : Real.pi ^ (((q - γ : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi_rel :
      Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((q - γ : ℕ) : ℝ) / 2) =
        Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    rw [Nat.cast_sub hγq.le]
    push_cast
    ring
  have h2pin : (2 * Real.pi / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2) =
      Real.pi ^ (((q - γ : ℕ) : ℝ) / 2) * (2 / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2) := by
    rw [show 2 * Real.pi / (n : ℝ) = Real.pi * (2 / (n : ℝ)) by ring,
      Real.mul_rpow Real.pi_pos.le (by positivity)]
  congr 1
  rw [EuclideanSpace.sphereArea_def, EuclideanSpace.sphereArea_def, h2pin]
  calc
    (2 * Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2) /
          (2 * Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((q + 1 : ℕ) : ℝ) / 2))) *
        (Real.pi ^ (((q - γ : ℕ) : ℝ) / 2) * (2 / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2))
      = ((Real.pi ^ (((γ + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (((q - γ : ℕ) : ℝ) / 2)) *
            Real.Gamma (((q + 1 : ℕ) : ℝ) / 2)) /
          (Real.pi ^ (((q + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((γ + 1 : ℕ) : ℝ) / 2)) *
          (2 / (n : ℝ)) ^ (((q - γ : ℕ) : ℝ) / 2) := by
          field_simp [hGγ, hGq, hpγ, hpq, hpd]
    _ = _ := by
          rw [hpi_rel]
          field_simp [hGγ, hGq, hpq]

/-- High-dimensional Stirling asymptotic for the Section 6 tangent-sphere expected distance
$\mathbb{E} d(o, E \cap L) / \sqrt{n} \to (2\pi)^{-1/2} \omega_{\gamma+1}/\omega_\gamma$ as
$n \to \infty$ for fixed $1 \le \gamma < q$. -/
theorem tendsto_tangentSphereExpectation_div_sqrt {q γ : ℕ} (hγ : 1 ≤ γ) (hγq : γ < q) :
    Tendsto
      (fun n : ℕ ↦
        ((EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q + γ)) /
            (EuclideanSpace.sphereArea γ *
              EuclideanSpace.sphereArea (n - (q - γ) + 1))) /
          Real.sqrt n)
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) *
        (EuclideanSpace.sphereArea (γ + 1) / EuclideanSpace.sphereArea γ))) := by
  have hshift_top : Tendsto (fun n : ℕ ↦ n - (q - γ)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h _)
      fun b ↦ ⟨b + (q - γ), by omega⟩
  have h1 := EuclideanSpace.tendsto_sphereArea_div_sphereArea_succ_mul_sqrt.comp hshift_top
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (((n - (q - γ) : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    have hinner : Tendsto (fun n : ℕ ↦ 1 - ((q - γ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hinner
    rw [Real.sqrt_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (max q 1)] with n hn
    have hqn : q ≤ n := le_of_max_le_left hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Function.comp_apply, Nat.cast_sub (by omega : q - γ ≤ n)]
    congr 1
    field_simp [hn0.ne']
  have hprod := (h1.mul hsqrt_lim).const_mul
    (EuclideanSpace.sphereArea (γ + 1) / EuclideanSpace.sphereArea γ)
  rw [mul_one, mul_comm (EuclideanSpace.sphereArea (γ + 1) / EuclideanSpace.sphereArea γ)] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max q 1)] with n hn
  have hqn : q ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm_pos : 0 < n - (q - γ) := by omega
  have hm0 : (0 : ℝ) < (n - (q - γ) : ℕ) := by exact_mod_cast hm_pos
  have hωγ : EuclideanSpace.sphereArea γ ≠ 0 := EuclideanSpace.sphereArea_ne_zero hγ
  have hωm1 : EuclideanSpace.sphereArea (n - (q - γ) + 1) ≠ 0 :=
    EuclideanSpace.sphereArea_ne_zero (by omega)
  have hsm : Real.sqrt ((n - (q - γ) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hidx : n - q + γ = n - (q - γ) := by omega
  rw [Function.comp_apply, hidx, Real.sqrt_div hm0.le]
  field_simp [hωγ, hωm1, hsm, hsn]

end HighDimensionalAsymptotics

section OddDimensionHalfFamilies

/-- First odd-dimensional $p_{n,q,\gamma} = 1/2$ family (`EmilMarkusChristoph.tex:701`): for
$n = 2k + 1$ ($k \ge 1$), $\gamma = k - 1$, and $q = k + 1$, one has $p_{n,q,\gamma} = 1/2$. -/
theorem unitBallInterProb_odd_half_mid {k : ℕ} (hk : 1 ≤ k) :
    let n := 2 * k + 1
    let γ := k - 1
    let q := k + 1
    γ < q ∧ q < n ∧
      (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n + 1)) /
        (EuclideanSpace.sphereArea (q + 1) *
          EuclideanSpace.sphereArea (n - (q - γ) + 1)) = 1 / 2 := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have h1 : k - 1 + 1 = k := by omega
  have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  have h3 : k + 1 + 1 = k + 2 := by omega
  have h4 : 2 * k + 1 - (k + 1 - (k - 1)) + 1 = 2 * k := by omega
  rw [h1, h2, h3, h4, EuclideanSpace.sphereArea_add_two hk,
    EuclideanSpace.sphereArea_add_two (by omega : 0 < 2 * k)]
  have hωk : EuclideanSpace.sphereArea k ≠ 0 := EuclideanSpace.sphereArea_ne_zero hk
  have hω2k : EuclideanSpace.sphereArea (2 * k) ≠ 0 :=
    EuclideanSpace.sphereArea_ne_zero (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  push_cast
  field_simp [hωk, hω2k, hk0, hpi]

/-- Second odd-dimensional $p_{n,q,\gamma} = 1/2$ family (`EmilMarkusChristoph.tex:701`): for
$n = 2k + 1$ ($k \ge 1$), $\gamma = k - 1$, and $q = 2k - 1$, one has $p_{n,q,\gamma} = 1/2$. -/
theorem unitBallInterProb_odd_half_top {k : ℕ} (hk : 1 ≤ k) :
    let n := 2 * k + 1
    let γ := k - 1
    let q := 2 * k - 1
    γ < q ∧ q < n ∧
      (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n + 1)) /
        (EuclideanSpace.sphereArea (q + 1) *
          EuclideanSpace.sphereArea (n - (q - γ) + 1)) = 1 / 2 := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have h1 : k - 1 + 1 = k := by omega
  have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  have h3 : 2 * k - 1 + 1 = 2 * k := by omega
  have h4 : 2 * k + 1 - (2 * k - 1 - (k - 1)) + 1 = k + 2 := by omega
  rw [h1, h2, h3, h4, EuclideanSpace.sphereArea_add_two hk,
    EuclideanSpace.sphereArea_add_two (by omega : 0 < 2 * k)]
  have hωk : EuclideanSpace.sphereArea k ≠ 0 := EuclideanSpace.sphereArea_ne_zero hk
  have hω2k : EuclideanSpace.sphereArea (2 * k) ≠ 0 :=
    EuclideanSpace.sphereArea_ne_zero (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  push_cast
  field_simp [hωk, hω2k, hk0, hpi]

end OddDimensionHalfFamilies

section ClosedFormDensitiesAndExpectations

/-- Raw piecewise density expression $f_{n,q,\gamma}(\delta)$ from Theorem 5.1 of
`arXiv:2404.14253` (`EmilMarkusChristoph.tex:570–573`), extended by $0$ for $\delta < 0$. -/
@[expose] noncomputable def rawUnitBallDensity (n q γ : ℕ) (δ : ℝ) : ℝ :=
  if δ < 0 then 0
  else if δ ≤ 1 then
    ((q - γ : ℕ) : ℝ) *
      (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q) /
        EuclideanSpace.sphereArea (n - (q - γ) + 1)) *
      (EuclideanSpace.sphereArea (n + 1) /
        (EuclideanSpace.sphereArea (q + 1) * EuclideanSpace.sphereArea (n - q))) *
      δ ^ (q - γ - 1)
  else
    ((q - γ : ℕ) : ℝ) *
      (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q) /
        EuclideanSpace.sphereArea (n - (q - γ) + 1)) *
      ((1 / 2 : ℝ) * δ ^ (q - γ - 1) *
        ProbabilityTheory.incompleteBeta (1 / δ ^ 2)
          (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2))

/-- Definitional unfolding lemma for `rawUnitBallDensity`. -/
theorem rawUnitBallDensity_def (n q γ : ℕ) (δ : ℝ) :
    rawUnitBallDensity n q γ δ =
      if δ < 0 then 0
      else if δ ≤ 1 then
        ((q - γ : ℕ) : ℝ) *
          (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q) /
            EuclideanSpace.sphereArea (n - (q - γ) + 1)) *
          (EuclideanSpace.sphereArea (n + 1) /
            (EuclideanSpace.sphereArea (q + 1) * EuclideanSpace.sphereArea (n - q))) *
          δ ^ (q - γ - 1)
      else
        ((q - γ : ℕ) : ℝ) *
          (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q) /
            EuclideanSpace.sphereArea (n - (q - γ) + 1)) *
          ((1 / 2 : ℝ) * δ ^ (q - γ - 1) *
            ProbabilityTheory.incompleteBeta (1 / δ ^ 2)
              (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) := rfl

/-- Evaluation of `rawUnitBallDensity` on `[0, 1]`. -/
theorem rawUnitBallDensity_of_mem_Icc (n q γ : ℕ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity n q γ δ =
      ((q - γ : ℕ) : ℝ) *
        (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q) /
          EuclideanSpace.sphereArea (n - (q - γ) + 1)) *
        (EuclideanSpace.sphereArea (n + 1) /
          (EuclideanSpace.sphereArea (q + 1) * EuclideanSpace.sphereArea (n - q))) *
        δ ^ (q - γ - 1) := by
  rw [rawUnitBallDensity_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hδ.1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hδ.2))]

/-- Evaluation of `rawUnitBallDensity` on `(1, ∞)`. -/
theorem rawUnitBallDensity_of_one_lt (n q γ : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity n q γ δ =
      ((q - γ : ℕ) : ℝ) *
        (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q) /
          EuclideanSpace.sphereArea (n - (q - γ) + 1)) *
        ((1 / 2 : ℝ) * δ ^ (q - γ - 1) *
          ProbabilityTheory.incompleteBeta (1 / δ ^ 2)
            (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) := by
  rw [rawUnitBallDensity_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ by linarith)]

private lemma rawUnitBallDensity_nonneg {n q : ℕ} (hqn : q < n) (γ : ℕ) (δ : ℝ) :
    0 ≤ rawUnitBallDensity n q γ δ := by
  rw [rawUnitBallDensity_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hδ : 0 ≤ δ := not_lt.mp h1
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (EuclideanSpace.sphereArea_nonneg _)
        (EuclideanSpace.sphereArea_nonneg _)) (EuclideanSpace.sphereArea_nonneg _)))
      (div_nonneg (EuclideanSpace.sphereArea_nonneg _)
        (mul_nonneg (EuclideanSpace.sphereArea_nonneg _) (EuclideanSpace.sphereArea_nonneg _))))
      (pow_nonneg hδ _)
  · have hδ : 0 ≤ δ := not_lt.mp h1
    have hnq : 0 < n - q := Nat.sub_pos_of_lt hqn
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (EuclideanSpace.sphereArea_nonneg _)
        (EuclideanSpace.sphereArea_nonneg _)) (EuclideanSpace.sphereArea_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hδ _))
        (ProbabilityTheory.incompleteBeta_nonneg (by positivity) (by positivity)))

private lemma sphereArea_five : EuclideanSpace.sphereArea 5 = 8 * Real.pi ^ 2 / 3 := by
  have h := EuclideanSpace.sphereArea_add_two (m := 3) (by norm_num)
  rw [EuclideanSpace.sphereArea_three] at h
  norm_num at h
  linarith

private lemma sphereArea_six : EuclideanSpace.sphereArea 6 = Real.pi ^ 3 := by
  have h := EuclideanSpace.sphereArea_add_two (m := 4) (by norm_num)
  rw [EuclideanSpace.sphereArea_four] at h
  norm_num at h
  linarith

private lemma sphereArea_seven : EuclideanSpace.sphereArea 7 = 16 * Real.pi ^ 3 / 15 := by
  have h := EuclideanSpace.sphereArea_add_two (m := 5) (by norm_num)
  rw [sphereArea_five] at h
  norm_num at h
  linarith

private lemma sphereArea_eight : EuclideanSpace.sphereArea 8 = Real.pi ^ 4 / 3 := by
  have h := EuclideanSpace.sphereArea_add_two (m := 6) (by norm_num)
  rw [sphereArea_six] at h
  norm_num at h
  linarith

private lemma sphereArea_nine : EuclideanSpace.sphereArea 9 = 32 * Real.pi ^ 4 / 105 := by
  have h := EuclideanSpace.sphereArea_add_two (m := 7) (by norm_num)
  rw [sphereArea_seven] at h
  norm_num at h
  linarith

private lemma sphereArea_ten : EuclideanSpace.sphereArea 10 = Real.pi ^ 5 / 12 := by
  have h := EuclideanSpace.sphereArea_add_two (m := 8) (by norm_num)
  rw [sphereArea_eight] at h
  norm_num at h
  linarith

private lemma incompleteBeta_three_three_halves {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.incompleteBeta c 3 (3 / 2) =
      (2 / 105) * (8 - (15 * c ^ 2 + 12 * c + 8) * Real.sqrt (1 - c) ^ 3) := by
  let g : ℝ → ℝ := fun x ↦
    ProbabilityTheory.incompleteBeta x 3 (3 / 2) -
      (2 / 105) * (8 - (15 * x ^ 2 + 12 * x + 8) * Real.sqrt (1 - x) ^ 3)
  have hg0 : g 0 = 0 := by
    simp [g, ProbabilityTheory.incompleteBeta_zero (by norm_num : (0 : ℝ) < 3)]
  have hg_cont : Continuous g := by
    refine (ProbabilityTheory.continuous_incompleteBeta (by norm_num) (by norm_num)).sub ?_
    fun_prop
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hsx1 : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr hx1).ne'
    have hsqx1 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hx1.le
    have hd_sq1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y))
        (1 / (2 * Real.sqrt (1 - x)) * (-1)) x :=
      (Real.hasDerivAt_sqrt hx1.ne').comp x ((hasDerivAt_id x).const_sub 1)
    have hd_cube : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y) ^ 3)
        ((3 : ℕ) * Real.sqrt (1 - x) ^ (3 - 1) * (1 / (2 * Real.sqrt (1 - x)) * (-1))) x :=
      hd_sq1.pow 3
    have hd_poly : HasDerivAt (fun y : ℝ ↦ 15 * y ^ 2 + 12 * y + 8)
        (15 * ((2 : ℕ) * x ^ (2 - 1)) + 12 * 1) x :=
      (((hasDerivAt_pow 2 x).const_mul 15).add ((hasDerivAt_id x).const_mul 12)).add_const 8
    have hd_rhs := ((hd_poly.mul hd_cube).const_sub 8).const_mul (2 / 105 : ℝ)
    dsimp only [Pi.mul_apply] at hd_rhs
    have hd_lhs := ProbabilityTheory.hasDerivAt_incompleteBeta (a := 3) (b := 3 / 2)
      (by norm_num) (by norm_num) hx
    refine (hd_lhs.sub hd_rhs).congr_deriv ?_
    have hexp1 : x ^ ((3 : ℝ) - 1) = x ^ 2 := by norm_num
    have hexp2 : (1 - x) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (1 - x) := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hexp1, hexp2]
    norm_num
    field_simp [hsx1]
    rw [hsqx1]
    ring
  suffices hgc : g c = 0 from sub_eq_zero.mp hgc
  rcases hc.1.eq_or_lt with rfl | hc0
  · exact hg0
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hc0
      hg_cont.continuousOn (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans_le hc.2⟩)
    rw [hg0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hc0.ne'

private lemma incompleteBeta_seven_halves_three_halves {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.incompleteBeta c (7 / 2) (3 / 2) =
      (5 / 64) * Real.arcsin (Real.sqrt c) -
        (1 / 192) * (15 + 10 * c + 8 * c ^ 2 - 48 * c ^ 3) * Real.sqrt c * Real.sqrt (1 - c) := by
  let g : ℝ → ℝ := fun x ↦
    ProbabilityTheory.incompleteBeta x (7 / 2) (3 / 2) -
      ((5 / 64) * Real.arcsin (Real.sqrt x) -
        (1 / 192) * (15 + 10 * x + 8 * x ^ 2 - 48 * x ^ 3) * Real.sqrt x * Real.sqrt (1 - x))
  have hg0 : g 0 = 0 := by
    simp [g, ProbabilityTheory.incompleteBeta_zero (by norm_num : (0 : ℝ) < 7 / 2)]
  have hg_cont : Continuous g := by
    refine (ProbabilityTheory.continuous_incompleteBeta (by norm_num) (by norm_num)).sub ?_
    fun_prop
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    have hsx1 : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr hx1).ne'
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1.le
    have hsqx1 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hx1.le
    have hlt1 : Real.sqrt x < 1 := (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one
    have hd_sq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.1.ne'
    have hd_sq1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y))
        (1 / (2 * Real.sqrt (1 - x)) * (-1)) x :=
      (Real.hasDerivAt_sqrt hx1.ne').comp x ((hasDerivAt_id x).const_sub 1)
    have hd_arc : HasDerivAt (fun y : ℝ ↦ Real.arcsin (Real.sqrt y))
        (1 / √(1 - Real.sqrt x ^ 2) * (1 / (2 * Real.sqrt x))) x :=
      (Real.hasDerivAt_arcsin (by linarith [Real.sqrt_pos.mpr hx.1]) hlt1.ne).comp x hd_sq
    have hd_poly : HasDerivAt
        (fun y : ℝ ↦ (1 / 192 : ℝ) * (15 + 10 * y + 8 * y ^ 2 - 48 * y ^ 3))
        ((1 / 192 : ℝ) * (0 + 10 * 1 + 8 * ((2 : ℕ) * x ^ (2 - 1)) -
          48 * ((3 : ℕ) * x ^ (3 - 1)))) x :=
      ((((hasDerivAt_const x (15 : ℝ)).add ((hasDerivAt_id x).const_mul 10)).add
        ((hasDerivAt_pow 2 x).const_mul 8)).sub
        ((hasDerivAt_pow 3 x).const_mul 48)).const_mul (1 / 192 : ℝ)
    have hd_rhs : HasDerivAt
        (fun y : ℝ ↦ (5 / 64) * Real.arcsin (Real.sqrt y) -
          (1 / 192) * (15 + 10 * y + 8 * y ^ 2 - 48 * y ^ 3) * Real.sqrt y * Real.sqrt (1 - y))
        ((5 / 64) * (1 / √(1 - Real.sqrt x ^ 2) * (1 / (2 * Real.sqrt x))) -
          (((1 / 192 : ℝ) * (0 + 10 * 1 + 8 * ((2 : ℕ) * x ^ (2 - 1)) -
              48 * ((3 : ℕ) * x ^ (3 - 1))) * Real.sqrt x +
            (1 / 192 : ℝ) * (15 + 10 * x + 8 * x ^ 2 - 48 * x ^ 3) * (1 / (2 * Real.sqrt x))) *
              Real.sqrt (1 - x) +
            (1 / 192 : ℝ) * (15 + 10 * x + 8 * x ^ 2 - 48 * x ^ 3) * Real.sqrt x *
              (1 / (2 * Real.sqrt (1 - x)) * (-1)))) x :=
      (hd_arc.const_mul (5 / 64)).sub ((hd_poly.mul hd_sq).mul hd_sq1)
    have hd_lhs := ProbabilityTheory.hasDerivAt_incompleteBeta (a := 7 / 2) (b := 3 / 2)
      (by norm_num) (by norm_num) hx
    refine (hd_lhs.sub hd_rhs).congr_deriv ?_
    have hexp1 : x ^ ((7 : ℝ) / 2 - 1) = x ^ 2 * Real.sqrt x := by
      rw [show (7 : ℝ) / 2 - 1 = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hx.1,
        Real.rpow_two, Real.sqrt_eq_rpow]
    have hexp2 : (1 - x) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (1 - x) := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hexp1, hexp2, hsqx]
    norm_num
    field_simp [hsx, hsx1]
    rw [hsqx, hsqx1]
    ring
  suffices hgc : g c = 0 from sub_eq_zero.mp hgc
  rcases hc.1.eq_or_lt with rfl | hc0
  · exact hg0
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hc0
      hg_cont.continuousOn (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans_le hc.2⟩)
    rw [hg0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hc0.ne'

private lemma hasDerivAt_one_div {δ : ℝ} (hδ : δ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / δ ^ 2)) δ := by
  simpa only [one_div] using (hasDerivAt_inv hδ).congr_deriv (by ring)

private lemma hasDerivAt_one_div_sq {δ : ℝ} (hδ : δ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-(2 / δ ^ 3)) δ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * δ ^ (2 - 1)) / (δ ^ 2) ^ 2) δ :=
    (hasDerivAt_pow 2 δ).inv (pow_ne_zero 2 hδ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-(2 * δ ^ (2 - 1)) / (δ ^ 2) ^ 2) δ := by
    simpa only [one_div] using h1
  refine h2.congr_deriv ?_
  norm_num
  field_simp [hδ]

private lemma continuousWithinAt_one_div_pow_Ici_one (k : ℕ) :
    ContinuousWithinAt (fun x : ℝ ↦ 1 / x ^ k) (Ici 1) 1 :=
  continuousWithinAt_const.div (continuous_pow k).continuousWithinAt (by norm_num)

private lemma integral_zero_one_const_mul_pow (g : ℝ → ℝ) (c : ℝ) (k : ℕ)
    (hcongr : EqOn g (fun δ : ℝ ↦ c * δ ^ k) (uIcc 0 1)) :
    IntegrableOn g (Ioc 0 1) ∧ ∫ δ in (0 : ℝ)..1, g δ = c / ((k : ℝ) + 1) := by
  have hcont : Continuous (fun δ : ℝ ↦ c * δ ^ k) := continuous_const.mul (continuous_pow k)
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hcont.intervalIntegrable 0 1).congr (hcongr.symm.mono Set.uIoc_subset_uIcc)
  · rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring

private lemma integral_Ioi_zero_of_antideriv {g F : ℝ → ℝ} {L : ℝ}
    (hF_cont : ContinuousWithinAt F (Ici 1) 1)
    (hF_deriv : ∀ δ ∈ Ioi (1 : ℝ), HasDerivAt F (g δ) δ)
    (hg_nonneg : ∀ δ ∈ Ioi (1 : ℝ), 0 ≤ g δ)
    (hF_lim : Tendsto F atTop (𝓝 L))
    (hint_Ioc : IntegrableOn g (Ioc 0 1)) :
    ∫ δ in Ioi (0 : ℝ), g δ = (∫ δ in (0 : ℝ)..1, g δ) + (L - F 1) := by
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint_Ioi : IntegrableOn g (Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hg_nonneg hF_lim
  have hval_Ioi : ∫ δ in Ioi (1 : ℝ), g δ = L - F 1 :=
    integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hg_nonneg hF_lim
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
    intervalIntegral.integral_of_le zero_le_one, hval_Ioi]

private lemma arcsin_sub_self_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    0 ≤ Real.arcsin u - u ∧ Real.arcsin u - u ≤ (2 / 3 : ℝ) * u ^ 3 := by
  rcases hu0.eq_or_lt with rfl | hu
  · simp
  · constructor
    · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope Real.arcsin
        (fun x ↦ 1 / √(1 - x ^ 2)) hu Real.continuous_arcsin.continuousOn
        (fun x hx ↦ Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2, hu_half]))
      rw [Real.arcsin_zero, sub_zero, sub_zero, eq_div_iff hu.ne'] at hs
      have hsq_le : √(1 - ξ ^ 2) ≤ 1 := by
        conv_rhs => rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith [hξ.1])
      have hsqrt_pos : 0 < √(1 - ξ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hξ.1, hξ.2, hu_half])
      have hone_le : 1 ≤ 1 / √(1 - ξ ^ 2) := (one_le_div hsqrt_pos).mpr hsq_le
      nlinarith
    · let ψ : ℝ → ℝ := fun x ↦ Real.arcsin x - x - (2 / 3 : ℝ) * x ^ 3
      obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope ψ
        (fun x ↦ 1 / √(1 - x ^ 2) - 1 - 2 * x ^ 2) hu
        ((Real.continuous_arcsin.sub continuous_id).sub
          (continuous_const.mul (continuous_pow 3))).continuousOn
        (fun x hx ↦ by
          have hd := ((Real.hasDerivAt_arcsin (by linarith [hx.1])
            (by linarith [hx.2, hu_half])).sub (hasDerivAt_id x)).sub
            ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))
          refine hd.congr_deriv ?_
          norm_num
          ring)
      have hξ1 : ξ < 1 / 2 := lt_of_lt_of_le hξ.2 hu_half
      have hsqrt_ge : 1 / 2 ≤ √(1 - ξ ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ1])
      have hsqrt_pos : 0 < √(1 - ξ ^ 2) := by linarith
      have hsq : √(1 - ξ ^ 2) ^ 2 = 1 - ξ ^ 2 := Real.sq_sqrt (by nlinarith [hξ.1, hξ1])
      have hnum : 1 - √(1 - ξ ^ 2) ≤ ξ ^ 2 := by nlinarith [hsqrt_ge]
      have hdiv : 1 / √(1 - ξ ^ 2) - 1 ≤ 2 * ξ ^ 2 := by
        rw [div_sub_one hsqrt_pos.ne', div_le_iff₀ hsqrt_pos]
        nlinarith [hsqrt_ge, sq_nonneg ξ]
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      rw [hψ0, sub_zero, sub_zero] at hs
      have hψ_le : ψ u ≤ 0 := by
        have hmul : ψ u = (1 / √(1 - ξ ^ 2) - 1 - 2 * ξ ^ 2) * u :=
          (div_eq_iff hu.ne').mp hs.symm
        rw [hmul]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
      dsimp [ψ] at hψ_le
      linarith

private lemma tendsto_arcsin_inv_sub_inv_atTop :
    Tendsto (fun δ : ℝ ↦ δ ^ 2 * (Real.arcsin (1 / δ) - 1 / δ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun δ : ℝ ↦ (2 / 3 : ℝ) / δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with δ hδ
    have hu_half : 1 / δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    exact mul_nonneg (sq_nonneg δ) (arcsin_sub_self_bounds (by positivity) hu_half).1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with δ hδ
    have hu_half : 1 / δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    have hb := (arcsin_sub_self_bounds (by positivity) hu_half).2
    calc
      δ ^ 2 * (Real.arcsin (1 / δ) - 1 / δ)
        ≤ δ ^ 2 * ((2 / 3 : ℝ) * (1 / δ) ^ 3) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg δ)
      _ = (2 / 3 : ℝ) / δ := by field_simp [show δ ≠ 0 by linarith]

private lemma tendsto_sub_sqrt_sq_sub_one_atTop :
    Tendsto (fun δ : ℝ ↦ δ - Real.sqrt (δ ^ 2 - 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun δ : ℝ ↦ (1 : ℝ) / δ) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with δ hδ
    have hle : Real.sqrt (δ ^ 2 - 1) ≤ δ := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ δ)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with δ hδ
    have hsq : Real.sqrt (δ ^ 2 - 1) ^ 2 = δ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hpos : 0 < δ + Real.sqrt (δ ^ 2 - 1) := by
      linarith [Real.sqrt_nonneg (δ ^ 2 - 1)]
    have hid : δ - Real.sqrt (δ ^ 2 - 1) = 1 / (δ + Real.sqrt (δ ^ 2 - 1)) := by
      rw [eq_div_iff hpos.ne']
      nlinarith [hsq]
    rw [hid]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith)
      (by linarith [Real.sqrt_nonneg (δ ^ 2 - 1)])

private lemma tendsto_rpow_mul_incompleteBeta_inv_sq_atTop {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < 2 * a) :
    Tendsto (fun δ : ℝ ↦ δ ^ p * ProbabilityTheory.incompleteBeta (1 / δ ^ 2) a b)
      atTop (𝓝 0) := by
  have hinv_sq : Tendsto (fun δ : ℝ ↦ 1 / δ ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      exact mem_Ioi.mpr (by positivity)
  have hbeta := (ProbabilityTheory.tendsto_incompleteBeta_div_rpow_div ha hb).comp hinv_sq
  have hpow : Tendsto (fun δ : ℝ ↦ δ ^ (p - 2 * a) / a) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(p - 2 * a))).div_const a
  have hprod := hpow.mul hbeta
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have h1d2 : 0 < 1 / δ ^ 2 := by positivity
  have hinv_rpow : (1 / δ ^ 2) ^ (-a) = δ ^ (2 * a) := by
    rw [one_div, ← Real.rpow_natCast δ 2, ← Real.rpow_neg_one, ← Real.rpow_mul hδ.le,
      ← Real.rpow_mul hδ.le]
    congr 1
    push_cast
    ring
  have hrpow_eq : δ ^ (p - 2 * a) * (1 / δ ^ 2) ^ (-a) = δ ^ p := by
    rw [hinv_rpow, ← Real.rpow_add hδ]
    congr 1
    ring
  have hfrac : ProbabilityTheory.incompleteBeta (1 / δ ^ 2) a b / ((1 / δ ^ 2) ^ a / a) =
      ProbabilityTheory.incompleteBeta (1 / δ ^ 2) a b * a * (1 / δ ^ 2) ^ (-a) := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg h1d2.le]
  simp only [Function.comp_apply]
  rw [hfrac]
  calc
    δ ^ (p - 2 * a) / a *
          (ProbabilityTheory.incompleteBeta (1 / δ ^ 2) a b * a * (1 / δ ^ 2) ^ (-a))
      = (δ ^ (p - 2 * a) * (1 / δ ^ 2) ^ (-a)) *
          ProbabilityTheory.incompleteBeta (1 / δ ^ 2) a b * (a / a) := by ring
    _ = δ ^ p * ProbabilityTheory.incompleteBeta (1 / δ ^ 2) a b := by
          rw [hrpow_eq, div_self ha.ne', mul_one]

/-- Closed form of $f_{2,1,0}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:653–655`). -/
theorem rawUnitBallDensity_two_one_zero_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity 2 1 0 δ = 2 / Real.pi := by
  rw [rawUnitBallDensity_of_mem_Icc 2 1 0 hδ]
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two,
    EuclideanSpace.sphereArea_three]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Closed form of $f_{2,1,0}(\delta)$ for $\delta > 1$ (`EmilMarkusChristoph.tex:653–656`). -/
theorem rawUnitBallDensity_two_one_zero_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity 2 1 0 δ = (2 / Real.pi) * (1 - Real.sqrt (1 - δ ^ (-2 : ℤ))) := by
  have hc : 1 / δ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    nlinarith⟩
  rw [rawUnitBallDensity_of_one_lt 2 1 0 hδ]
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two]
  rw [← one_div, ProbabilityTheory.incompleteBeta_one_one_half hc]
  field_simp [Real.pi_pos.ne']
  ring

/-- Hitting probability $p_{2,1,0} = \int_0^1 f_{2,1,0}(\delta)\,d\delta = 2/\pi$. -/
theorem hittingProb_two_one_zero :
    ∫ δ in (0 : ℝ)..1, rawUnitBallDensity 2 1 0 δ = 2 / Real.pi := by
  have hcongr : EqOn (rawUnitBallDensity 2 1 0) (fun _ ↦ 2 / Real.pi) (uIcc 0 1) := by
    intro δ hδ
    rw [uIcc_of_le zero_le_one] at hδ
    exact rawUnitBallDensity_two_one_zero_of_mem_Icc hδ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp

/-- Repaired closed form of $f_{3,2,1}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:659–662`). -/
theorem rawUnitBallDensity_three_two_one_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity 3 2 1 δ = Real.pi / 4 := by
  rw [rawUnitBallDensity_of_mem_Icc 3 2 1 hδ]
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two,
    EuclideanSpace.sphereArea_three, EuclideanSpace.sphereArea_four]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Repaired closed form of $f_{3,2,1}(\delta)$ for $\delta > 1$
(`EmilMarkusChristoph.tex:659–662`). -/
theorem rawUnitBallDensity_three_two_one_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity 3 2 1 δ =
      (1 / 2) * (Real.arcsin (1 / δ) - Real.sqrt (1 - δ ^ (-2 : ℤ)) / δ) := by
  have hc : 1 / δ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    nlinarith⟩
  have hsqrt : Real.sqrt (1 / δ ^ 2) = 1 / δ := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith), ← one_div]
  rw [rawUnitBallDensity_of_one_lt 3 2 1 hδ]
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two,
    EuclideanSpace.sphereArea_three]
  rw [← one_div, ProbabilityTheory.incompleteBeta_three_halves_one_half hc, hsqrt, ← one_div]
  field_simp [Real.pi_pos.ne', show δ ≠ 0 by linarith]
  ring

/-- Hitting probability $p_{3,2,1} = \int_0^1 f_{3,2,1}(\delta)\,d\delta = \pi/4$. -/
theorem hittingProb_three_two_one :
    ∫ δ in (0 : ℝ)..1, rawUnitBallDensity 3 2 1 δ = Real.pi / 4 := by
  have hcongr : EqOn (rawUnitBallDensity 3 2 1) (fun _ ↦ Real.pi / 4) (uIcc 0 1) := by
    intro δ hδ
    rw [uIcc_of_le zero_le_one] at hδ
    exact rawUnitBallDensity_three_two_one_of_mem_Icc hδ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp

/-- Expected distance $\int_0^\infty \delta f_{3,2,1}(\delta)\,d\delta = \pi/4$
(`EmilMarkusChristoph.tex:673`). -/
theorem expectation_three_two_one :
    ∫ δ in Ioi (0 : ℝ), δ * rawUnitBallDensity 3 2 1 δ = Real.pi / 4 := by
  let g : ℝ → ℝ := fun δ ↦ δ * rawUnitBallDensity 3 2 1 δ
  let F : ℝ → ℝ := fun δ ↦ (1 / 4) * ((δ ^ 2 - 2) * Real.arcsin (1 / δ) - Real.sqrt (δ ^ 2 - 1))
  have hF_deriv : ∀ δ ∈ Ioi (1 : ℝ), HasDerivAt F (g δ) δ := by
    intro δ hδ
    have hδ0 : 0 < δ := by linarith [mem_Ioi.mp hδ]
    have hδ2 : 1 < δ ^ 2 := by nlinarith [mem_Ioi.mp hδ]
    have h1d : 1 / δ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hδ0.ne']
      linarith [mem_Ioi.mp hδ]
    have h1dm1 : 1 / δ ≠ -1 := by linarith [show (0 : ℝ) < 1 / δ by positivity]
    have hd_arc :=
      (Real.hasDerivAt_arcsin h1dm1 h1d).comp δ (hasDerivAt_one_div hδ0.ne')
    have hd_sq :=
      (Real.hasDerivAt_sqrt (by linarith)).comp δ ((hasDerivAt_pow 2 δ).sub_const 1)
    have hd_F := ((((hasDerivAt_pow 2 δ).sub_const 2).mul hd_arc).sub hd_sq).const_mul (1 / 4 : ℝ)
    refine hd_F.congr_deriv ?_
    have hsq_d2 : Real.sqrt (δ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsq_arc : √(1 - (1 / δ) ^ 2) = Real.sqrt (δ ^ 2 - 1) / δ := by
      rw [show 1 - (1 / δ) ^ 2 = (δ ^ 2 - 1) / δ ^ 2 by field_simp [hδ0.ne'],
        Real.sqrt_div (by linarith), Real.sqrt_sq hδ0.le]
    have hsq_zpow : Real.sqrt (1 - δ ^ (-2 : ℤ)) = Real.sqrt (δ ^ 2 - 1) / δ := by
      rw [show 1 - δ ^ (-2 : ℤ) = (δ ^ 2 - 1) / δ ^ 2 by
        rw [zpow_neg, zpow_two]
        field_simp [hδ0.ne'],
        Real.sqrt_div (by linarith), Real.sqrt_sq hδ0.le]
    dsimp [g]
    rw [rawUnitBallDensity_three_two_one_of_one_lt hδ, hsq_arc, hsq_zpow]
    field_simp [hδ0.ne', hsq_d2]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ δ ^ 2 - 1)]
  have hF_cont : ContinuousWithinAt F (Ici 1) 1 := by
    have h1 : ContinuousWithinAt (fun x : ℝ ↦ 1 / x) (Ici 1) 1 :=
      continuousWithinAt_const.div continuousWithinAt_id one_ne_zero
    have h2 : ContinuousWithinAt (fun x : ℝ ↦ Real.arcsin (1 / x)) (Ici 1) 1 :=
      Real.continuous_arcsin.continuousAt.comp_continuousWithinAt h1
    have h3 : ContinuousWithinAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 1)) (Ici 1) 1 :=
      Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        ((continuous_pow 2).sub continuous_const).continuousWithinAt
    dsimp [F]
    exact continuousWithinAt_const.mul
      ((((continuous_pow 2).sub continuous_const).continuousWithinAt.mul h2).sub h3)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h3 : Tendsto (fun δ : ℝ ↦ -2 * Real.arcsin (1 / δ)) atTop (𝓝 0) := by
      have ha : Tendsto (fun δ : ℝ ↦ Real.arcsin (1 / δ)) atTop (𝓝 0) := by
        have hc := Real.continuous_arcsin.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
        rw [Real.arcsin_zero] at hc
        exact hc
      simpa using ha.const_mul (-2 : ℝ)
    have hsum := ((tendsto_arcsin_inv_sub_inv_atTop.add
      tendsto_sub_sqrt_sq_sub_one_atTop).add h3).const_mul (1 / 4 : ℝ)
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    dsimp [F]
    field_simp [hδ.ne']
    ring
  have hF1 : F 1 = -(Real.pi / 8) := by
    dsimp [F]
    norm_num [Real.arcsin_one]
    ring
  obtain ⟨hint_Ioc, hval_01⟩ := integral_zero_one_const_mul_pow g (Real.pi / 4) 1 fun δ hδ ↦ by
    rw [uIcc_of_le zero_le_one] at hδ
    dsimp [g]
    rw [rawUnitBallDensity_three_two_one_of_mem_Icc hδ]
    ring
  change ∫ δ in Ioi (0 : ℝ), g δ = Real.pi / 4
  rw [integral_Ioi_zero_of_antideriv hF_cont hF_deriv
    (fun δ hδ ↦ mul_nonneg (by linarith [mem_Ioi.mp hδ])
      (rawUnitBallDensity_nonneg (by omega : 2 < 3) 1 δ))
    hF_lim hint_Ioc, hval_01, hF1]
  norm_num
  ring

/-- Closed form of $f_{3,1,0}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:665–668`). -/
theorem rawUnitBallDensity_three_one_zero_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity 3 1 0 δ = 1 / 2 := by
  rw [rawUnitBallDensity_of_mem_Icc 3 1 0 hδ]
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two,
    EuclideanSpace.sphereArea_three, EuclideanSpace.sphereArea_four]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Closed form of $f_{3,1,0}(\delta)$ for $\delta > 1$ (`EmilMarkusChristoph.tex:665–668`). -/
theorem rawUnitBallDensity_three_one_zero_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity 3 1 0 δ = (1 / 2) * δ ^ (-2 : ℤ) := by
  have hc : 1 / δ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    nlinarith⟩
  rw [rawUnitBallDensity_of_one_lt 3 1 0 hδ]
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two,
    EuclideanSpace.sphereArea_three]
  rw [← one_div, ProbabilityTheory.incompleteBeta_one_one hc]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Hitting probability $p_{3,1,0} = \int_0^1 f_{3,1,0}(\delta)\,d\delta = 1/2$. -/
theorem hittingProb_three_one_zero :
    ∫ δ in (0 : ℝ)..1, rawUnitBallDensity 3 1 0 δ = 1 / 2 := by
  have hcongr : EqOn (rawUnitBallDensity 3 1 0) (fun _ ↦ (1 / 2 : ℝ)) (uIcc 0 1) := by
    intro δ hδ
    rw [uIcc_of_le zero_le_one] at hδ
    exact rawUnitBallDensity_three_one_zero_of_mem_Icc hδ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp

/-- Closed form of $f_{8,5,2}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:684–687`). -/
theorem rawUnitBallDensity_eight_five_two_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity 8 5 2 δ = (128 / (35 * Real.pi)) * δ ^ 2 := by
  rw [rawUnitBallDensity_of_mem_Icc 8 5 2 hδ]
  norm_num [EuclideanSpace.sphereArea_three, sphereArea_six, sphereArea_nine]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Closed form of $f_{8,5,2}(\delta)$ for $\delta > 1$ (`EmilMarkusChristoph.tex:684–687`). -/
theorem rawUnitBallDensity_eight_five_two_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity 8 5 2 δ =
      (48 / (105 * Real.pi)) *
        ((8 * δ ^ 7 - (8 * δ ^ 6 + 4 * δ ^ 4 + 3 * δ ^ 2 - 15) * Real.sqrt (δ ^ 2 - 1)) /
          δ ^ 5) := by
  have hδ0 : 0 < δ := by linarith
  have hc : 1 / δ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    nlinarith⟩
  have hsqrt : Real.sqrt (1 - 1 / δ ^ 2) = Real.sqrt (δ ^ 2 - 1) / δ := by
    rw [show 1 - 1 / δ ^ 2 = (δ ^ 2 - 1) / δ ^ 2 by field_simp [hδ0.ne'],
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hδ0.le]
  rw [rawUnitBallDensity_of_one_lt 8 5 2 hδ]
  norm_num [EuclideanSpace.sphereArea_three, sphereArea_six]
  rw [← one_div, incompleteBeta_three_three_halves hc, hsqrt]
  field_simp [Real.pi_pos.ne', hδ0.ne']
  rw [show Real.sqrt (δ ^ 2 - 1) ^ 3 = Real.sqrt (δ ^ 2 - 1) ^ 2 * Real.sqrt (δ ^ 2 - 1) by ring,
    Real.sq_sqrt (by nlinarith)]
  ring

/-- Hitting probability $p_{8,5,2} = \int_0^1 f_{8,5,2}(\delta)\,d\delta = 128/(105\pi)$. -/
theorem hittingProb_eight_five_two :
    ∫ δ in (0 : ℝ)..1, rawUnitBallDensity 8 5 2 δ = 128 / (105 * Real.pi) := by
  have hcongr : EqOn (rawUnitBallDensity 8 5 2)
      (fun δ : ℝ ↦ (128 / (35 * Real.pi)) * δ ^ 2) (uIcc 0 1) := by
    intro δ hδ
    rw [uIcc_of_le zero_le_one] at hδ
    exact rawUnitBallDensity_eight_five_two_of_mem_Icc hδ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Expected distance $\int_0^\infty \delta f_{8,5,2}(\delta)\,d\delta = 4/\pi$
(`EmilMarkusChristoph.tex:687`). -/
theorem expectation_eight_five_two :
    ∫ δ in Ioi (0 : ℝ), δ * rawUnitBallDensity 8 5 2 δ = 4 / Real.pi := by
  let g : ℝ → ℝ := fun δ ↦ δ * rawUnitBallDensity 8 5 2 δ
  let F : ℝ → ℝ := fun δ ↦
    (24 / Real.pi) *
      ((δ ^ 4 / 4) * ProbabilityTheory.incompleteBeta (1 / δ ^ 2) 3 (3 / 2) +
        (1 / 6) * Real.sqrt (1 - 1 / δ ^ 2) ^ 3)
  have hF_deriv : ∀ δ ∈ Ioi (1 : ℝ), HasDerivAt F (g δ) δ := by
    intro δ hδ
    have hδ0 : 0 < δ := by linarith [mem_Ioi.mp hδ]
    have hδ2 : 1 < δ ^ 2 := by nlinarith [mem_Ioi.mp hδ]
    have h1d2_pos : 0 < 1 / δ ^ 2 := by positivity
    have h1d2_lt : 1 / δ ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact hδ2
    have h1m_pos : 0 < 1 - 1 / δ ^ 2 := sub_pos.mpr h1d2_lt
    have hd_inv2 := hasDerivAt_one_div_sq hδ0.ne'
    have hd_beta :=
      (ProbabilityTheory.hasDerivAt_incompleteBeta (a := 3) (b := 3 / 2)
        (by norm_num) (by norm_num) ⟨h1d2_pos, h1d2_lt⟩).comp δ hd_inv2
    have hd_sq :=
      (Real.hasDerivAt_sqrt h1m_pos.ne').comp δ (hd_inv2.const_sub 1)
    have hd_F := ((((hasDerivAt_pow 4 δ).div_const 4).mul hd_beta).add
      ((hd_sq.pow 3).const_mul (1 / 6 : ℝ))).const_mul (24 / Real.pi)
    refine hd_F.congr_deriv ?_
    have hsq : Real.sqrt (1 - 1 / δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    have hsq2 : Real.sqrt (1 - 1 / δ ^ 2) ^ 2 = 1 - 1 / δ ^ 2 := Real.sq_sqrt h1m_pos.le
    have hexp1 : (1 / δ ^ 2) ^ ((3 : ℝ) - 1) = (1 / δ ^ 2) ^ 2 := by norm_num
    have hexp2 : (1 - 1 / δ ^ 2) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (1 - 1 / δ ^ 2) := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    dsimp [g]
    rw [rawUnitBallDensity_of_one_lt 8 5 2 hδ, hexp1, hexp2]
    norm_num [EuclideanSpace.sphereArea_three, sphereArea_six]
    field_simp [Real.pi_pos.ne', hδ0.ne', hsq]
    nlinarith [hsq2]
  have hF_cont : ContinuousWithinAt F (Ici 1) 1 := by
    have h1 : ContinuousWithinAt (fun x : ℝ ↦
        ProbabilityTheory.incompleteBeta (1 / x ^ 2) 3 (3 / 2)) (Ici 1) 1 :=
      (ProbabilityTheory.continuous_incompleteBeta (by norm_num)
        (by norm_num)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_one_div_pow_Ici_one 2)
    have h2 : ContinuousWithinAt (fun x : ℝ ↦ Real.sqrt (1 - 1 / x ^ 2) ^ 3) (Ici 1) 1 :=
      (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.sub (continuousWithinAt_one_div_pow_Ici_one 2))).pow 3
    dsimp [F]
    exact continuousWithinAt_const.mul
      ((((continuous_pow 4).div_const 4).continuousWithinAt.mul h1).add
        (continuousWithinAt_const.mul h2))
  have hF_lim : Tendsto F atTop (𝓝 (4 / Real.pi)) := by
    have h1 : Tendsto (fun δ : ℝ ↦
        (δ ^ 4 / 4) * ProbabilityTheory.incompleteBeta (1 / δ ^ 2) 3 (3 / 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_incompleteBeta_inv_sq_atTop (a := 3) (b := 3 / 2) (p := 4)
        (by norm_num) (by norm_num) (by norm_num)).div_const 4
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ _
      norm_num
      ring
    have h2 : Tendsto (fun δ : ℝ ↦ (1 / 6 : ℝ) * Real.sqrt (1 - 1 / δ ^ 2) ^ 3)
        atTop (𝓝 (1 / 6)) := by
      have hsub : Tendsto (fun δ : ℝ ↦ 1 - 1 / δ ^ 2) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
      rw [Real.sqrt_one] at hsq
      simpa using (hsq.pow 3).const_mul (1 / 6 : ℝ)
    have hsum := (h1.add h2).const_mul (24 / Real.pi)
    rw [zero_add, show (24 / Real.pi) * (1 / 6) = 4 / Real.pi by ring] at hsum
    exact hsum.congr fun _ ↦ rfl
  have hF1 : F 1 = 32 / (35 * Real.pi) := by
    have hbeta1 : ProbabilityTheory.incompleteBeta 1 3 (3 / 2) = 16 / 105 := by
      rw [show (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) / 2 by norm_num,
        show (3 : ℝ) = ((6 : ℕ) : ℝ) / 2 by norm_num,
        ProbabilityTheory.incompleteBeta_one_half_natCast (by norm_num) (by norm_num),
        sphereArea_nine, sphereArea_six, EuclideanSpace.sphereArea_three]
      field_simp [Real.pi_pos.ne']
      norm_num
    dsimp [F]
    norm_num [hbeta1]
    ring
  obtain ⟨hint_Ioc, hval_01⟩ := integral_zero_one_const_mul_pow g (128 / (35 * Real.pi)) 3
    fun δ hδ ↦ by
      rw [uIcc_of_le zero_le_one] at hδ
      dsimp [g]
      rw [rawUnitBallDensity_eight_five_two_of_mem_Icc hδ]
      ring
  change ∫ δ in Ioi (0 : ℝ), g δ = 4 / Real.pi
  rw [integral_Ioi_zero_of_antideriv hF_cont hF_deriv
    (fun δ hδ ↦ mul_nonneg (by linarith [mem_Ioi.mp hδ])
      (rawUnitBallDensity_nonneg (by omega : 5 < 8) 2 δ))
    hF_lim hint_Ioc, hval_01, hF1]
  norm_num
  ring

/-- Closed form of $f_{9,5,3}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:688–691`). -/
theorem rawUnitBallDensity_nine_five_three_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity 9 5 3 δ = δ := by
  rw [rawUnitBallDensity_of_mem_Icc 9 5 3 hδ]
  norm_num [EuclideanSpace.sphereArea_four, sphereArea_six, sphereArea_eight, sphereArea_ten]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Closed form of $f_{9,5,3}(\delta)$ for $\delta > 1$ (`EmilMarkusChristoph.tex:688–691`). -/
theorem rawUnitBallDensity_nine_five_three_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity 9 5 3 δ = (4 * δ ^ 2 - 3) / δ ^ 7 := by
  have hδ0 : 0 < δ := by linarith
  have hc : 1 / δ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    nlinarith⟩
  have hbeta : ProbabilityTheory.incompleteBeta (1 / δ ^ 2) 3 2 =
      (4 * δ ^ 2 - 3) / (12 * δ ^ 8) := by
    rw [ProbabilityTheory.incompleteBeta_eq_intervalIntegral (by norm_num) (by norm_num) hc]
    have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / δ ^ 2),
        HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - x ^ 4 / 4)
          (t ^ ((3 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1)) t := by
      intro t _
      refine (((hasDerivAt_pow 3 t).div_const 3).sub
        ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)
        ⟨le_rfl, zero_le_one⟩ hc))]
    norm_num
    field_simp [hδ0.ne']
    ring
  rw [rawUnitBallDensity_of_one_lt 9 5 3 hδ]
  norm_num [EuclideanSpace.sphereArea_four, sphereArea_eight]
  rw [← one_div, hbeta]
  field_simp [Real.pi_pos.ne', hδ0.ne']
  ring

/-- Hitting probability $p_{9,5,3} = \int_0^1 f_{9,5,3}(\delta)\,d\delta = 1/2$. -/
theorem hittingProb_nine_five_three :
    ∫ δ in (0 : ℝ)..1, rawUnitBallDensity 9 5 3 δ = 1 / 2 := by
  have hcongr : EqOn (rawUnitBallDensity 9 5 3) (fun δ : ℝ ↦ δ) (uIcc 0 1) := by
    intro δ hδ
    rw [uIcc_of_le zero_le_one] at hδ
    exact rawUnitBallDensity_nine_five_three_of_mem_Icc hδ
  rw [intervalIntegral.integral_congr hcongr, integral_id]
  norm_num

/-- Expected distance $\int_0^\infty \delta f_{9,5,3}(\delta)\,d\delta = 16/15$
(`EmilMarkusChristoph.tex:691`). -/
theorem expectation_nine_five_three :
    ∫ δ in Ioi (0 : ℝ), δ * rawUnitBallDensity 9 5 3 δ = 16 / 15 := by
  let g : ℝ → ℝ := fun δ ↦ δ * rawUnitBallDensity 9 5 3 δ
  let F : ℝ → ℝ := fun δ ↦ -(4 / 3) * (δ ^ 3)⁻¹ + (3 / 5) * (δ ^ 5)⁻¹
  have hF_deriv : ∀ δ ∈ Ioi (1 : ℝ), HasDerivAt F (g δ) δ := by
    intro δ hδ
    have hδ0 : 0 < δ := by linarith [mem_Ioi.mp hδ]
    have hd3 := (hasDerivAt_pow 3 δ).inv (pow_ne_zero 3 hδ0.ne')
    have hd5 := (hasDerivAt_pow 5 δ).inv (pow_ne_zero 5 hδ0.ne')
    refine ((hd3.const_mul (-(4 / 3 : ℝ))).add (hd5.const_mul (3 / 5 : ℝ))).congr_deriv ?_
    dsimp [g]
    rw [rawUnitBallDensity_nine_five_three_of_one_lt hδ]
    norm_num
    field_simp [hδ0.ne']
    ring
  have hF_cont : ContinuousWithinAt F (Ici 1) 1 := by
    dsimp [F]
    exact (continuousWithinAt_const.mul
      ((continuous_pow 3).continuousWithinAt.inv₀ (by norm_num))).add
      (continuousWithinAt_const.mul ((continuous_pow 5).continuousWithinAt.inv₀ (by norm_num)))
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h3 : Tendsto (fun δ : ℝ ↦ -(4 / 3 : ℝ) * (δ ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).inv_tendsto_atTop.const_mul
        (-(4 / 3 : ℝ))
    have h5 : Tendsto (fun δ : ℝ ↦ (3 / 5 : ℝ) * (δ ^ 5)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop (by norm_num : 5 ≠ 0)).inv_tendsto_atTop.const_mul
        (3 / 5 : ℝ)
    have hadd := h3.add h5
    rw [add_zero] at hadd
    exact hadd.congr fun _ ↦ rfl
  have hF1 : F 1 = -(11 / 15) := by dsimp [F]; norm_num
  obtain ⟨hint_Ioc, hval_01⟩ := integral_zero_one_const_mul_pow g 1 2 fun δ hδ ↦ by
    rw [uIcc_of_le zero_le_one] at hδ
    dsimp [g]
    rw [rawUnitBallDensity_nine_five_three_of_mem_Icc hδ]
    ring
  change ∫ δ in Ioi (0 : ℝ), g δ = 16 / 15
  rw [integral_Ioi_zero_of_antideriv hF_cont hF_deriv
    (fun δ hδ ↦ mul_nonneg (by linarith [mem_Ioi.mp hδ])
      (rawUnitBallDensity_nonneg (by omega : 5 < 9) 3 δ))
    hF_lim hint_Ioc, hval_01, hF1]
  norm_num

/-- Repaired closed form of $f_{9,6,1}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:692–695`). -/
theorem rawUnitBallDensity_nine_six_one_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    rawUnitBallDensity 9 6 1 δ = (75 * Real.pi / 256) * δ ^ 4 := by
  rw [rawUnitBallDensity_of_mem_Icc 9 6 1 hδ]
  norm_num [EuclideanSpace.sphereArea_two, EuclideanSpace.sphereArea_three,
    sphereArea_five, sphereArea_seven, sphereArea_ten]
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Repaired closed form of $f_{9,6,1}(\delta)$ for $\delta > 1$
(`EmilMarkusChristoph.tex:692–695`). -/
theorem rawUnitBallDensity_nine_six_one_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    rawUnitBallDensity 9 6 1 δ =
      (75 * δ ^ 8 * Real.arcsin (1 / δ) -
        5 * (15 * δ ^ 6 + 10 * δ ^ 4 + 8 * δ ^ 2 - 48) * Real.sqrt (δ ^ 2 - 1)) /
        (128 * δ ^ 4) := by
  have hδ0 : 0 < δ := by linarith
  have hc : 1 / δ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    nlinarith⟩
  have hsqrt1 : Real.sqrt (1 / δ ^ 2) = 1 / δ := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hδ0.le, ← one_div]
  have hsqrt2 : Real.sqrt (1 - 1 / δ ^ 2) = Real.sqrt (δ ^ 2 - 1) / δ := by
    rw [show 1 - 1 / δ ^ 2 = (δ ^ 2 - 1) / δ ^ 2 by field_simp [hδ0.ne'],
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hδ0.le]
  rw [rawUnitBallDensity_of_one_lt 9 6 1 hδ]
  norm_num [EuclideanSpace.sphereArea_two, EuclideanSpace.sphereArea_three, sphereArea_five]
  rw [← one_div, incompleteBeta_seven_halves_three_halves hc, hsqrt1, hsqrt2]
  field_simp [Real.pi_pos.ne', hδ0.ne']
  ring

/-- Hitting probability $p_{9,6,1} = \int_0^1 f_{9,6,1}(\delta)\,d\delta = 15\pi/256$. -/
theorem hittingProb_nine_six_one :
    ∫ δ in (0 : ℝ)..1, rawUnitBallDensity 9 6 1 δ = 15 * Real.pi / 256 := by
  have hcongr : EqOn (rawUnitBallDensity 9 6 1)
      (fun δ : ℝ ↦ (75 * Real.pi / 256) * δ ^ 4) (uIcc 0 1) := by
    intro δ hδ
    rw [uIcc_of_le zero_le_one] at hδ
    exact rawUnitBallDensity_nine_six_one_of_mem_Icc hδ
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Expected distance $\int_0^\infty \delta f_{9,6,1}(\delta)\,d\delta = 5\pi/8$
(`EmilMarkusChristoph.tex:695`). -/
theorem expectation_nine_six_one :
    ∫ δ in Ioi (0 : ℝ), δ * rawUnitBallDensity 9 6 1 δ = 5 * Real.pi / 8 := by
  let g : ℝ → ℝ := fun δ ↦ δ * rawUnitBallDensity 9 6 1 δ
  let F : ℝ → ℝ := fun δ ↦
    (5 / 4) *
      (δ ^ 6 * ProbabilityTheory.incompleteBeta (1 / δ ^ 2) (7 / 2) (3 / 2) -
        Real.sqrt (1 - 1 / δ ^ 2) / δ - Real.arcsin (1 / δ))
  have hF_deriv : ∀ δ ∈ Ioi (1 : ℝ), HasDerivAt F (g δ) δ := by
    intro δ hδ
    have hδ0 : 0 < δ := by linarith [mem_Ioi.mp hδ]
    have hδ2 : 1 < δ ^ 2 := by nlinarith [mem_Ioi.mp hδ]
    have h1d2_pos : 0 < 1 / δ ^ 2 := by positivity
    have h1d2_lt : 1 / δ ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact hδ2
    have h1m_pos : 0 < 1 - 1 / δ ^ 2 := sub_pos.mpr h1d2_lt
    have h1d : 1 / δ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hδ0.ne']
      linarith [mem_Ioi.mp hδ]
    have h1dm1 : 1 / δ ≠ -1 := by linarith [show (0 : ℝ) < 1 / δ by positivity]
    have hd_inv := hasDerivAt_one_div hδ0.ne'
    have hd_inv2 := hasDerivAt_one_div_sq hδ0.ne'
    have hd_beta :=
      (ProbabilityTheory.hasDerivAt_incompleteBeta (a := 7 / 2) (b := 3 / 2)
        (by norm_num) (by norm_num) ⟨h1d2_pos, h1d2_lt⟩).comp δ hd_inv2
    have hd_sq :=
      (Real.hasDerivAt_sqrt h1m_pos.ne').comp δ (hd_inv2.const_sub 1)
    have hd_arc :=
      (Real.hasDerivAt_arcsin h1dm1 h1d).comp δ hd_inv
    have hd_F := (((hasDerivAt_pow 6 δ).mul hd_beta).sub
      (hd_sq.div (hasDerivAt_id δ) hδ0.ne')).sub hd_arc |>.const_mul (5 / 4 : ℝ)
    refine hd_F.congr_deriv ?_
    have hsq_d2 : Real.sqrt (δ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsq_eq : Real.sqrt (1 - 1 / δ ^ 2) = Real.sqrt (δ ^ 2 - 1) / δ := by
      rw [show 1 - 1 / δ ^ 2 = (δ ^ 2 - 1) / δ ^ 2 by field_simp [hδ0.ne'],
        Real.sqrt_div (by linarith), Real.sqrt_sq hδ0.le]
    have hexp1 : (1 / δ ^ 2) ^ ((5 : ℝ) / 2) = (1 / δ) ^ 5 := by
      rw [show (1 / δ ^ 2) = (1 / δ) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast (1 / δ) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hexp2 : (1 - 1 / δ ^ 2) ^ ((1 : ℝ) / 2) = Real.sqrt (1 - 1 / δ ^ 2) := by
      rw [Real.sqrt_eq_rpow]
    dsimp [g]
    rw [rawUnitBallDensity_of_one_lt 9 6 1 hδ]
    norm_num [EuclideanSpace.sphereArea_two, EuclideanSpace.sphereArea_three, sphereArea_five]
    rw [← one_div, hexp1, hexp2, hsq_eq]
    field_simp [Real.pi_pos.ne', hδ0.ne', hsq_d2]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ δ ^ 2 - 1)]
  have hF_cont : ContinuousWithinAt F (Ici 1) 1 := by
    have h1 : ContinuousWithinAt (fun x : ℝ ↦
        ProbabilityTheory.incompleteBeta (1 / x ^ 2) (7 / 2) (3 / 2)) (Ici 1) 1 :=
      (ProbabilityTheory.continuous_incompleteBeta (by norm_num)
        (by norm_num)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_one_div_pow_Ici_one 2)
    have h2 : ContinuousWithinAt (fun x : ℝ ↦ Real.sqrt (1 - 1 / x ^ 2) / x) (Ici 1) 1 :=
      (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.sub (continuousWithinAt_one_div_pow_Ici_one 2))).div
        continuousWithinAt_id one_ne_zero
    have h3 : ContinuousWithinAt (fun x : ℝ ↦ Real.arcsin (1 / x)) (Ici 1) 1 :=
      Real.continuous_arcsin.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_one_div_pow_Ici_one 1 |>.congr
          (fun x _ ↦ by simp) (by simp))
    dsimp [F]
    exact continuousWithinAt_const.mul
      ((((continuous_pow 6).continuousWithinAt.mul h1).sub h2).sub h3)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦
        δ ^ 6 * ProbabilityTheory.incompleteBeta (1 / δ ^ 2) (7 / 2) (3 / 2)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_incompleteBeta_inv_sq_atTop (a := 7 / 2) (b := 3 / 2) (p := 6)
        (by norm_num) (by norm_num) (by norm_num)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ _
      norm_num
    have h2 : Tendsto (fun δ : ℝ ↦ Real.sqrt (1 - 1 / δ ^ 2) / δ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun δ : ℝ ↦ 1 - 1 / δ ^ 2) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
      rw [Real.sqrt_one] at hsq
      simpa using hsq.div_atTop tendsto_id
    have h3 : Tendsto (fun δ : ℝ ↦ Real.arcsin (1 / δ)) atTop (𝓝 0) := by
      have hc := Real.continuous_arcsin.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      rw [Real.arcsin_zero] at hc
      exact hc
    have hsum := ((h1.sub h2).sub h3).const_mul (5 / 4 : ℝ)
    simp only [sub_zero, mul_zero] at hsum
    exact hsum.congr fun _ ↦ rfl
  have hF1 : F 1 = 25 * Real.pi / 512 - 5 * Real.pi / 8 := by
    have hbeta1 : ProbabilityTheory.incompleteBeta 1 (7 / 2) (3 / 2) = 5 * Real.pi / 128 := by
      rw [show (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) / 2 by norm_num,
        show (7 : ℝ) / 2 = ((7 : ℕ) : ℝ) / 2 by norm_num,
        ProbabilityTheory.incompleteBeta_one_half_natCast (by norm_num) (by norm_num),
        sphereArea_ten, sphereArea_seven, EuclideanSpace.sphereArea_three]
      field_simp [Real.pi_pos.ne']
      norm_num
    dsimp [F]
    norm_num [hbeta1, Real.arcsin_one]
    ring
  obtain ⟨hint_Ioc, hval_01⟩ := integral_zero_one_const_mul_pow g (75 * Real.pi / 256) 5
    fun δ hδ ↦ by
      rw [uIcc_of_le zero_le_one] at hδ
      dsimp [g]
      rw [rawUnitBallDensity_nine_six_one_of_mem_Icc hδ]
      ring
  change ∫ δ in Ioi (0 : ℝ), g δ = 5 * Real.pi / 8
  rw [integral_Ioi_zero_of_antideriv hF_cont hF_deriv
    (fun δ hδ ↦ mul_nonneg (by linarith [mem_Ioi.mp hδ])
      (rawUnitBallDensity_nonneg (by omega : 6 < 9) 1 δ))
    hF_lim hint_Ioc, hval_01, hF1]
  norm_num
  ring

end ClosedFormDensitiesAndExpectations

section SourceErrataRefutations

/-- Refutation of the misprinted $\pi$-placement in the second expression of
`EmilMarkusChristoph.tex:634`: the true asymptotic denominator has $(2\pi/n)^{(q-\gamma)/2}$
rather than $(2/(\pi n))^{(q-\gamma)/2}$. -/
theorem not_published_unitBallInterProb_asymptotic :
    ¬ ∀ (q γ : ℕ), γ < q →
      Tendsto
        (fun n : ℕ ↦
          ((EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n + 1)) /
              (EuclideanSpace.sphereArea (q + 1) *
                EuclideanSpace.sphereArea (n - (q - γ) + 1))) /
            ((EuclideanSpace.sphereArea (γ + 1) / EuclideanSpace.sphereArea (q + 1)) *
              (2 / (Real.pi * (n : ℝ))) ^ (((q - γ : ℕ) : ℝ) / 2)))
        atTop (𝓝 1) := by
  intro h
  have h10 := h 1 0 zero_lt_one
  have htrue := tendsto_unitBallInterProb_asymptotic (q := 1) (γ := 0) zero_lt_one
  have hscaled :
      Tendsto
        (fun n : ℕ ↦
          ((EuclideanSpace.sphereArea 1 * EuclideanSpace.sphereArea (n + 1)) /
              (EuclideanSpace.sphereArea 2 * EuclideanSpace.sphereArea (n - (1 - 0) + 1))) /
            ((EuclideanSpace.sphereArea 1 / EuclideanSpace.sphereArea 2) *
              (2 / (Real.pi * (n : ℝ))) ^ (((1 - 0 : ℕ) : ℝ) / 2)))
        atTop (𝓝 Real.pi) := by
    have hmul := htrue.const_mul Real.pi
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrpow :
        (2 * Real.pi / (n : ℝ)) ^ (((1 - 0 : ℕ) : ℝ) / 2) =
          Real.pi * (2 / (Real.pi * (n : ℝ))) ^ (((1 - 0 : ℕ) : ℝ) / 2) := by
      rw [show (((1 - 0 : ℕ) : ℝ) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow]
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hpi, hn0.ne']
    rw [hrpow]
    field_simp [hpi]
  have hpi1 : Real.pi = 1 := tendsto_nhds_unique hscaled h10
  linarith [Real.two_le_pi]

/-- Refutation of the published formula for $f_{3,2,1}(\delta)$ ($\delta > 1$) in
`EmilMarkusChristoph.tex:661`, which omitted the factor $1/\delta$ multiplying
$\sqrt{1 - \delta^{-2}}$. -/
theorem not_published_f_3_2_1 :
    ¬ ∀ δ > 1, rawUnitBallDensity 3 2 1 δ =
      (1 / 2) * (Real.arcsin (1 / δ) - Real.sqrt (1 - δ ^ (-2 : ℤ))) := by
  intro h
  have h2 := h 2 (by norm_num)
  rw [rawUnitBallDensity_three_two_one_of_one_lt (by norm_num)] at h2
  ring_nf at h2
  have hpos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Refutation of the published denominator `265` (transposed from `256`) in $f_{9,6,1}(\delta)$
($0 \le \delta \le 1$) at `EmilMarkusChristoph.tex:693`. -/
theorem not_published_f_9_6_1_le_one :
    ¬ ∀ δ ∈ Icc (0 : ℝ) 1, rawUnitBallDensity 9 6 1 δ = (75 * Real.pi / 265) * δ ^ 4 := by
  intro h
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  rw [rawUnitBallDensity_nine_six_one_of_mem_Icc ⟨zero_le_one, le_rfl⟩] at h1
  linarith [Real.pi_pos]

/-- Refutation of the published coefficient `16` (for `15`) in $f_{9,6,1}(\delta)$ ($\delta > 1$)
at `EmilMarkusChristoph.tex:694`. -/
theorem not_published_f_9_6_1_gt_one :
    ¬ ∀ δ > 1, rawUnitBallDensity 9 6 1 δ =
      (75 * δ ^ 8 * Real.arcsin (1 / δ) -
        5 * (16 * δ ^ 6 + 10 * δ ^ 4 + 8 * δ ^ 2 - 48) * Real.sqrt (δ ^ 2 - 1)) /
        (128 * δ ^ 4) := by
  intro h
  have h2 := h 2 (by norm_num)
  rw [rawUnitBallDensity_nine_six_one_of_one_lt (by norm_num)] at h2
  ring_nf at h2
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Refutation of the second equality in Corollary 6.3 (`EmilMarkusChristoph.tex:871–874`),
which erroneously asserts $\omega_{\gamma+1}/\omega_{n-(q-\gamma)+1} = (2\pi)^{-(n-q)}$. -/
theorem not_published_corollary_6_3_second_eq :
    ¬ ∀ (n q γ : ℕ), 2 ≤ n → 1 ≤ q → q < n → 1 ≤ γ → γ < q →
      (EuclideanSpace.sphereArea (γ + 1) * EuclideanSpace.sphereArea (n - q + γ)) /
          (EuclideanSpace.sphereArea γ * EuclideanSpace.sphereArea (n - (q - γ) + 1)) =
        (EuclideanSpace.sphereArea (n - q + γ) / EuclideanSpace.sphereArea γ) *
          (2 * Real.pi) ^ (-((n - q : ℕ) : ℝ)) := by
  intro h
  have h321 := h 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [EuclideanSpace.sphereArea_one, EuclideanSpace.sphereArea_two,
    EuclideanSpace.sphereArea_three, Real.rpow_neg_one] at h321
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi] at h321
  linarith [Real.two_le_pi]

end SourceErrataRefutations

end Papers.arxiv_2404_14253
