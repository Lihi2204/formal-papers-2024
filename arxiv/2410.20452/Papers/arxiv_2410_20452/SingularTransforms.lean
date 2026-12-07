module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicPower
public import Papers.arxiv_2410_20452.SpectralOperator

/-!
# Periodic Power Hilbert Transforms, Deep-Water Babenko Formulation, and Singular Coefficients

This module establishes the local $C^\infty$ remainder decompositions of the $2\pi$-periodic
Hilbert principal-value transform $\mathcal{H}$ on symmetric subintervals $(-u_0, u_0) \subset
(-\pi, \pi)$ for the even and odd fractional power kernels $|u|^{\nu - 1}$ and
$|u|^{\nu - 1}\,\mathrm{sgn}(u)$ with $\nu \in (0, 1)$, defines the deep-water Babenko residual
and crest-deviation fixed-point operator $T_\infty$, proves their exact equivalence, and derives
the trigonometric and algebraic singular-coefficient identities governing the leading and
subleading crest exponents $\beta = 2/3$ and $\mu \in (1, 2)$. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20452.lemma_1_hasPeriodicHilbertPV_abs_rpow_sub_one`:
  local $C^\infty((-u_0, u_0))$ odd-remainder decomposition
  $\mathcal{H}(|u|^{\nu - 1}) = -\cot(\pi \nu / 2) |u|^{\nu - 1} \mathrm{sgn}(u) + F(u)$ for
  $\nu \in (0, 1)$ and $u_0 \in (0, \pi)$.
* `Papers.arxiv_2410_20452.lemma_2_hasPeriodicHilbertPV_abs_rpow_sub_one_sign`:
  local $C^\infty((-u_0, u_0))$ even-remainder decomposition
  $\mathcal{H}(|u|^{\nu - 1} \mathrm{sgn}(u)) = \tan(\pi \nu / 2) |u|^{\nu - 1} + F(u)$ on
  $(-u_0, u_0) \setminus \{0\}$ for $\nu \in (0, 1)$ and $u_0 \in (0, \pi)$.
* `Papers.arxiv_2410_20452.deepWaterBabenkoResidual`,
  `Papers.arxiv_2410_20452.deepWaterBabenkoResidual_def`,
  `Papers.arxiv_2410_20452.deepWaterFixedPointOp`,
  `Papers.arxiv_2410_20452.deepWaterFixedPointOp_def`,
  `Papers.arxiv_2410_20452.deepWaterBabenkoResidual_eq_sub_fixedPointOp`,
  `Papers.arxiv_2410_20452.deepWaterBabenkoEq_iff_fixedPoint`,
  `Papers.arxiv_2410_20452.deepWaterBabenkoEq_iff_fixedPoint_of_linear`:
  deep-water Babenko residual $(c^2 K_\infty - 1)\eta - \eta K_\infty \eta -
  \tfrac{1}{2} K_\infty(\eta^2)$, crest-deviation fixed-point operator
  $T_\infty \tilde{\eta} = \tfrac{c^2}{2} + \tfrac{1}{2} K_\infty(\tilde{\eta}^2) +
  \tilde{\eta} K_\infty \tilde{\eta}$, and their exact equivalence.
* `Papers.arxiv_2410_20452.leading_singular_coeff_identity`,
  `Papers.arxiv_2410_20452.leading_singular_coeff_from_cot_identity`,
  `Papers.arxiv_2410_20452.two_thirds_tan_pi_mul`,
  `Papers.arxiv_2410_20452.two_thirds_tan_pi_half_mul`,
  `Papers.arxiv_2410_20452.two_thirds_leading_coeff_eq`,
  `Papers.arxiv_2410_20452.two_thirds_sq_coeff_eq`,
  `Papers.arxiv_2410_20452.two_thirds_singular_cancellation`,
  `Papers.arxiv_2410_20452.subleading_singular_coeff_identity`:
  singular-coefficient identities for the leading $|u|^{2\beta - 1}$ balance, the $|u|^{1/3}$
  cancellation at $\beta = 2/3$, and the subleading $|u|^{\mu - 1/3}$ Grant equation balance.
* `Papers.arxiv_2410_20452.exists_half_power_periodicHilbertPV_witness`,
  `Papers.arxiv_2410_20452.exists_deepWaterFixedPoint_trivial_witness`:
  concrete non-vacuity witnesses for the fractional power decompositions and fixed-point
  equivalence.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Lemma 1, Eq. (15):
    `Papers.arxiv_2410_20452.lemma_1_hasPeriodicHilbertPV_abs_rpow_sub_one`.
  - Lemma 2, Eq. (16):
    `Papers.arxiv_2410_20452.lemma_2_hasPeriodicHilbertPV_abs_rpow_sub_one_sign`.
  - Eq. (4), Eq. (13):
    `Papers.arxiv_2410_20452.deepWaterBabenkoResidual`,
    `Papers.arxiv_2410_20452.deepWaterFixedPointOp`,
    `Papers.arxiv_2410_20452.deepWaterBabenkoEq_iff_fixedPoint`.
  - Eq. (19), Eq. (21):
    `Papers.arxiv_2410_20452.leading_singular_coeff_identity`,
    `Papers.arxiv_2410_20452.leading_singular_coeff_from_cot_identity`.
  - Eq. (11):
    `Papers.arxiv_2410_20452.two_thirds_tan_pi_mul`,
    `Papers.arxiv_2410_20452.two_thirds_tan_pi_half_mul`,
    `Papers.arxiv_2410_20452.two_thirds_singular_cancellation`,
    `Papers.arxiv_2410_20452.subleading_singular_coeff_identity`.

## Formalization Notes

- In `lemma_2_hasPeriodicHilbertPV_abs_rpow_sub_one_sign` (Lemma 2 of `main.tex`), the identity
  is stated on the punctured interval `Ioo (-u₀) u₀ \ {0}` (and almost everywhere on `(-u₀, u₀)` in
  `PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicPower`) because $|u|^{\nu - 1}$ and
  the principal-value transform diverge at $u = 0$ for $\nu \in (0, 1)$.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set

namespace Papers.arxiv_2410_20452

/-! ### 1. Periodic Hilbert Transform of Fractional Power Kernels on `(-u₀, u₀)` -/

section PeriodicPowerHilbert

/-- For every `ν ∈ (0, 1)` and `u₀ ∈ (0, π)`, the `2π`-periodic parity-preserving extension of
`y ↦ |y| ^ (ν - 1)` admits a $C^\infty((-u_0, u_0))$ odd remainder `F : ℝ → ℝ` such that at
every `u ∈ (-u₀, u₀)` its periodic Hilbert principal value equals
`-Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u + F u`. -/
theorem lemma_1_hasPeriodicHilbertPV_abs_rpow_sub_one {ν u₀ : ℝ}
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ F : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-u₀) u₀) ∧
      Function.Odd F ∧
      ∀ u ∈ Ioo (-u₀) u₀,
        HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1)) u
            (-Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u + F u) ∧
          periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1)) u =
            -Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u + F u := by
  obtain ⟨F, hF_smooth, hF_odd, hF_pv⟩ :=
    exists_contDiffOn_Ioo_periodicHilbertPV_abs_rpow hν hu₀
  refine ⟨F, hF_smooth, hF_odd, fun u hu ↦ ?_⟩
  have hpv := hF_pv u hu
  exact ⟨hpv, hpv.periodicHilbertPV_eq⟩

/-- For every `ν ∈ (0, 1)` and `u₀ ∈ (0, π)`, the `2π`-periodic parity-preserving extension of
`y ↦ |y| ^ (ν - 1) * Real.sign y` admits a $C^\infty((-u_0, u_0))$ even remainder `F : ℝ → ℝ`
such that at every nonzero `u ∈ (-u₀, u₀)` its periodic Hilbert principal value equals
`Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) + F u`. -/
theorem lemma_2_hasPeriodicHilbertPV_abs_rpow_sub_one_sign {ν u₀ : ℝ}
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ F : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-u₀) u₀) ∧
      Function.Even F ∧
      ∀ u ∈ Ioo (-u₀) u₀ \ {0},
        HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1) * Real.sign y) u
            (Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) + F u) ∧
          periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1) * Real.sign y) u =
            Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) + F u := by
  have hν_mem : ν ∈ Ioo (0 : ℝ) 3 := ⟨hν.1, by linarith [hν.2]⟩
  have hν_ne : ν ≠ 1 := hν.2.ne
  obtain ⟨F, hF_smooth, hF_even, hF_pv⟩ :=
    exists_contDiffOn_periodicHilbertPV_abs_rpow_sign hν_mem hν_ne
  have hsub : Ioo (-u₀) u₀ ⊆ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo (by linarith [hu₀.2]) hu₀.2.le
  refine ⟨F, hF_smooth.mono hsub, hF_even, fun u hu ↦ ?_⟩
  have hpv := hF_pv u (hsub hu.1) hu.2
  exact ⟨hpv, hpv.periodicHilbertPV_eq⟩

end PeriodicPowerHilbert

/-! ### 2. Deep-Water Babenko Equation and Crest-Deviation Fixed-Point Operator -/

section DeepWaterFixedPoint

/-- Pointwise residual of Babenko's water-wave equation in the deep-water limit for wave speed `c`,
nonlocal operator `K`, surface profile `η`, and evaluation point `u`:
`c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u`. -/
@[expose] noncomputable def deepWaterBabenkoResidual (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ)) (η : ℝ → ℝ)
    (u : ℝ) : ℝ :=
  c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u

/-- Definitional unfolding of `Papers.arxiv_2410_20452.deepWaterBabenkoResidual`. -/
theorem deepWaterBabenkoResidual_def (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ)) (η : ℝ → ℝ) (u : ℝ) :
    deepWaterBabenkoResidual c K η u =
      c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u :=
  rfl

/-- Deep-water crest-deviation fixed-point operator `T_∞` for wave speed `c`, nonlocal operator `K`,
deviation profile `ηTilde = c ^ 2 / 2 - η`, and evaluation point `u`:
`c ^ 2 / 2 + (1 / 2) * K (fun x ↦ ηTilde x ^ 2) u + ηTilde u * K ηTilde u`. -/
@[expose] noncomputable def deepWaterFixedPointOp (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ)) (ηTilde : ℝ → ℝ)
    (u : ℝ) : ℝ :=
  c ^ 2 / 2 + (1 / 2) * K (fun x ↦ ηTilde x ^ 2) u + ηTilde u * K ηTilde u

/-- Definitional unfolding of `Papers.arxiv_2410_20452.deepWaterFixedPointOp`. -/
theorem deepWaterFixedPointOp_def (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ)) (ηTilde : ℝ → ℝ) (u : ℝ) :
    deepWaterFixedPointOp c K ηTilde u =
      c ^ 2 / 2 + (1 / 2) * K (fun x ↦ ηTilde x ^ 2) u + ηTilde u * K ηTilde u :=
  rfl

/-- Exact algebraic relation between `deepWaterBabenkoResidual c K η u` and
`babenkoDeviation c η u - deepWaterFixedPointOp c K (babenkoDeviation c η) u` whenever `K`
annihilates constants linearly along `η` and `η ^ 2`. -/
theorem deepWaterBabenkoResidual_eq_sub_fixedPointOp (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ))
    (η : ℝ → ℝ) (u : ℝ)
    (hK_lin : K η u = -K (babenkoDeviation c η) u)
    (hK_sq : K (fun x ↦ η x ^ 2) u =
      -c ^ 2 * K (babenkoDeviation c η) u + K (fun x ↦ babenkoDeviation c η x ^ 2) u) :
    deepWaterBabenkoResidual c K η u =
      babenkoDeviation c η u - deepWaterFixedPointOp c K (babenkoDeviation c η) u := by
  rw [deepWaterBabenkoResidual_def, deepWaterFixedPointOp_def]
  exact babenkoResidual_eq_deviationFixedPoint_sub c K η u hK_lin hK_sq

/-- Pointwise equivalence between Babenko's water-wave equation
`deepWaterBabenkoResidual c K η u = 0` and the crest-deviation fixed-point equation
`babenkoDeviation c η u = deepWaterFixedPointOp c K (babenkoDeviation c η) u`. -/
theorem deepWaterBabenkoEq_iff_fixedPoint (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ))
    (η : ℝ → ℝ) (u : ℝ)
    (hK_lin : K η u = -K (babenkoDeviation c η) u)
    (hK_sq : K (fun x ↦ η x ^ 2) u =
      -c ^ 2 * K (babenkoDeviation c η) u + K (fun x ↦ babenkoDeviation c η x ^ 2) u) :
    deepWaterBabenkoResidual c K η u = 0 ↔
      babenkoDeviation c η u = deepWaterFixedPointOp c K (babenkoDeviation c η) u := by
  rw [deepWaterBabenkoResidual_def, deepWaterFixedPointOp_def]
  exact babenkoEq_iff_deviationFixedPoint c K η u hK_lin hK_sq

/-- Pointwise equivalence between `deepWaterBabenkoResidual c K η u = 0` and the crest-deviation
fixed-point equation for any `ℝ`-linear operator `K : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)` that annihilates
the constant function `1` at `u`. -/
theorem deepWaterBabenkoEq_iff_fixedPoint_of_linear (c : ℝ) (K : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (η : ℝ → ℝ) (u : ℝ) (hK_const : K (fun _ ↦ 1) u = 0) :
    deepWaterBabenkoResidual c K η u = 0 ↔
      babenkoDeviation c η u = deepWaterFixedPointOp c K (babenkoDeviation c η) u := by
  have hη_eq : η = (c ^ 2 / 2) • (fun _ : ℝ ↦ (1 : ℝ)) - babenkoDeviation c η := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, babenkoDeviation_apply]
    ring
  have hK_lin : K η u = -K (babenkoDeviation c η) u := by
    conv_lhs => rw [hη_eq]
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hK_const, mul_zero,
      zero_sub]
  have hη_sq_eq : (fun x ↦ η x ^ 2) =
      (c ^ 4 / 4) • (fun _ : ℝ ↦ (1 : ℝ)) +
        ((-c ^ 2) • babenkoDeviation c η + fun x ↦ babenkoDeviation c η x ^ 2) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, babenkoDeviation_apply]
    ring
  have hK_sq : K (fun x ↦ η x ^ 2) u =
      -c ^ 2 * K (babenkoDeviation c η) u + K (fun x ↦ babenkoDeviation c η x ^ 2) u := by
    conv_lhs => rw [hη_sq_eq]
    rw [map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hK_const, mul_zero, zero_add]
  exact deepWaterBabenkoEq_iff_fixedPoint c K η u hK_lin hK_sq

end DeepWaterFixedPoint

/-! ### 3. Singular-Coefficient Identities for the Leading and Subleading Exponents -/

section SingularCoefficients

/-- Algebraic combination of the `|u| ^ (2 * β - 1)` singular coefficients from
`(1 / 2) * K_∞(|u| ^ (2 * β))` and `|u| ^ β * K_∞(|u| ^ β)` in the regime `2 * β ∈ (0, 1)`. -/
theorem leading_singular_coeff_identity (A β : ℝ) :
    A ^ 2 * (-(1 / 2 : ℝ) * (2 * β * Real.tan (Real.pi * β))) +
        A ^ 2 * (-(β * Real.tan (Real.pi * β / 2))) =
      -(A ^ 2 * β * (Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2))) := by
  ring

/-- Cotangent-to-tangent combination of the `|u| ^ (2 * β - 1)` singular coefficients in the
regime `2 * β ∈ (1, 2)`, rewriting `Real.cot ((2 * β - 1) * Real.pi / 2)` as
`-Real.tan (Real.pi * β)`. -/
theorem leading_singular_coeff_from_cot_identity (A β : ℝ) :
    A ^ 2 * ((1 / 2 : ℝ) * (2 * β * Real.cot ((2 * β - 1) * Real.pi / 2))) +
        A ^ 2 * (-(β * Real.tan (Real.pi * β / 2))) =
      -(A ^ 2 * β * (Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2))) := by
  rw [cot_pi_mul_sub_half]
  ring

/-- Exact tangent value `Real.tan (Real.pi * (2 / 3)) = -Real.sqrt 3`. -/
theorem two_thirds_tan_pi_mul : Real.tan (Real.pi * (2 / 3)) = -Real.sqrt 3 := by
  rw [show Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.tan_pi_sub,
    Real.tan_pi_div_three]

/-- Exact tangent value `Real.tan (Real.pi * (2 / 3) / 2) = Real.sqrt 3`. -/
theorem two_thirds_tan_pi_half_mul : Real.tan (Real.pi * (2 / 3) / 2) = Real.sqrt 3 := by
  rw [show Real.pi * (2 / 3 : ℝ) / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]

/-- Exact radical value of the leading `|u| ^ (1 / 3)` coefficient in `ηTilde * K_∞ ηTilde` at
`β = 2 / 3`:
`-(2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3) / 2) * A ^ 2 = -(2 / Real.sqrt 3) * A ^ 2`. -/
theorem two_thirds_leading_coeff_eq (A : ℝ) :
    -(2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3) / 2) * A ^ 2 = -(2 / Real.sqrt 3 : ℝ) * A ^ 2 := by
  rw [show Real.pi * (2 / 3 : ℝ) / 2 = Real.pi / 3 by ring,
    show -(2 / 3 : ℝ) * Real.tan (Real.pi / 3) * A ^ 2 =
      -((2 / 3 : ℝ) * Real.tan (Real.pi / 3)) * A ^ 2 by ring,
    two_thirds_mul_tan_pi_div_three]

/-- Exact radical value of the leading `|u| ^ (1 / 3)` coefficient in `(1 / 2) * K_∞(ηTilde ^ 2)`
at `β = 2 / 3`:
`-(1 / 2 : ℝ) * (2 * (2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3))) * A ^ 2 =`
`(2 / Real.sqrt 3) * A ^ 2`. -/
theorem two_thirds_sq_coeff_eq (A : ℝ) :
    -(1 / 2 : ℝ) * (2 * (2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3))) * A ^ 2 =
      (2 / Real.sqrt 3 : ℝ) * A ^ 2 := by
  rw [show Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.tan_pi_sub,
    show -(1 / 2 : ℝ) * (2 * (2 / 3 : ℝ) * -Real.tan (Real.pi / 3)) * A ^ 2 =
      ((2 / 3 : ℝ) * Real.tan (Real.pi / 3)) * A ^ 2 by ring,
    two_thirds_mul_tan_pi_div_three]

/-- Exact cancellation of the `|u| ^ (1 / 3)` singular terms from `ηTilde * K_∞ ηTilde` and
`(1 / 2) * K_∞(ηTilde ^ 2)` at the leading exponent `β = 2 / 3`. -/
theorem two_thirds_singular_cancellation (A : ℝ) :
    -(2 / Real.sqrt 3 : ℝ) * A ^ 2 + (2 / Real.sqrt 3 : ℝ) * A ^ 2 = 0 := by
  ring

/-- Exact algebraic combination of the subleading `|u| ^ (μ - 1 / 3)` singular coefficients from
`ηTilde * K_∞ ηTilde` and `(1 / 2) * K_∞(ηTilde ^ 2)` into `-(A * B * grantFn μ)`. -/
theorem subleading_singular_coeff_identity (A B μ : ℝ) :
    -(A * B * (2 / Real.sqrt 3 + μ * Real.tan (Real.pi * μ / 2))) +
        -(A * B * ((μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3))) =
      -(A * B * grantFn μ) := by
  rw [grantFn_def]
  ring

end SingularCoefficients

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `ν = 1 / 2`, `u₀ = π / 2` instantiation of the local periodic Hilbert decomposition
for `|y| ^ (ν - 1)` and `|y| ^ (ν - 1) * Real.sign y`. -/
theorem exists_half_power_periodicHilbertPV_witness :
    ∃ (F_even F_odd : ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) F_even (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Function.Odd F_even ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F_odd (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Function.Even F_odd ∧
      (∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ ((1 / 2 : ℝ) - 1)) u =
          -Real.cot (Real.pi * (1 / 2 : ℝ) / 2) * |u| ^ ((1 / 2 : ℝ) - 1) * Real.sign u +
            F_even u) ∧
      (∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) \ {0},
        periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ ((1 / 2 : ℝ) - 1) * Real.sign y) u =
          Real.tan (Real.pi * (1 / 2 : ℝ) / 2) * |u| ^ ((1 / 2 : ℝ) - 1) + F_odd u) := by
  have hν : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu₀ : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  obtain ⟨F_even, hFe_smooth, hFe_odd, hFe_pv⟩ :=
    lemma_1_hasPeriodicHilbertPV_abs_rpow_sub_one hν hu₀
  obtain ⟨F_odd, hFo_smooth, hFo_even, hFo_pv⟩ :=
    lemma_2_hasPeriodicHilbertPV_abs_rpow_sub_one_sign hν hu₀
  exact ⟨F_even, F_odd, hFe_smooth, hFe_odd, hFo_smooth, hFo_even,
    fun u hu ↦ (hFe_pv u hu).2, fun u hu ↦ (hFo_pv u hu).2⟩

/-- Concrete non-vacuity witness for `deepWaterBabenkoEq_iff_fixedPoint_of_linear` on the zero
operator `K = 0` and nontrivial stagnation-level constant profile `η ≡ c ^ 2 / 2` (`c ≠ 0`). -/
theorem exists_deepWaterFixedPoint_trivial_witness {c : ℝ} (hc : c ≠ 0) :
    ∃ (K : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (η : ℝ → ℝ),
      η 0 = c ^ 2 / 2 ∧
      c ^ 2 / 2 ≠ 0 ∧
      (∀ u : ℝ, deepWaterBabenkoResidual c K η u = 0 ↔
        babenkoDeviation c η u = deepWaterFixedPointOp c K (babenkoDeviation c η) u) := by
  refine ⟨0, fun _ ↦ c ^ 2 / 2, rfl, div_ne_zero (pow_ne_zero 2 hc) two_ne_zero, fun u ↦ ?_⟩
  exact deepWaterBabenkoEq_iff_fixedPoint_of_linear c 0 (fun _ ↦ c ^ 2 / 2) u rfl

end Witnesses

end Papers.arxiv_2410_20452
