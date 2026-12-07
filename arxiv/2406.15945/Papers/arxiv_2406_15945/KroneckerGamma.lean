module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.FisherInformationMatrix

/-!
# Kronecker-Product CRB Factorization, Exact $\Gamma$ Factor, and Steering Inner Products

This module formalizes the Section III.A Kronecker-product Cramér-Rao bound (CRB) factorization,
the exact nuisance-projection factor `gammaFactorExact`, the Appendix A.1 steering-vector inner
products and exact/leading-order derivative norms (`rxDerivNormSqLead`), the Section III.A
missing-square counterexample (`gammaFactorNoSqTypo_ne_gammaFactorExact_counterexample`), and the
Appendix A.1 sign-erratum proofs (`sum_weighted_star_deriv_rxSteeringSector_ne_printed_neg`,
`rxSteeringInnerProd_L3_ne_printed_neg_witness`).

## Main declarations

* `Papers.arxiv_2406_15945.gammaFactorExact`, `gammaFactorExact_le_one`,
  `gammaFactorExact_nonneg`, `sum_kronecker_norm_sq`, `kronecker_fisher_info_decomp`,
  `kronecker_fisher_info_eq_gammaFactorExact`:
  Exact Kronecker-product factorization of the effective Fisher information with cross-term
  cancellation and Cauchy-Schwarz bounds $0 \le \Gamma \le 1$.
* `Papers.arxiv_2406_15945.sum_norm_patternWeightedRxSector_sq`,
  `sum_star_deriv_rxSteeringSector_mul_self`, `sum_star_deriv_rxSteeringSector_mul_self_two`,
  `sum_weighted_star_deriv_rxSteeringSector_mul_self`,
  `sum_weighted_star_deriv_rxSteeringSector_ne_printed_neg`,
  `rxSteeringInnerProd_L3_ne_printed_neg_witness`,
  `norm_sum_weighted_star_deriv_rxSteeringSector_sq`, `sum_norm_deriv_rxSteeringSector_sq`,
  `gammaFactorNoSqTypo_ne_gammaFactorExact_counterexample`, `rxDerivNormSqLead`,
  `rxDerivNormSqLead_eq_tan`, `sum_weighted_norm_deriv_rxSteeringSector_sq_eq_lead_sub`:
  Steering-vector inner products, exact and $M_{\mathrm{S}}^3$ leading-order derivative norms,
  Section III.A missing-square counterexample, and Appendix A.1 sign-erratum proofs.

## Source correspondence

* Section III.A, `\label{eq_CRB_conclusion1}`:
  Kronecker factorization and exact factor $\Gamma_{\mathrm{I/S}}$.
* Appendix A.1, `\label{eq_APPEN_gamma_conclusion}`:
  steering-vector inner products and exact/leading derivative norms.

## Formalization Notes

* In Section III.A `\label{eq_CRB_conclusion3}` (arXiv:2406.15945v2, line 315), the intermediate
  algebraic display omits the $+$ sign at the line break between the two Fisher-information summands
  and omits the exponent $2$ on the inner-product norms $\|\dot{\mathbf{b}}^T \mathbf{b}^*\|$ and
  $\|\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H \mathbf{a}^{\mathrm{p}}(\theta)\|$ (both present in
  `\label{eq_CRB_conclusion2}` line 314 and Appendix A.1 `\label{eq_APPEN_CRB_1_Gamma}` line 635),
  and `\label{eq_CRB_conclusion1}` (line 316) swaps the labels $\Gamma_{\mathrm{I}}(\theta)$ and
  $\Gamma_{\mathrm{S}}(\theta)$ relative to line 315 and line 635
  (`kronecker_fisher_info_eq_gammaFactorExact` and
  `gammaFactorNoSqTypo_ne_gammaFactorExact_counterexample`).
* In Appendix A.1 `\label{eq_app_a_derivative_a}` (arXiv:2406.15945v2, line 644), the asymptotic
  leading-order ($M_{\mathrm{S}}^2$) inner product $\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H
  \mathbf{a}^{\mathrm{p}}(\theta)$ prints a minus sign $-j \pi F_{\mathrm{S}}^2(\theta, l)
  \frac{M_{\mathrm{S}}^2}{2 \tan(\pi / L)} \sin(\theta - \phi_l)$, whereas conjugating the
  derivative $[\dot{\mathbf{a}}_l(\theta)]_m = j \pi \left([\mathbf{p}^{\mathrm{L}}_{\mathrm{S},
  y}]_m \cos(\theta - \phi_l) - \frac{M_{\mathrm{S}} \sin(\theta - \phi_l)}{2 \tan(\pi / L)}
  \right) [\mathbf{a}_l(\theta)]_m$ gives $(-j\pi)(-1) = +j\pi$
  (`sum_weighted_star_deriv_rxSteeringSector_mul_self`,
  `sum_weighted_star_deriv_rxSteeringSector_ne_printed_neg`, and
  `rxSteeringInnerProd_L3_ne_printed_neg_witness`). Taking the squared modulus
  $\|\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H \mathbf{a}^{\mathrm{p}}(\theta)\|^2$ in
  `\label{eq_APPEN_gamma_conclusion}` (line 660) squares out the sign, leaving
  `\label{eq_APPEN_gamma_conclusion}` unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Section III.A: Kronecker-Product CRB Factorization and Exact $\Gamma$ Factor -/

/-- Exact nuisance-projection factor
$\Gamma(\mathbf{v}, \dot{\mathbf{v}}) =
1 - \frac{\|\dot{\mathbf{v}}^H \mathbf{v}\|^2}{\|\dot{\mathbf{v}}\|^2 \|\mathbf{v}\|^2}$ measuring
the squared sine of the angle between a steering vector $\mathbf{v}$ and its derivative
$\dot{\mathbf{v}}$. -/
noncomputable def gammaFactorExact {ι : Type*} [Fintype ι] (v dv : ι → ℂ) : ℝ :=
  1 - ‖∑ i : ι, star (dv i) * v i‖ ^ 2 / ((∑ i : ι, ‖dv i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2))

/-- Definitional expansion of `gammaFactorExact`. -/
theorem gammaFactorExact_def {ι : Type*} [Fintype ι] (v dv : ι → ℂ) :
    gammaFactorExact v dv =
      1 - ‖∑ i : ι, star (dv i) * v i‖ ^ 2 /
        ((∑ i : ι, ‖dv i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2)) := rfl

/-- The exact factor `gammaFactorExact` never exceeds $1$: $\Gamma(\mathbf{v}, \dot{\mathbf{v}})
\le 1$. -/
theorem gammaFactorExact_le_one {ι : Type*} [Fintype ι] (v dv : ι → ℂ) :
    gammaFactorExact v dv ≤ 1 := by
  unfold gammaFactorExact
  have h_nn : 0 ≤ ‖∑ i : ι, star (dv i) * v i‖ ^ 2 /
      ((∑ i : ι, ‖dv i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2)) :=
    div_nonneg (sq_nonneg _)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

/-- By the Cauchy-Schwarz inequality, `gammaFactorExact` is always non-negative:
$0 \le \Gamma(\mathbf{v}, \dot{\mathbf{v}})$. -/
theorem gammaFactorExact_nonneg {ι : Type*} [Fintype ι] (v dv : ι → ℂ) :
    0 ≤ gammaFactorExact v dv := by
  unfold gammaFactorExact
  rw [sub_nonneg]
  exact div_le_one_of_le₀ (norm_sum_star_mul_sq_le dv v)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Norm squared of a Kronecker-product signal $\mu_{(i, j)} = u_i v_j$ factors into the product of
the constituent squared norms: $\sum_{(i, j)} \|u_i v_j\|^2 =
\left(\sum_i \|u_i\|^2\right) \left(\sum_j \|v_j\|^2\right)$. -/
theorem sum_kronecker_norm_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : ι₁ → ℂ) (v : ι₂ → ℂ) :
    (∑ p : ι₁ × ι₂, ‖u p.1 * v p.2‖ ^ 2) =
      (∑ i : ι₁, ‖u i‖ ^ 2) * (∑ j : ι₂, ‖v j‖ ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact Kronecker-product Fisher information decomposition: for a product signal
$\mu_{(i, j)} = u_i v_j$ with Leibniz derivative $d\mu_{(i, j)} = du_i v_j + u_i dv_j$, the
cross terms between $du$ and $dv$ in $\|\dot{\boldsymbol{\mu}}\|^2$ and
$\frac{|\dot{\boldsymbol{\mu}}^H \boldsymbol{\mu}|^2}{\|\boldsymbol{\mu}\|^2}$ cancel identically.
-/
theorem kronecker_fisher_info_decomp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u du : ι₁ → ℂ) (v dv : ι₂ → ℂ)
    (hu : (∑ i : ι₁, ‖u i‖ ^ 2) ≠ 0) (hv : (∑ j : ι₂, ‖v j‖ ^ 2) ≠ 0) :
    (∑ p : ι₁ × ι₂, ‖du p.1 * v p.2 + u p.1 * dv p.2‖ ^ 2) -
      ‖∑ p : ι₁ × ι₂, star (du p.1 * v p.2 + u p.1 * dv p.2) * (u p.1 * v p.2)‖ ^ 2 /
        (∑ p : ι₁ × ι₂, ‖u p.1 * v p.2‖ ^ 2) =
    ((∑ i : ι₁, ‖du i‖ ^ 2) * (∑ j : ι₂, ‖v j‖ ^ 2) +
      (∑ i : ι₁, ‖u i‖ ^ 2) * (∑ j : ι₂, ‖dv j‖ ^ 2)) -
      (‖(∑ i : ι₁, star (du i) * u i) * ((∑ j : ι₂, ‖v j‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 +
        ‖((∑ i : ι₁, ‖u i‖ ^ 2 : ℝ) : ℂ) * (∑ j : ι₂, star (dv j) * v j)‖ ^ 2) /
        ((∑ i : ι₁, ‖u i‖ ^ 2) * (∑ j : ι₂, ‖v j‖ ^ 2)) := by
  set U : ℝ := ∑ i : ι₁, ‖u i‖ ^ 2
  set V : ℝ := ∑ j : ι₂, ‖v j‖ ^ 2
  set dU : ℝ := ∑ i : ι₁, ‖du i‖ ^ 2
  set dV : ℝ := ∑ j : ι₂, ‖dv j‖ ^ 2
  set Cu : ℂ := ∑ i : ι₁, star (du i) * u i
  set Cv : ℂ := ∑ j : ι₂, star (dv j) * v j
  have h_denom : (∑ p : ι₁ × ι₂, ‖u p.1 * v p.2‖ ^ 2) = U * V := sum_kronecker_norm_sq u v
  have h_dmu_sq :
      (∑ p : ι₁ × ι₂, ‖du p.1 * v p.2 + u p.1 * dv p.2‖ ^ 2) =
        dU * V + U * dV + 2 * (Cu * star Cv).re := by
    rw [Fintype.sum_prod_type]
    have h_entry : ∀ i : ι₁, ∀ j : ι₂,
        ‖du i * v j + u i * dv j‖ ^ 2 =
          ‖du i‖ ^ 2 * ‖v j‖ ^ 2 + ‖u i‖ ^ 2 * ‖dv j‖ ^ 2 +
            2 * ((star (du i) * u i) * star (star (dv j) * v j)).re := by
      intro i j
      rw [norm_add_sq_complex, norm_mul, norm_mul, mul_pow, mul_pow]
      have h_star :
          star (du i * v j) * (u i * dv j) =
            (star (du i) * u i) * star (star (dv j) * v j) := by
        simp only [star_mul, star_star]
        ring
      rw [h_star]
    simp_rw [h_entry, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
    rfl
  have h_inner :
      (∑ p : ι₁ × ι₂, star (du p.1 * v p.2 + u p.1 * dv p.2) * (u p.1 * v p.2)) =
        Cu * (V : ℂ) + (U : ℂ) * Cv := by
    rw [Fintype.sum_prod_type]
    have h_entry : ∀ i : ι₁, ∀ j : ι₂,
        star (du i * v j + u i * dv j) * (u i * v j) =
          (star (du i) * u i) * ((‖v j‖ ^ 2 : ℝ) : ℂ) +
            ((‖u i‖ ^ 2 : ℝ) : ℂ) * (star (dv j) * v j) := by
      intro i j
      have h_alg :
          star (du i * v j + u i * dv j) * (u i * v j) =
            (star (du i) * u i) * (star (v j) * v j) +
              (star (u i) * u i) * (star (dv j) * v j) := by
        simp only [star_add, star_mul]
        ring
      rw [h_alg, star_mul_self_eq_ofReal_norm_sq, star_mul_self_eq_ofReal_norm_sq]
    simp_rw [h_entry, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Complex.ofReal_sum]
    rfl
  have h_inner_norm_sq :
      ‖Cu * (V : ℂ) + (U : ℂ) * Cv‖ ^ 2 =
        ‖Cu * (V : ℂ)‖ ^ 2 + ‖(U : ℂ) * Cv‖ ^ 2 + 2 * (U * V) * (Cu * star Cv).re := by
    rw [norm_add_sq_complex]
    have h_re : (star (Cu * (V : ℂ)) * ((U : ℂ) * Cv)).re = (U * V) * (Cu * star Cv).re := by
      simp only [star_mul, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h_re]
    ring
  rw [h_denom, h_dmu_sq, h_inner, h_inner_norm_sq]
  have hUV : U * V ≠ 0 := mul_ne_zero hu hv
  field_simp [hUV]
  ring

/-- Exact Kronecker-product Fisher information expressed in terms of `gammaFactorExact`:
$\|\dot{\boldsymbol{\mu}}\|^2 -
\frac{|\dot{\boldsymbol{\mu}}^H \boldsymbol{\mu}|^2}{\|\boldsymbol{\mu}\|^2} =
\|\dot{\mathbf{u}}\|^2 \|\mathbf{v}\|^2 \Gamma(\mathbf{u}, \dot{\mathbf{u}}) +
\|\mathbf{u}\|^2 \|\dot{\mathbf{v}}\|^2 \Gamma(\mathbf{v}, \dot{\mathbf{v}})$. -/
theorem kronecker_fisher_info_eq_gammaFactorExact {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u du : ι₁ → ℂ) (v dv : ι₂ → ℂ)
    (hu : 0 < ∑ i : ι₁, ‖u i‖ ^ 2) (hv : 0 < ∑ j : ι₂, ‖v j‖ ^ 2)
    (hdu : (∑ i : ι₁, ‖du i‖ ^ 2) ≠ 0) (hdv : (∑ j : ι₂, ‖dv j‖ ^ 2) ≠ 0) :
    (∑ p : ι₁ × ι₂, ‖du p.1 * v p.2 + u p.1 * dv p.2‖ ^ 2) -
      ‖∑ p : ι₁ × ι₂, star (du p.1 * v p.2 + u p.1 * dv p.2) * (u p.1 * v p.2)‖ ^ 2 /
        (∑ p : ι₁ × ι₂, ‖u p.1 * v p.2‖ ^ 2) =
    (∑ i : ι₁, ‖du i‖ ^ 2) * (∑ j : ι₂, ‖v j‖ ^ 2) * gammaFactorExact u du +
      (∑ i : ι₁, ‖u i‖ ^ 2) * (∑ j : ι₂, ‖dv j‖ ^ 2) * gammaFactorExact v dv := by
  rw [kronecker_fisher_info_decomp u du v dv hu.ne' hv.ne']
  unfold gammaFactorExact
  set U : ℝ := ∑ i : ι₁, ‖u i‖ ^ 2
  set V : ℝ := ∑ j : ι₂, ‖v j‖ ^ 2
  set dU : ℝ := ∑ i : ι₁, ‖du i‖ ^ 2
  set dV : ℝ := ∑ j : ι₂, ‖dv j‖ ^ 2
  set Cu : ℂ := ∑ i : ι₁, star (du i) * u i
  set Cv : ℂ := ∑ j : ι₂, star (dv j) * v j
  have h_n1 : ‖Cu * (V : ℂ)‖ ^ 2 = ‖Cu‖ ^ 2 * V ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le, mul_pow]
  have h_n2 : ‖(U : ℂ) * Cv‖ ^ 2 = U ^ 2 * ‖Cv‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, mul_pow]
  rw [h_n1, h_n2]
  have hU_ne : U ≠ 0 := hu.ne'
  have hV_ne : V ≠ 0 := hv.ne'
  field_simp [hU_ne, hV_ne, hdu, hdv]
  ring

/-! ### Appendix A.1: Steering-Vector Inner Products and Asymptotic $\Gamma_{\mathrm{S}}(\theta)$ -/

/-- Exact norm squared of the pattern-weighted receive steering vector across $L$ sectors and
$M_{\mathrm{S}}$ sensors per sector:
$\mathbf{a}^{\mathrm{p}}(\theta)^H \mathbf{a}^{\mathrm{p}}(\theta) =
\sum_{l=1}^L F_{\mathrm{S}}(\theta, l)^2 M_{\mathrm{S}}$. -/
theorem sum_norm_patternWeightedRxSector_sq (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M_S, ‖patternWeightedRxSector L M_S l F_S θ m‖ ^ 2 =
      ∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * (M_S : ℝ) := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mul_comm]

/-- Exact inner product $\dot{\mathbf{a}}_l(\theta)^H \mathbf{a}_l(\theta)$ between the angular
derivative of the receive steering vector and the receive steering vector at sector $l$: the
centered ULA linear moment vanishes by `sum_localElemY`, leaving the pure $M_{\mathrm{S}}^2$ term
$j \pi M_{\mathrm{S}}^2 \frac{\cot(\pi / L)}{2} \sin(\theta - \phi_l)$ (which vanishes at $L = 2$
and equals $j \pi \frac{M_{\mathrm{S}}^2}{2 \tan(\pi / L)} \sin(\theta - \phi_l)$ for $L \ge 3$). -/
theorem sum_star_deriv_rxSteeringSector_mul_self (L M_S l : ℕ) (θ : ℝ) :
    ∑ m : Fin M_S,
      star (deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) * rxSteeringSector L M_S l θ m =
      Complex.I * (Real.pi : ℂ) *
        (((M_S : ℝ) ^ 2 * sectorInradiusFactor L *
          Real.sin (θ - sectorAngle L l) : ℝ) : ℂ) := by
  have h_term : ∀ m : Fin M_S,
      star (deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) * rxSteeringSector L M_S l θ m =
        (-Complex.I * (Real.pi : ℂ)) *
          ((localElemY M_S m * Real.cos (θ - sectorAngle L l) -
            (M_S : ℝ) * sectorInradiusFactor L *
              Real.sin (θ - sectorAngle L l) : ℝ) : ℂ) := by
    intro m
    rw [deriv_rxSteeringSector]
    have h_cast :
        (localElemY M_S m : ℂ) * (Real.cos (θ - sectorAngle L l) : ℂ) -
          ((M_S : ℝ) : ℂ) * (sectorInradiusFactor L : ℂ) *
            (Real.sin (θ - sectorAngle L l) : ℂ) =
        ((localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          (M_S : ℝ) * sectorInradiusFactor L *
            Real.sin (θ - sectorAngle L l) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h_cast]
    set r : ℝ := localElemY M_S m * Real.cos (θ - sectorAngle L l) -
      (M_S : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)
    have h_star :
        star (Complex.I * (Real.pi : ℂ) * (r : ℂ) * rxSteeringSector L M_S l θ m) *
          rxSteeringSector L M_S l θ m =
        (-Complex.I * (Real.pi : ℂ)) * (r : ℂ) *
          (star (rxSteeringSector L M_S l θ m) * rxSteeringSector L M_S l θ m) := by
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h_star, star_rxSteeringSector_mul_self, mul_one]
  simp_rw [h_term, ← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_localElemY, zero_mul, zero_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For $L = 2$, the steering vector and its angular derivative at each sector are orthogonal:
$\dot{\mathbf{a}}_l(\theta)^H \mathbf{a}_l(\theta) = 0$. -/
theorem sum_star_deriv_rxSteeringSector_mul_self_two (M_S l : ℕ) (θ : ℝ) :
    ∑ m : Fin M_S,
      star (deriv (fun t ↦ rxSteeringSector 2 M_S l t m) θ) * rxSteeringSector 2 M_S l θ m = 0 := by
  rw [sum_star_deriv_rxSteeringSector_mul_self, sectorInradiusFactor_two]
  simp

/-- Exact pattern-weighted steering inner product
$\sum_{l=1}^L F_{\mathrm{S}}(\theta, l)^2 \dot{\mathbf{a}}_l(\theta)^H \mathbf{a}_l(\theta)$
for $L \ge 3$, showing that the $M_{\mathrm{S}}^2$ leading-order inner product in Appendix A.1
`\label{eq_app_a_derivative_a}` carries a positive $+j\pi$ coefficient
$j\pi \sum_{l=1}^L F_{\mathrm{S}}(\theta, l)^2 \frac{M_{\mathrm{S}}^2}{2\tan(\pi / L)}
\sin(\theta - \phi_l)$. -/
theorem sum_weighted_star_deriv_rxSteeringSector_mul_self {L : ℕ} (hL : 3 ≤ L) (M_S : ℕ)
    (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    ∑ l ∈ Finset.Icc 1 L, ((F_S θ l) ^ 2 : ℂ) *
      ∑ m : Fin M_S,
        star (deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) *
          rxSteeringSector L M_S l θ m =
      Complex.I * (Real.pi : ℂ) *
        ∑ l ∈ Finset.Icc 1 L,
          (((F_S θ l) ^ 2 * ((M_S : ℝ) ^ 2 / (2 * Real.tan (Real.pi / (L : ℝ)))) *
            Real.sin (θ - sectorAngle L l) : ℝ) : ℂ) := by
  simp_rw [sum_star_deriv_rxSteeringSector_mul_self, sectorInradiusFactor_eq_one_div_two_tan hL]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring

private theorem sum_Icc_three_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ l ∈ Finset.Icc 1 3, f l = f 1 + f 2 + f 3 := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- Counterexample family at $L = 3$, $\theta = \pi / 3$ ($M_{\mathrm{S}} \ge 1$) showing that the
exact pattern-weighted steering inner product in Appendix A.1 `\label{eq_app_a_derivative_a}`
strictly differs from the printed $-j\pi$ formula on line 644 whenever $F_{\mathrm{S}}(\pi / 3, 1)
= F_{\mathrm{S}}(\pi / 3, 2) = 0$ and $F_{\mathrm{S}}(\pi / 3, 3)^2 = 2$. -/
theorem sum_weighted_star_deriv_rxSteeringSector_ne_printed_neg (M_S : ℕ) (hM : 1 ≤ M_S)
    (F_S : ℝ → ℕ → ℝ) (h1 : F_S (Real.pi / 3) 1 = 0) (h2 : F_S (Real.pi / 3) 2 = 0)
    (h3 : (F_S (Real.pi / 3) 3) ^ 2 = 2) :
    ∑ l ∈ Finset.Icc 1 3, ((F_S (Real.pi / 3) l) ^ 2 : ℂ) *
      ∑ m : Fin M_S,
        star (deriv (fun t ↦ rxSteeringSector 3 M_S l t m) (Real.pi / 3)) *
          rxSteeringSector 3 M_S l (Real.pi / 3) m ≠
      ∑ l ∈ Finset.Icc 1 3,
        -Complex.I * (Real.pi : ℂ) *
          (((F_S (Real.pi / 3) l) ^ 2 * ((M_S : ℝ) ^ 2 / (2 * Real.tan (Real.pi / (3 : ℕ)))) *
            Real.sin (Real.pi / 3 - sectorAngle 3 l) : ℝ) : ℂ) := by
  rw [sum_weighted_star_deriv_rxSteeringSector_mul_self (by decide)]
  have h_ang : Real.pi / 3 - sectorAngle 3 3 = Real.pi / 6 - 2 * Real.pi := by
    rw [sectorAngle_def]
    push_cast
    ring
  have h_sin : Real.sin (Real.pi / 3 - sectorAngle 3 3) = 1 / 2 := by
    rw [h_ang, Real.sin_sub_two_pi, Real.sin_pi_div_six]
  have h_tan : Real.tan (Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 := by
    push_cast
    exact Real.tan_pi_div_three
  have h_sum :
      (∑ l ∈ Finset.Icc 1 3,
        (((F_S (Real.pi / 3) l) ^ 2 *
          ((M_S : ℝ) ^ 2 / (2 * Real.tan (Real.pi / ((3 : ℕ) : ℝ)))) *
          Real.sin (Real.pi / 3 - sectorAngle 3 l) : ℝ) : ℂ)) =
        (((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
    rw [sum_Icc_three_eq]
    rw [h1, h2, h3, h_sin, h_tan]
    push_cast
    ring
  have h_printed :
      (∑ l ∈ Finset.Icc 1 3,
        -Complex.I * (Real.pi : ℂ) *
          (((F_S (Real.pi / 3) l) ^ 2 *
            ((M_S : ℝ) ^ 2 / (2 * Real.tan (Real.pi / (3 : ℕ)))) *
            Real.sin (Real.pi / 3 - sectorAngle 3 l) : ℝ) : ℂ)) =
        -Complex.I * (Real.pi : ℂ) * (((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, h_sum]
  rw [h_sum, h_printed]
  intro h_eq
  have h_im := congrArg Complex.im h_eq
  have h_im_lhs :
      (Complex.I * (Real.pi : ℂ) * (((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3) : ℝ) : ℂ)).im =
        Real.pi * ((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3)) := by
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_im, Complex.ofReal_re]
  have h_im_rhs :
      (-Complex.I * (Real.pi : ℂ) * (((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3) : ℝ) : ℂ)).im =
        -(Real.pi * ((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3))) := by
    rw [neg_mul, neg_mul, Complex.neg_im, h_im_lhs]
  rw [h_im_lhs, h_im_rhs] at h_im
  have hM_pos : (0 : ℝ) < (M_S : ℝ) := Nat.cast_pos.mpr hM
  have h_pos : 0 < Real.pi * ((M_S : ℝ) ^ 2 / (2 * Real.sqrt 3)) := by positivity
  linarith

/-- Concrete closed-form witness at $L = 3$, $M_{\mathrm{S}} = 1$, $\theta = \pi / 3$ with
$F_{\mathrm{S}}(\theta, l) = \text{if } l = 3 \text{ then } \sqrt{2} \text{ else } 0$: the
exact inner product equals $+j \pi / \sqrt{3}$, strictly disagrees with the printed $-j\pi$
display in `\label{eq_app_a_derivative_a}` (line 644), and preserves the squared modulus
$\|\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H \mathbf{a}^{\mathrm{p}}(\theta)\|^2$ entering
`\label{eq_APPEN_gamma_conclusion}` (line 660). -/
theorem rxSteeringInnerProd_L3_ne_printed_neg_witness :
    let F_S : ℝ → ℕ → ℝ := fun _ l ↦ if l = 3 then Real.sqrt 2 else 0
    let θ : ℝ := Real.pi / 3
    let lhs : ℂ :=
      ∑ l ∈ Finset.Icc 1 3, ((F_S θ l) ^ 2 : ℂ) *
        ∑ m : Fin 1,
          star (deriv (fun t ↦ rxSteeringSector 3 1 l t m) θ) *
            rxSteeringSector 3 1 l θ m
    let printed : ℂ :=
      ∑ l ∈ Finset.Icc 1 3,
        -Complex.I * (Real.pi : ℂ) *
          (((F_S θ l) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / (2 * Real.tan (Real.pi / (3 : ℕ))) *
            Real.sin (θ - sectorAngle 3 l) : ℝ) : ℂ)
    lhs = Complex.I * ((Real.pi / (2 * Real.sqrt 3) : ℝ) : ℂ) ∧
      lhs ≠ printed ∧ ‖lhs‖ ^ 2 = ‖printed‖ ^ 2 := by
  intro F_S θ lhs printed
  have h1 : F_S (Real.pi / 3) 1 = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
  have h2 : F_S (Real.pi / 3) 2 = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
  have h3 : (F_S (Real.pi / 3) 3) ^ 2 = 2 := by
    have h3_eq : F_S (Real.pi / 3) 3 = Real.sqrt 2 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    rw [h3_eq, Real.sq_sqrt (by norm_num)]
  have h_ang : Real.pi / 3 - sectorAngle 3 3 = Real.pi / 6 - 2 * Real.pi := by
    rw [sectorAngle_def]
    push_cast
    ring
  have h_sin : Real.sin (Real.pi / 3 - sectorAngle 3 3) = 1 / 2 := by
    rw [h_ang, Real.sin_sub_two_pi, Real.sin_pi_div_six]
  have h_tan' : Real.tan (Real.pi / (3 : ℝ)) = Real.sqrt 3 := Real.tan_pi_div_three
  have h_tan_c : Complex.tan ((Real.pi : ℂ) / 3) = (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_tan, h_tan']
  have h_lhs : lhs = Complex.I * ((Real.pi / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
    dsimp [lhs, θ]
    simp_rw [← Complex.star_def]
    rw [sum_weighted_star_deriv_rxSteeringSector_mul_self (L := 3) (by decide), sum_Icc_three_eq,
      h1, h2, h3, h_sin]
    push_cast
    rw [h_tan_c]
    ring
  have h_printed : printed = -Complex.I * ((Real.pi / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
    dsimp [printed, θ]
    rw [sum_Icc_three_eq, h1, h2, h3, h_sin]
    push_cast
    rw [h_tan_c]
    ring
  have h_ne : lhs ≠ printed := by
    rw [h_lhs, h_printed]
    intro h_eq
    have h_im := congrArg Complex.im h_eq
    rw [Complex.I_mul_im, Complex.ofReal_re, neg_mul, Complex.neg_im, Complex.I_mul_im,
      Complex.ofReal_re] at h_im
    have h_pos : 0 < Real.pi / (2 * Real.sqrt 3) := by positivity
    linarith
  refine ⟨h_lhs, h_ne, ?_⟩
  rw [h_lhs, h_printed, neg_mul, norm_neg]

/-- Squared modulus of the pattern-weighted inner product
$\sum_{l=1}^L F_{\mathrm{S}}(\theta, l)^2 \dot{\mathbf{a}}_l(\theta)^H \mathbf{a}_l(\theta)$ across
all $L$ sectors. -/
theorem norm_sum_weighted_star_deriv_rxSteeringSector_sq (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    ‖∑ l ∈ Finset.Icc 1 L, ((F_S θ l) ^ 2 : ℂ) *
      ∑ m : Fin M_S,
        star (deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) *
          rxSteeringSector L M_S l θ m‖ ^ 2 =
      Real.pi ^ 2 * (M_S : ℝ) ^ 4 *
        (∑ l ∈ Finset.Icc 1 L,
          (F_S θ l) ^ 2 * (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l))) ^ 2 := by
  simp_rw [sum_star_deriv_rxSteeringSector_mul_self]
  have h_pull :
      (∑ l ∈ Finset.Icc 1 L, ((F_S θ l) ^ 2 : ℂ) *
        (Complex.I * (Real.pi : ℂ) *
          (((M_S : ℝ) ^ 2 * sectorInradiusFactor L *
            Real.sin (θ - sectorAngle L l) : ℝ) : ℂ))) =
      Complex.I * ((Real.pi * (M_S : ℝ) ^ 2 *
        ∑ l ∈ Finset.Icc 1 L,
          (F_S θ l) ^ 2 * (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast
    ring
  rw [h_pull, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Exact squared norm $\|\dot{\mathbf{a}}_l(\theta)\|^2 =
\sum_{m=0}^{M_{\mathrm{S}}-1} \|[\dot{\mathbf{a}}_l(\theta)]_m\|^2$ of the receive steering-vector
derivative at sector $l$, evaluated via the centered ULA moments `sum_localElemY` and
`sum_localElemY_sq`. -/
theorem sum_norm_deriv_rxSteeringSector_sq (L M_S l : ℕ) (θ : ℝ) :
    ∑ m : Fin M_S, ‖deriv (fun t ↦ rxSteeringSector L M_S l t m) θ‖ ^ 2 =
      Real.pi ^ 2 *
        (((M_S : ℝ) ^ 3 - (M_S : ℝ)) / 12 * Real.cos (θ - sectorAngle L l) ^ 2 +
          (M_S : ℝ) ^ 3 * sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) := by
  have h_term : ∀ m : Fin M_S,
      ‖deriv (fun t ↦ rxSteeringSector L M_S l t m) θ‖ ^ 2 =
        Real.pi ^ 2 *
          ((localElemY M_S m) ^ 2 * Real.cos (θ - sectorAngle L l) ^ 2 -
            localElemY M_S m *
              (2 * Real.cos (θ - sectorAngle L l) * (M_S : ℝ) *
                sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) +
            (M_S : ℝ) ^ 2 * sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) := by
    intro m
    rw [deriv_rxSteeringSector]
    have h_cast :
        (localElemY M_S m : ℂ) * (Real.cos (θ - sectorAngle L l) : ℂ) -
          ((M_S : ℝ) : ℂ) * (sectorInradiusFactor L : ℂ) *
            (Real.sin (θ - sectorAngle L l) : ℂ) =
        ((localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          (M_S : ℝ) * sectorInradiusFactor L *
            Real.sin (θ - sectorAngle L l) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h_cast, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_eq_abs, norm_rxSteeringSector, mul_one,
      mul_pow, sq_abs]
    ring
  simp_rw [h_term, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_localElemY_sq, sum_localElemY, zero_mul, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Counterexample on the genuine sector-$3$ receive steering vector `rxSteeringSector 3 4 3
(Real.pi / 3)` ($L = 3$, $M_{\mathrm{S}} = 4$, $\theta = \pi / 3$, where sector $3$ lies strictly
in the illuminated half-space $\cos(\theta - \phi_3) = \sqrt{3} / 2 > 0$) verifying that omitting
the exponent $2$ on $\|\dot{\mathbf{v}}^H \mathbf{v}\|$ in the Cauchy-Schwarz projection quotient
disagrees with `gammaFactorExact`. -/
theorem gammaFactorNoSqTypo_ne_gammaFactorExact_counterexample :
    let v : Fin 4 → ℂ := fun m ↦ rxSteeringSector 3 4 3 (Real.pi / 3) m
    let dv : Fin 4 → ℂ := fun m ↦ deriv (fun t ↦ rxSteeringSector 3 4 3 t m) (Real.pi / 3)
    1 - ‖∑ m : Fin 4, star (dv m) * v m‖ /
        ((∑ m : Fin 4, ‖dv m‖ ^ 2) * (∑ m : Fin 4, ‖v m‖ ^ 2)) ≠
      gammaFactorExact v dv := by
  intro v dv
  have h_ang : Real.pi / 3 - sectorAngle 3 3 = Real.pi / 6 - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have h_sin : Real.sin (Real.pi / 3 - sectorAngle 3 3) = 1 / 2 := by
    rw [h_ang, Real.sin_sub_two_pi, Real.sin_pi_div_six]
  have h_cos : Real.cos (Real.pi / 3 - sectorAngle 3 3) = Real.sqrt 3 / 2 := by
    rw [h_ang, Real.cos_sub_two_pi, Real.cos_pi_div_six]
  have h_inr : sectorInradiusFactor 3 = 1 / (2 * Real.sqrt 3) := by
    rw [sectorInradiusFactor_eq_one_div_two_tan (by decide)]; push_cast; rw [Real.tan_pi_div_three]
  have h_c : ‖∑ m : Fin 4, star (dv m) * v m‖ = 4 * Real.pi / Real.sqrt 3 := by
    change ‖∑ m : Fin 4,
      star (deriv (fun t ↦ rxSteeringSector 3 4 3 t m) (Real.pi / 3)) *
        rxSteeringSector 3 4 3 (Real.pi / 3) m‖ = _
    rw [sum_star_deriv_rxSteeringSector_mul_self, h_inr, h_sin, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    push_cast; ring
  have h_s3_lt : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hc_gt_one : 1 < ‖∑ m : Fin 4, star (dv m) * v m‖ := by
    rw [h_c, one_lt_div (by positivity)]; linarith [Real.two_le_pi]
  have hv_pos : 0 < ∑ m : Fin 4, ‖v m‖ ^ 2 := by
    dsimp [v]; simp
  have hdv_pos : 0 < ∑ m : Fin 4, ‖dv m‖ ^ 2 := by
    dsimp [dv]
    rw [sum_norm_deriv_rxSteeringSector_sq, h_cos, h_sin, h_inr]
    have h_pos : 0 < (((4 : ℕ) : ℝ) ^ 3 - ((4 : ℕ) : ℝ)) / 12 * (Real.sqrt 3 / 2) ^ 2 +
        ((4 : ℕ) : ℝ) ^ 3 * (1 / (2 * Real.sqrt 3)) ^ 2 * (1 / 2) ^ 2 := by positivity
    exact mul_pos (sq_pos_of_pos Real.pi_pos) h_pos
  unfold gammaFactorExact
  set c : ℝ := ‖∑ m : Fin 4, star (dv m) * v m‖
  set D : ℝ := (∑ m : Fin 4, ‖dv m‖ ^ 2) * (∑ m : Fin 4, ‖v m‖ ^ 2)
  have hD_pos : 0 < D := mul_pos hdv_pos hv_pos
  have hc_lt_sq : c < c ^ 2 := by nlinarith
  have h_div_lt : c / D < c ^ 2 / D := div_lt_div_of_pos_right hc_lt_sq hD_pos
  intro h_eq; linarith

/-- Leading $M_{\mathrm{S}}^3$ term of
$\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H \dot{\mathbf{a}}^{\mathrm{p}}(\theta)$ in the large-array
regime (equal for $L \ge 3$ to
$\sum_{l=1}^L \pi^2 F_{\mathrm{S}}(\theta, l)^2 \left[\frac{\cos^2(\theta - \phi_l)}{12} +
\frac{\sin^2(\theta - \phi_l)}{4 \tan^2(\pi / L)}\right] M_{\mathrm{S}}^3$). -/
noncomputable def rxDerivNormSqLead (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L,
    Real.pi ^ 2 * (F_S θ l) ^ 2 *
      (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) *
      (M_S : ℝ) ^ 3

/-- Definitional expansion of `rxDerivNormSqLead`. -/
theorem rxDerivNormSqLead_def (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    rxDerivNormSqLead L M_S F_S θ =
      ∑ l ∈ Finset.Icc 1 L,
        Real.pi ^ 2 * (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
            sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) *
          (M_S : ℝ) ^ 3 := rfl

/-- For $L \ge 3$, `rxDerivNormSqLead` equals the large-array tangent-form sum with
$\frac{\sin^2(\theta - \phi_l)}{4 \tan^2(\pi / L)}$ and strictly positive $\tan(\pi / L)$. -/
theorem rxDerivNormSqLead_eq_tan {L : ℕ} (hL : 3 ≤ L) (M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    rxDerivNormSqLead L M_S F_S θ =
      ∑ l ∈ Finset.Icc 1 L,
        Real.pi ^ 2 * (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
            Real.sin (θ - sectorAngle L l) ^ 2 / (4 * Real.tan (Real.pi / (L : ℝ)) ^ 2)) *
          (M_S : ℝ) ^ 3 := by
  unfold rxDerivNormSqLead
  rw [sectorInradiusFactor_eq_one_div_two_tan hL]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Exact relationship between the pattern-weighted sum of $\|\dot{\mathbf{a}}_l(\theta)\|^2$ and
its $M_{\mathrm{S}}^3$ leading term `rxDerivNormSqLead`, isolating the exact $O(M_{\mathrm{S}})$
remainder. -/
theorem sum_weighted_norm_deriv_rxSteeringSector_sq_eq_lead_sub (L M_S : ℕ)
    (F_S : ℝ → ℕ → ℝ) (θ : ℝ) :
    (∑ l ∈ Finset.Icc 1 L,
      (F_S θ l) ^ 2 * ∑ m : Fin M_S, ‖deriv (fun t ↦ rxSteeringSector L M_S l t m) θ‖ ^ 2) =
      rxDerivNormSqLead L M_S F_S θ -
        (M_S : ℝ) * Real.pi ^ 2 / 12 *
          ∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.cos (θ - sectorAngle L l) ^ 2 := by
  unfold rxDerivNormSqLead
  simp_rw [sum_norm_deriv_rxSteeringSector_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end Papers.arxiv_2406_15945
