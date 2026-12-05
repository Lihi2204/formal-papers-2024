module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, Chinmay Sharma,
   "Bicomplex Mittag-Leffler Distribution", arXiv:2411.13589, https://arxiv.org/abs/2411.13589.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13589.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Bicomplex Mittag-Leffler Distribution: Normalization, MGF, Moments, Mean, and Variance

Formalizes Section 2 ("Results") of Singh and Sharma (`arXiv:2411.13589`) under standard Lean
axioms:
- Section 2.1: half-line Bochner integrability, idempotent series expansion, and normalization
  $\int_0^\infty F(x)\,dx = 1$ of the bicomplex Mittag-Leffler density.
- Section 2.2 (Eq. 2.1): moment generating function
  $M_\xi(t) = (1 + a)(1 - t)^{\alpha - 1}(a + (1 - t)^\alpha)^{-1}$.
- Sections 2.3–2.6 (Eqs. 2.2–2.5): first four raw moments $\mu_1', \mu_2', \mu_3', \mu_4'$
  about the origin.
- Section 2.7: mean $\mu_1'$ and variance $\mu_2' - (\mu_1')^2$, together with specializations
  to hyperbolic (multiperplex) parameters $\alpha \in \mathbb{D}_2$ where $\|a\| < 1$.

## Main declarations

- `projℂ_ringInverse`, `isUnit_bcGamma_add_nat`: idempotent projection of `Ring.inverse` and
  invertibility of $\Gamma(\alpha k + m)$ for $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$.
- `integrableOn_bcMLDensityReal`, `hasSum_integral_bcMLDensityReal`,
  `integral_bcMLDensityReal`, `integral_bcMLDensityReal_of_mem_multiperplex`: PDF integrability
  and normalization $\int_0^\infty F(x)\,dx = 1$.
- `IsValidMGFParams`, `isValidMGFParams_iff`, `IsValidMGFParams.isUnit_add_bcCpow_one_sub`,
  `integrableOn_bcMGF_integrand`, `bcMGF_eq`, `bcMGFReal_eq`, `bcMGFReal_of_mem_multiperplex`:
  MGF convergence domain and closed-form formula (Eq. 2.1).
- `integrableOn_bcRawMoment_integrand`, `bcRawMoment_one_eq`, `bcRawMoment_two_eq`,
  `bcRawMoment_three_eq`, `bcRawMoment_four_eq`: raw moments 1–4 (Eqs. 2.2–2.5).
- `bcMean_eq`, `bcVariance_eq`, `bcMean_eq_of_mem_multiperplex`,
  `bcVariance_eq_of_mem_multiperplex`: mean and variance identities.

## Source correspondence

Compiled source `Sintu_1980_23123_12.tex` (`arXiv:2411.13589`,
lines 195–457):
- Section 2.1 (lines 196–224): `integral_bcMLDensityReal`, `hasSum_integral_bcMLDensityReal`.
- Section 2.2, Eq. (2.1) (lines 225–262): `bcMGF_eq`, `bcMGFReal_eq`.
- Section 2.3, Eq. (2.2) (lines 268–301): `bcRawMoment_one_eq`.
- Section 2.4, Eq. (2.3) (lines 307–341): `bcRawMoment_two_eq`.
- Section 2.5, Eq. (2.4) (lines 347–383): `bcRawMoment_three_eq`.
- Section 2.6, Eq. (2.5) (lines 389–422): `bcRawMoment_four_eq`.
- Section 2.7 (lines 428–452): `bcMean_eq`, `bcVariance_eq`.

## Formalization Notes

See `Papers/arxiv_2411_13589/Errata.lean` and `README.md#formalization-notes` for explicit
counterexamples demonstrating why the Stirling convergence condition `IsValidMLParams a α`
(in particular $1 + a \notin \mathbb{NC}$ and $\|a_k\|\,\mathrm{laplaceRadius}(\alpha_k) < 1$) and
the half-line domain $(0, \infty)$ are required.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2411_13589

/-! ### Helper Lemmas on Bicomplex Inverses and Gamma Values -/

/-- Canonical idempotent projection commutes with `Ring.inverse` on units of $\mathbb{T}$. -/
theorem projℂ_ringInverse {η : Bicomplex} (hη : IsUnit η) (k : Fin 2) :
    Multicomplex.projℂ 1 k (Ring.inverse η) = (Multicomplex.projℂ 1 k η)⁻¹ := by
  have hproj : ∀ i : Fin (2 ^ 1), Multicomplex.projℂ 1 i η ≠ 0 :=
    (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 η).mp hη
  rw [Multicomplex.ringInverse_eq_sum_canonIdem 1 hproj]
  change Multicomplex.projℂ 1 k
      (∑ i : Fin 2, (Multicomplex.projℂ 1 i η)⁻¹ • Multicomplex.canonIdem ℝ 1 i) = _
  rw [Fin.sum_univ_two]
  fin_cases k <;> simp

/-- For $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $m \ge 1$, $\Gamma(\alpha k + m)$ is
invertible in $\mathbb{T}$ for every $k \in \mathbb{N}$. -/
theorem isUnit_bcGamma_add_nat {α : Bicomplex} (hα : |imJ α| < rePart α) (k m : ℕ)
    (hm : 0 < m) : IsUnit (bcGamma (α * (k : ℕ) + (m : ℕ))) := by
  obtain ⟨hα0, hα1⟩ := (abs_imJ_lt_rePart_iff α).mp hα
  rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]
  intro i
  rw [projℂ_bcGamma]
  refine Complex.Gamma_ne_zero_of_re_pos ?_
  have hi : 0 < (Multicomplex.projℂ 1 i α).re := by
    fin_cases i
    · exact hα0
    · exact hα1
  simp only [map_add, map_mul, map_natCast, Complex.add_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  positivity

private lemma integrableOn_rpow_bcMLDensityReal {a α : Bicomplex}
    (h : IsValidMLParams a α) (r : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x ^ r : ℝ) • bcMLDensityReal a α x) (Set.Ioi 0) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  rw [IntegrableOn, Multicomplex.integrable_iff_forall_projℂ]
  intro k
  have hk_re : 0 < (Multicomplex.projℂ 1 k α).re := by fin_cases k <;> assumption
  have hk_a : ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) < 1 := by
    fin_cases k <;> assumption
  have hs1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have ha1' : ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) <
      (1 : ℂ).re ^ (Multicomplex.projℂ 1 k α).re := by simpa using hk_a
  have hint := (integrableOn_rpow_exp_neg_mul_mittagLefflerOne hk_re hs1 r ha1').const_mul
    (1 + Multicomplex.projℂ 1 k a)
  refine IntegrableOn.congr_fun hint (fun x _ ↦ ?_) measurableSet_Ioi
  rw [projℂ_real_smul, projℂ_bcMLDensityReal, Complex.ofReal_pow]
  simp only [neg_mul, one_mul]
  ring

private lemma projℂ_bcRawMoment_eq {a α : Bicomplex} (h : IsValidMLParams a α)
    (r : ℕ) (k : Fin 2) :
    Multicomplex.projℂ 1 k (bcRawMoment a α r) =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ r * ((1 + Multicomplex.projℂ 1 k a) * Complex.exp (-x) *
          Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α)
            (-Multicomplex.projℂ 1 k a * (x : ℂ) ^ Multicomplex.projℂ 1 k α)) := by
  rw [bcRawMoment_def, Multicomplex.projℂ_integral (integrableOn_rpow_bcMLDensityReal h r) k]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [projℂ_real_smul, projℂ_bcMLDensityReal, Complex.ofReal_pow]

/-! ### Section 2.1: Probability Density Function Normalization -/

/-- Half-line Bochner integrability of the bicomplex Mittag-Leffler density
$x \mapsto F(x) = (1 + a)\mathrm{e}^{-x}\mathbb{E}_\alpha(-a x^\alpha)$ on $(0, \infty)$. -/
theorem integrableOn_bcMLDensityReal {a α : Bicomplex} (h : IsValidMLParams a α) :
    IntegrableOn (bcMLDensityReal a α) (Set.Ioi 0) := by
  have h0 := integrableOn_rpow_bcMLDensityReal h 0
  refine IntegrableOn.congr_fun h0 (fun x _ ↦ ?_) measurableSet_Ioi
  simp

/-- Section 2.1 series representation via canonical idempotents $e_1 + e_2 = 1$:
$\sum_{k=0}^\infty (1 + a)(-a)^k (e_1 + e_2) = \int_0^\infty F(x)\,dx$. -/
theorem hasSum_integral_bcMLDensityReal {a α : Bicomplex} (h : IsValidMLParams a α) :
    HasSum (fun k : ℕ ↦ (1 + a) * (-a) ^ k * (e₁ + e₂))
      (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  have hq0 : ‖-Multicomplex.projℂ 1 0 a‖ < 1 :=
    norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα0 ha0
  have hq1 : ‖-Multicomplex.projℂ 1 1 a‖ < 1 :=
    norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα1 ha1
  have hs0 : HasSum
      (fun k : ℕ ↦ ((1 + Multicomplex.projℂ 1 0 a) * (-Multicomplex.projℂ 1 0 a) ^ k) • e₁)
      ((∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) • e₁) := by
    have hg := ((hasSum_geometric_of_norm_lt_one hq0).mul_left
      (1 + Multicomplex.projℂ 1 0 a)).smul_const e₁
    have heval : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) =
        (1 + Multicomplex.projℂ 1 0 a) * (1 - -Multicomplex.projℂ 1 0 a)⁻¹ := by
      have hi := integral_mlDensity_complex hα0 ha0
      have hne : 1 + Multicomplex.projℂ 1 0 a ≠ 0 := by
        intro hz
        have : ‖-Multicomplex.projℂ 1 0 a‖ = 1 := by
          rw [show -Multicomplex.projℂ 1 0 a = 1 by linear_combination -hz, norm_one]
        linarith
      have hcongr : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) =
          ∫ x in Set.Ioi (0 : ℝ),
            (1 + Multicomplex.projℂ 1 0 a) * Complex.exp (-x) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
                (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ projℂ_bcMLDensityReal 0 a α x
      rw [hcongr, hi, sub_neg_eq_add]
      field_simp [hne]
    rwa [heval]
  have hs1 : HasSum
      (fun k : ℕ ↦ ((1 + Multicomplex.projℂ 1 1 a) * (-Multicomplex.projℂ 1 1 a) ^ k) • e₂)
      ((∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) • e₂) := by
    have hg := ((hasSum_geometric_of_norm_lt_one hq1).mul_left
      (1 + Multicomplex.projℂ 1 1 a)).smul_const e₂
    have heval : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) =
        (1 + Multicomplex.projℂ 1 1 a) * (1 - -Multicomplex.projℂ 1 1 a)⁻¹ := by
      have hi := integral_mlDensity_complex hα1 ha1
      have hne : 1 + Multicomplex.projℂ 1 1 a ≠ 0 := by
        intro hz
        have : ‖-Multicomplex.projℂ 1 1 a‖ = 1 := by
          rw [show -Multicomplex.projℂ 1 1 a = 1 by linear_combination -hz, norm_one]
        linarith
      have hcongr : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) =
          ∫ x in Set.Ioi (0 : ℝ),
            (1 + Multicomplex.projℂ 1 1 a) * Complex.exp (-x) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
                (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ projℂ_bcMLDensityReal 1 a α x
      rw [hcongr, hi, sub_neg_eq_add]
      field_simp [hne]
    rwa [heval]
  have hsum := hs0.add hs1
  have hlim : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) • e₁ +
      (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) • e₂ =
      ∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x := by
    rw [Multicomplex.integral_eq_sum_canonIdem (integrableOn_bcMLDensityReal h)]
    have h2 : ∑ k : Fin 2,
        (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 k (bcMLDensityReal a α x)) •
          Multicomplex.canonIdem ℝ 1 k =
        (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) • e₁ +
          (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) • e₂ := by
      rw [Fin.sum_univ_two, e₁_def, e₂_def]
    exact h2.symm
  rw [hlim] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [bicomplex_eq_iff_projℂ]
  simp

/-- Section 2.1: Normalization of the bicomplex Mittag-Leffler probability density on $(0, \infty)$,
$\int_0^\infty F(x)\,dx = 1$. -/
theorem integral_bcMLDensityReal {a α : Bicomplex} (h : IsValidMLParams a α) :
    (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x) = 1 := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  rw [Multicomplex.integral_eq_sum_canonIdem (integrableOn_bcMLDensityReal h)]
  change ∑ k : Fin 2,
      (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 k (bcMLDensityReal a α x)) •
        Multicomplex.canonIdem ℝ 1 k = 1
  rw [Fin.sum_univ_two, ← e₁_def, ← e₂_def]
  have h0 : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) = 1 := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 0 (bcMLDensityReal a α x)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (1 + Multicomplex.projℂ 1 0 a) * Complex.exp (-x) *
            Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
              (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ projℂ_bcMLDensityReal 0 a α x
    rw [hcongr, integral_mlDensity_complex hα0 ha0]
  have h1 : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) = 1 := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), Multicomplex.projℂ 1 1 (bcMLDensityReal a α x)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (1 + Multicomplex.projℂ 1 1 a) * Complex.exp (-x) *
            Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
              (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ projℂ_bcMLDensityReal 1 a α x
    rw [hcongr, integral_mlDensity_complex hα1 ha1]
  rw [h0, h1, one_smul, one_smul, e₁_add_e₂]

/-- Section 2.1 specialization to hyperbolic (multiperplex) order $\alpha \in \mathbb{D}_2$ with
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $\|a\| < 1$: $\int_0^\infty F(x)\,dx = 1$. -/
theorem integral_bcMLDensityReal_of_mem_multiperplex {a α : Bicomplex}
    (hα : α ∈ Multicomplex.multiperplex ℝ 2) (hα_re : |imJ α| < rePart α)
    (ha : ‖a‖ < 1) :
    (∫ x in Set.Ioi (0 : ℝ), bcMLDensityReal a α x) = 1 :=
  integral_bcMLDensityReal ((isValidMLParams_of_mem_multiperplex a hα).mpr ⟨hα_re, ha⟩)

/-! ### Section 2.2: Moment Generating Function (Eq. 2.1) -/

/-- Convergence parameter domain for the bicomplex Mittag-Leffler moment generating function
$M_\xi(t) = \int_0^\infty \mathrm{e}^{xt} F(x)\,dx$:
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$, $\mathrm{Re}(1 - t_k) > 0$, and
$\|a_k\|\,\mathrm{laplaceRadius}(\alpha_k) < \mathrm{Re}(1 - t_k)^{\mathrm{Re}(\alpha_k)}$
for $k = 0, 1$. -/
def IsValidMGFParams (a α t : Bicomplex) : Prop :=
  |imJ α| < rePart α ∧
    ∀ k : Fin 2,
      0 < (1 - Multicomplex.projℂ 1 k t).re ∧
        ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) <
          (1 - Multicomplex.projℂ 1 k t).re ^ (Multicomplex.projℂ 1 k α).re

theorem isValidMGFParams_def (a α t : Bicomplex) :
    IsValidMGFParams a α t ↔
      |imJ α| < rePart α ∧
        ∀ k : Fin 2,
          0 < (1 - Multicomplex.projℂ 1 k t).re ∧
            ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) <
              (1 - Multicomplex.projℂ 1 k t).re ^ (Multicomplex.projℂ 1 k α).re := by
  dsimp [IsValidMGFParams]
  exact Iff.rfl

/-- Componentwise characterization of `IsValidMGFParams a α t`. -/
@[simp]
theorem isValidMGFParams_iff (a α t : Bicomplex) :
    IsValidMGFParams a α t ↔
      (0 < (Multicomplex.projℂ 1 0 α).re ∧ 0 < (Multicomplex.projℂ 1 1 α).re) ∧
        (0 < (1 - Multicomplex.projℂ 1 0 t).re ∧
          ‖Multicomplex.projℂ 1 0 a‖ * laplaceRadius (Multicomplex.projℂ 1 0 α) <
            (1 - Multicomplex.projℂ 1 0 t).re ^ (Multicomplex.projℂ 1 0 α).re) ∧
        (0 < (1 - Multicomplex.projℂ 1 1 t).re ∧
          ‖Multicomplex.projℂ 1 1 a‖ * laplaceRadius (Multicomplex.projℂ 1 1 α) <
            (1 - Multicomplex.projℂ 1 1 t).re ^ (Multicomplex.projℂ 1 1 α).re) := by
  rw [isValidMGFParams_def, abs_imJ_lt_rePart_iff, Fin.forall_fin_two]

/-- Under `IsValidMGFParams a α t`, the denominator $a + (1 - t)^\alpha$ is a unit in
$\mathbb{T}$. -/
theorem IsValidMGFParams.isUnit_add_bcCpow_one_sub {a α t : Bicomplex}
    (h : IsValidMGFParams a α t) :
    IsUnit (a + bcCpow (1 - t) α) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨ht0, ha0⟩, ⟨ht1, ha1⟩⟩ := (isValidMGFParams_iff a α t).mp h
  rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]
  intro k
  have hk_α : 0 < (Multicomplex.projℂ 1 k α).re := by fin_cases k <;> assumption
  have hk_t : 0 < (1 - Multicomplex.projℂ 1 k t).re := by fin_cases k <;> assumption
  have hk_a : ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) <
      (1 - Multicomplex.projℂ 1 k t).re ^ (Multicomplex.projℂ 1 k α).re := by
    fin_cases k <;> assumption
  rw [map_add, projℂ_bcCpow, map_sub, map_one, add_comm]
  exact cpow_add_ne_zero_of_mul_laplaceRadius_lt hk_α hk_t hk_a

/-- Half-line Bochner integrability of the MGF integrand $x \mapsto \mathrm{e}^{xt} F(x)$
on $(0, \infty)$. -/
theorem integrableOn_bcMGF_integrand {a α t : Bicomplex} (h : IsValidMGFParams a α t) :
    IntegrableOn (fun x : ℝ ↦ bcExp (algebraMap ℝ Bicomplex x * t) * bcMLDensityReal a α x)
      (Set.Ioi 0) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨ht0, ha0⟩, ⟨ht1, ha1⟩⟩ := (isValidMGFParams_iff a α t).mp h
  rw [IntegrableOn, Multicomplex.integrable_iff_forall_projℂ]
  intro k
  have hk_α : 0 < (Multicomplex.projℂ 1 k α).re := by fin_cases k <;> assumption
  have hk_t : 0 < (1 - Multicomplex.projℂ 1 k t).re := by fin_cases k <;> assumption
  have hk_a : ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) <
      (1 - Multicomplex.projℂ 1 k t).re ^ (Multicomplex.projℂ 1 k α).re := by
    fin_cases k <;> assumption
  have hint := (integrableOn_rpow_exp_neg_mul_mittagLefflerOne hk_α hk_t 0 hk_a).const_mul
    (1 + Multicomplex.projℂ 1 k a)
  refine IntegrableOn.congr_fun hint (fun x _ ↦ ?_) measurableSet_Ioi
  rw [map_mul, projℂ_bcExp, map_mul, projℂ_algebraMap, projℂ_bcMLDensityReal, pow_zero, one_mul]
  calc
    (1 + Multicomplex.projℂ 1 k a) *
        (Complex.exp (-(1 - Multicomplex.projℂ 1 k t) * ↑x) *
          Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α)
            (-Multicomplex.projℂ 1 k a * (x : ℂ) ^ Multicomplex.projℂ 1 k α))
        = (1 + Multicomplex.projℂ 1 k a) *
            ((Complex.exp (↑x * Multicomplex.projℂ 1 k t) * Complex.exp (-↑x)) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α)
                (-Multicomplex.projℂ 1 k a * (x : ℂ) ^ Multicomplex.projℂ 1 k α)) := by
          rw [← Complex.exp_add]
          congr 3
          ring
    _ = Complex.exp (↑x * Multicomplex.projℂ 1 k t) *
          ((1 + Multicomplex.projℂ 1 k a) * Complex.exp (-↑x) *
            Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α)
              (-Multicomplex.projℂ 1 k a * (x : ℂ) ^ Multicomplex.projℂ 1 k α)) := by
          ring

/-- Section 2.2 (Eq. 2.1): closed-form moment generating function of the bicomplex
Mittag-Leffler distribution,
$M_\xi(t) = (1 + a)(1 - t)^{\alpha - 1}(a + (1 - t)^\alpha)^{-1}$. -/
theorem bcMGF_eq {a α t : Bicomplex} (h : IsValidMGFParams a α t) :
    bcMGF a α t =
      (1 + a) * bcCpow (1 - t) (α - 1) * Ring.inverse (a + bcCpow (1 - t) α) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨ht0, ha0⟩, ⟨ht1, ha1⟩⟩ := (isValidMGFParams_iff a α t).mp h
  have hunit := h.isUnit_add_bcCpow_one_sub
  rw [bicomplex_eq_iff_projℂ]
  constructor
  · rw [bcMGF_def, Multicomplex.projℂ_integral (integrableOn_bcMGF_integrand h) 0,
      map_mul, map_mul, map_add, map_one, projℂ_bcCpow, projℂ_ringInverse hunit 0,
      map_add, projℂ_bcCpow, map_sub, map_one, map_sub, map_one]
    have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        Multicomplex.projℂ 1 0
          (bcExp (algebraMap ℝ Bicomplex x * t) * bcMLDensityReal a α x)) =
        (1 + Multicomplex.projℂ 1 0 a) *
          ∫ x in Set.Ioi (0 : ℝ),
            Complex.exp (-(1 - Multicomplex.projℂ 1 0 t) * x) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
                (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [map_mul, projℂ_bcExp, map_mul, projℂ_algebraMap, projℂ_bcMLDensityReal]
      calc
        Complex.exp (↑x * Multicomplex.projℂ 1 0 t) *
            ((1 + Multicomplex.projℂ 1 0 a) * Complex.exp (-↑x) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
                (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α))
            = (1 + Multicomplex.projℂ 1 0 a) *
                ((Complex.exp (↑x * Multicomplex.projℂ 1 0 t) * Complex.exp (-↑x)) *
                  Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
                    (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α)) := by
              ring
        _ = (1 + Multicomplex.projℂ 1 0 a) *
              (Complex.exp (-(1 - Multicomplex.projℂ 1 0 t) * ↑x) *
                Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
                  (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α)) := by
              rw [← Complex.exp_add]
              congr 3
              ring
    rw [hcongr, integral_exp_neg_mul_mittagLefflerOne_complex hα0 ht0 ha0, div_eq_mul_inv,
      ← mul_assoc, add_comm ((1 - Multicomplex.projℂ 1 0 t) ^ Multicomplex.projℂ 1 0 α)]
  · rw [bcMGF_def, Multicomplex.projℂ_integral (integrableOn_bcMGF_integrand h) 1,
      map_mul, map_mul, map_add, map_one, projℂ_bcCpow, projℂ_ringInverse hunit 1,
      map_add, projℂ_bcCpow, map_sub, map_one, map_sub, map_one]
    have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        Multicomplex.projℂ 1 1
          (bcExp (algebraMap ℝ Bicomplex x * t) * bcMLDensityReal a α x)) =
        (1 + Multicomplex.projℂ 1 1 a) *
          ∫ x in Set.Ioi (0 : ℝ),
            Complex.exp (-(1 - Multicomplex.projℂ 1 1 t) * x) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
                (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [map_mul, projℂ_bcExp, map_mul, projℂ_algebraMap, projℂ_bcMLDensityReal]
      calc
        Complex.exp (↑x * Multicomplex.projℂ 1 1 t) *
            ((1 + Multicomplex.projℂ 1 1 a) * Complex.exp (-↑x) *
              Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
                (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α))
            = (1 + Multicomplex.projℂ 1 1 a) *
                ((Complex.exp (↑x * Multicomplex.projℂ 1 1 t) * Complex.exp (-↑x)) *
                  Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
                    (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α)) := by
              ring
        _ = (1 + Multicomplex.projℂ 1 1 a) *
              (Complex.exp (-(1 - Multicomplex.projℂ 1 1 t) * ↑x) *
                Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
                  (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α)) := by
              rw [← Complex.exp_add]
              congr 3
              ring
    rw [hcongr, integral_exp_neg_mul_mittagLefflerOne_complex hα1 ht1 ha1, div_eq_mul_inv,
      ← mul_assoc, add_comm ((1 - Multicomplex.projℂ 1 1 t) ^ Multicomplex.projℂ 1 1 α)]

/-- Section 2.2 (Eq. 2.1) for a real argument $t < 1$:
$M_\xi(t) = (1 + a)(1 - t)^{\alpha - 1}(a + (1 - t)^\alpha)^{-1}$. -/
theorem bcMGFReal_eq {a α : Bicomplex} {t : ℝ} (ht : t < 1)
    (hα : |imJ α| < rePart α)
    (ha : ∀ k : Fin 2,
      ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) <
        (1 - t) ^ (Multicomplex.projℂ 1 k α).re) :
    bcMGFReal a α t =
      (1 + a) * bcRpow (1 - t) (α - 1) * Ring.inverse (a + bcRpow (1 - t) α) := by
  have hvalid : IsValidMGFParams a α (algebraMap ℝ Bicomplex t) := by
    rw [isValidMGFParams_def]
    refine ⟨hα, fun k ↦ ?_⟩
    rw [projℂ_algebraMap, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re]
    exact ⟨sub_pos.mpr ht, ha k⟩
  rw [bcMGFReal_def, bcMGF_eq hvalid, ← map_one (algebraMap ℝ Bicomplex), ← map_sub,
    bcCpow_algebraMap, bcCpow_algebraMap]

/-- Section 2.2 specialization to hyperbolic order $\alpha \in \mathbb{D}_2$ and real $t < 1$. -/
theorem bcMGFReal_of_mem_multiperplex {a α : Bicomplex} {t : ℝ} (ht : t < 1)
    (hα : α ∈ Multicomplex.multiperplex ℝ 2) (hα_re : |imJ α| < rePart α)
    (ha : ∀ k : Fin 2, ‖a‖ < (1 - t) ^ (Multicomplex.projℂ 1 k α).re) :
    bcMGFReal a α t =
      (1 + a) * bcRpow (1 - t) (α - 1) * Ring.inverse (a + bcRpow (1 - t) α) := by
  have him : ∀ k : Fin 2, (Multicomplex.projℂ 1 k α).im = 0 :=
    (Multicomplex.mem_multiperplex_real_iff 1 α).mp hα
  obtain ⟨hα0, hα1⟩ := (abs_imJ_lt_rePart_iff α).mp hα_re
  refine bcMGFReal_eq ht hα_re fun k ↦ ?_
  have hk_re : 0 < (Multicomplex.projℂ 1 k α).re := by fin_cases k <;> assumption
  have hcoe : Multicomplex.projℂ 1 k α = ((Multicomplex.projℂ 1 k α).re : ℂ) :=
    Complex.ext rfl (him k)
  rw [hcoe, laplaceRadius_ofReal hk_re, mul_one]
  exact lt_of_le_of_lt (Multicomplex.norm_projℂ_le_norm 1 k a) (ha k)

/-! ### Sections 2.3–2.6: First Four Raw Moments About the Origin (Eqs. 2.2–2.5) -/

/-- Half-line Bochner integrability of $x \mapsto x^r F(x)$ on $(0, \infty)$ for every
$r \in \mathbb{N}$ under `IsValidMLParams a α`. -/
theorem integrableOn_bcRawMoment_integrand {a α : Bicomplex} (h : IsValidMLParams a α)
    (r : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x ^ r : ℝ) • bcMLDensityReal a α x) (Set.Ioi 0) :=
  integrableOn_rpow_bcMLDensityReal h r

/-- Section 2.3 (Eq. 2.2): First moment about the origin,
$\mu_1' = 1 - a \alpha (a + 1)^{-1}$. -/
theorem bcRawMoment_one_eq {a α : Bicomplex} (h : IsValidMLParams a α) :
    bcRawMoment a α 1 = 1 - a * α * Ring.inverse (a + 1) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  have hunit : IsUnit (a + 1) := by simpa [add_comm] using h.isUnit_one_add
  rw [bicomplex_eq_iff_projℂ]
  constructor
  · rw [projℂ_bcRawMoment_eq h 1 0, map_sub, map_one, map_mul, map_mul,
      projℂ_ringInverse hunit 0, map_add, map_one, ← div_eq_mul_inv]
    have hpow : (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (1 : ℕ) * ((1 + Multicomplex.projℂ 1 0 a) * Complex.exp (-x) *
          Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
            (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α))) =
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * ((1 + Multicomplex.projℂ 1 0 a) * Complex.exp (-x) *
            Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α)
              (-Multicomplex.projℂ 1 0 a * (x : ℂ) ^ Multicomplex.projℂ 1 0 α)) := by
      simp
    rw [hpow, integral_rawMoment_one_complex hα0 ha0]
  · rw [projℂ_bcRawMoment_eq h 1 1, map_sub, map_one, map_mul, map_mul,
      projℂ_ringInverse hunit 1, map_add, map_one, ← div_eq_mul_inv]
    have hpow : (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (1 : ℕ) * ((1 + Multicomplex.projℂ 1 1 a) * Complex.exp (-x) *
          Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
            (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α))) =
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) * ((1 + Multicomplex.projℂ 1 1 a) * Complex.exp (-x) *
            Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
              (-Multicomplex.projℂ 1 1 a * (x : ℂ) ^ Multicomplex.projℂ 1 1 α)) := by
      simp
    rw [hpow, integral_rawMoment_one_complex hα1 ha1]

/-- Section 2.4 (Eq. 2.3): Second moment about the origin,
$\mu_2' = 2 - 3 a \alpha (1 + a)^{-1} + a (a - 1) \alpha^2 ((1 + a)^2)^{-1}$. -/
theorem bcRawMoment_two_eq {a α : Bicomplex} (h : IsValidMLParams a α) :
    bcRawMoment a α 2 =
      2 - 3 * a * α * Ring.inverse (1 + a) +
        a * (a - 1) * α ^ 2 * Ring.inverse ((1 + a) ^ 2) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  have hunit1 : IsUnit (1 + a) := h.isUnit_one_add
  have hunit2 : IsUnit ((1 + a) ^ 2) := hunit1.pow 2
  rw [bicomplex_eq_iff_projℂ]
  constructor
  · rw [projℂ_bcRawMoment_eq h 2 0, integral_rawMoment_two_complex hα0 ha0]
    simp [map_ofNat, projℂ_ringInverse hunit1 0,
      projℂ_ringInverse hunit2 0, div_eq_mul_inv]
  · rw [projℂ_bcRawMoment_eq h 2 1, integral_rawMoment_two_complex hα1 ha1]
    simp [map_ofNat, projℂ_ringInverse hunit1 1,
      projℂ_ringInverse hunit2 1, div_eq_mul_inv]

/-- Section 2.5 (Eq. 2.4): Third moment about the origin,
$\mu_3' = 6 - 11 a \alpha (1 + a)^{-1} + 6 a (a - 1) \alpha^2 ((1 + a)^2)^{-1} -
a (a^2 - 4 a + 1) \alpha^3 ((1 + a)^3)^{-1}$. -/
theorem bcRawMoment_three_eq {a α : Bicomplex} (h : IsValidMLParams a α) :
    bcRawMoment a α 3 =
      6 - 11 * a * α * Ring.inverse (1 + a) +
        6 * a * (a - 1) * α ^ 2 * Ring.inverse ((1 + a) ^ 2) -
        a * (a ^ 2 - 4 * a + 1) * α ^ 3 * Ring.inverse ((1 + a) ^ 3) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  have hunit1 : IsUnit (1 + a) := h.isUnit_one_add
  have hunit2 : IsUnit ((1 + a) ^ 2) := hunit1.pow 2
  have hunit3 : IsUnit ((1 + a) ^ 3) := hunit1.pow 3
  rw [bicomplex_eq_iff_projℂ]
  constructor
  · rw [projℂ_bcRawMoment_eq h 3 0, integral_rawMoment_three_complex hα0 ha0]
    simp [map_ofNat, projℂ_ringInverse hunit1 0,
      projℂ_ringInverse hunit2 0, projℂ_ringInverse hunit3 0, div_eq_mul_inv]
  · rw [projℂ_bcRawMoment_eq h 3 1, integral_rawMoment_three_complex hα1 ha1]
    simp [map_ofNat, projℂ_ringInverse hunit1 1,
      projℂ_ringInverse hunit2 1, projℂ_ringInverse hunit3 1, div_eq_mul_inv]

/-- Section 2.6 (Eq. 2.5): Fourth moment about the origin,
$\mu_4' = 24 - 50 a \alpha (1 + a)^{-1} + 35 a (a - 1) \alpha^2 ((1 + a)^2)^{-1} -
10 a (a^2 - 4 a + 1) \alpha^3 ((1 + a)^3)^{-1} +
a (a^3 - 11 a^2 + 11 a - 1) \alpha^4 ((1 + a)^4)^{-1}$. -/
theorem bcRawMoment_four_eq {a α : Bicomplex} (h : IsValidMLParams a α) :
    bcRawMoment a α 4 =
      24 - 50 * a * α * Ring.inverse (1 + a) +
        35 * a * (a - 1) * α ^ 2 * Ring.inverse ((1 + a) ^ 2) -
        10 * a * (a ^ 2 - 4 * a + 1) * α ^ 3 * Ring.inverse ((1 + a) ^ 3) +
        a * (a ^ 3 - 11 * a ^ 2 + 11 * a - 1) * α ^ 4 * Ring.inverse ((1 + a) ^ 4) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  have hunit1 : IsUnit (1 + a) := h.isUnit_one_add
  have hunit2 : IsUnit ((1 + a) ^ 2) := hunit1.pow 2
  have hunit3 : IsUnit ((1 + a) ^ 3) := hunit1.pow 3
  have hunit4 : IsUnit ((1 + a) ^ 4) := hunit1.pow 4
  rw [bicomplex_eq_iff_projℂ]
  constructor
  · rw [projℂ_bcRawMoment_eq h 4 0, integral_rawMoment_four_complex hα0 ha0]
    simp [map_ofNat, projℂ_ringInverse hunit1 0,
      projℂ_ringInverse hunit2 0, projℂ_ringInverse hunit3 0,
      projℂ_ringInverse hunit4 0, div_eq_mul_inv]
  · rw [projℂ_bcRawMoment_eq h 4 1, integral_rawMoment_four_complex hα1 ha1]
    simp [map_ofNat, projℂ_ringInverse hunit1 1,
      projℂ_ringInverse hunit2 1, projℂ_ringInverse hunit3 1,
      projℂ_ringInverse hunit4 1, div_eq_mul_inv]

/-! ### Section 2.7: Mean and Variance -/

/-- Section 2.7: Mean of the bicomplex Mittag-Leffler distribution,
$\mathrm{Mean} = 1 - a \alpha (a + 1)^{-1}$. -/
theorem bcMean_eq {a α : Bicomplex} (h : IsValidMLParams a α) :
    bcMean a α = 1 - a * α * Ring.inverse (a + 1) := by
  rw [bcMean_def, bcRawMoment_one_eq h]

/-- Section 2.7: Variance of the bicomplex Mittag-Leffler distribution,
$\mathrm{Variance} = 1 - a \alpha (a + 1)^{-1} - a \alpha^2 ((a + 1)^2)^{-1}$. -/
theorem bcVariance_eq {a α : Bicomplex} (h : IsValidMLParams a α) :
    bcVariance a α =
      1 - a * α * Ring.inverse (a + 1) - a * α ^ 2 * Ring.inverse ((a + 1) ^ 2) := by
  have hunit1 : IsUnit (a + 1) := by simpa [add_comm] using h.isUnit_one_add
  have hunit2 : IsUnit ((a + 1) ^ 2) := hunit1.pow 2
  have hunit1' : IsUnit (1 + a) := h.isUnit_one_add
  have hunit2' : IsUnit ((1 + a) ^ 2) := hunit1'.pow 2
  rw [bcVariance_def, bcRawMoment_two_eq h, bcMean_eq h, bicomplex_eq_iff_projℂ]
  constructor
  · have ha : 1 + Multicomplex.projℂ 1 0 a ≠ 0 := by
      have := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 _).mp h.isUnit_one_add 0
      simpa using this
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      projℂ_ringInverse hunit1 0, projℂ_ringInverse hunit2 0,
      projℂ_ringInverse hunit1' 0, projℂ_ringInverse hunit2' 0, ← div_eq_mul_inv]
    exact variance_algebra_complex ha
  · have ha : 1 + Multicomplex.projℂ 1 1 a ≠ 0 := by
      have := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 _).mp h.isUnit_one_add 1
      simpa using this
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      projℂ_ringInverse hunit1 1, projℂ_ringInverse hunit2 1,
      projℂ_ringInverse hunit1' 1, projℂ_ringInverse hunit2' 1, ← div_eq_mul_inv]
    exact variance_algebra_complex ha

/-- Section 2.7 specialization of the mean to hyperbolic order $\alpha \in \mathbb{D}_2$ with
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $\|a\| < 1$. -/
theorem bcMean_eq_of_mem_multiperplex {a α : Bicomplex}
    (hα : α ∈ Multicomplex.multiperplex ℝ 2) (hα_re : |imJ α| < rePart α)
    (ha : ‖a‖ < 1) :
    bcMean a α = 1 - a * α * Ring.inverse (a + 1) :=
  bcMean_eq ((isValidMLParams_of_mem_multiperplex a hα).mpr ⟨hα_re, ha⟩)

/-- Section 2.7 specialization of the variance to hyperbolic order $\alpha \in \mathbb{D}_2$ with
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $\|a\| < 1$. -/
theorem bcVariance_eq_of_mem_multiperplex {a α : Bicomplex}
    (hα : α ∈ Multicomplex.multiperplex ℝ 2) (hα_re : |imJ α| < rePart α)
    (ha : ‖a‖ < 1) :
    bcVariance a α =
      1 - a * α * Ring.inverse (a + 1) - a * α ^ 2 * Ring.inverse ((a + 1) ^ 2) :=
  bcVariance_eq ((isValidMLParams_of_mem_multiperplex a hα).mpr ⟨hα_re, ha⟩)

end Papers.arxiv_2411_13589
