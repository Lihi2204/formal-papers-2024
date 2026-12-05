module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphericalCoordinates
public import Papers.arxiv_2404_03917.Defs

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Parameters, Spherical Weight Integral, and Optimal Method ($2 < p \le \infty$)

Core definitions, exponent/Beta identities, radial Beta-integral evaluations, spherical-coordinate
measure estimates, and strict positivity of the spherical weight integral $I$ from Section 3 of
K. Yu. Osipenko, *Recovery of differential operators from a noisy Fourier transform*
(`arXiv:2404.03917`, Theorem 1, lines 146–185), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponents, constants, spherical weight integral, and optimal method**:
   `invP`, `gammaHomog`, `qStarHomog`, `cpConst`, `sphericalWeightIntegrand`,
   `sphericalWeightIntegral`, `betaHomog`, and `optimalMethodHomog`, together with their
   definitional unfolding lemmas (`*_def`), `optimalMethodHomog_eq_of_memLp`, and
   `optimalMethodHomog_eq_zero_of_not_memLp`.
2. **Exponent, Beta, and radial-spherical helper theorems**:
   `invP_nonneg`, `invP_lt_half`, `half_sub_invP_pos`, `qStarHomog_pos`, `nu_sub_eta_ne_zero`,
   `qStar_mul_gamma_mul_half_sub_invP`, `dim_add_qStar_gamma_eta`, `beta_shift_identity`,
   `cpConst_pos`, `lintegral_rpow_mul_one_sub_rpow_posPart_ne_zero`,
   `lintegral_rpow_mul_indicator_lt_one_ne_zero`, `ae_sphericalJacobian_pos`, and
   `ae_sphericalDir_ne_zero`.
3. **Positivity of the spherical weight integral**:
   `ae_sphericalWeightIntegrand_nonneg` and `sphericalWeightIntegral_pos`.

## Main declarations

- `Papers.arxiv_2404_03917.invP`,
  `Papers.arxiv_2404_03917.invP_def`,
  `Papers.arxiv_2404_03917.invP_top`,
  `Papers.arxiv_2404_03917.invP_ofReal`,
  `Papers.arxiv_2404_03917.gammaHomog`,
  `Papers.arxiv_2404_03917.gammaHomog_def`,
  `Papers.arxiv_2404_03917.qStarHomog`,
  `Papers.arxiv_2404_03917.qStarHomog_def`,
  `Papers.arxiv_2404_03917.cpConst`,
  `Papers.arxiv_2404_03917.cpConst_def`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegrand`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegrand_def`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegral`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegral_def`,
  `Papers.arxiv_2404_03917.betaHomog`,
  `Papers.arxiv_2404_03917.betaHomog_def`,
  `Papers.arxiv_2404_03917.optimalMethodHomog`,
  `Papers.arxiv_2404_03917.optimalMethodHomog_eq_of_memLp`,
  `Papers.arxiv_2404_03917.optimalMethodHomog_eq_zero_of_not_memLp`,
  `Papers.arxiv_2404_03917.fact_one_le_of_two_lt`,
  `Papers.arxiv_2404_03917.ae_sphericalWeightIntegrand_nonneg`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegral_pos`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 3, lines 146–185):
  `invP`, `gammaHomog`, `qStarHomog`, `cpConst`, `sphericalWeightIntegrand`,
  `sphericalWeightIntegral`, `betaHomog`, `optimalMethodHomog`, `sphericalWeightIntegral_pos`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace Papers.arxiv_2404_03917

/-! ### Exponents, Constants, Spherical Weight Integral, and Optimal Method -/

section Definitions

/-- Reciprocal exponent $1/p \in [0, 1)$, interpreted as $0$ when $p = \infty$. -/
@[expose] noncomputable def invP (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else 1 / p.toReal

/-- Definitional unfolding of `invP`. -/
theorem invP_def (p : ℝ≥0∞) : invP p = if p = ⊤ then 0 else 1 / p.toReal :=
  rfl

@[simp]
theorem invP_top : invP ⊤ = 0 := by
  simp [invP_def]

@[simp]
theorem invP_ofReal {r : ℝ} (hr : 0 ≤ r) : invP (ENNReal.ofReal r) = 1 / r := by
  simp [invP_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- Optimal recovery exponent
$\gamma = (\nu - \eta) / (\nu + d(1/2 - 1/p))$. -/
@[expose] noncomputable def gammaHomog (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ) : ℝ :=
  (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP p))

/-- Definitional unfolding of `gammaHomog`. -/
theorem gammaHomog_def (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ) :
    gammaHomog d p ν η = (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP p)) :=
  rfl

/-- Conjugate spherical exponent
$q^* = 1 / (\gamma (1/2 - 1/p))$. -/
@[expose] noncomputable def qStarHomog (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ) : ℝ :=
  1 / (gammaHomog d p ν η * (1 / 2 - invP p))

/-- Definitional unfolding of `qStarHomog`. -/
theorem qStarHomog_def (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ) :
    qStarHomog d p ν η = 1 / (gammaHomog d p ν η * (1 / 2 - invP p)) :=
  rfl

/-- Sharp radial-Beta prefactor
$C_p(\nu, \eta) = \gamma^{-\gamma/p} (1 - \gamma)^{-(1 - \gamma)/2}
\bigl(B(q^*\gamma/p + 1, q^*(1 - \gamma)/2) / (2|\nu - \eta|)\bigr)^{1/q^*}$. -/
@[expose] noncomputable def cpConst (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ) : ℝ :=
  let γ := gammaHomog d p ν η
  let qs := qStarHomog d p ν η
  γ ^ (-γ * invP p) * (1 - γ) ^ (-(1 - γ) / 2) *
    (ProbabilityTheory.beta (qs * γ * invP p + 1) (qs * (1 - γ) / 2) / (2 * |ν - η|)) ^ (1 / qs)

/-- Definitional unfolding of `cpConst`. -/
theorem cpConst_def (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ) :
    cpConst d p ν η =
      let γ := gammaHomog d p ν η
      let qs := qStarHomog d p ν η
      γ ^ (-γ * invP p) * (1 - γ) ^ (-(1 - γ) / 2) *
        (ProbabilityTheory.beta (qs * γ * invP p + 1) (qs * (1 - γ) / 2) /
          (2 * |ν - η|)) ^ (1 / qs) :=
  rfl

/-- Angular integrand
$(\widetilde{\psi}(\omega)^{q^*} / \widetilde{\varphi}(\omega)^{q^*(1 - \gamma)}) J(\omega)$
on $\Pi^{d-1}$. -/
@[expose] noncomputable def sphericalWeightIntegrand (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ω : Fin (d - 1) → ℝ) : ℝ :=
  (‖ψ (MeasureTheory.sphericalDir d ω)‖ ^ qStarHomog d p ν η /
    ‖φ (MeasureTheory.sphericalDir d ω)‖ ^
      (qStarHomog d p ν η * (1 - gammaHomog d p ν η))) *
    MeasureTheory.sphericalJacobian d ω

/-- Definitional unfolding of `sphericalWeightIntegrand`. -/
theorem sphericalWeightIntegrand_def (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ω : Fin (d - 1) → ℝ) :
    sphericalWeightIntegrand d p ν η φ ψ ω =
      (‖ψ (MeasureTheory.sphericalDir d ω)‖ ^ qStarHomog d p ν η /
        ‖φ (MeasureTheory.sphericalDir d ω)‖ ^
          (qStarHomog d p ν η * (1 - gammaHomog d p ν η))) *
        MeasureTheory.sphericalJacobian d ω :=
  rfl

/-- Angular weight integral
$I = \int_{\Pi^{d-1}} (\widetilde{\psi}(\omega)^{q^*} /
\widetilde{\varphi}(\omega)^{q^*(1 - \gamma)}) J(\omega)\,d\omega$. -/
@[expose] noncomputable def sphericalWeightIntegral (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∫ ω in MeasureTheory.sphericalBox d, sphericalWeightIntegrand d p ν η φ ψ ω

/-- Definitional unfolding of `sphericalWeightIntegral`. -/
theorem sphericalWeightIntegral_def (d : ℕ) (p : ℝ≥0∞) (ν η : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    sphericalWeightIntegral d p ν η φ ψ =
      ∫ ω in MeasureTheory.sphericalBox d, sphericalWeightIntegrand d p ν η φ ψ ω :=
  rfl

/-- Threshold parameter
$\beta = \frac{1 - \gamma}{(2\pi)^{d\gamma}} C_p^2(\nu, \eta) (\delta I^{1/2 - 1/p})^{2\gamma}$. -/
@[expose] noncomputable def betaHomog (d : ℕ) (p : ℝ≥0∞) (ν η δ Ival : ℝ) : ℝ :=
  let γ := gammaHomog d p ν η
  (1 - γ) / (2 * Real.pi) ^ ((d : ℝ) * γ) * (cpConst d p ν η) ^ 2 *
    (δ * Ival ^ (1 / 2 - invP p)) ^ (2 * γ)

/-- Definitional unfolding of `betaHomog`. -/
theorem betaHomog_def (d : ℕ) (p : ℝ≥0∞) (ν η δ Ival : ℝ) :
    betaHomog d p ν η δ Ival =
      let γ := gammaHomog d p ν η
      (1 - γ) / (2 * Real.pi) ^ ((d : ℝ) * γ) * (cpConst d p ν η) ^ 2 *
        (δ * Ival ^ (1 / 2 - invP p)) ^ (2 * γ) :=
  rfl

/-- Optimal recovery method
$\widehat{m}(y) = F^{-1}\bigl((1 - \beta |\varphi|^2 / |\psi|^2)_+ \psi y\bigr)$ on
$L^p(\mathbb{R}^d)$, extended by `0` when the product does not lie in $L^2(\mathbb{R}^d)$. -/
noncomputable def optimalMethodHomog (d : ℕ) (p : ℝ≥0∞)
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) (β : ℝ)
    (y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : MemLp (fun t ↦
      ((max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) : ℝ) : ℂ) * ψ t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    nonUnitaryFourierInvL2 d (h.toLp _)
  else 0

/-- Unfolding `optimalMethodHomog` when the truncated multiplier product lies in $L^2$. -/
theorem optimalMethodHomog_eq_of_memLp {d : ℕ} {p : ℝ≥0∞}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ} {β : ℝ}
    {y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : MemLp (fun t ↦
      ((max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) : ℝ) : ℂ) * ψ t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    optimalMethodHomog d p φ ψ β y = nonUnitaryFourierInvL2 d (h.toLp _) := by
  classical simp [optimalMethodHomog, h]

/-- Evaluation of `optimalMethodHomog` when the truncated multiplier product is not in $L^2$. -/
theorem optimalMethodHomog_eq_zero_of_not_memLp {d : ℕ} {p : ℝ≥0∞}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ} {β : ℝ}
    {y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : ¬ MemLp (fun t ↦
      ((max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) : ℝ) : ℂ) * ψ t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    optimalMethodHomog d p φ ψ β y = 0 := by
  classical simp [optimalMethodHomog, h]

/-- Helper constructing `Fact (1 ≤ p)` from `2 < p`. -/
theorem fact_one_le_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) : Fact (1 ≤ p) :=
  ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le⟩

end Definitions

/-! ### Exponent, Beta, Radial, and Spherical Theorems and Helpers -/

section Helpers

/-- Nonnegativity of the reciprocal exponent `invP p`. -/
theorem invP_nonneg (p : ℝ≥0∞) : 0 ≤ invP p := by
  rw [invP_def]
  split_ifs
  · exact le_rfl
  · exact one_div_nonneg.mpr ENNReal.toReal_nonneg

/-- Strict upper bound `invP p < 1 / 2` for `2 < p`. -/
theorem invP_lt_half {p : ℝ≥0∞} (hp : 2 < p) : invP p < 1 / 2 := by
  rw [invP_def]
  split_ifs with htop
  · norm_num
  · have hp2 : (2 : ℝ) < p.toReal := by
      have h := ENNReal.toReal_strict_mono htop hp
      simpa using h
    rw [one_div_lt_one_div (by linarith) (by norm_num)]
    exact hp2

/-- Strict positivity of `1 / 2 - invP p` when `2 < p`. -/
theorem half_sub_invP_pos {p : ℝ≥0∞} (hp : 2 < p) : 0 < 1 / 2 - invP p :=
  sub_pos.mpr (invP_lt_half hp)

/-- Strict positivity of the conjugate spherical exponent `qStarHomog d p ν η`. -/
theorem qStarHomog_pos {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ} (hp : 2 < p)
    (hγ : 0 < gammaHomog d p ν η) : 0 < qStarHomog d p ν η :=
  one_div_pos.mpr (mul_pos hγ (half_sub_invP_pos hp))

/-- Nonvanishing of `ν - η` when `0 < gammaHomog d p ν η`. -/
theorem nu_sub_eta_ne_zero {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hγ : 0 < gammaHomog d p ν η) : ν - η ≠ 0 := by
  intro h0
  rw [gammaHomog_def, h0, zero_div] at hγ
  exact lt_irrefl 0 hγ

/-- Fundamental product identity
`qStarHomog d p ν η * gammaHomog d p ν η * (1 / 2 - invP p) = 1`. -/
theorem qStar_mul_gamma_mul_half_sub_invP {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hp : 2 < p) (hγ : 0 < gammaHomog d p ν η) :
    qStarHomog d p ν η * gammaHomog d p ν η * (1 / 2 - invP p) = 1 := by
  rw [qStarHomog_def, mul_assoc,
    one_div_mul_cancel (mul_ne_zero hγ.ne' (half_sub_invP_pos hp).ne')]

/-- Dimension-exponent identity `(d : ℝ) + q^* \gamma \eta = q^* (1 - \gamma) (\nu - \eta)`. -/
theorem dim_add_qStar_gamma_eta {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hp : 2 < p) (hγ : 0 < gammaHomog d p ν η) :
    (d : ℝ) + qStarHomog d p ν η * gammaHomog d p ν η * η =
      qStarHomog d p ν η * (1 - gammaHomog d p ν η) * (ν - η) := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set sp := 1 / 2 - invP p
  have hsp : sp ≠ 0 := (half_sub_invP_pos hp).ne'
  have hden : ν + (d : ℝ) * sp ≠ 0 := by
    intro h0
    have : γ = 0 := by
      simp only [γ, gammaHomog_def, div_eq_zero_iff]
      exact Or.inr (by simpa [sp] using h0)
    exact hγ.ne' this
  have hγ_eq : γ * (ν + (d : ℝ) * sp) = ν - η := by
    rw [show γ = (ν - η) / (ν + (d : ℝ) * sp) from rfl, div_mul_cancel₀ _ hden]
  have hqs_eq : qs * (γ * sp) = 1 := by
    rw [show qs = 1 / (γ * sp) from rfl, one_div_mul_cancel (mul_ne_zero hγ.ne' hsp)]
  have hd_eq : (d : ℝ) = qs * ((1 - γ) * ν - η) := by
    calc
      (d : ℝ) = (qs * (γ * sp)) * (d : ℝ) := by rw [hqs_eq, one_mul]
      _ = qs * (γ * (ν + (d : ℝ) * sp) - γ * ν) := by ring
      _ = qs * ((ν - η) - γ * ν) := by rw [hγ_eq]
      _ = qs * ((1 - γ) * ν - η) := by ring
  rw [hd_eq]
  ring

private lemma beta_symm_real (a b : ℝ) :
    ProbabilityTheory.beta a b = ProbabilityTheory.beta b a := by
  unfold ProbabilityTheory.beta
  rw [mul_comm, add_comm]

private lemma beta_add_one_left_real {a b : ℝ} (ha : a ≠ 0) (hab : a + b ≠ 0) :
    ProbabilityTheory.beta (a + 1) b = (a / (a + b)) * ProbabilityTheory.beta a b := by
  unfold ProbabilityTheory.beta
  rw [Real.Gamma_add_one ha, show a + 1 + b = (a + b) + 1 by ring, Real.Gamma_add_one hab]
  field_simp

/-- Euler Beta-function shift identities connecting $B(v, q^*\gamma/2 + 1)$,
$B(v + 1, q^*\gamma/2)$, and $B(u, v)$ for $u = q^*\gamma/p + 1$ and $v = q^*(1 - \gamma)/2$. -/
theorem beta_shift_identity {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt : gammaHomog d p ν η < 1) :
    let γ := gammaHomog d p ν η
    let qs := qStarHomog d p ν η
    let u := qs * γ * invP p + 1
    let v := qs * (1 - γ) / 2
    0 < u ∧ 0 < v ∧ u + v = qs / 2 ∧
      ProbabilityTheory.beta v (qs * γ / 2 + 1) = γ * ProbabilityTheory.beta u v ∧
      ProbabilityTheory.beta (v + 1) (qs * γ / 2) = (1 - γ) * ProbabilityTheory.beta u v ∧
      ProbabilityTheory.beta v (qs * γ / 2) = ProbabilityTheory.beta u v := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set u := qs * γ * invP p + 1
  set v := qs * (1 - γ) / 2
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hu : 0 < u := by
    have : 0 ≤ qs * γ * invP p := mul_nonneg (mul_nonneg hqs.le hγ_pos.le) (invP_nonneg p)
    linarith
  have hv : 0 < v := div_pos (mul_pos hqs (sub_pos.mpr hγ_lt)) two_pos
  have h1 : qs * γ * (1 / 2 - invP p) = 1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
  have hqsg : qs * γ / 2 = u := by
    dsimp only [u]
    linarith [show qs * γ / 2 = qs * γ * invP p + qs * γ * (1 / 2 - invP p) by ring]
  have huv : u + v = qs / 2 := by
    rw [← hqsg]
    dsimp only [v]
    ring
  have hu_div : u / (u + v) = γ := by
    rw [huv, ← hqsg]
    field_simp [hqs.ne']
  have hv_div : v / (u + v) = 1 - γ := by
    have : u / (u + v) + v / (u + v) = 1 := by
      rw [← add_div, div_self (add_pos hu hv).ne']
    linarith
  refine ⟨hu, hv, huv, ?_, ?_, ?_⟩
  · rw [hqsg, beta_symm_real v (u + 1), beta_add_one_left_real hu.ne' (add_pos hu hv).ne', hu_div]
  · rw [hqsg, beta_add_one_left_real hv.ne' (by linarith [add_pos hu hv]), add_comm v u, hv_div,
      beta_symm_real v u]
  · rw [hqsg, beta_symm_real]

/-- Strict positivity of the radial-Beta prefactor `cpConst d p ν η`. -/
theorem cpConst_pos {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt : gammaHomog d p ν η < 1) :
    0 < cpConst d p ν η := by
  obtain ⟨hu, hv, _, _, _, _⟩ := beta_shift_identity (d := d) (p := p) (ν := ν) (η := η)
    hp hγ_pos hγ_lt
  have hν_η : 0 < 2 * |ν - η| := mul_pos two_pos (abs_pos.mpr (nu_sub_eta_ne_zero hγ_pos))
  have hbeta := ProbabilityTheory.beta_pos hu hv
  rw [cpConst_def]
  dsimp only
  positivity

/-- Radial Beta-integral evaluation for
$\int_0^\infty \rho^{\alpha - 1} (1 - c\rho^\gamma)_+^{\beta - 1}\,d\rho$
for any nonzero real exponent $\gamma \neq 0$ with $\alpha / \gamma > 0$. -/
theorem lintegral_rpow_mul_one_sub_rpow_posPart_ne_zero {α β γ c : ℝ}
    (hαγ : 0 < α / γ) (hβ : 0 < β) (hβ1 : β ≠ 1) (hγ : γ ≠ 0) (hc : 0 < c) :
    ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1)) =
      ENNReal.ofReal (c ^ (-α / γ) / |γ| * ProbabilityTheory.beta (α / γ) β) := by
  rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · set k : ℝ := -γ
    set α' : ℝ := -α
    have hk : 0 < k := neg_pos.mpr hγ_neg
    have hα'k : 0 < α' / k := by simpa [k, α'] using hαγ
    have hα' : 0 < α' := (div_pos_iff_of_pos_right hk).mp hα'k
    have habs : |γ| = k := abs_of_neg hγ_neg
    have hquot : α' / k = α / γ := by simp [k, α']
    have hneg_quot : -α' / k = -α / γ := by simp [k, α']; ring
    have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(s ^ 2)⁻¹) (Set.Ioi 0) s := fun s hs ↦
      (hasDerivAt_inv (ne_of_gt hs)).hasDerivWithinAt
    have hinj : Set.InjOn (fun s : ℝ ↦ s⁻¹) (Set.Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ inv_inj.mp h
    have himg : (fun s : ℝ ↦ s⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; constructor
      · rintro ⟨s, hs, rfl⟩; exact inv_pos.mpr hs
      · intro hy; exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
    have hval : ∀ s ∈ Set.Ioi (0 : ℝ),
        |-(s ^ 2)⁻¹| • (s⁻¹ ^ (α - 1) * (max 0 (1 - c * s⁻¹ ^ γ)) ^ (β - 1)) =
          s ^ (α' - 1) * (max 0 (1 - c * s ^ k)) ^ (β - 1) := by
      intro s hs
      have hs0 : 0 < s := hs
      have hsq : (s ^ 2)⁻¹ = s ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le]; norm_cast
      have hpow1 : (s⁻¹) ^ (α - 1) = s ^ (-(α - 1)) := by
        rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
      have hpow2 : (s⁻¹) ^ γ = s ^ k := by
        rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs0)), hsq, hpow1, hpow2]
      have hpow : s ^ (-(2 : ℝ)) * s ^ (-(α - 1)) = s ^ (α' - 1) := by
        rw [← Real.rpow_add hs0]; congr 1; dsimp [α']; ring
      calc
        s ^ (-(2 : ℝ)) * (s ^ (-(α - 1)) * (max 0 (1 - c * s ^ k)) ^ (β - 1))
            = (s ^ (-(2 : ℝ)) * s ^ (-(α - 1))) * (max 0 (1 - c * s ^ k)) ^ (β - 1) := by ring
        _ = s ^ (α' - 1) * (max 0 (1 - c * s ^ k)) ^ (β - 1) := by rw [hpow]
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1))
    rw [himg] at hcov
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ s ^ (α' - 1) * (max 0 (1 - c * s ^ k)) ^ (β - 1)) (Set.Ioi 0) := by
      have hint_ofReal := MeasureTheory.lintegral_rpow_mul_one_sub_rpow_posPart hα' hβ hβ1 hk hc
      refine ⟨(by fun_prop : Measurable
        (fun s : ℝ ↦ s ^ (α' - 1) * (max 0 (1 - c * s ^ k)) ^ (β - 1))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (le_max_left _ _) _)), hint_ofReal]
      exact ENNReal.ofReal_lt_top
    have hint_ρ : IntegrableOn
        (fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1)) (Set.Ioi 0) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
      exact hint_s.congr_fun (fun s hs ↦ (hval s hs).symm) measurableSet_Ioi
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦
        mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (le_max_left _ _) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ hnn, hcov,
      setIntegral_congr_fun measurableSet_Ioi hval,
      MeasureTheory.integral_rpow_mul_one_sub_rpow_posPart hα' hβ hβ1 hk hc,
      habs, hquot, hneg_quot]
  · have hα : 0 < α := (div_pos_iff_of_pos_right hγ_pos).mp hαγ
    rw [abs_of_pos hγ_pos]
    exact MeasureTheory.lintegral_rpow_mul_one_sub_rpow_posPart hα hβ hβ1 hγ_pos hc

/-- Radial truncated power-law evaluation for
$\int_0^\infty \mathbf{1}_{\{c\rho^\gamma < 1\}} \rho^{\alpha - 1}\,d\rho$
for any nonzero real exponent $\gamma \neq 0$ with $\alpha / \gamma > 0$. -/
theorem lintegral_rpow_mul_indicator_lt_one_ne_zero {α γ c : ℝ}
    (hαγ : 0 < α / γ) (hγ : γ ≠ 0) (hc : 0 < c) :
    ∫⁻ ρ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ({ρ : ℝ | c * ρ ^ γ < 1}.indicator (fun ρ ↦ ρ ^ (α - 1)) ρ) =
      ENNReal.ofReal (c ^ (-α / γ) / |γ| * ProbabilityTheory.beta (α / γ) 1) := by
  have hmeas_lt : MeasurableSet {ρ : ℝ | c * ρ ^ γ < 1} :=
    measurableSet_lt (measurable_const.mul (measurable_id.pow_const _)) measurable_const
  have hnn_ind : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      {ρ : ℝ | c * ρ ^ γ < 1}.indicator (fun ρ ↦ ρ ^ (α - 1)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦
      Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg hρ.le _) _
  rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · set k : ℝ := -γ
    set α' : ℝ := -α
    have hk : 0 < k := neg_pos.mpr hγ_neg
    have hα'k : 0 < α' / k := by simpa [k, α'] using hαγ
    have hα' : 0 < α' := (div_pos_iff_of_pos_right hk).mp hα'k
    have habs : |γ| = k := abs_of_neg hγ_neg
    have hquot : α' / k = α / γ := by simp [k, α']
    have hneg_quot : -α' / k = -α / γ := by simp [k, α']; ring
    set R : ℝ := c ^ (-1 / k)
    have hR : 0 < R := Real.rpow_pos_of_pos hc _
    have hRpow : c * R ^ k = 1 := by
      dsimp [R]; rw [← Real.rpow_mul hc.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hk.ne',
        Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']
    have hset : Set.Ioi (0 : ℝ) ∩ {ρ : ℝ | c * ρ ^ γ < 1} = Set.Ioi R⁻¹ := by
      ext ρ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq]; constructor
      · rintro ⟨hρ, hlt⟩
        have hρk : c * (ρ⁻¹) ^ k < 1 := by
          have hp : ρ ^ γ = (ρ⁻¹) ^ k := by
            rw [Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]; dsimp [k]; rw [neg_neg]
          rwa [hp] at hlt
        have hltR : ρ⁻¹ < R := by
          by_contra hge
          push Not at hge
          have h1 : 1 ≤ c * (ρ⁻¹) ^ k := hRpow.symm.trans_le
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hge hk.le) hc.le)
          linarith
        exact (inv_lt_comm₀ hρ hR).mp hltR
      · intro hρ
        have hρ0 : 0 < ρ := (inv_pos.mpr hR).trans hρ
        have hltR : ρ⁻¹ < R := (inv_lt_comm₀ hR hρ0).mp hρ
        have hlt1 : c * (ρ⁻¹) ^ k < 1 :=
          (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (inv_pos.mpr hρ0).le hltR hk) hc).trans_eq
            hRpow
        have hp : (ρ⁻¹) ^ k = ρ ^ γ := by
          rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]; dsimp [k]; rw [neg_neg]
        rw [hp] at hlt1
        exact ⟨hρ0, hlt1⟩
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) R,
        HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(s ^ 2)⁻¹) (Set.Ioo 0 R) s := fun s hs ↦
      (hasDerivAt_inv (ne_of_gt hs.1)).hasDerivWithinAt
    have hinj : Set.InjOn (fun s : ℝ ↦ s⁻¹) (Set.Ioo (0 : ℝ) R) := fun _ _ _ _ h ↦ inv_inj.mp h
    have himg : (fun s : ℝ ↦ s⁻¹) '' Set.Ioo (0 : ℝ) R = Set.Ioi R⁻¹ := by
      ext y; constructor
      · rintro ⟨s, hs, rfl⟩; exact (inv_lt_inv₀ hR hs.1).mpr hs.2
      · intro hy
        have hy0 : 0 < y := (inv_pos.mpr hR).trans hy
        exact ⟨y⁻¹, ⟨inv_pos.mpr hy0, (inv_lt_comm₀ hR hy0).mp hy⟩, inv_inv y⟩
    have hval : ∀ s ∈ Set.Ioo (0 : ℝ) R,
        |-(s ^ 2)⁻¹| • (s⁻¹ ^ (α - 1)) = s ^ (α' - 1) * (1 - c * s ^ k) ^ ((1 : ℝ) - 1) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hsq : (s ^ 2)⁻¹ = s ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le]; norm_cast
      have hpow1 : (s⁻¹) ^ (α - 1) = s ^ (-(α - 1)) := by
        rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs0)), hsq, hpow1,
        ← Real.rpow_add hs0, sub_self, Real.rpow_zero, mul_one]
      congr 1; dsimp [α']; ring
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun ρ : ℝ ↦ ρ ^ (α - 1))
    rw [himg] at hcov
    have hbeta_eq := MeasureTheory.integral_rpow_mul_one_sub_rpow_Ioo hα' zero_lt_one hk hc
    have hint_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ (α' - 1) * (1 - c * s ^ k) ^ ((1 : ℝ) - 1))
        (Set.Ioo 0 R) := by
      by_contra hnot
      rw [integral_undef hnot] at hbeta_eq
      have hpos : 0 < c ^ (-α' / k) / k * ProbabilityTheory.beta (α' / k) 1 :=
        mul_pos (div_pos (Real.rpow_pos_of_pos hc _) hk)
          (ProbabilityTheory.beta_pos hα'k zero_lt_one)
      linarith
    have hint_Ioi : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (α - 1)) (Set.Ioi R⁻¹) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      exact hint_Ioo.congr_fun (fun s hs ↦ (hval s hs).symm) measurableSet_Ioo
    have hint_ind : IntegrableOn
        ({ρ : ℝ | c * ρ ^ γ < 1}.indicator (fun ρ ↦ ρ ^ (α - 1))) (Set.Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff hmeas_lt, IntegrableOn,
        Measure.restrict_restrict hmeas_lt, Set.inter_comm, hset]
      exact hint_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ind hnn_ind,
      setIntegral_indicator hmeas_lt, hset, hcov,
      setIntegral_congr_fun measurableSet_Ioo hval, hbeta_eq, habs, hquot, hneg_quot]
  · have hα : 0 < α := (div_pos_iff_of_pos_right hγ_pos).mp hαγ
    set R : ℝ := c ^ (-1 / γ)
    have hR : 0 < R := Real.rpow_pos_of_pos hc _
    have hRpow : c * R ^ γ = 1 := by
      dsimp [R]; rw [← Real.rpow_mul hc.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hγ_pos.ne',
        Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']
    have hset : Set.Ioi (0 : ℝ) ∩ {ρ : ℝ | c * ρ ^ γ < 1} = Set.Ioo 0 R := by
      ext ρ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_ofPred_eq]; constructor
      · rintro ⟨hρ, hlt⟩
        refine ⟨hρ, ?_⟩
        by_contra hge
        push Not at hge
        have h1 : 1 ≤ c * ρ ^ γ := hRpow.symm.trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hge hγ_pos.le) hc.le)
        linarith
      · rintro ⟨hρ0, hρR⟩
        exact ⟨hρ0, (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hρ0.le hρR hγ_pos) hc).trans_eq
          hRpow⟩
    have hbeta_eq := MeasureTheory.integral_rpow_mul_one_sub_rpow_Ioo hα zero_lt_one hγ_pos hc
    have hint_Ioo : IntegrableOn
        (fun ρ : ℝ ↦ ρ ^ (α - 1) * (1 - c * ρ ^ γ) ^ ((1 : ℝ) - 1)) (Set.Ioo 0 R) := by
      by_contra hnot
      rw [integral_undef hnot] at hbeta_eq
      have hpos : 0 < c ^ (-α / γ) / γ * ProbabilityTheory.beta (α / γ) 1 :=
        mul_pos (div_pos (Real.rpow_pos_of_pos hc _) hγ_pos)
          (ProbabilityTheory.beta_pos hαγ zero_lt_one)
      linarith
    have hint_Ioo' : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (α - 1)) (Set.Ioo 0 R) :=
      hint_Ioo.congr_fun (fun ρ _ ↦ by simp) measurableSet_Ioo
    have hint_ind : IntegrableOn
        ({ρ : ℝ | c * ρ ^ γ < 1}.indicator (fun ρ ↦ ρ ^ (α - 1))) (Set.Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff hmeas_lt, IntegrableOn,
        Measure.restrict_restrict hmeas_lt, Set.inter_comm, hset]
      exact hint_Ioo'
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ind hnn_ind,
      setIntegral_indicator hmeas_lt, hset]
    have hcongr : (∫ ρ in Set.Ioo (0 : ℝ) R, ρ ^ (α - 1)) =
        ∫ ρ in Set.Ioo (0 : ℝ) R, ρ ^ (α - 1) * (1 - c * ρ ^ γ) ^ ((1 : ℝ) - 1) :=
      setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by simp
    rw [hcongr, hbeta_eq, abs_of_pos hγ_pos]

private lemma measurable_sphericalDir_local (d : ℕ) :
    Measurable (MeasureTheory.sphericalDir d) := by
  have hdef : MeasureTheory.sphericalDir d =
      fun ω ↦ WithLp.toLp 2 fun j : Fin d ↦
        if hj : j.1 + 1 < d then
          (∏ i ∈ Finset.Iio (⟨j.1, by omega⟩ : Fin (d - 1)), Real.sin (ω i)) *
            Real.cos (ω ⟨j.1, by omega⟩)
        else
          ∏ i : Fin (d - 1), Real.sin (ω i) := by
    funext ω; exact MeasureTheory.sphericalDir_def d ω
  rw [hdef]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hj : j.1 + 1 < d <;> simp only [hj, ↓reduceDIte] <;> fun_prop

private lemma measurable_sphericalJacobian_local (d : ℕ) :
    Measurable (MeasureTheory.sphericalJacobian d) := by
  have hdef : MeasureTheory.sphericalJacobian d =
      fun ω ↦ ∏ k : Fin (d - 2), (Real.sin (ω ⟨k.1, by omega⟩)) ^ (d - 2 - k.1) := by
    funext ω; exact MeasureTheory.sphericalJacobian_def d ω
  rw [hdef]
  fun_prop

private lemma measurable_sphericalCoord_local (d : ℕ) :
    Measurable (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ MeasureTheory.sphericalCoord d p.1 p.2) := by
  have hdef : (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ MeasureTheory.sphericalCoord d p.1 p.2) =
      fun p ↦ p.1 • MeasureTheory.sphericalDir d p.2 := by
    funext p; exact MeasureTheory.sphericalCoord_def d p.1 p.2
  rw [hdef]
  exact continuous_smul.measurable.comp
    (measurable_fst.prodMk ((measurable_sphericalDir_local d).comp measurable_snd))

private lemma volume_coord_pi_eq_zero {m : ℕ} (i : Fin m) (c : ℝ) :
    (volume : Measure (Fin m → ℝ)) {ω | ω i = c} = 0 := by
  have heq : ({ω : Fin m → ℝ | ω i = c}) =
      Set.univ.pi (Function.update (fun _ : Fin m ↦ (Set.univ : Set ℝ)) i {c}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [hji]
    · intro h; simpa using h i
  rw [heq]
  change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Almost everywhere on the spherical parameter box $\Pi^{d-1}$, the spherical Jacobian
$J(\omega)$ is strictly positive. -/
theorem ae_sphericalJacobian_pos {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d),
      0 < MeasureTheory.sphericalJacobian d ω := by
  have hae : ∀ᵐ ω : Fin (d - 1) → ℝ ∂volume, ∀ k : Fin (d - 2),
      ω ⟨k.1, by omega⟩ ≠ 0 ∧ ω ⟨k.1, by omega⟩ ≠ Real.pi := by
    rw [ae_all_iff]; intro k
    have h0 : (volume : Measure (Fin (d - 1) → ℝ)) {ω | ω ⟨k.1, by omega⟩ = 0} = 0 :=
      volume_coord_pi_eq_zero _ 0
    have hpi : (volume : Measure (Fin (d - 1) → ℝ)) {ω | ω ⟨k.1, by omega⟩ = Real.pi} = 0 :=
      volume_coord_pi_eq_zero _ Real.pi
    exact (ae_iff.mpr (by simpa using h0)).and (ae_iff.mpr (by simpa using hpi))
  refine (ae_restrict_iff' (MeasureTheory.measurableSet_sphericalBox d)).mpr ?_
  filter_upwards [hae] with ω hω hbox
  rw [MeasureTheory.sphericalJacobian_def]
  refine Finset.prod_pos fun k _ ↦ pow_pos ?_ _
  have hk : (⟨k.1, by omega⟩ : Fin (d - 1)).1 + 1 < d - 1 := by simp; omega
  have hmem := (MeasureTheory.mem_sphericalBox.mp hbox) ⟨k.1, by omega⟩
  simp only [hk, ↓reduceIte, Set.mem_Icc] at hmem
  obtain ⟨hne0, hnepi⟩ := hω k
  exact Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hmem.1 (Ne.symm hne0))
    (lt_of_le_of_ne hmem.2 hnepi)

/-- If a measurable homogeneous symbol $f$ is almost everywhere nonzero on $\mathbb{R}^d$, its
spherical restriction $\omega \mapsto f(\mathrm{sphericalDir}\,d\,\omega)$ is almost everywhere
nonzero on $\Pi^{d-1}$. -/
theorem ae_sphericalDir_ne_zero {d : ℕ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hf_hom : IsHomogeneousDeg f κ) (hf_meas : Measurable f)
    (hf_ne : ∀ᵐ t, f t ≠ 0) :
    ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d),
      f (MeasureTheory.sphericalDir d ω) ≠ 0 := by
  let Z : Set (EuclideanSpace ℝ (Fin d)) := {t | f t = 0}
  have hZ_meas : MeasurableSet Z := hf_meas (measurableSet_singleton 0)
  have hZ_vol : volume Z = 0 := by simpa [Z] using ae_iff.mp hf_ne
  have hlint0 : ∫⁻ t : EuclideanSpace ℝ (Fin d), Z.indicator 1 t = 0 := by
    rw [lintegral_indicator_one hZ_meas, hZ_vol]
  rw [MeasureTheory.lintegral_eq_spherical hd (Z.indicator 1) (measurable_one.indicator hZ_meas)]
    at hlint0
  have hmeas_inner : Measurable (fun ω : Fin (d - 1) → ℝ ↦
      ENNReal.ofReal (MeasureTheory.sphericalJacobian d ω) *
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          Z.indicator 1 (MeasureTheory.sphericalCoord d ρ ω)) := by
    refine (ENNReal.measurable_ofReal.comp (measurable_sphericalJacobian_local d)).mul ?_
    exact (((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      ((measurable_one.indicator hZ_meas).comp
        ((measurable_sphericalCoord_local d).comp
          (measurable_snd.prodMk measurable_fst)))).lintegral_prod_right')
  have hae0 := (lintegral_eq_zero_iff hmeas_inner).mp hlint0
  filter_upwards [hae0, ae_sphericalJacobian_pos hd] with ω hω hjac hdir0
  dsimp only [Pi.zero_apply] at hω
  have hjac_ne : ENNReal.ofReal (MeasureTheory.sphericalJacobian d ω) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hjac).ne'
  rw [mul_eq_zero] at hω
  rcases hω with h1 | h2
  · exact hjac_ne h1
  · have hsub : (∫⁻ _ in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞)) ≤
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          Z.indicator 1 (MeasureTheory.sphericalCoord d ρ ω) := by
      calc
        (∫⁻ _ in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞))
            ≤ ∫⁻ ρ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
                Z.indicator 1 (MeasureTheory.sphericalCoord d ρ ω) := by
              refine setLIntegral_mono' measurableSet_Ioi fun ρ hρ ↦ ?_
              have hρ1 : (1 : ℝ) < ρ := hρ
              have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
              have hmemZ : MeasureTheory.sphericalCoord d ρ ω ∈ Z := by
                change f (MeasureTheory.sphericalCoord d ρ ω) = 0
                rw [← norm_eq_zero, MeasureTheory.sphericalCoord_def, hf_hom ρ hρ0, hdir0,
                  norm_zero, mul_zero]
              rw [Set.indicator_of_mem hmemZ, Pi.one_apply, mul_one, ENNReal.one_le_ofReal]
              exact one_le_pow₀ hρ1.le
        _ ≤ ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
              Z.indicator 1 (MeasureTheory.sphericalCoord d ρ ω) :=
              lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)
    rw [h2, nonpos_iff_eq_zero, setLIntegral_const, Real.volume_Ioi] at hsub
    simp at hsub

private lemma volume_sphericalBox_pos (d : ℕ) :
    0 < volume (MeasureTheory.sphericalBox d) := by
  have heq : MeasureTheory.sphericalBox d =
      Set.univ.pi fun k : Fin (d - 1) ↦
        if k.1 + 1 < d - 1 then Set.Icc 0 Real.pi else Set.Icc 0 (2 * Real.pi) := by
    ext ω
    simp only [MeasureTheory.mem_sphericalBox, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun k ↦ ?_
    split_ifs <;> rfl
  rw [heq]
  change 0 < Measure.pi (fun _ : Fin (d - 1) ↦ (volume : Measure ℝ)) _
  rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  by_cases hk : k.1 + 1 < d - 1 <;> simp only [hk, ↓reduceIte, Real.volume_Icc]
  · exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  · exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'

/-- Almost everywhere on the spherical parameter box $\Pi^{d-1}$, the spherical weight integrand
is nonnegative. -/
theorem ae_sphericalWeightIntegrand_nonneg {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hd : 2 ≤ d) :
    0 ≤ᵐ[volume.restrict (MeasureTheory.sphericalBox d)]
      sphericalWeightIntegrand d p ν η φ ψ := by
  refine ae_restrict_of_forall_mem (MeasureTheory.measurableSet_sphericalBox d) fun ω hω ↦ ?_
  rw [sphericalWeightIntegrand_def]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (MeasureTheory.sphericalJacobian_nonneg hd hω)

/-- Under the hypotheses of Theorem 1, the spherical weight integral $I$ is strictly positive. -/
theorem sphericalWeightIntegral_pos {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d)) :
    0 < sphericalWeightIntegral d p ν η φ ψ := by
  have hnn := ae_sphericalWeightIntegrand_nonneg (p := p) (ν := ν) (η := η) (φ := φ) (ψ := ψ) hd
  have hnonneg : 0 ≤ sphericalWeightIntegral d p ν η φ ψ :=
    integral_nonneg_of_ae hnn
  by_contra hle
  push Not at hle
  have hzero : sphericalWeightIntegral d p ν η φ ψ = 0 := le_antisymm hle hnonneg
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hI_int).mp hzero
  have hae_pos : ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d),
      0 < sphericalWeightIntegrand d p ν η φ ψ ω := by
    filter_upwards [ae_sphericalDir_ne_zero hd hψ_hom hψ_meas hψ_ne,
      ae_sphericalDir_ne_zero hd hφ_hom hφ_meas hφ_ne,
      ae_sphericalJacobian_pos hd] with ω hψω hφω hjac
    rw [sphericalWeightIntegrand_def]
    have h1 : 0 < ‖ψ (MeasureTheory.sphericalDir d ω)‖ := norm_pos_iff.mpr hψω
    have h2 : 0 < ‖φ (MeasureTheory.sphericalDir d ω)‖ := norm_pos_iff.mpr hφω
    positivity
  have hcomb : ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d), False := by
    filter_upwards [hae_zero, hae_pos] with ω h0 hpos
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  have hbox0 : volume (MeasureTheory.sphericalBox d) = 0 := by
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hcomb
  exact (volume_sphericalBox_pos d).ne' hbox0

end Helpers

end Papers.arxiv_2404_03917
