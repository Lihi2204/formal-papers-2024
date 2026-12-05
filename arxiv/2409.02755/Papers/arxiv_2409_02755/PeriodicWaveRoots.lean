module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02755.Defs
public import Papers.arxiv_2409_02755.LaxSpectrumProperties

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic Quadrature Polynomial, Kamchatnov Relations, and Regional Root Loci

Algebraic root theory of standing periodic waves in the massive Thirring model under $V = \bar{U}$:
the quadrature invariant $(\xi')^2 + R(\xi) = 0$, phase-angle evolution $\theta' = \xi - b\xi^{-1}$,
Vieta relations for $R(\xi)$, Kamchatnov root formulas, regional classification of roots of
$P(\lambda)$ across regions $\mathrm{I}$, $\mathrm{II}_A$, $\mathrm{II}_B$, and $\mathrm{III}$ and
their boundaries, regional parameterizations, and root-locus stability characterizations.

## Main declarations

- `quarticRReal`, `quarticR`, `quarticRReal_expand`, `quarticR_expand`,
  `deriv_xi_sq_add_quarticRReal_eq_zero`, `deriv_theta_eq_xi_sub_div`, `quarticR_eq_prod_iff_vieta`.
- `kamchatnovU1`–`kamchatnovU4`, `kamchatnov_vieta_relations`, `quarticR_eq_prod_kamchatnov`.
- `prop_roots_regionI`, `prop_roots_regionIIA`, `prop_roots_regionIIB`, `prop_roots_regionIII`.
- `sec61_parameterization`–`sec64_parameterization`, `sec64_root_order_counterexample`,
  `boundary_b_zero_roots`, `boundary_one_sub_omega_sq_roots`, `boundary_one_add_omega_sq_roots`.
- `rootsOnImagAxis_iff_of_periodicRegion`, `rootsOnDiagonals_iff_of_periodicRegion`,
  `rootsGlobalDisjunction_iff_of_periodicRegion`, `rootsOnImagOrDiagonals_iff_of_periodicRegion`.

## Source correspondence

- `arXiv:2409.02755v1`, Section 1 boxed root-locus stability criterion:
  `rootsOnImagAxis_iff_of_periodicRegion`–`rootsOnImagOrDiagonals_iff_of_periodicRegion`.
- `arXiv:2409.02755v1`, Section 6 (`sec_periodic_1`), `(exact_1)`, `(521)`, Proposition `pro_u1`,
  `(u1-u4)`, Proposition `prop-roots`, and Subsections 6.1–6.4 parameterizations and boundary
  remarks: all remaining declarations above.

## Formalization Notes

- In Subsection 6.4 (`arXiv:2409.02755v1`), for $\lambda_{1,2} = i\beta_{1,2}$ with
  $\beta_2 > \beta_1 > 1$, the unnumbered display swaps $u_1$ and $u_2$ relative to
  $0 \le u_4 \le u_3 \le u_2 \le u_1$: the printed formulas satisfy $u_1 < u_2$ (`\beta_1 = 11/10`,
  `\beta_2 = 14/10` in `sec64_root_order_counterexample`). Exchanging $u_1$ and $u_2$ yields
  $0 < u_4 < u_3 < \sqrt{b} < u_2 < u_1$ (`sec64_parameterization`).
-/

public section
noncomputable section
namespace Papers.arxiv_2409_02755
open Complex

/-! ### Spatial Quadrature Polynomial and Vieta Characterization -/

/-- Real spatial quadrature polynomial `R(\xi) = (b + 2\omega\xi + \xi^2)^2 - 4\xi^2`. -/
def quarticRReal (omega b xi : ℝ) : ℝ := (b + 2 * omega * xi + xi ^ 2) ^ 2 - 4 * xi ^ 2
theorem quarticRReal_def (omega b xi : ℝ) :
    quarticRReal omega b xi = (b + 2 * omega * xi + xi ^ 2) ^ 2 - 4 * xi ^ 2 := by rfl
/-- Complex extension of `R(\xi) = (b + 2\omega\xi + \xi^2)^2 - 4\xi^2`. -/
def quarticR (omega b : ℝ) (xi : ℂ) : ℂ :=
  ((b : ℂ) + 2 * (omega : ℂ) * xi + xi ^ 2) ^ 2 - 4 * xi ^ 2
theorem quarticR_def (omega b : ℝ) (xi : ℂ) :
    quarticR omega b xi = ((b : ℂ) + 2 * (omega : ℂ) * xi + xi ^ 2) ^ 2 - 4 * xi ^ 2 := by rfl
/-- Coercion compatibility between `quarticRReal` and `quarticR`. -/
@[simp] theorem quarticR_ofReal (omega b xi : ℝ) :
    quarticR omega b (xi : ℂ) = (quarticRReal omega b xi : ℂ) := by
  simp [quarticR_def, quarticRReal_def]
/-- Monic quartic expansion of `quarticRReal`. -/
theorem quarticRReal_expand (omega b xi : ℝ) : quarticRReal omega b xi = xi ^ 4 +
    4 * omega * xi ^ 3 + (4 * omega ^ 2 + 2 * b - 4) * xi ^ 2 + 4 * b * omega * xi + b ^ 2 := by
  rw [quarticRReal_def]; ring
/-- Monic quartic expansion of `quarticR` over `\mathbb{C}`. -/
theorem quarticR_expand (omega b : ℝ) (xi : ℂ) : quarticR omega b xi =
    xi ^ 4 + 4 * (omega : ℂ) * xi ^ 3 + (4 * (omega : ℂ) ^ 2 + 2 * (b : ℂ) - 4) * xi ^ 2 +
      4 * (b : ℂ) * (omega : ℂ) * xi + (b : ℂ) ^ 2 := by rw [quarticR_def]; ring

/-- First-order spatial quadrature invariant `(\xi'(x))^2 + R(\xi(x)) = 0` on level `b`. -/
theorem deriv_xi_sq_add_quarticRReal_eq_zero {omega b : ℝ} {xi theta : ℝ → ℝ} {x : ℝ}
    (hode : IsXiThetaODE omega xi theta) (hlevel : levelFunction omega (theta x) (xi x) = b) :
    deriv xi x ^ 2 + quarticRReal omega b (xi x) = 0 := by
  rcases (isXiThetaODE_def omega xi theta).mp hode x with ⟨_, _, hdxi, _⟩
  rw [levelFunction_def] at hlevel
  have hcos : b + 2 * omega * xi x + xi x ^ 2 = -(2 * xi x * Real.cos (theta x)) := by linarith
  rw [hdxi, quarticRReal_def, hcos]; linear_combination 4 * xi x ^ 2 * Real.sin_sq_add_cos_sq _

/-- Phase-angle derivative `\theta'(x) = \xi(x) - b / \xi(x)` on level `b` for `\xi(x) \neq 0`,
strictly positive when `b < 0 < \xi(x)`. -/
theorem deriv_theta_eq_xi_sub_div {omega b : ℝ} {xi theta : ℝ → ℝ} {x : ℝ}
    (hode : IsXiThetaODE omega xi theta) (hlevel : levelFunction omega (theta x) (xi x) = b)
    (hxi : xi x ≠ 0) :
    deriv theta x = xi x - b / xi x ∧ (b < 0 → 0 < xi x → 0 < deriv theta x) := by
  rcases (isXiThetaODE_def omega xi theta).mp hode x with ⟨_, _, _, hdth⟩
  rw [levelFunction_def] at hlevel
  have heq : deriv theta x = xi x - b / xi x := by
    rw [hdth]; apply mul_left_cancel₀ hxi; field_simp [hxi]; linarith
  exact ⟨heq, fun hb hpos ↦ by rw [heq]; linarith [div_neg_of_neg_of_pos hb hpos]⟩

/-- Vieta characterization of the roots `(u_1, u_2, u_3, u_4)` of the monic quartic `quarticR`. -/
theorem quarticR_eq_prod_iff_vieta (omega b : ℝ) (u1 u2 u3 u4 : ℂ) :
    (∀ xi : ℂ, quarticR omega b xi = (xi - u1) * (xi - u2) * (xi - u3) * (xi - u4)) ↔
      u1 + u2 + u3 + u4 = -4 * (omega : ℂ) ∧
      u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4 =
        4 * (omega : ℂ) ^ 2 + 2 * (b : ℂ) - 4 ∧
      u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4 = -4 * (b : ℂ) * (omega : ℂ) ∧
      u1 * u2 * u3 * u4 = (b : ℂ) ^ 2 := by
  let e1 : ℂ := u1 + u2 + u3 + u4; let e4 : ℂ := u1 * u2 * u3 * u4
  let e2 : ℂ := u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4
  let e3 : ℂ := u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4
  let A : ℂ := 4 * (omega : ℂ) + e1; let B : ℂ := 4 * (omega : ℂ) ^ 2 + 2 * (b : ℂ) - 4 - e2
  let C : ℂ := 4 * (b : ℂ) * (omega : ℂ) + e3; let D : ℂ := (b : ℂ) ^ 2 - e4
  have hp : ∀ xi : ℂ, (xi - u1) * (xi - u2) * (xi - u3) * (xi - u4) =
      xi ^ 4 - e1 * xi ^ 3 + e2 * xi ^ 2 - e3 * xi + e4 := fun _ ↦ by
    dsimp only [e1, e2, e3, e4]; ring
  refine ⟨fun h ↦ ?_, fun ⟨hv1, hv2, hv3, hv4⟩ xi ↦ ?_⟩
  · have hd : ∀ xi : ℂ, A * xi ^ 3 + B * xi ^ 2 + C * xi + D = 0 := fun xi ↦ by
      have hxi := h xi; rw [quarticR_expand, hp xi] at hxi
      dsimp only [A, B, C, D]; linear_combination hxi
    have h0 := hd 0; have h1 := hd 1; have hm1 := hd (-1); have h2 := hd 2
    have hA : A = 0 := by
      linear_combination (1 / 6 : ℂ) * h2 - (1 / 2 : ℂ) * h1 -
        (1 / 6 : ℂ) * hm1 + (1 / 2 : ℂ) * h0
    have hB : B = 0 := by linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hm1 - h0
    have hC : C = 0 := by
      linear_combination -(1 / 6 : ℂ) * h2 + h1 - (1 / 3 : ℂ) * hm1 - (1 / 2 : ℂ) * h0
    exact ⟨by dsimp only [A, e1] at hA; linear_combination hA,
      by dsimp only [B, e2] at hB; linear_combination -hB,
      by dsimp only [C, e3] at hC; linear_combination hC,
      by dsimp only [D, e4] at h0; linear_combination -h0⟩
  · rw [quarticR_expand, hp xi]; dsimp only [e1, e2, e3, e4]; rw [hv1, hv2, hv3, hv4]; ring

/-! ### Kamchatnov Root Formulas -/

/-- First Kamchatnov root `u_1` in terms of `(\lambda_1, \lambda_2)`. -/
def kamchatnovU1 (lam1 lam2 : ℂ) : ℂ := -(1 / 4 : ℂ) * (lam1 - lam1⁻¹ - lam2 + lam2⁻¹) ^ 2
/-- Second Kamchatnov root `u_2` in terms of `(\lambda_1, \lambda_2)`. -/
def kamchatnovU2 (lam1 lam2 : ℂ) : ℂ := -(1 / 4 : ℂ) * (lam1 + lam1⁻¹ - lam2 - lam2⁻¹) ^ 2
/-- Third Kamchatnov root `u_3` in terms of `(\lambda_1, \lambda_2)`. -/
def kamchatnovU3 (lam1 lam2 : ℂ) : ℂ := -(1 / 4 : ℂ) * (lam1 - lam1⁻¹ + lam2 - lam2⁻¹) ^ 2
/-- Fourth Kamchatnov root `u_4` in terms of `(\lambda_1, \lambda_2)`. -/
def kamchatnovU4 (lam1 lam2 : ℂ) : ℂ := -(1 / 4 : ℂ) * (lam1 + lam1⁻¹ + lam2 + lam2⁻¹) ^ 2
theorem kamchatnovU1_def (lam1 lam2 : ℂ) :
    kamchatnovU1 lam1 lam2 = -(1 / 4 : ℂ) * (lam1 - lam1⁻¹ - lam2 + lam2⁻¹) ^ 2 := by rfl
theorem kamchatnovU2_def (lam1 lam2 : ℂ) :
    kamchatnovU2 lam1 lam2 = -(1 / 4 : ℂ) * (lam1 + lam1⁻¹ - lam2 - lam2⁻¹) ^ 2 := by rfl
theorem kamchatnovU3_def (lam1 lam2 : ℂ) :
    kamchatnovU3 lam1 lam2 = -(1 / 4 : ℂ) * (lam1 - lam1⁻¹ + lam2 - lam2⁻¹) ^ 2 := by rfl
theorem kamchatnovU4_def (lam1 lam2 : ℂ) :
    kamchatnovU4 lam1 lam2 = -(1 / 4 : ℂ) * (lam1 + lam1⁻¹ + lam2 + lam2⁻¹) ^ 2 := by rfl

/-- Under the Vieta system for `P(\lambda)`, the four Kamchatnov expressions satisfy all four
symmetric Vieta relations for `R(\xi)`. -/
theorem kamchatnov_vieta_relations {omega b : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    let u1 := kamchatnovU1 lam1 lam2; let u2 := kamchatnovU2 lam1 lam2
    let u3 := kamchatnovU3 lam1 lam2; let u4 := kamchatnovU4 lam1 lam2
    u1 + u2 + u3 + u4 = -4 * (omega : ℂ) ∧
    u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4 =
      4 * (omega : ℂ) ^ 2 + 2 * (b : ℂ) - 4 ∧
    u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4 = -4 * (b : ℂ) * (omega : ℂ) ∧
    u1 * u2 * u3 * u4 = (b : ℂ) ^ 2 := by
  intro u1 u2 u3 u4
  let A : ℂ := lam1 - lam1⁻¹; let B : ℂ := lam1 + lam1⁻¹
  let C : ℂ := lam2 - lam2⁻¹; let D : ℂ := lam2 + lam2⁻¹
  have hAB : B ^ 2 - A ^ 2 = 4 := by dsimp only [A, B]; field_simp [hlam1]; ring
  have hCD : D ^ 2 - C ^ 2 = 4 := by dsimp only [C, D]; field_simp [hlam2]; ring
  have hS1 : lam1 ^ 2 + lam1⁻¹ ^ 2 = A ^ 2 + 2 := by dsimp only [A]; field_simp [hlam1]; ring
  have hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = C ^ 2 + 2 := by dsimp only [C]; field_simp [hlam2]; ring
  have hw : (omega : ℂ) = (A ^ 2 + C ^ 2 + 4) / 4 := by
    rw [show lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) + (lam2 ^ 2 + lam2⁻¹ ^ 2) by ring, hS1, hS2] at h1
    linear_combination (1 / 4 : ℂ) * h1
  have hb : (b : ℂ) = (A ^ 2 - C ^ 2) ^ 2 / 16 := by
    rw [hS1, hS2, hw] at h2; linear_combination -(1 / 4 : ℂ) * h2
  have hu1 : u1 = -(A - C) ^ 2 / 4 := by dsimp only [u1, A, C]; rw [kamchatnovU1_def]; ring
  have hu2 : u2 = -(B - D) ^ 2 / 4 := by dsimp only [u2, B, D]; rw [kamchatnovU2_def]; ring
  have hu3 : u3 = -(A + C) ^ 2 / 4 := by dsimp only [u3, A, C]; rw [kamchatnovU3_def]; ring
  have hu4 : u4 = -(B + D) ^ 2 / 4 := by dsimp only [u4, B, D]; rw [kamchatnovU4_def]; ring
  have hu13s : u1 + u3 = -(A ^ 2 + C ^ 2) / 2 := by rw [hu1, hu3]; ring
  have hu24s : u2 + u4 = -(A ^ 2 + C ^ 2 + 8) / 2 := by
    rw [hu2, hu4]; linear_combination -(1 / 2 : ℂ) * hAB - (1 / 2 : ℂ) * hCD
  have hu13p : u1 * u3 = (A ^ 2 - C ^ 2) ^ 2 / 16 := by rw [hu1, hu3]; ring
  have hu24p : u2 * u4 = (A ^ 2 - C ^ 2) ^ 2 / 16 := by
    rw [hu2, hu4, show -(B - D) ^ 2 / 4 * (-(B + D) ^ 2 / 4) = (B ^ 2 - D ^ 2) ^ 2 / 16 by ring,
      show B ^ 2 - D ^ 2 = A ^ 2 - C ^ 2 from by linear_combination hAB - hCD]
  exact ⟨by rw [hw]; linear_combination hu13s + hu24s,
    by rw [show u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4 =
         u1 * u3 + u2 * u4 + (u1 + u3) * (u2 + u4) by ring, hu13p, hu24p, hu13s, hu24s, hw, hb]
       ring,
    by rw [show u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4 =
         u1 * u3 * (u2 + u4) + u2 * u4 * (u1 + u3) by ring, hu13p, hu24p, hu13s, hu24s, hw, hb]
       ring,
    by rw [show u1 * u2 * u3 * u4 = (u1 * u3) * (u2 * u4) by ring, hu13p, hu24p, hb]; ring⟩

/-- Factorization of `quarticR` into linear factors at the four Kamchatnov roots. -/
theorem quarticR_eq_prod_kamchatnov {omega b : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    ∀ xi : ℂ, quarticR omega b xi = (xi - kamchatnovU1 lam1 lam2) *
      (xi - kamchatnovU2 lam1 lam2) * (xi - kamchatnovU3 lam1 lam2) *
      (xi - kamchatnovU4 lam1 lam2) :=
  (quarticR_eq_prod_iff_vieta omega b _ _ _ _).mpr (kamchatnov_vieta_relations hlam1 hlam2 h1 h2)

/-! ### Regional Classification of Characteristic Roots -/

private lemma mul_conj_re_im (a b : ℝ) :
    ((a : ℂ) + I * (b : ℂ)) * ((a : ℂ) - I * (b : ℂ)) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  push_cast; linear_combination -(b : ℂ) ^ 2 * Complex.I_sq
private lemma add_I_mul_sq (a b : ℝ) :
    ((a : ℂ) + I * (b : ℂ)) ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + 2 * I * ((a * b : ℝ) : ℂ) := by
  push_cast; linear_combination (b : ℂ) ^ 2 * Complex.I_sq
private lemma sub_I_mul_sq (a b : ℝ) :
    ((a : ℂ) - I * (b : ℂ)) ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) - 2 * I * ((a * b : ℝ) : ℂ) := by
  push_cast; linear_combination (b : ℂ) ^ 2 * Complex.I_sq
private lemma norm_I_mul_of_pos {x : ℝ} (hx : 0 < x) : ‖I * (x : ℂ)‖ = x := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
private lemma imag_axis_alg {beta : ℝ} (hb : beta ≠ 0) :
    let z : ℂ := I * (beta : ℂ)
    z ≠ 0 ∧ z⁻¹ = -I * ((beta⁻¹ : ℝ) : ℂ) ∧ z - z⁻¹ = I * ((beta + beta⁻¹ : ℝ) : ℂ) ∧
    z + z⁻¹ = I * ((beta - beta⁻¹ : ℝ) : ℂ) ∧
    z ^ 2 + z⁻¹ ^ 2 = ((-(beta ^ 2 + beta⁻¹ ^ 2) : ℝ) : ℂ) := by
  intro z; have hbC : (beta : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  have hp : z * (-I * ((beta⁻¹ : ℝ) : ℂ)) = 1 := by
    dsimp only [z]; push_cast
    rw [show I * (beta : ℂ) * (-I * (beta : ℂ)⁻¹) = -I ^ 2 * ((beta : ℂ) * (beta : ℂ)⁻¹) by ring,
      Complex.I_sq, mul_inv_cancel₀ hbC]; ring
  have hinv : z⁻¹ = -I * ((beta⁻¹ : ℝ) : ℂ) := (eq_inv_of_mul_eq_one_right hp).symm
  refine ⟨mul_ne_zero I_ne_zero hbC, hinv, by rw [hinv]; dsimp only [z]; push_cast; ring,
    by rw [hinv]; dsimp only [z]; push_cast; ring, ?_⟩
  rw [hinv]; dsimp only [z]; push_cast
  linear_combination ((beta : ℂ) ^ 2 + (beta : ℂ)⁻¹ ^ 2) * Complex.I_sq
private lemma im_sq_add_inv_sq_eq_zero_iff (lam : ℂ) :
    (lam ^ 2 + lam⁻¹ ^ 2).im = 0 ↔ lam.re = 0 ∨ lam.im = 0 ∨ ‖lam‖ = 1 := by
  set w : ℂ := lam ^ 2
  have him_w : w.im = 2 * (lam.re * lam.im) := by simp [w, sq, mul_im]; ring
  have him_sum : (lam ^ 2 + lam⁻¹ ^ 2).im = w.im * (1 - (Complex.normSq w)⁻¹) := by
    rw [inv_pow, add_im, inv_im]; ring
  have hnsq_iff : 1 - (Complex.normSq w)⁻¹ = 0 ↔ ‖lam‖ = 1 := by
    rw [sub_eq_zero, eq_comm, inv_eq_one, Complex.normSq_eq_norm_sq,
      show ‖w‖ ^ 2 = (‖lam‖ ^ 2) ^ 2 by rw [norm_pow], sq_eq_one_iff, sq_eq_one_iff]
    exact ⟨fun h ↦ (h.resolve_right (by nlinarith)).resolve_right
      (by linarith [norm_nonneg lam]), fun h ↦ Or.inl (Or.inl h)⟩
  rw [him_sum, mul_eq_zero, hnsq_iff, him_w, mul_eq_zero, mul_eq_zero]; simp [or_assoc]
private def InQuadruplet (w lam : ℂ) : Prop := lam = w ∨ lam = -w ∨ lam = w⁻¹ ∨ lam = -w⁻¹
private lemma characteristicP_eq_zero_iff_quadruplets {omega b : ℝ} {lam1 lam2 lam : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hlam : lam ≠ 0)
    (h1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (h2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    characteristicP omega b lam = 0 ↔ InQuadruplet lam1 lam ∨ InQuadruplet lam2 lam := by
  rw [characteristicP_eq_zero_iff_roots hlam1 hlam2 hlam h1 h2]; dsimp only [InQuadruplet]; tauto
private lemma characteristicP_root_pair {omega b : ℝ} {lam1 lam2 : ℂ}
    (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0)
    (hv1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (hv2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) :
    characteristicP omega b lam1 = 0 ∧ characteristicP omega b lam2 = 0 :=
  ⟨(characteristicP_eq_zero_iff_quadruplets h1 h2 h1 hv1 hv2).mpr (Or.inl (Or.inl rfl)),
   (characteristicP_eq_zero_iff_quadruplets h1 h2 h2 hv1 hv2).mpr (Or.inr (Or.inl rfl))⟩
private lemma inQuadruplet_sq_add_inv_sq {w lam : ℂ} (h : InQuadruplet w lam) :
    lam ^ 2 + lam⁻¹ ^ 2 = w ^ 2 + w⁻¹ ^ 2 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [add_comm]
private def cSqrt (w : ℂ) : ℂ :=
  ((Real.sqrt ((‖w‖ + w.re) / 2) : ℝ) : ℂ) +
    (if 0 ≤ w.im then (1 : ℂ) else -1) * I * ((Real.sqrt ((‖w‖ - w.re) / 2) : ℝ) : ℂ)
private lemma cSqrt_sq (w : ℂ) : cSqrt w ^ 2 = w := by
  have habs := Complex.abs_re_le_norm w
  have h1 : 0 ≤ (‖w‖ + w.re) / 2 := by linarith [(abs_le.mp habs).1]
  have h2 : 0 ≤ (‖w‖ - w.re) / 2 := by linarith [(abs_le.mp habs).2]
  set x : ℝ := Real.sqrt ((‖w‖ + w.re) / 2); set y : ℝ := Real.sqrt ((‖w‖ - w.re) / 2)
  have hx2 := Real.sq_sqrt h1; have hy2 := Real.sq_sqrt h2
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hxy : 2 * (x * y) = |w.im| := by
    have hmul : x * y = |w.im| / 2 := by
      dsimp only [x, y]; rw [← Real.sqrt_mul h1, show ((‖w‖ + w.re) / 2) * ((‖w‖ - w.re) / 2) =
        (w.im / 2) ^ 2 by linear_combination hnorm / 4, Real.sqrt_sq_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  unfold cSqrt; split_ifs with him
  · rw [one_mul, add_I_mul_sq, show x ^ 2 - y ^ 2 = w.re by linarith,
      show 2 * I * ((x * y : ℝ) : ℂ) = ((2 * (x * y) : ℝ) : ℂ) * I by push_cast; ring,
      hxy, abs_of_nonneg him, Complex.re_add_im]
  · push Not at him; have habs_im : |w.im| = -w.im := abs_of_neg him
    rw [show (x : ℂ) + -1 * I * (y : ℂ) = (x : ℂ) - I * (y : ℂ) by ring, sub_I_mul_sq,
      show x ^ 2 - y ^ 2 = w.re by linarith,
      show (w.re : ℂ) - 2 * I * ((x * y : ℝ) : ℂ) = (w.re : ℂ) + ((-2 * (x * y) : ℝ) : ℂ) * I by
        push_cast; ring, show -2 * (x * y) = w.im by linarith, Complex.re_add_im]
private lemma cSqrt_first_quadrant {w : ℂ} (him : 0 < w.im) (hnorm : 1 < ‖w‖) :
    0 < (cSqrt w).re ∧ 0 < (cSqrt w).im ∧ 1 < ‖cSqrt w‖ := by
  have hnorm_sq : w.re ^ 2 < ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [mul_pos him him]
  have habs_lt : |w.re| < ‖w‖ := Real.sqrt_sq_eq_abs w.re ▸ Real.sqrt_sq (norm_nonneg w) ▸
    Real.sqrt_lt_sqrt (sq_nonneg _) hnorm_sq
  have hcs : cSqrt w = ((Real.sqrt ((‖w‖ + w.re) / 2) : ℝ) : ℂ) +
      ((Real.sqrt ((‖w‖ - w.re) / 2) : ℝ) : ℂ) * I := by
    unfold cSqrt; rw [ite_eq_left_iff.mpr (fun h ↦ absurd him.le h)]; ring
  have hpos1 : 0 < (‖w‖ + w.re) / 2 := by linarith [(abs_lt.mp habs_lt).1]
  have hpos2 : 0 < (‖w‖ - w.re) / 2 := by linarith [(abs_lt.mp habs_lt).2]
  refine ⟨by rw [hcs]; simpa using Real.sqrt_pos.mpr hpos1,
    by rw [hcs]; simpa using Real.sqrt_pos.mpr hpos2, ?_⟩
  by_contra hle; push Not at hle
  have hsq : ‖cSqrt w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (cSqrt w)]
  rw [← norm_pow, cSqrt_sq] at hsq; linarith
private lemma vieta_of_real_pair_sums {omega b : ℝ} {lam1 lam2 : ℂ} (hb : 0 ≤ b)
    (hS1 : lam1 ^ 2 + lam1⁻¹ ^ 2 = 2 * ((omega + Real.sqrt b : ℝ) : ℂ))
    (hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = 2 * ((omega - Real.sqrt b : ℝ) : ℂ)) :
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) := by
  have hsbC : (Real.sqrt b : ℂ) ^ 2 = (b : ℂ) := by exact_mod_cast Real.sq_sqrt hb
  push_cast at hS1 hS2
  exact ⟨by linear_combination -hS1 - hS2, by rw [hS1, hS2]; linear_combination 4 * hsbC⟩
private lemma unitCircle_root_of_abs_lt_one {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1) :
    let theta := Real.arccos c / 2; let lam := Complex.exp (I * (theta : ℂ))
    0 < theta ∧ theta < Real.pi / 2 ∧ ‖lam‖ = 1 ∧ lam.re = Real.cos theta ∧
    lam.im = Real.sin theta ∧ 0 < lam.re ∧ 0 < lam.im ∧ lam ^ 2 + lam⁻¹ ^ 2 = 2 * (c : ℂ) := by
  intro theta lam
  have ht_pos : 0 < theta := by dsimp only [theta]; linarith [Real.arccos_pos.mpr hc2]
  have ht_lt : theta < Real.pi / 2 := by dsimp only [theta]; linarith [Real.arccos_lt_pi.mpr hc1]
  have hexp : lam = ((Real.cos theta : ℝ) : ℂ) + ((Real.sin theta : ℝ) : ℂ) * I := by
    dsimp only [lam]; rw [mul_comm I, Complex.exp_ofReal_mul_I]
  have hnorm : ‖lam‖ = 1 := by dsimp only [lam]; rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have hre : lam.re = Real.cos theta := by
    rw [hexp]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero]; ring
  have him : lam.im = Real.sin theta := by
    rw [hexp]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero]; ring
  have hsq1 : lam ^ 2 = ((c : ℝ) : ℂ) + ((Real.sin (Real.arccos c) : ℝ) : ℂ) * I := by
    have h1 : lam ^ 2 = Complex.exp (((Real.arccos c : ℝ) : ℂ) * I) := by
      dsimp only [lam, theta]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I, Real.cos_arccos hc1.le hc2.le]
  have hsum : lam ^ 2 + lam⁻¹ ^ 2 = 2 * (c : ℂ) := by
    rw [inv_pow, Complex.inv_eq_conj (by rw [norm_pow, hnorm, one_pow]), Complex.add_conj, hsq1]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero]; push_cast; ring
  exact ⟨ht_pos, ht_lt, hnorm, hre, him,
    hre ▸ Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩,
    him ▸ Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos]), hsum⟩
private lemma imag_root_of_lt_neg_one {c : ℝ} (hc : c < -1) :
    let beta := Real.sqrt (-(c + 1) / 2) + Real.sqrt (-(c - 1) / 2); let lam := I * (beta : ℂ)
    1 < beta ∧ lam.re = 0 ∧ lam.im = beta ∧ ‖lam‖ = beta ∧ lam ^ 2 + lam⁻¹ ^ 2 = 2 * (c : ℂ) := by
  intro beta lam; set u := Real.sqrt (-(c + 1) / 2); set v := Real.sqrt (-(c - 1) / 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_gt : 1 < v := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hb_gt : 1 < beta := by change 1 < u + v; linarith
  have hb_ne : beta ≠ 0 := by linarith
  have hv2 : v ^ 2 = -(c - 1) / 2 := Real.sq_sqrt (by linarith)
  have hu2 : u ^ 2 = -(c + 1) / 2 := Real.sq_sqrt (by linarith)
  have hinv : beta⁻¹ = v - u := by
    apply mul_right_cancel₀ hb_ne; rw [inv_mul_cancel₀ hb_ne]
    change 1 = (v - u) * (u + v); linear_combination hu2 - hv2
  have hsum_r : beta ^ 2 + beta⁻¹ ^ 2 = -2 * c := by
    rw [hinv]; change (u + v) ^ 2 + (v - u) ^ 2 = -2 * c; linear_combination 2 * hu2 + 2 * hv2
  rcases imag_axis_alg hb_ne with ⟨_, _, _, _, hS⟩
  exact ⟨hb_gt, by simp [lam], by simp [lam], norm_I_mul_of_pos (by linarith),
    by dsimp only [lam]; rw [hS, hsum_r]; push_cast; ring⟩
private lemma unit_quadruplet_locus {w lam : ℂ} (hw : ‖w‖ = 1) (hre : 0 < w.re) (him : 0 < w.im)
    (hmem : InQuadruplet w lam) : ‖lam‖ = 1 ∧ lam.re ≠ 0 ∧ lam.im ≠ 0 := by
  have hinv : w⁻¹ = starRingEnd ℂ w := Complex.inv_eq_conj hw
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨hw, hre.ne', him.ne'⟩
  · exact ⟨by simpa using hw, by simp [hre.ne'], by simp [him.ne']⟩
  · rw [hinv]; exact ⟨by simpa using hw, by simp [hre.ne'], by simp [him.ne']⟩
  · rw [hinv]; exact ⟨by simpa using hw, by simp [hre.ne'], by simp [him.ne']⟩
private lemma imag_quadruplet_locus {beta0 : ℝ} {lam : ℂ} (hb0 : 1 < beta0)
    (hmem : InQuadruplet (I * (beta0 : ℂ)) lam) : lam.re = 0 ∧ lam.im ≠ 0 ∧ ‖lam‖ ≠ 1 := by
  have hb0_pos : 0 < beta0 := by linarith
  have hinv_lt : beta0⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb0
  have hinv_pos : 0 < beta0⁻¹ := inv_pos.mpr hb0_pos
  rcases imag_axis_alg hb0_pos.ne' with ⟨_, hinv_eq, _, _, _⟩
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨by simp, by simp [hb0_pos.ne'], by rw [norm_I_mul_of_pos hb0_pos]; linarith⟩
  · exact ⟨by simp, by simp [hb0_pos.ne'], by rw [norm_neg, norm_I_mul_of_pos hb0_pos]; linarith⟩
  · rw [hinv_eq, show -I * ((beta0⁻¹ : ℝ) : ℂ) = -(I * ((beta0⁻¹ : ℝ) : ℂ)) by ring]
    exact ⟨by simp, by simp [hinv_pos.ne'], by rw [norm_neg, norm_I_mul_of_pos hinv_pos]; linarith⟩
  · rw [hinv_eq, show -(-I * ((beta0⁻¹ : ℝ) : ℂ)) = I * ((beta0⁻¹ : ℝ) : ℂ) by ring]
    exact ⟨by simp, by simp [hinv_pos.ne'], by rw [norm_I_mul_of_pos hinv_pos]; linarith⟩
private lemma regionIIA_bounds {b omega : ℝ} (hIIA : RegionIIA b omega) :
    0 < b ∧ 0 < Real.sqrt b ∧ -1 < omega + Real.sqrt b ∧ omega + Real.sqrt b < 1 ∧
    -1 < omega - Real.sqrt b ∧ omega - Real.sqrt b < 1 := by
  rcases (regionIIA_def b omega).mp hIIA with ⟨hb, hwm1, hw1, hbm, hbp⟩
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsb_m := (Real.sqrt_lt_sqrt hb.le hbm).trans_eq (Real.sqrt_sq (by linarith))
  have hsb_p := (Real.sqrt_lt_sqrt hb.le hbp).trans_eq (Real.sqrt_sq (by linarith))
  exact ⟨hb, hsb_pos, by linarith, by linarith, by linarith, by linarith⟩
private lemma regionIIB_bounds {b omega : ℝ} (hIIB : RegionIIB b omega) :
    0 < b ∧ -1 < omega + Real.sqrt b ∧ omega + Real.sqrt b < 1 ∧ omega - Real.sqrt b < -1 := by
  rcases (regionIIB_def b omega).mp hIIB with ⟨hbp, hbm, hw0⟩
  have hb : 0 < b := lt_of_le_of_lt (sq_nonneg _) hbp
  have hsb_m := (Real.sqrt_lt_sqrt hb.le hbm).trans_eq (Real.sqrt_sq (by linarith))
  have habs := (Real.sqrt_sq_eq_abs (1 + omega)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hbp)
  exact ⟨hb, by linarith [(abs_lt.mp habs).1], by linarith, by linarith [(abs_lt.mp habs).2]⟩

/-- Root classification in `RegionI`: for `b < 0`, there exist conjugate characteristic roots
`\lambda_1` and `\lambda_2 = \bar{\lambda}_1` outside `\mathbb{S}^1` in the open first/fourth
quadrants, and every nonzero root of `P(\lambda)` lies outside `\mathbb{R} \cup i\mathbb{R} \cup
\mathbb{S}^1`. -/
theorem prop_roots_regionI {b omega : ℝ} (hI : RegionI b omega) :
    (∃ lam1 lam2 : ℂ, 0 < lam1.re ∧ 0 < lam1.im ∧ 1 < ‖lam1‖ ∧ lam2 = starRingEnd ℂ lam1 ∧
      4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
      4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2)) ∧
    ∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 →
      lam.re ≠ 0 ∧ lam.im ≠ 0 ∧ ‖lam‖ ≠ 1 := by
  rw [regionI_def] at hI; refine ⟨?_, ?_⟩
  · let q : ℝ := Real.sqrt (-b); have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have hq_sq : (q : ℂ) ^ 2 = -(b : ℂ) := by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -b)
    let s : ℂ := (omega : ℂ) + (q : ℂ) * I
    let zPlus : ℂ := s + cSqrt (s ^ 2 - 1); let zMinus : ℂ := s - cSqrt (s ^ 2 - 1)
    have hprod : zPlus * zMinus = 1 := by
      dsimp only [zPlus, zMinus]; linear_combination -cSqrt_sq (s ^ 2 - 1)
    have hzMinus_eq : zMinus = zPlus⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hsum_pm : zPlus + zMinus = 2 * s := by dsimp only [zPlus, zMinus]; ring
    have hnorm_ne_one : ‖zPlus‖ ≠ 1 := fun h1 ↦ by
      have him0 : (zPlus + zMinus).im = 0 := by
        rw [hzMinus_eq, Complex.inv_eq_conj h1, Complex.add_conj, ofReal_im]
      rw [hsum_pm] at him0; have him_s : (2 * s).im = 2 * q := by simp [s]
      linarith
    let z : ℂ := if 1 < ‖zPlus‖ then zPlus else zMinus
    have hz_props : 1 < ‖z‖ ∧ z + z⁻¹ = 2 * s := by
      unfold z; split_ifs with hgt
      · exact ⟨hgt, by rw [← hzMinus_eq, hsum_pm]⟩
      · have hlt : ‖zPlus‖ < 1 := lt_of_le_of_ne (not_lt.mp hgt) hnorm_ne_one
        have hnorm_prod : ‖zPlus‖ * ‖zMinus‖ = 1 := by rw [← norm_mul, hprod, norm_one]
        have hzp : zPlus ≠ 0 := left_ne_zero_of_mul_eq_one hprod
        exact ⟨by nlinarith [norm_pos_iff.mpr hzp, norm_nonneg zMinus],
          by rw [(eq_inv_of_mul_eq_one_left hprod).symm]; linear_combination hsum_pm⟩
    rcases hz_props with ⟨hz_norm, hz_sum⟩
    have hz_im : 0 < z.im := by
      have hnsq_gt : 1 < Complex.normSq z := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      have him_eq : (z + z⁻¹).im = z.im * (1 - (Complex.normSq z)⁻¹) := by
        rw [add_im, inv_im]; ring
      have him_rhs : (z + z⁻¹).im = 2 * q := by rw [hz_sum]; simp [s]
      nlinarith [sub_pos.mpr (inv_lt_one_of_one_lt₀ hnsq_gt)]
    let lam1 : ℂ := cSqrt z; let lam2 : ℂ := starRingEnd ℂ lam1
    rcases cSqrt_first_quadrant hz_im hz_norm with ⟨hre1, him1, hnorm1⟩
    have hS1 : lam1 ^ 2 + lam1⁻¹ ^ 2 = 2 * s := by rw [inv_pow, cSqrt_sq z, hz_sum]
    have hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = 2 * ((omega : ℂ) - (q : ℂ) * I) := by
      dsimp only [lam2]; rw [← map_pow, ← map_inv₀, ← map_pow, ← map_add, hS1]
      simp only [s, map_mul, map_add, map_ofNat, conj_ofReal, conj_I]; ring
    refine ⟨lam1, lam2, hre1, him1, hnorm1, rfl,
      by dsimp only [s] at hS1; linear_combination -hS1 - hS2, ?_⟩
    rw [hS1, hS2]; dsimp only [s]; linear_combination 4 * (q : ℂ) ^ 2 * Complex.I_sq - 4 * hq_sq
  · intro lam _ hP
    have him_ne : (lam ^ 2 + lam⁻¹ ^ 2).im ≠ 0 := fun h0 ↦ by
      rw [characteristicP_def, div_eq_mul_inv (1 : ℂ) (lam ^ 2), one_mul, ← inv_pow] at hP
      let t : ℝ := (lam ^ 2 + lam⁻¹ ^ 2).re
      have ht : lam ^ 2 + lam⁻¹ ^ 2 = (t : ℂ) := Complex.ext rfl (h0.trans (ofReal_im t).symm)
      rw [ht, show (1 / 4 : ℂ) * ((t : ℂ) - 2 * (omega : ℂ)) ^ 2 - (b : ℂ) =
        (((1 / 4 : ℝ) * (t - 2 * omega) ^ 2 - b : ℝ) : ℂ) by push_cast; ring] at hP
      have hre := congrArg re hP; rw [ofReal_re, zero_re] at hre
      linarith [show 0 ≤ (1 / 4 : ℝ) * (t - 2 * omega) ^ 2 by positivity]
    rwa [Ne, im_sq_add_inv_sq_eq_zero_iff lam, not_or, not_or] at him_ne

/-- Root classification in `RegionIIA`: `\lambda_{1,2} = e^{i\theta_{1,2}}` with
`\theta_{1,2} = \frac{1}{2}\arccos(\omega \pm \sqrt{b})` satisfy `0 < \theta_1 < \theta_2 < \pi/2`
and `\lambda_1 \neq \lambda_2` on `\mathbb{S}^1`, and every nonzero root of `P(\lambda)` lies on
`\mathbb{S}^1 \setminus (\mathbb{R} \cup i\mathbb{R})`. -/
theorem prop_roots_regionIIA {b omega : ℝ} (hIIA : RegionIIA b omega) :
    let theta1 := Real.arccos (omega + Real.sqrt b) / 2
    let theta2 := Real.arccos (omega - Real.sqrt b) / 2
    let lam1 := Complex.exp (I * (theta1 : ℂ)); let lam2 := Complex.exp (I * (theta2 : ℂ))
    0 < theta1 ∧ theta1 < theta2 ∧ theta2 < Real.pi / 2 ∧ ‖lam1‖ = 1 ∧ ‖lam2‖ = 1 ∧
    0 < lam1.re ∧ 0 < lam1.im ∧ 0 < lam2.re ∧ 0 < lam2.im ∧ lam1 ≠ lam2 ∧
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    (∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 →
      ‖lam‖ = 1 ∧ lam.re ≠ 0 ∧ lam.im ≠ 0) := by
  intro theta1 theta2 lam1 lam2
  rcases regionIIA_bounds hIIA with ⟨hb, hsb_pos, hc1_lo, hc1_hi, hc2_lo, hc2_hi⟩
  rcases unitCircle_root_of_abs_lt_one hc1_lo hc1_hi with
    ⟨ht1_pos, ht1_lt, hnorm1, hre1_eq, _, hre1, him1, hS1⟩
  rcases unitCircle_root_of_abs_lt_one hc2_lo hc2_hi with
    ⟨ht2_pos, ht2_lt, hnorm2, hre2_eq, _, hre2, him2, hS2⟩
  have ht12 : theta1 < theta2 := by
    dsimp only [theta1, theta2]
    linarith [Real.strictAntiOn_arccos ⟨hc2_lo.le, hc2_hi.le⟩ ⟨hc1_lo.le, hc1_hi.le⟩
      (by linarith : omega - Real.sqrt b < omega + Real.sqrt b)]
  have hne12 : lam1 ≠ lam2 := fun heq ↦ by
    have ht1_le : theta1 ≤ Real.pi := le_of_lt (ht1_lt.trans (by linarith [Real.pi_pos]))
    have ht2_le : theta2 ≤ Real.pi := le_of_lt (ht2_lt.trans (by linarith [Real.pi_pos]))
    have hcos_lt := Real.strictAntiOn_cos ⟨ht1_pos.le, ht1_le⟩ ⟨ht2_pos.le, ht2_le⟩ ht12
    have hre_eq := congrArg re heq
    change lam1.re = Real.cos theta1 at hre1_eq; change lam2.re = Real.cos theta2 at hre2_eq
    linarith
  rcases vieta_of_real_pair_sums hb.le hS1 hS2 with ⟨hv1, hv2⟩
  refine ⟨ht1_pos, ht12, ht2_lt, hnorm1, hnorm2, hre1, him1, hre2, him2, hne12, hv1, hv2,
    fun lam hlam hP ↦ ?_⟩
  rcases (characteristicP_eq_zero_iff_quadruplets (exp_ne_zero _) (exp_ne_zero _)
    hlam hv1 hv2).mp hP with h1 | h2
  · exact unit_quadruplet_locus hnorm1 hre1 him1 h1
  · exact unit_quadruplet_locus hnorm2 hre2 him2 h2

/-- Root classification in `RegionIIB`: `\lambda_1 = e^{i\theta_1} \in \mathbb{S}^1 \setminus
(\mathbb{R} \cup i\mathbb{R})` and `\lambda_2 = i\beta_2 \in i\mathbb{R} \setminus (\mathbb{R}
\cup \mathbb{S}^1)` (`\beta_2 > 1`), and every nonzero root lies on one of these two loci. -/
theorem prop_roots_regionIIB {b omega : ℝ} (hIIB : RegionIIB b omega) :
    let theta1 := Real.arccos (omega + Real.sqrt b) / 2
    let beta2 := Real.sqrt (-(omega - Real.sqrt b + 1) / 2) +
      Real.sqrt (-(omega - Real.sqrt b - 1) / 2)
    let lam1 := Complex.exp (I * (theta1 : ℂ)); let lam2 := I * (beta2 : ℂ)
    0 < theta1 ∧ theta1 < Real.pi / 2 ∧ ‖lam1‖ = 1 ∧ 0 < lam1.re ∧ 0 < lam1.im ∧
    1 < beta2 ∧ lam2.re = 0 ∧ lam2.im = beta2 ∧ ‖lam2‖ ≠ 1 ∧
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    (∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 →
      (‖lam‖ = 1 ∧ lam.re ≠ 0 ∧ lam.im ≠ 0) ∨ (lam.re = 0 ∧ lam.im ≠ 0 ∧ ‖lam‖ ≠ 1)) := by
  intro theta1 beta2 lam1 lam2
  rcases regionIIB_bounds hIIB with ⟨hb, hc1_lo, hc1_hi, hc2_lt⟩
  rcases unitCircle_root_of_abs_lt_one hc1_lo hc1_hi with
    ⟨ht1_pos, ht1_lt, hnorm1, _, _, hre1, him1, hS1⟩
  rcases imag_root_of_lt_neg_one hc2_lt with ⟨hb2_gt, hre2, him2, hnorm2, hS2⟩
  rcases vieta_of_real_pair_sums hb.le hS1 hS2 with ⟨hv1, hv2⟩
  have hlam2_ne : lam2 ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
  refine ⟨ht1_pos, ht1_lt, hnorm1, hre1, him1, hb2_gt, hre2, him2, by linarith, hv1, hv2,
    fun lam hlam hP ↦ ?_⟩
  rcases (characteristicP_eq_zero_iff_quadruplets (exp_ne_zero _) hlam2_ne hlam hv1 hv2).mp hP with
    h1 | h2
  · exact Or.inl (unit_quadruplet_locus hnorm1 hre1 him1 h1)
  · exact Or.inr (imag_quadruplet_locus hb2_gt h2)

/-- Root classification in `RegionIII`: `\lambda_{1,2} = i\beta_{1,2}` satisfy
`1 < \beta_1 < \beta_2`, and every nonzero root of `P(\lambda)` lies on
`i\mathbb{R} \setminus (\mathbb{R} \cup \mathbb{S}^1)`. -/
theorem prop_roots_regionIII {b omega : ℝ} (hIII : RegionIII b omega) :
    let beta1 := Real.sqrt (-(omega + Real.sqrt b + 1) / 2) +
      Real.sqrt (-(omega + Real.sqrt b - 1) / 2)
    let beta2 := Real.sqrt (-(omega - Real.sqrt b + 1) / 2) +
      Real.sqrt (-(omega - Real.sqrt b - 1) / 2)
    let lam1 := I * (beta1 : ℂ); let lam2 := I * (beta2 : ℂ)
    1 < beta1 ∧ beta1 < beta2 ∧
    lam1.re = 0 ∧ lam1.im = beta1 ∧ ‖lam1‖ ≠ 1 ∧ lam2.re = 0 ∧ lam2.im = beta2 ∧ ‖lam2‖ ≠ 1 ∧
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    (∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 →
      lam.re = 0 ∧ lam.im ≠ 0 ∧ ‖lam‖ ≠ 1) := by
  intro beta1 beta2 lam1 lam2
  rcases (regionIII_def b omega).mp hIII with ⟨hb, hbp, hwm1⟩
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsb_lt : Real.sqrt b < -(1 + omega) := by
    rw [show (1 + omega) ^ 2 = (-(1 + omega)) ^ 2 by ring] at hbp
    exact (Real.sqrt_lt_sqrt hb.le hbp).trans_eq (Real.sqrt_sq (by linarith))
  rcases imag_root_of_lt_neg_one (by linarith : omega + Real.sqrt b < -1) with
    ⟨hb1_gt, hre1, him1, hnorm1, hS1⟩
  rcases imag_root_of_lt_neg_one (by linarith : omega - Real.sqrt b < -1) with
    ⟨hb2_gt, hre2, him2, hnorm2, hS2⟩
  have hb12 : beta1 < beta2 := by
    dsimp only [beta1, beta2]
    linarith [Real.sqrt_lt_sqrt (by linarith)
        (by linarith : -(omega + Real.sqrt b + 1) / 2 < -(omega - Real.sqrt b + 1) / 2),
      Real.sqrt_lt_sqrt (by linarith)
        (by linarith : -(omega + Real.sqrt b - 1) / 2 < -(omega - Real.sqrt b - 1) / 2)]
  rcases vieta_of_real_pair_sums hb.le hS1 hS2 with ⟨hv1, hv2⟩
  have hlam1_ne : lam1 ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
  have hlam2_ne : lam2 ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
  refine ⟨hb1_gt, hb12, hre1, him1, by linarith, hre2, him2, by linarith, hv1, hv2,
    fun lam hlam hP ↦ ?_⟩
  rcases (characteristicP_eq_zero_iff_quadruplets hlam1_ne hlam2_ne hlam hv1 hv2).mp hP with h1 | h2
  · exact imag_quadruplet_locus hb1_gt h1
  · exact imag_quadruplet_locus hb2_gt h2

/-! ### Explicit Regional Parameterizations and Boundary Bifurcations -/

private lemma mul_conj_complex (X Y : ℂ) : (X + I * Y) * (X - I * Y) = X ^ 2 + Y ^ 2 := by
  linear_combination -Y ^ 2 * Complex.I_sq
private lemma neg_quarter_mul_I_sq (z : ℂ) : -(1 / 4 : ℂ) * (I * z) ^ 2 = z ^ 2 / 4 := by
  linear_combination -(1 / 4 : ℂ) * z ^ 2 * Complex.I_sq
private lemma sq_div_four_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : x ^ 2 / 4 < y ^ 2 / 4 := by
  nlinarith
private lemma sq_eq_sub_inv_sq {x : ℝ} (hx : x ≠ 0) : x ^ 2 = (x - x⁻¹) ^ 2 + 2 - x⁻¹ ^ 2 := by
  field_simp [hx]; ring
private lemma unit_circle_alg {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    let z : ℂ := (a : ℂ) + I * (b : ℂ)
    z ≠ 0 ∧ z - z⁻¹ = I * ((2 * b : ℝ) : ℂ) ∧ z + z⁻¹ = ((2 * a : ℝ) : ℂ) ∧
    z ^ 2 + z⁻¹ ^ 2 = ((2 * (a ^ 2 - b ^ 2) : ℝ) : ℂ) := by
  intro z
  have hp : z * ((a : ℂ) - I * (b : ℂ)) = 1 := by
    dsimp only [z]; rw [mul_conj_re_im, h, ofReal_one]
  have hinv : z⁻¹ = (a : ℂ) - I * (b : ℂ) := (eq_inv_of_mul_eq_one_right hp).symm
  refine ⟨left_ne_zero_of_mul_eq_one hp, by rw [hinv]; dsimp only [z]; push_cast; ring,
    by rw [hinv]; dsimp only [z]; push_cast; ring, ?_⟩
  rw [hinv]; dsimp only [z]; rw [add_I_mul_sq, sub_I_mul_sq]; push_cast; ring
private lemma vieta_of_pair_real (omega b : ℝ) {s1 s2 : ℝ} {lam1 lam2 : ℂ}
    (hS1 : lam1 ^ 2 + lam1⁻¹ ^ 2 = (s1 : ℂ)) (hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = (s2 : ℂ))
    (hw : 4 * omega = s1 + s2) (hb : 4 * omega ^ 2 - 4 * b = s1 * s2) :
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) :=
  ⟨by rw [show lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 =
        (lam1 ^ 2 + lam1⁻¹ ^ 2) + (lam2 ^ 2 + lam2⁻¹ ^ 2) by ring, hS1, hS2]; exact_mod_cast hw,
   by rw [hS1, hS2]; exact_mod_cast hb⟩
private lemma kamchatnov_of_diffs {lam1 lam2 a1 b1 a2 b2 : ℂ}
    (hA1 : lam1 - lam1⁻¹ = a1) (hB1 : lam1 + lam1⁻¹ = b1)
    (hA2 : lam2 - lam2⁻¹ = a2) (hB2 : lam2 + lam2⁻¹ = b2) :
    kamchatnovU1 lam1 lam2 = -(1 / 4 : ℂ) * (a1 - a2) ^ 2 ∧
    kamchatnovU2 lam1 lam2 = -(1 / 4 : ℂ) * (b1 - b2) ^ 2 ∧
    kamchatnovU3 lam1 lam2 = -(1 / 4 : ℂ) * (a1 + a2) ^ 2 ∧
    kamchatnovU4 lam1 lam2 = -(1 / 4 : ℂ) * (b1 + b2) ^ 2 :=
  ⟨by rw [kamchatnovU1_def, show lam1 - lam1⁻¹ - lam2 + lam2⁻¹ =
        (lam1 - lam1⁻¹) - (lam2 - lam2⁻¹) by ring, hA1, hA2],
   by rw [kamchatnovU2_def, show lam1 + lam1⁻¹ - lam2 - lam2⁻¹ =
        (lam1 + lam1⁻¹) - (lam2 + lam2⁻¹) by ring, hB1, hB2],
   by rw [kamchatnovU3_def, show lam1 - lam1⁻¹ + lam2 - lam2⁻¹ =
        (lam1 - lam1⁻¹) + (lam2 - lam2⁻¹) by ring, hA1, hA2],
   by rw [kamchatnovU4_def, show lam1 + lam1⁻¹ + lam2 + lam2⁻¹ =
        (lam1 + lam1⁻¹) + (lam2 + lam2⁻¹) by ring, hB1, hB2]⟩
private lemma quarticRReal_of_kamchatnov_perm {omega b u1 u2 u3 u4 : ℝ} {lam1 lam2 : ℂ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (hv1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2)
    (hv2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2))
    (hperm : ∀ z : ℂ, (z - kamchatnovU1 lam1 lam2) * (z - kamchatnovU2 lam1 lam2) *
      (z - kamchatnovU3 lam1 lam2) * (z - kamchatnovU4 lam1 lam2) =
      (z - (u1 : ℂ)) * (z - (u2 : ℂ)) * (z - (u3 : ℂ)) * (z - (u4 : ℂ)))
    (xi : ℝ) : quarticRReal omega b xi = (xi - u1) * (xi - u2) * (xi - u3) * (xi - u4) := by
  have h := quarticR_eq_prod_kamchatnov hlam1 hlam2 hv1 hv2 (xi : ℂ)
  rw [quarticR_ofReal, hperm] at h; exact_mod_cast h

/-- Explicit parameterization in `RegionI` for `\lambda_{1,2} = \alpha_1 \pm i\beta_1` with
`\alpha_1 \neq 0`, `\beta_1 \neq 0`, and `\alpha_1^2 + \beta_1^2 \neq 1`, yielding four real roots
`u_4 < u_3 < 0 < u_2 < u_1` of `quarticRReal`. -/
theorem sec61_parameterization {alpha1 beta1 : ℝ}
    (ha : alpha1 ≠ 0) (hb1 : beta1 ≠ 0) (hr : alpha1 ^ 2 + beta1 ^ 2 ≠ 1) :
    let r2 : ℝ := alpha1 ^ 2 + beta1 ^ 2
    let lam1 : ℂ := (alpha1 : ℂ) + I * (beta1 : ℂ); let lam2 : ℂ := (alpha1 : ℂ) - I * (beta1 : ℂ)
    let omega : ℝ := (alpha1 ^ 2 - beta1 ^ 2) * (r2 ^ 2 + 1) / (2 * r2 ^ 2)
    let b : ℝ := -((r2 - 1) ^ 2 * (r2 + 1) ^ 2 * beta1 ^ 2 * alpha1 ^ 2) / r2 ^ 4
    let u1 : ℝ := beta1 ^ 2 * (r2 + 1) ^ 2 / r2 ^ 2; let u2 : ℝ := beta1 ^ 2 * (r2 - 1) ^ 2 / r2 ^ 2
    let u3 : ℝ := -(alpha1 ^ 2 * (r2 - 1) ^ 2 / r2 ^ 2)
    let u4 : ℝ := -(alpha1 ^ 2 * (r2 + 1) ^ 2 / r2 ^ 2)
    RegionI b omega ∧ 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    kamchatnovU1 lam1 lam2 = (u1 : ℂ) ∧ kamchatnovU2 lam1 lam2 = (u2 : ℂ) ∧
    kamchatnovU3 lam1 lam2 = (u3 : ℂ) ∧ kamchatnovU4 lam1 lam2 = (u4 : ℂ) ∧
    u4 < u3 ∧ u3 < 0 ∧ 0 < u2 ∧ u2 < u1 ∧
    ∀ xi : ℝ, quarticRReal omega b xi = (xi - u1) * (xi - u2) * (xi - u3) * (xi - u4) := by
  intro r2 lam1 lam2 omega b u1 u2 u3 u4
  have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
  have hr2_ne : (r2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr2_pos.ne'
  have hr_sub : r2 - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hprod : lam1 * lam2 = (r2 : ℂ) := mul_conj_re_im alpha1 beta1
  have hlam1_ne : lam1 ≠ 0 := fun h0 ↦ hr2_ne (by rw [← hprod, h0, zero_mul])
  have hlam2_ne : lam2 ≠ 0 := fun h0 ↦ hr2_ne (by rw [← hprod, h0, mul_zero])
  have hinv1 : lam1⁻¹ = lam2 / (r2 : ℂ) :=
    (eq_inv_of_mul_eq_one_right (by rw [mul_div_assoc', hprod, div_self hr2_ne])).symm
  have hinv2 : lam2⁻¹ = lam1 / (r2 : ℂ) :=
    (eq_inv_of_mul_eq_one_right (by rw [mul_div_assoc', mul_comm, hprod, div_self hr2_ne])).symm
  let X : ℂ := (((alpha1 ^ 2 - beta1 ^ 2) * (r2 ^ 2 + 1) : ℝ) : ℂ) / (r2 : ℂ) ^ 2
  let Y : ℂ := ((2 * alpha1 * beta1 * (r2 ^ 2 - 1) : ℝ) : ℂ) / (r2 : ℂ) ^ 2
  have hS1 : lam1 ^ 2 + lam1⁻¹ ^ 2 = X + I * Y := by
    rw [hinv1, div_pow]; dsimp only [lam1, lam2, X, Y]
    rw [add_I_mul_sq, sub_I_mul_sq]; push_cast; field_simp [hr2_ne]; ring
  have hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = X - I * Y := by
    rw [hinv2, div_pow]; dsimp only [lam1, lam2, X, Y]
    rw [add_I_mul_sq, sub_I_mul_sq]; push_cast; field_simp [hr2_ne]; ring
  have hv1 : 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 := by
    rw [show lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) + (lam2 ^ 2 + lam2⁻¹ ^ 2) by ring, hS1, hS2]
    dsimp only [omega, X]; push_cast; field_simp [hr2_ne]; ring
  have hv2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) := by
    rw [hS1, hS2, mul_conj_complex]; dsimp only [omega, b, X, Y]; push_cast; field_simp [hr2_ne]
    ring
  have hsub : lam1 - lam2 = I * (2 * (beta1 : ℂ)) := by dsimp only [lam1, lam2]; ring
  have hadd : lam1 + lam2 = 2 * (alpha1 : ℂ) := by dsimp only [lam1, lam2]; ring
  have hk1 : kamchatnovU1 lam1 lam2 = (u1 : ℂ) := by
    rw [kamchatnovU1_def, show lam1 - lam1⁻¹ - lam2 + lam2⁻¹ =
      (lam1 - lam2) * (1 + 1 / (r2 : ℂ)) by rw [hinv1, hinv2]; ring, hsub, mul_assoc,
      neg_quarter_mul_I_sq]; dsimp only [u1]; push_cast; field_simp [hr2_ne]; ring
  have hk2 : kamchatnovU2 lam1 lam2 = (u2 : ℂ) := by
    rw [kamchatnovU2_def, show lam1 + lam1⁻¹ - lam2 - lam2⁻¹ =
      (lam1 - lam2) * (1 - 1 / (r2 : ℂ)) by rw [hinv1, hinv2]; ring, hsub, mul_assoc,
      neg_quarter_mul_I_sq]; dsimp only [u2]; push_cast; field_simp [hr2_ne]; ring
  have hk3 : kamchatnovU3 lam1 lam2 = (u3 : ℂ) := by
    rw [kamchatnovU3_def, show lam1 - lam1⁻¹ + lam2 - lam2⁻¹ =
      (lam1 + lam2) * (1 - 1 / (r2 : ℂ)) by rw [hinv1, hinv2]; ring, hadd]
    dsimp only [u3]; push_cast; field_simp [hr2_ne]; ring
  have hk4 : kamchatnovU4 lam1 lam2 = (u4 : ℂ) := by
    rw [kamchatnovU4_def, show lam1 + lam1⁻¹ + lam2 + lam2⁻¹ =
      (lam1 + lam2) * (1 + 1 / (r2 : ℂ)) by rw [hinv1, hinv2]; ring, hadd]
    dsimp only [u4]; push_cast; field_simp [hr2_ne]; ring
  have hdiff_sq : (r2 - 1) ^ 2 < (r2 + 1) ^ 2 := by nlinarith
  exact ⟨by rw [regionI_def]; dsimp only [b]
            exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity),
    hv1, hv2, hk1, hk2, hk3, hk4,
    by dsimp only [u3, u4]; rw [neg_lt_neg_iff]
       exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdiff_sq (by positivity))
         (by positivity),
    by dsimp only [u3]; exact neg_neg_of_pos (by positivity), by dsimp only [u2]; positivity,
    by dsimp only [u1, u2]
       exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdiff_sq (by positivity))
         (by positivity),
    quarticRReal_of_kamchatnov_perm hlam1_ne hlam2_ne hv1 hv2 (fun z ↦ by rw [hk1, hk2, hk3, hk4])⟩

/-- Explicit parameterization in `RegionIIA` for distinct first-quadrant unit-circle roots
`\lambda_{1,2} = \alpha_{1,2} + i\beta_{1,2}`, yielding four real roots `u_4 < u_3 < 0 < u_2 < u_1`
of `quarticRReal`. -/
theorem sec62_parameterization {alpha1 beta1 alpha2 beta2 : ℝ}
    (ha1 : 0 < alpha1) (hb1 : 0 < beta1) (ha2 : 0 < alpha2) (hb2 : 0 < beta2)
    (hu1_norm : alpha1 ^ 2 + beta1 ^ 2 = 1) (hu2_norm : alpha2 ^ 2 + beta2 ^ 2 = 1)
    (hne : alpha1 ≠ alpha2) :
    let lam1 : ℂ := (alpha1 : ℂ) + I * (beta1 : ℂ); let lam2 : ℂ := (alpha2 : ℂ) + I * (beta2 : ℂ)
    let omega : ℝ := (alpha1 ^ 2 + alpha2 ^ 2 - beta1 ^ 2 - beta2 ^ 2) / 2
    let b : ℝ := (beta1 ^ 2 - beta2 ^ 2) ^ 2
    let u1 : ℝ := (beta1 + beta2) ^ 2; let u2 : ℝ := (beta1 - beta2) ^ 2
    let u3 : ℝ := -(alpha1 - alpha2) ^ 2; let u4 : ℝ := -(alpha1 + alpha2) ^ 2
    b = -(alpha1 ^ 2 - alpha2 ^ 2) * (beta1 ^ 2 - beta2 ^ 2) ∧ RegionIIA b omega ∧
    4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    kamchatnovU3 lam1 lam2 = (u1 : ℂ) ∧ kamchatnovU1 lam1 lam2 = (u2 : ℂ) ∧
    kamchatnovU2 lam1 lam2 = (u3 : ℂ) ∧ kamchatnovU4 lam1 lam2 = (u4 : ℂ) ∧
    u4 < u3 ∧ u3 < 0 ∧ 0 < u2 ∧ u2 < u1 ∧
    ∀ xi : ℝ, quarticRReal omega b xi = (xi - u1) * (xi - u2) * (xi - u3) * (xi - u4) := by
  intro lam1 lam2 omega b u1 u2 u3 u4
  have ha1_sq : alpha1 ^ 2 = 1 - beta1 ^ 2 := by linarith
  have ha2_sq : alpha2 ^ 2 = 1 - beta2 ^ 2 := by linarith
  have hb1_sq : beta1 ^ 2 = 1 - alpha1 ^ 2 := by linarith
  have hb2_sq : beta2 ^ 2 = 1 - alpha2 ^ 2 := by linarith
  rcases unit_circle_alg hu1_norm with ⟨hlam1_ne, hA1, hB1, hS1⟩
  rcases unit_circle_alg hu2_norm with ⟨hlam2_ne, hA2, hB2, hS2⟩
  have ha_sub : alpha1 - alpha2 ≠ 0 := sub_ne_zero.mpr hne
  have hb_sq_ne : beta1 ^ 2 - beta2 ^ 2 ≠ 0 := by
    rw [hb1_sq, hb2_sq, show 1 - alpha1 ^ 2 - (1 - alpha2 ^ 2) =
      -(alpha1 - alpha2) * (alpha1 + alpha2) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr ha_sub) (by positivity)
  have hb_ne : beta1 - beta2 ≠ 0 := fun h0 ↦ hb_sq_ne (by rw [sub_eq_zero.mp h0, sub_self])
  have hIIA : RegionIIA b omega := by
    rw [regionIIA_def]
    have hw_b : omega = 1 - beta1 ^ 2 - beta2 ^ 2 := by
      dsimp only [omega]; rw [ha1_sq, ha2_sq]; ring
    have hw_a : omega = alpha1 ^ 2 + alpha2 ^ 2 - 1 := by
      dsimp only [omega]; rw [hb1_sq, hb2_sq]; ring
    exact ⟨by dsimp only [b]; positivity, by linarith [sq_pos_of_pos ha1, sq_pos_of_pos ha2],
      by linarith [sq_pos_of_pos hb1, sq_pos_of_pos hb2],
      by have : (1 - omega) ^ 2 - b = 4 * beta1 ^ 2 * beta2 ^ 2 := by
           rw [hw_b]; dsimp only [b]; ring
         linarith [show 0 < 4 * beta1 ^ 2 * beta2 ^ 2 by positivity],
      by have : (1 + omega) ^ 2 - b = 4 * alpha1 ^ 2 * alpha2 ^ 2 := by
           rw [hw_a]; dsimp only [b]; rw [hb1_sq, hb2_sq]; ring
         linarith [show 0 < 4 * alpha1 ^ 2 * alpha2 ^ 2 by positivity]⟩
  rcases vieta_of_pair_real omega b hS1 hS2 (by dsimp only [omega]; ring)
    (by dsimp only [omega, b]; rw [ha1_sq, ha2_sq]; ring) with ⟨hv1, hv2⟩
  rcases kamchatnov_of_diffs hA1 hB1 hA2 hB2 with ⟨hk1', hk2', hk3', hk4'⟩
  have hk1 : kamchatnovU1 lam1 lam2 = (u2 : ℂ) := by
    rw [hk1', ← mul_sub, neg_quarter_mul_I_sq]; dsimp only [u2]; push_cast; ring
  have hk2 : kamchatnovU2 lam1 lam2 = (u3 : ℂ) := by rw [hk2']; dsimp only [u3]; push_cast; ring
  have hk3 : kamchatnovU3 lam1 lam2 = (u1 : ℂ) := by
    rw [hk3', ← mul_add, neg_quarter_mul_I_sq]; dsimp only [u1]; push_cast; ring
  have hk4 : kamchatnovU4 lam1 lam2 = (u4 : ℂ) := by rw [hk4']; dsimp only [u4]; push_cast; ring
  exact ⟨by dsimp only [b]; rw [ha1_sq, ha2_sq]; ring, hIIA, hv1, hv2, hk3, hk1, hk2, hk4,
    by dsimp only [u3, u4]; linarith [mul_pos ha1 ha2],
    by dsimp only [u3]; exact neg_neg_of_pos (by positivity), by dsimp only [u2]; positivity,
    by dsimp only [u1, u2]; linarith [mul_pos hb1 hb2],
    quarticRReal_of_kamchatnov_perm hlam1_ne hlam2_ne hv1 hv2
      (fun z ↦ by rw [hk1, hk2, hk3, hk4]; ring)⟩

/-- Explicit parameterization in `RegionIIB` for `\lambda_1 = \alpha_1 + i\beta_1 \in \mathbb{S}^1`
(`\alpha_1, \beta_1 > 0`) and `\lambda_2 = i\beta_2` (`\beta_2 > 1`), yielding real roots
`0 < u_2 < u_1` and conjugate nonreal roots `\gamma \pm i\eta` (`\eta > 0`) of `quarticRReal`. -/
theorem sec63_parameterization {alpha1 beta1 beta2 : ℝ}
    (ha1 : 0 < alpha1) (hb1 : 0 < beta1) (hu1_norm : alpha1 ^ 2 + beta1 ^ 2 = 1)
    (hb2 : 1 < beta2) :
    let lam1 : ℂ := (alpha1 : ℂ) + I * (beta1 : ℂ); let lam2 : ℂ := I * (beta2 : ℂ)
    let omega : ℝ := -(beta2 ^ 2 + beta2⁻¹ ^ 2 - 2 * alpha1 ^ 2 + 2 * beta1 ^ 2) / 4
    let b : ℝ := (beta2 ^ 2 + beta2⁻¹ ^ 2 + 2 - 4 * beta1 ^ 2) ^ 2 / 16
    let u1 : ℝ := (2 * beta1 + beta2 + beta2⁻¹) ^ 2 / 4
    let u2 : ℝ := (2 * beta1 - beta2 - beta2⁻¹) ^ 2 / 4
    let gamma : ℝ := -alpha1 ^ 2 + (beta2 - beta2⁻¹) ^ 2 / 4
    let eta : ℝ := alpha1 * (beta2 - beta2⁻¹)
    RegionIIB b omega ∧ 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    kamchatnovU3 lam1 lam2 = (u1 : ℂ) ∧ kamchatnovU1 lam1 lam2 = (u2 : ℂ) ∧
    kamchatnovU2 lam1 lam2 = (gamma : ℂ) + I * (eta : ℂ) ∧
    kamchatnovU4 lam1 lam2 = (gamma : ℂ) - I * (eta : ℂ) ∧ 0 < u2 ∧ u2 < u1 ∧ 0 < eta ∧
    ∀ xi : ℝ, quarticRReal omega b xi = (xi - u1) * (xi - u2) * ((xi - gamma) ^ 2 + eta ^ 2) := by
  intro lam1 lam2 omega b u1 u2 gamma eta
  have ha1_sq : alpha1 ^ 2 = 1 - beta1 ^ 2 := by linarith
  have hb2_pos : 0 < beta2 := by linarith
  have hb2_ne : beta2 ≠ 0 := hb2_pos.ne'
  rcases unit_circle_alg hu1_norm with ⟨hlam1_ne, hA1, hB1, hS1⟩
  rcases imag_axis_alg hb2_ne with ⟨hlam2_ne, _, hA2, hB2, hS2⟩
  have hdiff_pos : 0 < beta2 - beta2⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hb2]
  have hM_gt : 2 < beta2 ^ 2 + beta2⁻¹ ^ 2 := by
    linarith [sq_eq_sub_inv_sq hb2_ne, sq_pos_of_pos hdiff_pos]
  have hsum_gt : 2 < beta2 + beta2⁻¹ := by
    have hid : beta2 + beta2⁻¹ - 2 = (beta2 - 1) ^ 2 / beta2 := by field_simp [hb2_ne]; ring
    linarith [div_pos (sq_pos_of_pos (by linarith : 0 < beta2 - 1)) hb2_pos]
  have hb1_lt : beta1 < 1 := by
    have := sq_lt_sq.mp (by linarith [sq_pos_of_pos ha1] : beta1 ^ 2 < 1 ^ 2)
    rwa [abs_of_pos hb1, abs_one] at this
  have hIIB : RegionIIB b omega := by
    rw [regionIIB_def]; set M : ℝ := beta2 ^ 2 + beta2⁻¹ ^ 2
    have hw_alt : omega = -(M - 2 + 4 * beta1 ^ 2) / 4 := by
      dsimp only [omega, M]; rw [ha1_sq]; ring
    exact ⟨by have : b - (1 + omega) ^ 2 = (M - 2) * alpha1 ^ 2 := by
                rw [hw_alt, ha1_sq]; dsimp only [b, M]; ring
              linarith [mul_pos (by linarith : 0 < M - 2) (sq_pos_of_pos ha1)],
      by have : (1 - omega) ^ 2 - b = beta1 ^ 2 * (M + 2) := by rw [hw_alt]; dsimp only [b, M]; ring
         linarith [mul_pos (sq_pos_of_pos hb1) (by linarith : 0 < M + 2)],
      by rw [hw_alt]; linarith [sq_pos_of_pos hb1]⟩
  rcases vieta_of_pair_real omega b hS1 hS2 (by dsimp only [omega]; ring)
    (by dsimp only [omega, b]; rw [ha1_sq]; ring) with ⟨hv1, hv2⟩
  rcases kamchatnov_of_diffs hA1 hB1 hA2 hB2 with ⟨hk1', hk2', hk3', hk4'⟩
  have hk1 : kamchatnovU1 lam1 lam2 = (u2 : ℂ) := by
    rw [hk1', ← mul_sub, neg_quarter_mul_I_sq]; dsimp only [u2]; push_cast; ring
  have hk3 : kamchatnovU3 lam1 lam2 = (u1 : ℂ) := by
    rw [hk3', ← mul_add, neg_quarter_mul_I_sq]; dsimp only [u1]; push_cast; ring
  have hk2 : kamchatnovU2 lam1 lam2 = (gamma : ℂ) + I * (eta : ℂ) := by
    rw [hk2']; dsimp only [gamma, eta]; push_cast
    linear_combination -(1 / 4 : ℂ) * ((beta2 : ℂ) - (beta2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
  have hk4 : kamchatnovU4 lam1 lam2 = (gamma : ℂ) - I * (eta : ℂ) := by
    rw [hk4']; dsimp only [gamma, eta]; push_cast
    linear_combination -(1 / 4 : ℂ) * ((beta2 : ℂ) - (beta2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
  refine ⟨hIIB, hv1, hv2, hk3, hk1, hk2, hk4,
    by dsimp only [u2]; exact div_pos (sq_pos_of_ne_zero (by linarith)) (by norm_num),
    by have : u1 - u2 = 2 * beta1 * (beta2 + beta2⁻¹) := by dsimp only [u1, u2]; ring
       linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hb1)
         (by linarith : 0 < beta2 + beta2⁻¹)],
    mul_pos ha1 hdiff_pos, fun xi ↦ ?_⟩
  have hfac := quarticR_eq_prod_kamchatnov hlam1_ne hlam2_ne hv1 hv2 (xi : ℂ)
  rw [quarticR_ofReal, hk1, hk2, hk3, hk4, show ((xi : ℂ) - (u2 : ℂ)) *
    ((xi : ℂ) - ((gamma : ℂ) + I * (eta : ℂ))) * ((xi : ℂ) - (u1 : ℂ)) *
    ((xi : ℂ) - ((gamma : ℂ) - I * (eta : ℂ))) = ((xi : ℂ) - (u1 : ℂ)) * ((xi : ℂ) - (u2 : ℂ)) *
      ((((xi - gamma : ℝ) : ℂ) + I * (eta : ℂ)) *
        (((xi - gamma : ℝ) : ℂ) - I * (eta : ℂ))) by push_cast; ring, mul_conj_re_im] at hfac
  exact_mod_cast hfac

/-- Counterexample to the swapped `u_1` and `u_2` ordering in `RegionIII` for all
`1 < \beta_1 < \beta_2` and concretely at `\beta_1 = 11/10`, `\beta_2 = 14/10`. -/
theorem sec64_root_order_counterexample :
    (∀ beta1 beta2 : ℝ, 1 < beta1 → beta1 < beta2 →
      (beta1 - beta1⁻¹ + beta2 - beta2⁻¹) ^ 2 / 4 <
        (beta1 + beta1⁻¹ + beta2 + beta2⁻¹) ^ 2 / 4) ∧
    (let beta1 : ℝ := 11 / 10; let beta2 : ℝ := 14 / 10
     (beta1 - beta1⁻¹ + beta2 - beta2⁻¹) ^ 2 / 4 <
       (beta1 + beta1⁻¹ + beta2 + beta2⁻¹) ^ 2 / 4) := by
  refine ⟨fun beta1 beta2 hb1 hb12 ↦ ?_, by norm_num⟩
  have hb1_pos : 0 < beta1 := by linarith
  have hb2_pos : 0 < beta2 := by linarith
  have h1 : beta1⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have h2 : beta2⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hp : 0 < beta1⁻¹ + beta2⁻¹ := by positivity
  exact sq_div_four_lt (by linarith) (by linarith)

/-- Repaired parameterization in `RegionIII` for `\lambda_{1,2} = i\beta_{1,2}` with
`1 < \beta_1 < \beta_2`, proving `0 < u_4 < u_3 < \sqrt{b} < u_2 < u_1` and the real factorization
of `quarticRReal`. -/
theorem sec64_parameterization {beta1 beta2 : ℝ} (hb1 : 1 < beta1) (hb12 : beta1 < beta2) :
    let lam1 : ℂ := I * (beta1 : ℂ); let lam2 : ℂ := I * (beta2 : ℂ)
    let omega : ℝ := -(beta1 ^ 2 + beta1⁻¹ ^ 2 + beta2 ^ 2 + beta2⁻¹ ^ 2) / 4
    let b : ℝ := (beta1 ^ 2 + beta1⁻¹ ^ 2 - beta2 ^ 2 - beta2⁻¹ ^ 2) ^ 2 / 16
    let u1 : ℝ := (beta1 + beta1⁻¹ + beta2 + beta2⁻¹) ^ 2 / 4
    let u2 : ℝ := (beta1 - beta1⁻¹ + beta2 - beta2⁻¹) ^ 2 / 4
    let u3 : ℝ := (beta1 - beta1⁻¹ - beta2 + beta2⁻¹) ^ 2 / 4
    let u4 : ℝ := (beta1 + beta1⁻¹ - beta2 - beta2⁻¹) ^ 2 / 4
    RegionIII b omega ∧ 4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 ∧
    4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = (lam1 ^ 2 + lam1⁻¹ ^ 2) * (lam2 ^ 2 + lam2⁻¹ ^ 2) ∧
    kamchatnovU3 lam1 lam2 = (u1 : ℂ) ∧ kamchatnovU4 lam1 lam2 = (u2 : ℂ) ∧
    kamchatnovU2 lam1 lam2 = (u3 : ℂ) ∧ kamchatnovU1 lam1 lam2 = (u4 : ℂ) ∧
    0 < u4 ∧ u4 < u3 ∧ u3 < Real.sqrt b ∧ Real.sqrt b < u2 ∧ u2 < u1 ∧
    ∀ xi : ℝ, quarticRReal omega b xi = (xi - u1) * (xi - u2) * (xi - u3) * (xi - u4) := by
  intro lam1 lam2 omega b u1 u2 u3 u4
  have hb1_pos : 0 < beta1 := by linarith
  have hb2_pos : 0 < beta2 := by linarith
  have hb1_ne : beta1 ≠ 0 := hb1_pos.ne'; have hb2_ne : beta2 ≠ 0 := hb2_pos.ne'
  rcases imag_axis_alg hb1_ne with ⟨hlam1_ne, _, hA1, hB1, hS1⟩
  rcases imag_axis_alg hb2_ne with ⟨hlam2_ne, _, hA2, hB2, hS2⟩
  set m1 : ℝ := beta1 - beta1⁻¹; set m2 : ℝ := beta2 - beta2⁻¹
  set p1 : ℝ := beta1 + beta1⁻¹; set p2 : ℝ := beta2 + beta2⁻¹
  have hm1_pos : 0 < m1 := by dsimp only [m1]; linarith [inv_lt_one_of_one_lt₀ hb1]
  have hp_diff : p2 - p1 = (beta2 - beta1) * (1 - (beta1 * beta2)⁻¹) := by
    dsimp only [p1, p2]; field_simp [hb1_ne, hb2_ne]; ring
  have hm_diff : m2 - m1 = (beta2 - beta1) * (1 + (beta1 * beta2)⁻¹) := by
    dsimp only [m1, m2]; field_simp [hb1_ne, hb2_ne]; ring
  have hprod_gt : 1 < beta1 * beta2 := by
    simpa using mul_lt_mul hb1 (by linarith) zero_lt_one hb1_pos.le
  have hp_diff_pos : 0 < p2 - p1 :=
    hp_diff ▸ mul_pos (by linarith) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hprod_gt))
  have hpm_lt : p2 - p1 < m2 - m1 := by
    rw [hp_diff, hm_diff]
    exact mul_lt_mul_of_pos_left (by linarith [show 0 < (beta1 * beta2)⁻¹ by positivity])
      (by linarith)
  have hm_diff_pos : 0 < m2 - m1 := lt_trans hp_diff_pos hpm_lt
  have hm2_pos : 0 < m2 := by linarith
  have hm_sum_pos : 0 < m2 + m1 := by linarith
  have hm1_sq : beta1 ^ 2 = m1 ^ 2 + 2 - beta1⁻¹ ^ 2 := sq_eq_sub_inv_sq hb1_ne
  have hm2_sq : beta2 ^ 2 = m2 ^ 2 + 2 - beta2⁻¹ ^ 2 := sq_eq_sub_inv_sq hb2_ne
  have hb_eq : b = ((m2 - m1) * (m2 + m1) / 4) ^ 2 := by dsimp only [b]; rw [hm1_sq, hm2_sq]; ring
  have hsb_eq : Real.sqrt b = (m2 - m1) * (m2 + m1) / 4 := hb_eq ▸ Real.sqrt_sq (by positivity)
  have hIII : RegionIII b omega := by
    rw [regionIII_def]
    have hw_eq : omega = -1 - (m1 ^ 2 + m2 ^ 2) / 4 := by
      dsimp only [omega]; rw [hm1_sq, hm2_sq]; ring
    exact ⟨by rw [hb_eq]; positivity,
      by have : (1 + omega) ^ 2 - b = m1 ^ 2 * m2 ^ 2 / 4 := by rw [hw_eq, hb_eq]; ring
         linarith [show 0 < m1 ^ 2 * m2 ^ 2 / 4 by positivity],
      by rw [hw_eq]; linarith [sq_pos_of_pos hm1_pos, sq_pos_of_pos hm2_pos]⟩
  rcases vieta_of_pair_real omega b hS1 hS2 (by dsimp only [omega]; ring)
    (by dsimp only [omega, b]; ring) with ⟨hv1, hv2⟩
  rcases kamchatnov_of_diffs hA1 hB1 hA2 hB2 with ⟨hk1', hk2', hk3', hk4'⟩
  have hk1 : kamchatnovU1 lam1 lam2 = (u4 : ℂ) := by
    rw [hk1', ← mul_sub, neg_quarter_mul_I_sq]; dsimp only [u4, p1, p2]; push_cast; ring
  have hk2 : kamchatnovU2 lam1 lam2 = (u3 : ℂ) := by
    rw [hk2', ← mul_sub, neg_quarter_mul_I_sq]; dsimp only [u3, m1, m2]; push_cast; ring
  have hk3 : kamchatnovU3 lam1 lam2 = (u1 : ℂ) := by
    rw [hk3', ← mul_add, neg_quarter_mul_I_sq]; dsimp only [u1, p1, p2]; push_cast; ring
  have hk4 : kamchatnovU4 lam1 lam2 = (u2 : ℂ) := by
    rw [hk4', ← mul_add, neg_quarter_mul_I_sq]; dsimp only [u2, m1, m2]; push_cast; ring
  have hu4_eq : u4 = (p2 - p1) ^ 2 / 4 := by dsimp only [u4, p1, p2]; ring
  have hu3_eq : u3 = (m2 - m1) ^ 2 / 4 := by dsimp only [u3, m1, m2]; ring
  have hu2_eq : u2 = (m2 + m1) ^ 2 / 4 := by dsimp only [u2, m1, m2]; ring
  exact ⟨hIII, hv1, hv2, hk3, hk4, hk2, hk1,
    by rw [hu4_eq]; positivity, by rw [hu4_eq, hu3_eq]; exact sq_div_four_lt hp_diff_pos.le hpm_lt,
    by rw [hu3_eq, hsb_eq, sq]
       exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hm_diff_pos)
         (by norm_num),
    by rw [hsb_eq, hu2_eq, sq]
       exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hm_sum_pos)
         (by norm_num),
    sec64_root_order_counterexample.1 beta1 beta2 hb1 hb12,
    quarticRReal_of_kamchatnov_perm hlam1_ne hlam2_ne hv1 hv2
      (fun z ↦ by rw [hk1, hk2, hk3, hk4]; ring)⟩

private lemma sq_add_inv_sq_ge_two {x : ℝ} (hx : x ≠ 0) : 2 ≤ x ^ 2 + x⁻¹ ^ 2 := by
  linarith [sq_eq_sub_inv_sq hx, sq_nonneg (x - x⁻¹)]

/-- Along `b = 0`, nonzero roots of `P(\lambda)` satisfy `\lambda^2 + \lambda^{-2} = 2\omega`,
coalescing on `\mathbb{S}^1` for `\omega \in (-1, 1)`, `\mathbb{R}` for `\omega > 1`, and
`i\mathbb{R}` for `\omega < -1`. -/
theorem boundary_b_zero_roots {omega : ℝ} {lam : ℂ} (hlam : lam ≠ 0) :
    (characteristicP omega 0 lam = 0 ↔ lam ^ 2 + 1 / lam ^ 2 = 2 * (omega : ℂ)) ∧
    (characteristicP omega 0 lam = 0 → ((-1 < omega ∧ omega < 1 → ‖lam‖ = 1) ∧
      (1 < omega → lam.im = 0) ∧ (omega < -1 → lam.re = 0))) := by
  have hiff : characteristicP omega 0 lam = 0 ↔ lam ^ 2 + 1 / lam ^ 2 = 2 * (omega : ℂ) := by
    rw [characteristicP_def, ofReal_zero, sub_zero]
    exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left
      (by norm_num))), fun h ↦ by rw [h, sub_self]; simp⟩
  refine ⟨hiff, fun hP ↦ ?_⟩
  have hS : lam ^ 2 + lam⁻¹ ^ 2 = ((2 * omega : ℝ) : ℂ) := by
    rw [inv_pow, ← one_div, hiff.mp hP]; push_cast; rfl
  rcases (im_sq_add_inv_sq_eq_zero_iff lam).mp (by rw [hS, ofReal_im]) with hr0 | hi0 | hn1
  · have hlam_eq : lam = I * (lam.im : ℂ) := by apply Complex.ext <;> simp [hr0]
    have hy_ne : lam.im ≠ 0 := fun hi ↦ hlam (Complex.ext hr0 hi)
    rcases imag_axis_alg hy_ne with ⟨_, _, _, _, hSi⟩
    have h1 := hS; rw [hlam_eq, hSi] at h1
    have hle : omega ≤ -1 := by linarith [ofReal_injective h1, sq_add_inv_sq_ge_two hy_ne]
    exact ⟨fun ⟨hlo, _⟩ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ hr0⟩
  · have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (hi0.trans (ofReal_im _).symm)
    have hx_ne : lam.re ≠ 0 := fun hr ↦ hlam (Complex.ext hr hi0)
    have h1 : ((lam.re ^ 2 + lam.re⁻¹ ^ 2 : ℝ) : ℂ) = ((2 * omega : ℝ) : ℂ) := by
      rw [← hS, hlam_eq]; push_cast; rfl
    have hge : 1 ≤ omega := by linarith [ofReal_injective h1, sq_add_inv_sq_ge_two hx_ne]
    exact ⟨fun ⟨_, hhi⟩ ↦ by linarith, fun _ ↦ hi0, fun _ ↦ by linarith⟩
  · have h1 := hS
    rw [inv_pow, Complex.inv_eq_conj (by rw [norm_pow, hn1, one_pow]), Complex.add_conj] at h1
    have habs := abs_le.mp ((Complex.abs_re_le_norm (lam ^ 2)).trans_eq
      (by rw [norm_pow, hn1, one_pow]))
    have heq := ofReal_injective h1
    exact ⟨fun _ ↦ hn1, fun _ ↦ by linarith [habs.2], fun _ ↦ by linarith [habs.1]⟩

private lemma boundary_pm_sq_factor {omega b c : ℝ} {s lam : ℂ} (hlam : lam ≠ 0)
    (hs : s ^ 2 = 1 ∨ s ^ 2 = -1)
    (hfac : characteristicP omega b lam = (1 / 4 : ℂ) * (lam ^ 2 + 1 / lam ^ 2 - 2 * s ^ 2) *
      (lam ^ 2 + 1 / lam ^ 2 - 2 * (c : ℂ))) :
    characteristicP omega b lam = 0 ↔
      lam = s ∨ lam = -s ∨ lam ^ 2 + 1 / lam ^ 2 = 2 * (c : ℂ) := by
  have hroot : lam ^ 2 + 1 / lam ^ 2 - 2 * s ^ 2 = 0 ↔ lam = s ∨ lam = -s := by
    have hsq : lam ^ 2 + 1 / lam ^ 2 - 2 * s ^ 2 = (lam ^ 2 - s ^ 2) ^ 2 / lam ^ 2 := by
      rcases hs with hs1 | hs1 <;> (field_simp [hlam]; rw [hs1]; ring)
    rw [hsq, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    simp [pow_ne_zero 2 hlam]
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp only [show (1 / 4 : ℂ) ≠ 0 by norm_num, false_or, hroot, sub_eq_zero, or_assoc]

/-- Along `b = (1 - \omega)^2`, four roots of `P(\lambda)` coalesce at `\pm 1`. -/
theorem boundary_one_sub_omega_sq_roots (omega : ℝ) {lam : ℂ} (hlam : lam ≠ 0) :
    characteristicP omega ((1 - omega) ^ 2) lam = 0 ↔
      lam = 1 ∨ lam = -1 ∨ lam ^ 2 + 1 / lam ^ 2 = 2 * ((2 * omega - 1 : ℝ) : ℂ) :=
  boundary_pm_sq_factor hlam (Or.inl (one_pow 2)) (by rw [characteristicP_def]; push_cast; ring)

/-- Along `b = (1 + \omega)^2`, four roots of `P(\lambda)` coalesce at `\pm i`. -/
theorem boundary_one_add_omega_sq_roots (omega : ℝ) {lam : ℂ} (hlam : lam ≠ 0) :
    characteristicP omega ((1 + omega) ^ 2) lam = 0 ↔
      lam = I ∨ lam = -I ∨ lam ^ 2 + 1 / lam ^ 2 = 2 * ((2 * omega + 1 : ℝ) : ℂ) :=
  boundary_pm_sq_factor hlam (Or.inr Complex.I_sq)
    (by rw [characteristicP_def, Complex.I_sq]; push_cast; ring)

/-! ### Characterization of Root-Locus Stability Predicates -/

private lemma re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero {lam : ℂ} (hlam : lam ≠ 0) :
    lam.re ^ 2 = lam.im ^ 2 ↔ (lam ^ 2 + lam⁻¹ ^ 2).re = 0 := by
  have hpos : 0 < 1 + (Complex.normSq (lam ^ 2))⁻¹ := by
    linarith [inv_pos.mpr (Complex.normSq_pos.mpr (pow_ne_zero 2 hlam))]
  have hre_sq : (lam ^ 2).re = lam.re ^ 2 - lam.im ^ 2 := by simp [sq, mul_re]
  have hre_sum : (lam ^ 2 + lam⁻¹ ^ 2).re = (lam ^ 2).re * (1 + (Complex.normSq (lam ^ 2))⁻¹) := by
    rw [inv_pow, add_re, inv_re]; ring
  rw [hre_sum, mul_eq_zero, hre_sq]
  exact ⟨fun h ↦ Or.inl (sub_eq_zero.mpr h), fun h ↦ sub_eq_zero.mp (h.resolve_right hpos.ne')⟩
private lemma rootsOnDiagonals_of_regionI_omega_zero {b : ℝ} (hI : RegionI b 0) :
    RootsOnDiagonals 0 b := by
  rw [regionI_def] at hI; intro lam hlam hP; rw [re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero hlam]
  rw [characteristicP_def, ofReal_zero, mul_zero, sub_zero, div_eq_mul_inv (1 : ℂ) (lam ^ 2),
    one_mul, ← inv_pow] at hP
  set z : ℂ := lam ^ 2 + lam⁻¹ ^ 2
  have hsq : z ^ 2 = ((4 * b : ℝ) : ℂ) := by push_cast; linear_combination 4 * hP
  have him := congrArg im hsq; have hre := congrArg re hsq
  simp only [sq, mul_im, mul_re, ofReal_im, ofReal_re] at him hre
  rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with hz_re | hz_im
  · exact hz_re
  · exfalso; rw [hz_im, mul_zero, sub_zero] at hre; nlinarith [mul_self_nonneg z.re]
private lemma omega_eq_zero_of_regionI_imagOrDiag {b omega : ℝ}
    (hI : RegionI b omega) (h : RootsOnImagOrDiagonals omega b) : omega = 0 := by
  rcases (prop_roots_regionI hI).1 with ⟨lam1, lam2, hre1, _, _, hconj, hv1, hv2⟩
  have hne1 : lam1 ≠ 0 := fun h0 ↦ hre1.ne' (by simp [h0])
  have hne2 : lam2 ≠ 0 := hconj ▸ (map_ne_zero (starRingEnd ℂ)).mpr hne1
  have hreS1 := (re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero hne1).mp
    ((h lam1 hne1 (characteristicP_root_pair hne1 hne2 hv1 hv2).1).resolve_left hre1.ne')
  have hS2 : lam2 ^ 2 + lam2⁻¹ ^ 2 = starRingEnd ℂ (lam1 ^ 2 + lam1⁻¹ ^ 2) := by
    rw [hconj, ← map_pow, ← map_inv₀, ← map_pow, ← map_add]
  have hre_v1 := congrArg re hv1
  rw [show lam1 ^ 2 + lam1⁻¹ ^ 2 + lam2 ^ 2 + lam2⁻¹ ^ 2 =
      (lam1 ^ 2 + lam1⁻¹ ^ 2) + (lam2 ^ 2 + lam2⁻¹ ^ 2) by ring,
    hS2, Complex.add_conj, ofReal_re, hreS1, mul_zero] at hre_v1
  have hw4 : 4 * omega = 0 := by simpa using hre_v1
  linarith
private lemma not_rootsOnImagOrDiagonals_of_regionIIA {b omega : ℝ}
    (hIIA : RegionIIA b omega) : ¬ RootsOnImagOrDiagonals omega b := by
  intro h; rcases regionIIA_bounds hIIA with ⟨hb, hsb_pos, hc1_lo, hc1_hi, hc2_lo, hc2_hi⟩
  rcases unitCircle_root_of_abs_lt_one hc1_lo hc1_hi with ⟨_, _, _, _, _, hre1, _, hS1⟩
  rcases unitCircle_root_of_abs_lt_one hc2_lo hc2_hi with ⟨_, _, _, _, _, hre2, _, hS2⟩
  rcases vieta_of_real_pair_sums hb.le hS1 hS2 with ⟨hv1, hv2⟩
  have hne1 := exp_ne_zero (I * ((Real.arccos (omega + Real.sqrt b) / 2 : ℝ) : ℂ))
  have hne2 := exp_ne_zero (I * ((Real.arccos (omega - Real.sqrt b) / 2 : ℝ) : ℂ))
  rcases characteristicP_root_pair hne1 hne2 hv1 hv2 with ⟨hr1_0, hr2_0⟩
  have hr1 := (re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero hne1).mp
    ((h _ hne1 hr1_0).resolve_left hre1.ne')
  have hr2 := (re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero hne2).mp
    ((h _ hne2 hr2_0).resolve_left hre2.ne')
  have hc1 : 2 * (omega + Real.sqrt b) = 0 := by simpa using hr1.symm.trans (congrArg re hS1)
  have hc2 : 2 * (omega - Real.sqrt b) = 0 := by simpa using hr2.symm.trans (congrArg re hS2)
  linarith
private lemma regionIIB_witness {b omega : ℝ} (hIIB : RegionIIB b omega) :
    ∃ (lam1 : ℂ) (beta2 : ℝ), lam1 ≠ 0 ∧ 0 < lam1.re ∧ 1 < beta2 ∧
      lam1 ^ 2 + lam1⁻¹ ^ 2 = 2 * ((omega + Real.sqrt b : ℝ) : ℂ) ∧
      4 * (omega : ℂ) = lam1 ^ 2 + lam1⁻¹ ^ 2 + (I * (beta2 : ℂ)) ^ 2 + (I * (beta2 : ℂ))⁻¹ ^ 2 ∧
      4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) =
        (lam1 ^ 2 + lam1⁻¹ ^ 2) * ((I * (beta2 : ℂ)) ^ 2 + (I * (beta2 : ℂ))⁻¹ ^ 2) := by
  rcases regionIIB_bounds hIIB with ⟨hb, hc1_lo, hc1_hi, hc2_lt⟩
  rcases unitCircle_root_of_abs_lt_one hc1_lo hc1_hi with ⟨_, _, _, _, _, hre1, _, hS1⟩
  rcases imag_root_of_lt_neg_one hc2_lt with ⟨hb2, _, _, _, hS2⟩
  rcases vieta_of_real_pair_sums hb.le hS1 hS2 with ⟨hv1, hv2⟩
  exact ⟨_, _, exp_ne_zero _, hre1, hb2, hS1, hv1, hv2⟩

/-- Across the periodic-wave existence regions, all nonzero roots of `P(\lambda)` lie on
`i\mathbb{R}` if and only if `(b, \omega)` belongs to `RegionIII`. -/
theorem rootsOnImagAxis_iff_of_periodicRegion {b omega : ℝ}
    (hreg : RegionI b omega ∨ RegionIIA b omega ∨ RegionIIB b omega ∨ RegionIII b omega) :
    RootsOnImagAxis omega b ↔ RegionIII b omega := by
  refine ⟨fun himag ↦ ?_,
    fun hIII lam hlam hP ↦ ((prop_roots_regionIII hIII).2.2.2.2.2.2.2.2.2.2 lam hlam hP).1⟩
  rcases hreg with hI | hIIA | hIIB | hIII
  · rcases (prop_roots_regionI hI).1 with ⟨lam1, lam2, hre1, _, _, hconj, hv1, hv2⟩
    have hne1 : lam1 ≠ 0 := fun h0 ↦ hre1.ne' (by simp [h0])
    have hne2 : lam2 ≠ 0 := hconj ▸ (map_ne_zero (starRingEnd ℂ)).mpr hne1
    exact absurd (himag lam1 hne1 (characteristicP_root_pair hne1 hne2 hv1 hv2).1) hre1.ne'
  · rcases prop_roots_regionIIA hIIA with ⟨_, _, _, _, _, hre1, _, _, _, _, hv1, hv2, _⟩
    exact absurd (himag _ (exp_ne_zero _)
      (characteristicP_root_pair (exp_ne_zero _) (exp_ne_zero _) hv1 hv2).1) hre1.ne'
  · rcases regionIIB_witness hIIB with ⟨lam1, beta2, hne1, hre1, hb2, _, hv1, hv2⟩
    have hne2 : I * (beta2 : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
    exact absurd (himag lam1 hne1 (characteristicP_root_pair hne1 hne2 hv1 hv2).1) hre1.ne'
  · exact hIII

/-- Across the periodic-wave existence regions, all nonzero roots of `P(\lambda)` lie on the
diagonals `\mathrm{Re}(\lambda)^2 = \mathrm{Im}(\lambda)^2` if and only if `RegionI b omega` and
`\omega = 0`. -/
theorem rootsOnDiagonals_iff_of_periodicRegion {b omega : ℝ}
    (hreg : RegionI b omega ∨ RegionIIA b omega ∨ RegionIIB b omega ∨ RegionIII b omega) :
    RootsOnDiagonals omega b ↔ RegionI b omega ∧ omega = 0 := by
  refine ⟨fun hdiag ↦ ?_, fun ⟨hI, h0⟩ ↦ h0 ▸ rootsOnDiagonals_of_regionI_omega_zero (h0 ▸ hI)⟩
  have hunion : RootsOnImagOrDiagonals omega b := fun lam hlam hP ↦ Or.inr (hdiag lam hlam hP)
  rcases hreg with hI | hIIA | hIIB | hIII
  · exact ⟨hI, omega_eq_zero_of_regionI_imagOrDiag hI hunion⟩
  · exact absurd hunion (not_rootsOnImagOrDiagonals_of_regionIIA hIIA)
  · rcases regionIIB_witness hIIB with ⟨lam1, beta2, hne1, _, hb2, _, hv1, hv2⟩
    have hne2 : I * (beta2 : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
    have hd2 := hdiag _ hne2 (characteristicP_root_pair hne1 hne2 hv1 hv2).2
    simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, mul_im] at hd2; nlinarith
  · rcases prop_roots_regionIII hIII with ⟨hb1, _, hre1, him1, _, _, _, _, hv1, hv2, _⟩
    have hne1 : I * ((Real.sqrt (-(omega + Real.sqrt b + 1) / 2) +
        Real.sqrt (-(omega + Real.sqrt b - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
    have hne2 : I * ((Real.sqrt (-(omega - Real.sqrt b + 1) / 2) +
        Real.sqrt (-(omega - Real.sqrt b - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
    have hd1 := hdiag _ hne1 (characteristicP_root_pair hne1 hne2 hv1 hv2).1
    rw [hre1, him1] at hd1; nlinarith

/-- Across the periodic-wave existence regions, `RootsGlobalDisjunction omega b` holds if and only
if `(b, \omega)` lies in `RegionIII` or along `RegionI b omega ∧ \omega = 0`. -/
theorem rootsGlobalDisjunction_iff_of_periodicRegion {b omega : ℝ}
    (hreg : RegionI b omega ∨ RegionIIA b omega ∨ RegionIIB b omega ∨ RegionIII b omega) :
    RootsGlobalDisjunction omega b ↔ RegionIII b omega ∨ (RegionI b omega ∧ omega = 0) :=
  or_congr (rootsOnImagAxis_iff_of_periodicRegion hreg)
    (rootsOnDiagonals_iff_of_periodicRegion hreg)

/-- Across the periodic-wave existence regions, `RootsOnImagOrDiagonals omega b` holds if and only
if `(b, \omega)` lies in `RegionIII`, on `RegionI` with `\omega = 0`, or on `\omega + \sqrt{b} = 0`
inside `RegionIIB`. -/
theorem rootsOnImagOrDiagonals_iff_of_periodicRegion {b omega : ℝ}
    (hreg : RegionI b omega ∨ RegionIIA b omega ∨ RegionIIB b omega ∨ RegionIII b omega) :
    RootsOnImagOrDiagonals omega b ↔ RegionIII b omega ∨ (RegionI b omega ∧ omega = 0) ∨
      (RegionIIB b omega ∧ omega + Real.sqrt b = 0) := by
  constructor
  · intro hunion; rcases hreg with hI | hIIA | hIIB | hIII
    · exact Or.inr (Or.inl ⟨hI, omega_eq_zero_of_regionI_imagOrDiag hI hunion⟩)
    · exact absurd hunion (not_rootsOnImagOrDiagonals_of_regionIIA hIIA)
    · rcases regionIIB_witness hIIB with ⟨lam1, beta2, hne1, hre1, hb2, hS1, hv1, hv2⟩
      have hne2 : I * (beta2 : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
      have hr1 := (re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero hne1).mp
        ((hunion lam1 hne1 (characteristicP_root_pair hne1 hne2 hv1 hv2).1).resolve_left hre1.ne')
      have hc1 : 2 * (omega + Real.sqrt b) = 0 := by simpa using hr1.symm.trans (congrArg re hS1)
      exact Or.inr (Or.inr ⟨hIIB, by linarith⟩)
    · exact Or.inl hIII
  · rintro (hIII | ⟨hI, rfl⟩ | ⟨hIIB, hcurve⟩) lam hlam hP
    · exact Or.inl (((rootsOnImagAxis_iff_of_periodicRegion (Or.inr (Or.inr (Or.inr hIII)))).mpr
        hIII) lam hlam hP)
    · exact Or.inr (rootsOnDiagonals_of_regionI_omega_zero hI lam hlam hP)
    · rcases regionIIB_witness hIIB with ⟨lam1, beta2, hne1, _, hb2, hS1, hv1, hv2⟩
      have hne2 : I * (beta2 : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by linarith))
      rcases (characteristicP_eq_zero_iff_quadruplets hne1 hne2 hlam hv1 hv2).mp hP with h1 | h2
      · right; rw [re_sq_eq_im_sq_iff_re_add_inv_sq_eq_zero hlam, inQuadruplet_sq_add_inv_sq h1,
          hS1, hcurve]; simp
      · exact Or.inl (imag_quadruplet_locus hb2 h2).1

end Papers.arxiv_2409_02755
end
