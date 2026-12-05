module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.ZKRecurrence
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Nearly-Linear Limiting Matrix and Zhou–Kadanoff Thresholds

Formalization of the $2 \times 2$ limiting normal-velocity matrix, its eigenvalue modulus bounds,
and the critical restitution thresholds $r_{\mathrm{exist}}$ and $r_{\mathrm{stabi}}$ from
Sections 4.1–4.2 (`\eqref{EQUATSS3.4MatriLimitLinea}`, `\eqref{EQUATSS3.4ZKCl1CondiExist}`,
`\eqref{EQUATSS3.4ZKCl2CondiStabi}`) of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of
inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2402_13803.linearCollapseMat`, `linearCollapseMat_def`,
  `linearCollapseMat_charpoly`, `linearCollapseMat_eigenvalue_norm_lt_one`.
- `Papers.arxiv_2402_13803.rExist`, `rExist_def`, `rExist_pos`, `rExist_lt_one`, `rStabi`,
  `rStabi_def`, `rStabi_pos`, `rStabi_lt_rExist`, `rStabi_lt_one`, `collinear_existence_iff`.
- `Papers.arxiv_2402_13803.zkStabilityCurve`, `zkStabilityCurve_def`, `zkStabilityCurve_zero`,
  `zkStabilityCurve_one`, `zkStabilityCurve_strictMonoOn`, `zkStabilityCurve_rStabi`,
  `zkStabilityCurve_lt_one_iff`, `zkPhiMinus_div_sq_lt_one_iff`.

## Source correspondence

Corresponds to `main.tex`, Sections 4.1–4.2 (lines 1031–1132):
- `2 × 2` limiting matrix (`\eqref{EQUATSS3.4MatriLimitLinea}`): `linearCollapseMat`,
  `linearCollapseMat_charpoly`, `linearCollapseMat_eigenvalue_norm_lt_one`.
- Existence and stability thresholds (`\eqref{EQUATSS3.4ZKCl1CondiExist}`–
  `\eqref{EQUATSS3.4ZKCl2CondiStabi}`): `rExist`, `rStabi`, `collinear_existence_iff`,
  `zkStabilityCurve`, `zkStabilityCurve_rStabi`, `zkPhiMinus_div_sq_lt_one_iff`.

## Formalization Notes

None (the reversed inequality on `zkStabilityCurve r < -cos θ₀` in Section 4.3 is documented in
`Papers.arxiv_2402_13803.Errata` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_13803

open Polynomial

/-! ### 1. Limiting 2 × 2 matrix and eigenvalues -/

section LimitingMatrix2x2

/-- Limiting `2 × 2` normal-velocity transition matrix `\eqref{EQUATSS3.4MatriLimitLinea}` for a
nearly-linear collapse with restitution `r` and limit cosine `cosTheta`. -/
@[expose] noncomputable def linearCollapseMat (r cosTheta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -r; 1, -((1 + r) / 2 * cosTheta)]

/-- Definitional formula for `linearCollapseMat`. -/
theorem linearCollapseMat_def (r cosTheta : ℝ) :
    linearCollapseMat r cosTheta = !![0, -r; 1, -((1 + r) / 2 * cosTheta)] := rfl

/-- Exact characteristic polynomial of `linearCollapseMat r cosTheta`. -/
theorem linearCollapseMat_charpoly (r cosTheta : ℝ) :
    (linearCollapseMat r cosTheta).charpoly =
      X ^ 2 + C ((1 + r) / 2 * cosTheta) * X + C r := by
  apply Polynomial.funext
  intro x
  rw [linearCollapseMat_def, Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.reduceEq,
    ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul,
    eval_pow, eval_X, eval_C]
  ring

/-- Eigenvalue bounds for `linearCollapseMat r cosTheta`: for `0 < r < 1` and `|cosTheta| ≤ 1`,
every complex eigenvalue `μ` satisfies `‖μ‖ < 1`; when the discriminant is negative, `‖μ‖ ^ 2 = r`;
when `4 * √r / (1 + r) ≤ -cosTheta`, the discriminant is nonnegative and every eigenvalue is real
in `[0, (1 + r) / 2 * |cosTheta|)`. -/
theorem linearCollapseMat_eigenvalue_norm_lt_one {r cosTheta : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcos : |cosTheta| ≤ 1) {μ : ℂ}
    (hμ : ((linearCollapseMat r cosTheta).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ) :
    ‖μ‖ < 1 ∧
      (((1 + r) / 2 * cosTheta) ^ 2 - 4 * r < 0 → ‖μ‖ ^ 2 = r) ∧
      (4 * Real.sqrt r / (1 + r) ≤ -cosTheta →
        0 ≤ ((1 + r) / 2 * cosTheta) ^ 2 - 4 * r ∧ μ.im = 0 ∧
          μ.re ∈ Set.Ico 0 ((1 + r) / 2 * |cosTheta|)) := by
  let b : ℝ := (1 + r) / 2 * cosTheta
  have hroot : μ * μ + (b : ℂ) * μ + (r : ℂ) = 0 := by
    rw [linearCollapseMat_charpoly] at hμ
    simpa [IsRoot.def, pow_two, b] using hμ
  have hre : μ.re ^ 2 - μ.im ^ 2 + b * μ.re + r = 0 := by
    have h := congrArg Complex.re hroot
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    simpa only [← sq] using h
  have him : (2 * μ.re + b) * μ.im = 0 := by
    have h := congrArg Complex.im hroot
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at h
    linarith
  have hdiscr_neg : b ^ 2 - 4 * r < 0 → ‖μ‖ ^ 2 = r := fun hlt ↦ by
    have hy : μ.im ≠ 0 := fun hy0 ↦ by rw [hy0] at hre; nlinarith [sq_nonneg (2 * μ.re + b)]
    have hx : μ.re = -b / 2 := by linarith [(mul_eq_zero.mp him).resolve_right hy]
    have hy2 : μ.im ^ 2 = r - b ^ 2 / 4 := by rw [hx] at hre; linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hx, hy2]; ring
  have hdiscr_nonneg : 0 ≤ b ^ 2 - 4 * r → μ.im = 0 := fun hge ↦ by
    by_contra hy
    have hx : μ.re = -b / 2 := by linarith [(mul_eq_zero.mp him).resolve_right hy]
    have hy2 : μ.im ^ 2 = -(b ^ 2 - 4 * r) / 4 := by rw [hx] at hre; linarith
    nlinarith [sq_pos_of_ne_zero hy]
  have hα_lt : (1 + r) / 2 * |cosTheta| < 1 := by
    have h2 : (1 + r) / 2 * |cosTheta| ≤ (1 + r) / 2 * 1 :=
      mul_le_mul_of_nonneg_left hcos (by linarith)
    linarith
  have hnorm_lt : ‖μ‖ < 1 := by
    rcases lt_or_ge (b ^ 2 - 4 * r) 0 with hlt | hge
    · nlinarith [hdiscr_neg hlt, norm_nonneg μ]
    · have hy0 := hdiscr_nonneg hge
      have hb_abs : |b| = (1 + r) / 2 * |cosTheta| := by
        dsimp only [b]; rw [abs_mul, abs_of_pos (by linarith)]
      have hx_le : μ.re ^ 2 + r ≤ (1 + r) / 2 * |cosTheta| * |μ.re| := by
        have h1 : μ.re ^ 2 + r = -b * μ.re := by rw [hy0] at hre; linarith
        calc μ.re ^ 2 + r = -b * μ.re := h1
          _ ≤ |-b * μ.re| := le_abs_self _
          _ = (1 + r) / 2 * |cosTheta| * |μ.re| := by rw [abs_mul, abs_neg, hb_abs]
      have habs_lt : |μ.re| < 1 := by
        by_contra h1le
        have h1 : 1 ≤ |μ.re| := not_lt.mp h1le
        have hsq : |μ.re| ≤ μ.re ^ 2 := by nlinarith [sq_abs μ.re]
        have hlt1 : (1 + r) / 2 * |cosTheta| * |μ.re| < |μ.re| := by nlinarith [hα_lt, h1]
        linarith only [hr0, hsq, hx_le, hlt1]
      have hμ_eq : ‖μ‖ = |μ.re| := by
        rw [Complex.norm_def, Complex.normSq_apply, hy0, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs]
      linarith only [hμ_eq, habs_lt]
  refine ⟨hnorm_lt, hdiscr_neg, fun hcond ↦ ?_⟩
  have h1r : 0 < 1 + r := by linarith
  have hsqrt_pos : 0 < 4 * Real.sqrt r / (1 + r) := by positivity
  have hcos_neg : cosTheta < 0 := by linarith
  have hb_le : 2 * Real.sqrt r ≤ -b := by
    have hm := mul_le_mul_of_nonneg_left hcond (show 0 ≤ (1 + r) / 2 by linarith)
    have hid : (1 + r) / 2 * (4 * Real.sqrt r / (1 + r)) = 2 * Real.sqrt r := by
      field_simp [h1r.ne']; ring
    dsimp only [b]; linarith
  have hge : 0 ≤ b ^ 2 - 4 * r := by
    have hsq : (2 * Real.sqrt r) ^ 2 ≤ (-b) ^ 2 := by nlinarith [Real.sqrt_nonneg r]
    rw [mul_pow, Real.sq_sqrt hr0.le] at hsq; linarith
  have hy0 := hdiscr_nonneg hge
  have hx_eq : μ.re ^ 2 + b * μ.re + r = 0 := by rw [hy0] at hre; linarith
  let α : ℝ := (1 + r) / 2 * |cosTheta|
  have hα_eq : α = -b := by dsimp only [α, b]; rw [abs_of_neg hcos_neg]; ring
  have hα_pos : 0 < α := by rw [hα_eq]; linarith [Real.sqrt_pos.mpr hr0]
  have hprod : μ.re * (α - μ.re) = r := by rw [hα_eq]; linarith
  have hx_pos : 0 < μ.re := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by linarith : 0 ≤ α - μ.re)
    linarith
  have hrem_pos : 0 < α - μ.re := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos hx_pos.le (not_lt.mp hle)
    linarith
  exact ⟨hge, hy0, hx_pos.le, show μ.re < α by linarith⟩

end LimitingMatrix2x2

/-! ### 2. Necessary existence and stability thresholds (Section 4.2) -/

section Thresholds

/-- Collinear existence threshold `r_exist = 7 - 4 * √3`. -/
@[expose] noncomputable def rExist : ℝ := 7 - 4 * Real.sqrt 3

/-- Definitional formula for `rExist`. -/
theorem rExist_def : rExist = 7 - 4 * Real.sqrt 3 := rfl

/-- Positivity `0 < rExist`. -/
theorem rExist_pos : 0 < rExist := by
  have hs3 : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [rExist_def]; linarith

/-- Upper bound `rExist < 1`. -/
theorem rExist_lt_one : rExist < 1 := by
  have hs3 : 3 / 2 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [rExist_def]; linarith

/-- Collinear stability threshold `r_stabi = 9 - 4 * √5`. -/
@[expose] noncomputable def rStabi : ℝ := 9 - 4 * Real.sqrt 5

/-- Definitional formula for `rStabi`. -/
theorem rStabi_def : rStabi = 9 - 4 * Real.sqrt 5 := rfl

/-- Positivity `0 < rStabi`. -/
theorem rStabi_pos : 0 < rStabi := by
  have hs5 : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [rStabi_def]; linarith

/-- Strict ordering `rStabi < rExist`. -/
theorem rStabi_lt_rExist : rStabi < rExist := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : 1 + 2 * Real.sqrt 3 < 2 * Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 5]
  rw [rStabi_def, rExist_def]; linarith

/-- Upper bound `rStabi < 1`. -/
theorem rStabi_lt_one : rStabi < 1 := rStabi_lt_rExist.trans rExist_lt_one

/-- Collinear existence characterization (`main.tex:1121–1124`). -/
theorem collinear_existence_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (4 * Real.sqrt r / (1 + r) ≤ 1 ↔ r ≤ rExist) ∧
      (4 * Real.sqrt r / (1 + r) ≤ 1 ↔ 0 ≤ r ^ 2 - 14 * r + 1) := by
  have hden : 0 < 1 + r := by linarith
  have hquad : 4 * Real.sqrt r / (1 + r) ≤ 1 ↔ 0 ≤ r ^ 2 - 14 * r + 1 := by
    rw [div_le_one hden]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq : (4 * Real.sqrt r) ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [Real.sqrt_nonneg r]
      rw [mul_pow, Real.sq_sqrt hr0.le] at hsq; linarith
    · have hsq : (4 * Real.sqrt r) ^ 2 ≤ (1 + r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr0.le]; linarith
      nlinarith [Real.sqrt_nonneg r]
  have hfac : r ^ 2 - 14 * r + 1 = (rExist - r) * ((7 + 4 * Real.sqrt 3) - r) := by
    rw [rExist_def]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hpos_fac : 0 < (7 + 4 * Real.sqrt 3) - r := by linarith [Real.sqrt_nonneg 3]
  have hroot : 0 ≤ r ^ 2 - 14 * r + 1 ↔ r ≤ rExist := by
    rw [hfac]; exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg (sub_nonneg.mpr h) hpos_fac.le⟩
  exact ⟨hquad.trans hroot, hquad⟩

/-- Zhou–Kadanoff stability curve `r ↦ 2 * r ^ (1 / 3) * (1 + r ^ (1 / 3)) / (1 + r)`
(`\eqref{EQUATSS3.4ZKCl2CondiStabi}`). -/
@[expose] noncomputable def zkStabilityCurve (r : ℝ) : ℝ :=
  2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r)

/-- Definitional formula for `zkStabilityCurve`. -/
theorem zkStabilityCurve_def (r : ℝ) :
    zkStabilityCurve r = 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) := rfl

/-- Boundary value `zkStabilityCurve 0 = 0`. -/
@[simp]
theorem zkStabilityCurve_zero : zkStabilityCurve 0 = 0 := by
  rw [zkStabilityCurve_def, Real.zero_rpow (by norm_num)]; norm_num

/-- Boundary value `zkStabilityCurve 1 = 2`. -/
@[simp]
theorem zkStabilityCurve_one : zkStabilityCurve 1 = 2 := by
  rw [zkStabilityCurve_def, Real.one_rpow]; norm_num

/-- Strict monotonicity of `zkStabilityCurve` on `Set.Icc 0 1`. -/
theorem zkStabilityCurve_strictMonoOn : StrictMonoOn zkStabilityCurve (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  let t₁ : ℝ := r₁ ^ (1 / 3 : ℝ)
  let t₂ : ℝ := r₂ ^ (1 / 3 : ℝ)
  have ht_lt : t₁ < t₂ :=
    Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num) hr₁.1 hr₂.1 hlt
  have ht₁_nn : 0 ≤ t₁ := Real.rpow_nonneg hr₁.1 _
  have ht₂_nn : 0 ≤ t₂ := Real.rpow_nonneg hr₂.1 _
  have ht₂_le : t₂ ≤ 1 :=
    (Real.rpow_le_rpow hr₂.1 hr₂.2 (by norm_num)).trans_eq (Real.one_rpow _)
  have ht₁_cube : t₁ ^ 3 = r₁ := by
    have h := (Real.rpow_mul_natCast hr₁.1 (1 / 3 : ℝ) 3).symm
    have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h
  have ht₂_cube : t₂ ^ 3 = r₂ := by
    have h := (Real.rpow_mul_natCast hr₂.1 (1 / 3 : ℝ) 3).symm
    have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h
  rw [zkStabilityCurve_def, zkStabilityCurve_def,
    div_lt_div_iff₀ (by linarith [hr₁.1]) (by linarith [hr₂.1])]
  change 2 * t₁ * (1 + t₁) * (1 + r₂) < 2 * t₂ * (1 + t₂) * (1 + r₁)
  have hid : 2 * t₂ * (1 + t₂) * (1 + r₁) - 2 * t₁ * (1 + t₁) * (1 + r₂) =
      2 * (t₂ - t₁) * ((1 - t₁ ^ 2 * t₂ ^ 2) + (t₁ + t₂) * (1 - t₁ * t₂)) := by
    rw [← ht₁_cube, ← ht₂_cube]; ring
  have hprod_lt : t₁ * t₂ < 1 := by have : t₁ < 1 := ht_lt.trans_le ht₂_le; nlinarith
  have hpos_fac : 0 < (1 - t₁ ^ 2 * t₂ ^ 2) + (t₁ + t₂) * (1 - t₁ * t₂) := by
    have h1 : 0 < 1 - t₁ ^ 2 * t₂ ^ 2 := by nlinarith [mul_nonneg ht₁_nn ht₂_nn]
    have h2 : 0 ≤ (t₁ + t₂) * (1 - t₁ * t₂) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith [mul_pos (mul_pos two_pos (sub_pos.mpr ht_lt)) hpos_fac]

/-- Critical value `zkStabilityCurve rStabi = 1`. -/
theorem zkStabilityCurve_rStabi : zkStabilityCurve rStabi = 1 := by
  let u : ℝ := (3 - Real.sqrt 5) / 2
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu3 : u ^ 3 = rStabi := by
    rw [rStabi_def]
    calc u ^ 3 = (27 - 27 * Real.sqrt 5 + 9 * Real.sqrt 5 ^ 2 -
          Real.sqrt 5 * Real.sqrt 5 ^ 2) / 8 := by dsimp only [u]; ring
      _ = 9 - 4 * Real.sqrt 5 := by rw [hs5_sq]; ring
  have hpow : rStabi ^ (1 / 3 : ℝ) = u := by
    rw [← hu3, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]; norm_num
  have hu_root : u ^ 2 - 3 * u + 1 = 0 := by
    calc u ^ 2 - 3 * u + 1 = (Real.sqrt 5 ^ 2 - 5) / 4 := by dsimp only [u]; ring
      _ = 0 := by rw [hs5_sq]; ring
  rw [zkStabilityCurve_def, hpow, div_eq_one_iff_eq (by linarith [rStabi_pos])]
  calc 2 * u * (1 + u) = (1 + u ^ 3) - (1 + u) * (u ^ 2 - 3 * u + 1) := by ring
    _ = 1 + rStabi := by rw [hu3, hu_root]; ring

/-- Threshold equivalence on `(0, 1)`: `zkStabilityCurve r < 1 ↔ r < rStabi`. -/
theorem zkStabilityCurve_lt_one_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    zkStabilityCurve r < 1 ↔ r < rStabi := by
  rw [← zkStabilityCurve_rStabi]
  exact zkStabilityCurve_strictMonoOn.lt_iff_lt ⟨hr0.le, hr1.le⟩
    ⟨rStabi_pos.le, rStabi_lt_one.le⟩

/-- Exact equivalence for the Zhou–Kadanoff contraction condition on `(0, 1)`. -/
theorem zkPhiMinus_div_sq_lt_one_iff {r cosNeg : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcos : 4 * Real.sqrt r / (1 + r) ≤ cosNeg) :
    zkPhiMinus r cosNeg / (zkAlpha r cosNeg - zkPhiMinus r cosNeg) ^ 2 < 1 ↔
      zkStabilityCurve r < cosNeg := by
  let α := zkAlpha r cosNeg
  let φ := zkPhiMinus r cosNeg
  let ψ := α - φ
  have h1r : 0 < 1 + r := by linarith
  have hα_def : α = (1 + r) / 2 * cosNeg := rfl
  have h2r : 2 * Real.sqrt r ≤ α := by
    have hmul := mul_le_mul_of_nonneg_left hcos (show 0 ≤ (1 + r) / 2 by linarith)
    have hid : (1 + r) / 2 * (4 * Real.sqrt r / (1 + r)) = 2 * Real.sqrt r := by
      field_simp [h1r.ne']; ring
    linarith [hα_def]
  have hdisc : 0 ≤ α ^ 2 - 4 * r := by
    have hsq : (2 * Real.sqrt r) ^ 2 ≤ α ^ 2 := by nlinarith [Real.sqrt_nonneg r]
    rw [mul_pow, Real.sq_sqrt hr0.le] at hsq; linarith
  have hmul_eq : φ * ψ = r := by
    dsimp only [φ, ψ]; rw [zkPhiMinus_def]
    have hid : (α - Real.sqrt (α ^ 2 - 4 * r)) / 2 * (α - (α - Real.sqrt (α ^ 2 - 4 * r)) / 2) =
        (α ^ 2 - Real.sqrt (α ^ 2 - 4 * r) ^ 2) / 4 := by ring
    rw [hid, Real.sq_sqrt hdisc]; ring
  have hψ_ge : Real.sqrt r ≤ ψ := by
    dsimp only [ψ, φ]; rw [zkPhiMinus_def]; linarith [Real.sqrt_nonneg (α ^ 2 - 4 * r)]
  have hψ_pos : 0 < ψ := lt_of_lt_of_le (Real.sqrt_pos.mpr hr0) hψ_ge
  let t : ℝ := r ^ (1 / 3 : ℝ)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hr0 _
  have ht3 : t ^ 3 = r := by
    have h := (Real.rpow_mul_natCast hr0.le (1 / 3 : ℝ) 3).symm
    have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h
  have hsqrt_lt_t : Real.sqrt r < t := by
    have hs6 : Real.sqrt r ^ 6 < t ^ 6 := by
      have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
      calc Real.sqrt r ^ 6 = (Real.sqrt r ^ 2) ^ 3 := by ring
        _ = r ^ 3 := by rw [hs2]
        _ < r ^ 2 := by nlinarith [sq_pos_of_pos hr0]
        _ = (t ^ 3) ^ 2 := by rw [ht3]
        _ = t ^ 6 := by ring
    exact (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg r) ht0.le (by decide)).mp hs6
  have hψt_gt : r < ψ * t := by
    calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr0.le).symm
      _ ≤ ψ * Real.sqrt r := mul_le_mul_of_nonneg_right hψ_ge (Real.sqrt_nonneg r)
      _ < ψ * t := mul_lt_mul_of_pos_left hsqrt_lt_t hψ_pos
  have hratio : φ / ψ ^ 2 < 1 ↔ t < ψ := by
    have hrew : φ / ψ ^ 2 = r / ψ ^ 3 := by
      have hφ : φ = r / ψ := eq_div_of_mul_eq hψ_pos.ne' hmul_eq
      rw [hφ]; field_simp [hψ_pos.ne']
    rw [hrew, div_lt_one (pow_pos hψ_pos 3), ← ht3]
    exact ⟨fun h ↦ lt_of_not_ge fun hle ↦ not_le_of_gt h (pow_le_pow_left₀ hψ_pos.le hle 3),
      fun h ↦ pow_lt_pow_left₀ h ht0.le (by decide)⟩
  have hstab : zkStabilityCurve r < cosNeg ↔ t < ψ := by
    have hcurve : zkStabilityCurve r < cosNeg ↔ t * (1 + t) < α := by
      rw [zkStabilityCurve_def, hα_def]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hmul := mul_lt_mul_of_pos_left h (show 0 < (1 + r) / 2 by linarith)
        have hid : (1 + r) / 2 * (2 * t * (1 + t) / (1 + r)) = t * (1 + t) := by
          field_simp [h1r.ne']
        dsimp only [t] at *; linarith
      · have hmul := mul_lt_mul_of_pos_left h (show 0 < 2 / (1 + r) by positivity)
        have hid1 : 2 / (1 + r) * (t * (1 + t)) = 2 * t * (1 + t) / (1 + r) := by ring
        have hid2 : 2 / (1 + r) * ((1 + r) / 2 * cosNeg) = cosNeg := by field_simp [h1r.ne']
        dsimp only [t] at *; linarith
    have hid_alg : α - t * (1 + t) = (ψ - t) * (ψ * t - r) / (ψ * t) := by
      have hα_sum : α = ψ + r / ψ := by
        have h1 : φ = r / ψ := eq_div_of_mul_eq hψ_pos.ne' hmul_eq
        dsimp only [ψ] at h1 ⊢; linarith
      have hr_t : t * (1 + t) = t + r / t := by rw [← ht3]; field_simp [ht0.ne']
      rw [hα_sum, hr_t]; field_simp [hψ_pos.ne', ht0.ne']; ring
    have hden_pos : 0 < ψ * t := mul_pos hψ_pos ht0
    have hfac_pos : 0 < ψ * t - r := sub_pos.mpr hψt_gt
    rw [hcurve]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact sub_pos.mp ((mul_pos_iff_of_pos_right hfac_pos).mp
        ((div_pos_iff_of_pos_right hden_pos).mp (by linarith)))
    · have hpos : 0 < (ψ - t) * (ψ * t - r) / (ψ * t) :=
        div_pos (mul_pos (sub_pos.mpr h) hfac_pos) hden_pos
      linarith
  exact hratio.trans hstab.symm

end Thresholds

end Papers.arxiv_2402_13803
